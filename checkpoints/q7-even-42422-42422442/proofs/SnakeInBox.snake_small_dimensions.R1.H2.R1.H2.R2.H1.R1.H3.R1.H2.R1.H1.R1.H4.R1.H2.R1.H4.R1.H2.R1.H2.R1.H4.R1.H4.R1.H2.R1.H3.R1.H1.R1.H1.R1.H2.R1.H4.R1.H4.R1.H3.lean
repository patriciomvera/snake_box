import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s31483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 936846589766008882) (lf 57349)) (node (lf 2080595987) (lf 1144026468625399884) (lf 2080595987) (lf 2080595987)) (node (lf 12953460897) (lf 8265006123018195828766) (lf 12953460897) (lf 12953460897)) (node (lf 1827023) (lf 950352989259120652) (lf 1827023) (lf 1827023))) (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 819738698689249304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7969930299079227113608) (lf 113262583201856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 1004407182319927344) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 8265096191712208519192) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412305) (lf 9150503893848021368884) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657386792259289136) (lf 6124958620587021942796) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 1581209) (lf 918839882200645660) (lf 1581209) (lf 1581209)) (node (lf 103367511432038938879508502) (lf 9150593969139103825978) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457101795695841518534718) (lf 87970460631054) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3178801) (lf 8560054952304818077732) (lf 1204363)) (node (lf 88521357615255) (lf 9371630615761105649680) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943859833552900) (lf 136350985551916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 950349691261059092) (lf 942187) (lf 942187))) (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 1908901) (lf 7822194189957278826520) (lf 1908901) (lf 1908901)) (node (lf 8634004080183119200394) (lf 139651667968076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 7010393326728413020168) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 1116999920173121560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 819749693805658140) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595533) (lf 8264979114614571089974) (lf 132505178595533) (lf 132505178595533)) (node (lf 16174948529) (lf 1071944681640542220) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454618) (lf 1080976068271767580) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288981) (lf 9371864829330008408128) (lf 6510288981) (lf 6510288981)) (node (lf 1843393) (lf 8781532962685419290638) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630814725) (lf 3309885) (lf 7674638261661448142890) (lf 4630814725)) (node (lf 123705863954577) (lf 116557896908816) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302181895) (lf 9150593961442522431532) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 122608298491966) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 6715425574329711493144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027432077) (lf 6863008549512073887796) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 747685508200841224) (lf 16174915757) (lf 16174915757))) (node (node (lf 79724190736521) (lf 123158389325852) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170917) (lf 16107044892) (lf 12148170917) (lf 12148170917)) (node (lf 132506252353681) (lf 9371873831031705026614) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 7674611223571009454092) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 878307492667850806) (lf 3691241495) (lf 3691241495)) (node (lf 1423169371576303644) (lf 98966650126366) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15101272217) (lf 9150539933640156676168) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 1044931878358679600) (lf 2617368583)) (node (lf 1400995) (lf 9371765723749927010320) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 113261912113206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 950373881590972452) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234445) (lf 8264979098121896673304) (lf 11611234445) (lf 11611234445)) (node (lf 131405532717199) (lf 8855274923874838855732) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 6494019600652427411464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114909770817673) (lf 900827138461597726) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015642841255) (lf 918834384642424860) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 7600959380553625829434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264484952) (lf 882782500563746828) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10330573011789929414664) (lf 954868679756505152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911309471) (lf 7600869293167915466782) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 87970057805832) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 90170691846180) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1071961175657136190) (lf 155659)) (node (lf 10671579275) (lf 1144030866671910996) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 950363984375562252) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205143287027277830) (lf 3424599) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1035927981061849222) (lf 918817891967795224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 136352327729216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196222757368004680) (lf 1044957720908464176) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 87420906365067) (lf 87420906365067)) (node (lf 32439284441139) (lf 9372026936926361485336) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388905489) (lf 8265096207105371308084) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194289) (lf 7674485122781442850828) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 1116998272919437464) (lf 1080969471201902620) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 2023641) (lf 9372062984415078187066) (lf 2023641) (lf 2023641)) (node (lf 1148553160883421374) (lf 7674584203072756809742) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597587) (lf 3162419) (lf 7674638258362913259556) (lf 1597587)) (node (lf 105014166282383) (lf 900799095143366672) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111478853765) (lf 7084360466799689891884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1004407180440879124) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1908873) (lf 98966247473176) (lf 1908873) (lf 1908873)) (node (lf 12249052440094493458500) (lf 136353267253326) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925291) (lf 720654014831771656) (lf 1925291) (lf 1925291))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 1008900880973791260) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 7527136373262611120182) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 6493992581253686394892) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 16644333688) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362559541) (lf 1080977167783411740) (lf 4362559541) (lf 4362559541)) (node (lf 6510288969) (lf 9150512907644345892928) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 936826795603918862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 7674728333653995716650) (lf 13221568645)) (node (lf 864779649745617040) (lf 139647641436176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512007) (lf 109963242962996) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 116012436684880) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 7600869289869380583448) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 7600878312461798129716) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992568731861164) (lf 936836692550746120) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 88520417992841) (lf 136352529055772) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517749035156) (lf 837768490630152220) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906933904) (lf 9150593966940080570422) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130743) (lf 7010555458514021908492) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 1116992774085738550) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244511) (lf 109961766567966) (lf 35738356244511) (lf 35738356244511)) (node (lf 761939) (lf 9150666036628746534988) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 8781695128555888640080) (lf 13355786375)) (node (lf 10773348927599370608674) (lf 7527136352371890192400) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99135754527527676485877768) (lf 136351656640566) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 1071979317867429924) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3277179) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 7379562404179991855128) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 7527136372163099492404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374758) (lf 7231916385199915925512) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7674566190327676371080) (lf 1080971123556745246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282405017) (lf 1080963973643681820) (lf 12282405017) (lf 12282405017)) (node (lf 972894631594852500) (lf 9150485882748046737466) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2040041) (lf 1071933684913651724) (lf 2040041) (lf 2040041))) (node (node (lf 10805780631) (lf 1080969474624847936) (lf 10805780631) (lf 10805780631)) (node (lf 864796144299327646) (lf 9371756724247253647390) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122059885199514) (lf 1004399483054063624) (lf 122059885199514) (lf 122059885199514)) (node (lf 3408153) (lf 1071947981517602854) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 114359947657296) (lf 1138821)) (node (lf 837756402512576650) (lf 1144037463741677664) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 102266124582956) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1044951121422778380) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499207) (lf 3391835) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450151) (lf 1080947480969052184) (lf 1450151) (lf 1450151)) (node (lf 5302214667) (lf 123158724870216) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 1044957721847988286) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124972175) (lf 1080971122617221136) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619602099) (lf 837756396002066460) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192777) (lf 8855446060660679245876) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194289) (lf 666609718449569804) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840811) (lf 927851479636181020) (lf 3959840811) (lf 3959840811)) (node (lf 1728663) (lf 8265042170506912530496) (lf 1728663) (lf 1728663)) (node (lf 2089153) (lf 7231916388498450808846) (lf 2089153) (lf 2089153)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 801730901410463780) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 6641539514444890226704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 8855247897879028072492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 122606687879206) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 109961363914776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249052438445024641036) (lf 136353669906516) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974507) (lf 7231763262812585050120) (lf 1974507) (lf 1974507))) (node (node (lf 26939175837705) (lf 107214597963804) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187605) (lf 12214255644) (lf 3557187605) (lf 3557187605)) (node (lf 132505178579145) (lf 8855301946572114755638) (lf 132505178579145) (lf 132505178579145)) (node (lf 66528305913909) (lf 8560027917512914272268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230218758660702340) (lf 819754091852234787) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857181) (lf 1144030862041055260) (lf 3959857181) (lf 3959857181)) (node (lf 5973286937) (lf 9150539929242110165056) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 1071944682177413140) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 7674701315354766327856) (lf 11074183301)) (node (lf 8265006124671624741008) (lf 7379508356586416799760) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 127558315409512) (lf 1908965) (lf 1908965))) (node (node (lf 42334217674763) (lf 3309941) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288703013) (lf 9371756720948718764056) (lf 3288703013) (lf 3288703013)) (node (lf 100948774286038799349235726) (lf 9150404814656219037748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 6125057697579801018376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114909770817679) (lf 10940039198) (lf 114909770817679) (lf 114909770817679)) (node (lf 11437512784544503480342) (lf 927840484519739420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942163) (lf 7379562422871689527354) (lf 942163) (lf 942163)) (node (lf 17114783927) (lf 8781442889593360089100) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 864793393975787578) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 123155906297886) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 9372062995410194464846) (lf 680011) (lf 680011)) (node (lf 3260685) (lf 747687708834709540) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 9150449830861283524624) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 113262180548666) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1004399485335765034) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446929) (lf 8855301930079440338968) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523156041) (lf 8855301945472603127860) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 7674647250169005228040) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 1144021519279570988) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688375) (lf 918836583665713180) (lf 16711688375) (lf 16711688375)) (node (lf 729159) (lf 9150503897146556252218) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 666610817961197582) (lf 8523833451) (lf 8523833451))) (node (node (lf 14563877013) (lf 918844288233209928) (lf 14563877013) (lf 14563877013)) (node (lf 1144019871287656606) (lf 9150404802561591132190) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 936823495659749384) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 936842191719497770) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7674593222366639472676) (lf 1138823)) (node (lf 10551960965571011592206) (lf 6715299469142098378768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 113261241024556) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 950352989393338382) (lf 843877) (lf 843877))) (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (node (lf 1450149) (lf 6641539518842936737816) (lf 1450149) (lf 1450149)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 720652915320127496) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 878307490654584856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 954849988058529820) (lf 133602810945683) (lf 133602810945683)) (node (lf 101553901350691461298454544) (lf 7084387493895012302902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145137) (lf 792721504743063564) (lf 16175145137) (lf 16175145137))) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276699) (lf 1144024264971190300) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 7822338327135587500096) (lf 2023623) (lf 2023623)) (node (lf 2040033) (lf 7674647253467540111374) (lf 2040033) (lf 2040033)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 88521357598865) (lf 102264245534736) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 116010289201200) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 837764100167843978) (lf 123155503644696) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175112397) (lf 720657313366704136) (lf 16175112397) (lf 16175112397))) (node (node (lf 10035389073414974177288) (lf 109964249595932) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557072917) (lf 13690830876) (lf 3557072917) (lf 3557072917)) (node (lf 132505178579089) (lf 9371846809433940754486) (lf 132505178579089) (lf 132505178579089)) (node (lf 13724918087123332661300) (lf 7674593209172499939340) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1677910035) (lf 1080971125033140276) (lf 1677910035) (lf 1677910035)) (node (lf 4362444829) (lf 1117024657037197340) (lf 4362444829) (lf 4362444829)) (node (lf 16711885013) (lf 9150666030031676768320) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 8781388850795878055956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3342661) (lf 882802291773046832) (lf 1105927)) (node (lf 352291) (lf 9371756716550672252944) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 102266795671606) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1004396186398179364) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 9150404799263056248856) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 7527109350565335220276) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 7231862342004387381256) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 97317584773261) (lf 878300893987373086) (lf 97317584773261) (lf 97317584773261)) (node (lf 16577388723) (lf 1144013269854748700) (lf 16577388723) (lf 16577388723)) (node (lf 1728659) (lf 8265006138411358617658) (lf 1728659) (lf 1728659)) (node (lf 66528440393833) (lf 7674701295563557027852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 6715425577628246376478) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 9372026969911710318676) (lf 614427) (lf 614427)) (node (lf 3375377) (lf 855774099891798052) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3293521) (lf 13745036271623) (lf 13745036271623)) (node (lf 1368103) (lf 8265069165716397735952) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 136351925076026) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 950373881993625642) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 79169333723152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369155863667154960) (lf 8855337958876459368472) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750412361) (lf 8855337974269622157364) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 8781587002582412951560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 1080966172666970140) (lf 1581237) (lf 1581237)) (node (lf 778263) (lf 9371873833230728282170) (lf 778263) (lf 778263)) (node (lf 14093884496544902529118) (lf 882793497424855054) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 9371783745845017919518) (lf 12953575601) (lf 12953575601)) (node (lf 778319) (lf 122606285062156) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 936845490254381104) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 97867273240626) (lf 90117)) (node (lf 2080595979) (lf 1008922877850550356) (lf 2080595979) (lf 2080595979)) (node (lf 1581233) (lf 9371810767442782191646) (lf 1581233) (lf 1581233)) (node (lf 2089183) (lf 1004396184787566604) (lf 2089183) (lf 2089183))) (node (node (lf 9739988966106397196292) (lf 3539285) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 837753097467166744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560226109437932765320) (lf 116561118134336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 950367285326413872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961376916589078724614) (lf 13087408144) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174686353) (lf 9150539907251877609496) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434513) (lf 9371864822732938641460) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194345) (lf 6272532573176966791180) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2040001) (lf 927847081589604380) (lf 2040001) (lf 2040001)) (node (lf 1777875) (lf 9371954898024021098554) (lf 1777875) (lf 1777875)) (node (lf 17114783983) (lf 6125057700878335901710) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335435) (lf 3211569) (lf 8781415881189735350308) (lf 1335435)) (node (lf 88521357615247) (lf 9663905808) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 139649520484396) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 950352989795991572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637717129) (lf 8264916047727113371672) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 116562057658446) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 1144021517937393688) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 837764092583575580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858316945) (lf 9150422830154240180278) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 87970326413324) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190661) (lf 16107044899) (lf 99516071190661) (lf 99516071190661)) (node (lf 104466155389082) (lf 1144026463994478620) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973385289) (lf 7822347334334842257472) (lf 5973385289) (lf 5973385289)) (node (lf 16712081601) (lf 882783600075374606) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 8560081977201117233194) (lf 9463472261)) (node (lf 123708011454623) (lf 123154966773776) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 100067638165556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 116011631378500) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 6862999526919656341528) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 7084369478396991160372) (lf 13758931085) (lf 13758931085)) (node (lf 1876173) (lf 765699906710355976) (lf 1876173) (lf 1876173))) (node (node (lf 88520417992845) (lf 131952334995484) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148170901) (lf 16643981340) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966728) (lf 8265096208204882935862) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712130803) (lf 8560054939110678544396) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 918841538581725238) (lf 3691175943) (lf 3691175943)) (node (lf 1423172670111186972) (lf 100066161770526) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 16711885001) (lf 8265069198701746569292) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 8560081965106489327636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3342667) (lf 1071953476122951728) (lf 2617434119)) (node (lf 1466531) (lf 8264979093723850162192) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 116560447045686) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1004417077119418404) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 3539321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686285) (lf 8855274908481676066840) (lf 11879686285) (lf 11879686285)) (node (lf 131405532684431) (lf 9150422829054728552500) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 7231889363602151653384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559497) (lf 918841536971112478) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653868811560468630) (lf 927841584031383580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 7822320309438543102010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693419988130267224) (lf 8560226075896518934540) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853262856) (lf 954870336271843392) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200551866551) (lf 7822230222052832739358) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 122606285029384) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 792724804620124198) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 936856485370658884) (lf 548875)) (node (lf 12550660251) (lf 1080987068958376032) (lf 12550660251) (lf 12550660251)) (node (lf 581699) (lf 9372062969021915398174) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1004407179904008204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205143287027277828) (lf 3490135) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879637157) (lf 927825091356753944) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 139650862661696) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 1071972721602969648) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 113809185431691) (lf 113809185431691)) (node (lf 63225610018867) (lf 9372062965723380514840) (lf 63225610018867) (lf 63225610018867)) (node (lf 62128917192781) (lf 8855392017465150701620) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 8781289767206029213708) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496389) (lf 12885450816) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 1116998268757737500) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 7527172407557188288576) (lf 1777815) (lf 1777815)) (node (lf 2089209) (lf 8781388847497343172622) (lf 2089209) (lf 2089209)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 8560081973902582349860) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 918813493921284112) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 7527082324569524437036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 116009483894820) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3260771) (lf 1138699) (lf 1138699)) (node (lf 1044931881714614408) (lf 100065759117336) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 100344237589254090412032012) (lf 139651802185806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 6051171642093026263048) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 1597468) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 1116987273641295900) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 7600923349557583544374) (lf 123709085573265) (lf 123709085573265)) (node (lf 135256239390898) (lf 7010501415318493364236) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 810731505810817156) (lf 16644595832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362559533) (lf 1144027563506122780) (lf 4362559533) (lf 4362559533)) (node (lf 8120967257) (lf 9371873836529263165504) (lf 8120967257) (lf 8120967257)) (node (lf 3187075) (lf 8781695092272004923406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 8560172049193664806954) (lf 10000375941)) (node (lf 1008894837821472912) (lf 6715425569931664982032) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 112162266251316) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 114359947485264) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3178869) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251173) (lf 7822230218754297856024) (lf 3020251173) (lf 3020251173)) (node (lf 61028197556295) (lf 7822239241346715402292) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1044923083607834632) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 139646432993308) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 864790088797028380) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 9371954895824997842998) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114783987) (lf 7231916387398939181068) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282175639) (lf 1116999922186387510) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 112160789856286) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 9372062994310682837068) (lf 761931) (lf 761931)) (node (lf 3178765) (lf 8560226080294565445652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1044949470544724048) (lf 10134610055)) (node (lf 10773348923200854310916) (lf 7600923328666862616592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485861384) (lf 139650191573046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 950352991003951142) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 7527136356769936703512) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 7600923348458071916596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796814) (lf 7674638242969750470664) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7674638247921714299016) (lf 1144021518340046878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16711606453) (lf 1116992771199516700) (lf 16711606453) (lf 16711606453)) (node (lf 118761551708308) (lf 9371846811632964010042) (lf 118761551708308) (lf 118761551708308)) (node (lf 2040025) (lf 720657313769357326) (lf 2040025) (lf 2040025))) (node (node (lf 88520954912905) (lf 1080971125838446656) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019871287689398) (lf 6863008537417445982238) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321749) (lf 1004407179635572744) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 792727003643379754) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1071984265401319528) (lf 1204357)) (node (lf 1946329101) (lf 1117024662070427760) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 1071979316256817164) (lf 15101272225) (lf 15101272225))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637815463) (lf 1116976278524887064) (lf 15637815463) (lf 15637815463)) (node (lf 99740291179273090748661770) (lf 131954818023496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 1071979319612260414) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955787) (lf 1144021517400522768) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 864777994168942620) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750363153) (lf 9371954894725486215220) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 738678309214519308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959775259) (lf 954873077803057180) (lf 3959775259) (lf 3959775259)) (node (lf 1827015) (lf 8855337980866691924032) (lf 1827015) (lf 1827015)) (node (lf 17114800369) (lf 7674638246268285353998) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 94567664025616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 9371756731943835041836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 116009886548010) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 112160387203096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249052440094493409292) (lf 139652204838996) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925325) (lf 7674485120582419595272) (lf 1925325) (lf 1925325))) (node (node (lf 44531361882121) (lf 105564055535644) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852171315) (lf 12482723868) (lf 7852171315) (lf 7852171315)) (node (lf 114912724066449) (lf 9150449851752004452406) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724918087124272316468) (lf 8781388846397831544844) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 954862087049461892) (lf 819754092724666420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959791645) (lf 1080987063388209180) (lf 3959791645) (lf 3959791645)) (node (lf 8120901657) (lf 9371900858127027437632) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 87970863284244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 8781505959779352690736) (lf 13221666949)) (node (lf 1008911880453030032) (lf 7600869285471334072336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120453701) (lf 131953475846196) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 130856044986478) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055082509) (lf 6863008534118911098904) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 9371765743541136310324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 6272631650169745866760) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559503) (lf 10603749406) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292339) (lf 1008905279020367900) (lf 12819292339) (lf 12819292339)) (node (lf 1745107) (lf 7527136375461634375738) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 792710508016173068) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 1144016570873266234) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 131951999451166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007699) (lf 9150593983432754987092) (lf 1007699) (lf 1007699)) (node (lf 3293453) (lf 765702107344224292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 11611185285) (lf 7600977371862391160848) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 116560715481146) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 950357389318963242) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 9150449835259330035736) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750412365) (lf 9150449850652492824628) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 7674701293364533772296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (node (lf 1499289) (lf 927843783054671900) (lf 1499289) (lf 1499289)) (node (lf 974937) (lf 8265069188806141919290) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 738678309348737038) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805780617) (lf 927851487487967304) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1004417075240370184) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 1044928582776586282) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 6494019616045590200356) (lf 1204359)) (node (lf 10551960982613777399830) (lf 6862873421732043227152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 116559775957036) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 950356287928270862) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879620745) (lf 6862900447727854010392) (lf 11879620745) (lf 11879620745)) (node (lf 15772278987) (lf 123158993305676) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227))) (node (node (lf 927820697673220230) (lf 900827138058944536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 1008893184392282140) (lf 102816619585683) (lf 102816619585683)) (node (lf 101553901350691461164236816) (lf 7379535399074901999670) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974481) (lf 855771899526365196) (lf 1974481) (lf 1974481))) (node (node (lf 83418980840616371656237060) (lf 15033172003) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911211163) (lf 927853678659469340) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 8265060184905422045248) (lf 1630359) (lf 1630359)) (node (lf 2040001) (lf 801718806782558222) (lf 2040001) (lf 2040001)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 6494019617145101828134) (lf 4630618117)) (node (lf 106113677910169) (lf 105562780467216) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 8265042159511796252716) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 122607358967856) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3260783) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578930204834) (lf 131951596797976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13758980237) (lf 136355548954736) (lf 13758980237) (lf 13758980237)) (node (lf 16175112365) (lf 7674512142180183867400) (lf 16175112365) (lf 16175112365))) (node (node (lf 10035389090457605750796) (lf 116559171977244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852171301) (lf 13825064988) (lf 7852171301) (lf 7852171301)) (node (lf 132506252353737) (lf 9150503894947532996662) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 6494019602851450667020) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 1116991674574110772) (lf 2080579607) (lf 2080579607)) (node (lf 3557138461) (lf 1144046255204073500) (lf 3557138461) (lf 3557138461)) (node (lf 14564368537) (lf 9372026958916594040896) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 738671710534139924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 417827) (lf 6863008529720864587792) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 950356289404665892) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686315) (lf 9371765728147973521432) (lf 11879686315) (lf 11879686315)) (node (lf 114912858300559) (lf 7600896326860307644468) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182222) (lf 7674584199774221926408) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 114909770817677) (lf 819744752982736926) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819292327) (lf 837769590141796380) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 8855301948771138011194) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 855760902799474700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261021641035644936) (lf 927847087293972544) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11732696719620923932726) (lf 6862999530218191224862) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007643) (lf 116009886015530) (lf 1007643) (lf 1007643)) (node (lf 3408145) (lf 882795697656070180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 40133852209159) (lf 40133852209159)) (node (lf 1324087979878400006) (lf 8855364976076177129488) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107668906181) (lf 139650460008506) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1044951123436044330) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 107212047613968) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 9371846792941266337816) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 9150485879449511854132) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662138960) (lf 936823497069035528) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (node (lf 1482905) (lf 1116994970222805020) (lf 1482905) (lf 1482905)) (node (lf 974919) (lf 8265096210403906191418) (lf 974919) (lf 974919)) (node (lf 14093884496544902398014) (lf 936836692953399310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080612379) (lf 927853686511222860) (lf 2080612379) (lf 2080612379)) (node (lf 1581247) (lf 7379562407478526738462) (lf 1581247) (lf 1581247)) (node (lf 1040479) (lf 950349690724188172) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 1071953479075741744) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 936853186835775550) (lf 90119)) (node (lf 3959676955) (lf 1080980471888609364) (lf 3959676955) (lf 3959676955)) (node (lf 1581217) (lf 8265096195010743402526) (lf 1581217) (lf 1581217)) (node (lf 1826975) (lf 950356287794053132) (lf 1826975) (lf 1826975))) (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 864774695634042904) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 123158187999296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860044900) (lf 950373882396278832) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9961593089371192508422) (lf 878301992559493136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080969475564863632) (lf 8855446045267516456984) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750395977) (lf 8855364995867386429492) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974511) (lf 6493893502061884063756) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 16711688345) (lf 954868679756480540) (lf 16711688345) (lf 16711688345)) (node (lf 1827033) (lf 9150666026733141884986) (lf 1827033) (lf 1827033)) (node (lf 17114783935) (lf 6493992582353198022670) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597579) (lf 3244337) (lf 7010555471708161441828) (lf 1597579)) (node (lf 105014166282395) (lf 810727101253779472) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713432342661) (lf 6715425585324827770924) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 950356288330924052) (lf 1892581) (lf 1892581))) (node (node (lf 13490069641) (lf 3162467) (lf 13490069641) (lf 13490069641)) (node (lf 1450121) (lf 8855211858086892765208) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958123) (lf 7674476113383164837896) (lf 1958123) (lf 1958123))) (node (node (lf 9346855575561) (lf 107212987154460) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 900814488306286620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085573321) (lf 9371783759039157452854) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 6125057699778824273932) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 16107044931) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816283967642) (lf 954876376337989660) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901717) (lf 8265069192104676802624) (lf 8120901717) (lf 8120901717)) (node (lf 16711950529) (lf 8560226076996030562318) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8781442906086034505770) (lf 10000343173)) (node (lf 123705863905425) (lf 131951059927056) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181639) (lf 102266661453876) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 122608701145156) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 7084360455804573614104) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 7379517383576880857140) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1876141) (lf 792721504474628104) (lf 1876141) (lf 1876141))) (node (node (lf 97316511015053) (lf 131954482479132) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 17046683676) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855378520966094717072) (lf 9371900852629469298742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114800375) (lf 8781415867995595816972) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893331) (lf 954870335600754742) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 102265185058846) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 8855365009061525962828) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 792714906062684180) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 8560226103384309628990) (lf 4765048839)) (node (lf 1351717) (lf 9150422809263519252496) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 123157516910646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1044951123033391140) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 9150422813661565763608) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 9371783757939645825076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 7674611221371986198536) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844690577) (lf 954870333990141982) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953510069) (lf 954863182198259740) (lf 12953510069) (lf 12953510069)) (node (lf 102762974726248130400632852) (lf 8265042167208377647162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130793) (lf 8781587004781436207116) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261056275853246472) (lf 1008911880586788928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200551866527) (lf 8855247890182446678046) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 950352988990685192) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 855775199403425830) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1044949473497514064) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 1117015863829921888) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 98967589650476) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 950373879980359692) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432583) (lf 3539287) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368229) (lf 954846689523630104) (lf 1368229) (lf 1368229)) (node (lf 5302231115) (lf 112163608428616) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860028488) (lf 1004417078864248894) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 774706000279355420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 9150539922645040398388) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 6272559594774731063308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341811) (lf 1144019866924613660) (lf 4228341811) (lf 4228341811)) (node (lf 1728711) (lf 7600959383852160712768) (lf 1728711) (lf 1728711)) (node (lf 2089201) (lf 6494019603950962294798) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1089541) (lf 3227955) (lf 8781442902787499622436) (lf 1089541)) (node (lf 105014031999119) (lf 1080943082922541072) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289221) (lf 7822230229749414133804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 122606553661476) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 10994520700901422022666) (lf 102264782405656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12248998395249496195084) (lf 123159530176596) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943787) (lf 6124958618387998687240) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 107214463729692) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 1144008871808172060) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 7822284278442500816950) (lf 132505178595473) (lf 132505178595473)) (node (lf 66528306159701) (lf 7231862344203410636812) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 17046986878) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362559517) (lf 1008922871206674460) (lf 4362559517) (lf 4362559517)) (node (lf 6510288921) (lf 8265096213702441074752) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 738678309751390228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 8560226092389193351210) (lf 11074117765)) (node (lf 1008911880453079192) (lf 6862999522521609830416) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 113261777895476) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 122609506451536) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3195253) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 8855247886883911794712) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 8264961099116549947444) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574827) (lf 1071944681372106760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059465) (lf 139651063988252) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512784544503578646) (lf 900818886352863260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 9372026953419035902006) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 7674638245168773726220) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 1144014369366392867) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 113260301500446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 9150539936938691559502) (lf 1007709) (lf 1007709)) (node (lf 3195149) (lf 8781587009179482718228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 8265006115321614434320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614661) (lf 105565599039546) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1004407181648838694) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 7600923333064909127704) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 7822284277342989189172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 8560081958509419560968) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7674638256168252850316) (lf 810742495423397932) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1581239) (lf 1144014369366392860) (lf 1581239) (lf 1581239)) (node (lf 972894631594852500) (lf 8265060181606887161914) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712016089) (lf 6493920524759159963662) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805780629) (lf 1116998271643877440) (lf 10805780629) (lf 10805780629)) (node (lf 9371810785588751548574) (lf 7084369466302363254814) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 936823494854443016) (lf 6510321741) (lf 6510321741)) (node (lf 3473689) (lf 801734202898137130) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 6272640672762163413028) (lf 1335429)) (node (lf 10478164980977407000588) (lf 1144046259834699888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 116009215311886) (lf 15101206689) (lf 15101206689))) (node (node (lf 13490004103) (lf 3318163) (lf 13490004103) (lf 13490004103)) (node (lf 1368201) (lf 1143997876691763224) (lf 1368201) (lf 1368201)) (node (lf 13893214411) (lf 139651399532616) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 1071972723750453328) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816485367955) (lf 900806791724777500) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843385361) (lf 9150666023434607001652) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974505) (lf 747685508469276684) (lf 1974505) (lf 1974505))) (node (node (lf 83417800140907063963435012) (lf 13691805772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8254873643) (lf 1008916274136809500) (lf 8254873643) (lf 8254873643)) (node (lf 2023647) (lf 9371846814931498893376) (lf 2023647) (lf 2023647)) (node (lf 17114800321) (lf 8560081961807954444302) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8781532974780047196196) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 98965710602256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 122606956314666) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 113259898847256) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432139) (lf 131956428636256) (lf 14027432139) (lf 14027432139)) (node (lf 1925293) (lf 8781289765007005958152) (lf 1925293) (lf 1925293))) (node (node (lf 44533509398541) (lf 107215269134364) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 12885426204) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353741) (lf 9371810780636921724982) (lf 132506252353741) (lf 132506252353741)) (node (lf 112434528969722038816768052) (lf 7010510422517748121612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087250813060) (lf 837768497676632116) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362510381) (lf 1117015860944044060) (lf 4362510381) (lf 4362510381)) (node (lf 15101272277) (lf 8855446067257749012544) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 136351522422836) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876165) (lf 130856850292846) (lf 1876165) (lf 1876165))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702989) (lf 7084369463003828371480) (lf 3288702989) (lf 3288702989)) (node (lf 100949364644900102929432590) (lf 7084387492795500675124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 6493992579054663139336) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520417976457) (lf 13087522846) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388647) (lf 1080962874132037660) (lf 12282388647) (lf 12282388647)) (node (lf 1728707) (lf 7600923351756606799930) (lf 1728707) (lf 1728707)) (node (lf 9372063017957968363702) (lf 801717707270930444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159239) (lf 900825489529700416) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705591) (lf 136350046027806) (lf 69823216705591) (lf 69823216705591)) (node (lf 679963) (lf 9371954912317672259668) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 792723705108496420) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148056197) (lf 8265060158517142978576) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013061) (lf 123157785346106) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 950363986388828202) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369155863667154988) (lf 9371810764144247308312) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434573) (lf 9371810779537410097204) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 7674728314962298044424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422724115) (lf 12080930868) (lf 3422724115) (lf 3422724115)) (node (lf 2039991) (lf 954865381221548060) (lf 2039991) (lf 2039991)) (node (lf 729111) (lf 8855364999165921312826) (lf 729111) (lf 729111)) (node (lf 13946306040905086091322) (lf 792721504877281294) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 14563942553) (lf 954873085252239432) (lf 14563942553) (lf 14563942553)) (node (lf 4362592305) (lf 7084387480700872769566) (lf 4362592305) (lf 4362592305)) (node (lf 6241755165) (lf 950340894631034892) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 855780696961564720) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 7010528450110397169700) (lf 1335431)) (node (lf 10551960982613777399822) (lf 8264825971336519286800) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1004407180038225934) (lf 876647) (lf 876647))) (node (node (lf 10268778629) (lf 3473761) (lf 10268778629) (lf 10268778629)) (node (lf 15637815461) (lf 94568200896536) (lf 15637815461) (lf 15637815461)) (node (lf 13893197963) (lf 131955086458956) (lf 13893197963) (lf 13893197963)) (node (lf 8255299691) (lf 6272523563778688778248) (lf 8255299691) (lf 8255299691))) (node (node (lf 927828394321764490) (lf 1080971123154092056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213631667) (lf 1080950779503951900) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 7527109351664846848054) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974449) (lf 936836692819181580) (lf 1974449) (lf 1974449))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816351084699) (lf 954875276826345500) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 8855355995265201438784) (lf 2023575) (lf 2023575)) (node (lf 1974497) (lf 8781505941087655018510) (lf 1974497) (lf 1974497)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 7010555475006696325162) (lf 2483200005)) (node (lf 123705863954585) (lf 109960827043856) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912811079) (lf 8855392013067104190508) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 97867272970290) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 1053936882281627786) (lf 136349643374616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432133) (lf 139654083887216) (lf 14027432133) (lf 14027432133)) (node (lf 1974477) (lf 8781316786604770230280) (lf 1974477) (lf 1974477))) (node (node (lf 10035389090457605750792) (lf 116561319460892) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852171285) (lf 14227767324) (lf 7852171285) (lf 7852171285)) (node (lf 123709085524113) (lf 9371864823832450269238) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 7010528436916257636364) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910023) (lf 1116999922052169780) (lf 1677910023) (lf 1677910023)) (node (lf 11658630516849915559964) (lf 1144050653250650140) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101272265) (lf 9372062987713613070400) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 6494019607249497178132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 936845487301591088) (lf 2617319431)) (node (lf 1351843) (lf 7084369458605781860368) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 109963377180726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1004399484933111844) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7527109335172172431384) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 7822257255745224917044) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 8781388844198808289288) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114910844559501) (lf 878301993499017246) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282290327) (lf 864791188308672540) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045589) (lf 9150449853951027707962) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693419988264583272) (lf 7674728317161321299980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330573011789929414664) (lf 954868679756480547) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 7379508364282998194206) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608356753915930) (lf 87970057707528) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457297) (lf 936838893184614436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 13745036271621) (lf 13745036271621)) (node (lf 1324114369164140578) (lf 8855446040869469945872) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128106595131529) (lf 109964048269376) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1071972721200316458) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204107) (lf 878288798419763216) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686289) (lf 7600977376260437671960) (lf 11879686289) (lf 11879686289)) (node (lf 44535523123217) (lf 9371846808334429126708) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657386792661942320) (lf 720654015100207116) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 2039989) (lf 1144016568389681180) (lf 2039989) (lf 2039989)) (node (lf 581655) (lf 9371900854828492554298) (lf 581655) (lf 581655)) (node (lf 14093884496544365527102) (lf 1044923084010487822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1946378251) (lf 1080976073842098252) (lf 1946378251) (lf 1946378251)) (node (lf 106115691323553) (lf 7527136360068471586846) (lf 106115691323553) (lf 106115691323553)) (node (lf 778271) (lf 1004392886252634124) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 96767761612848) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548871) (lf 3195173) (lf 1044939577892864062) (lf 548871)) (node (lf 10671579283) (lf 1117009268907638868) (lf 10671579283) (lf 10671579283)) (node (lf 12953460897) (lf 9150593953745941037086) (lf 12953460897) (lf 12953460897)) (node (lf 1843297) (lf 1004399483322499084) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 900803493189877784) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 131954281152576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 1044951123838697520) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 864780748316999696) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466419) (lf 9150593950447406153752) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9150512901047276126260) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 7231763265011608305676) (lf 16175194321) (lf 16175194321))) (node (node (lf 15944596496403) (lf 12885426211) (lf 15944596496403) (lf 15944596496403)) (node (lf 2039961) (lf 1008911876090232860) (lf 2039961) (lf 2039961)) (node (lf 1777863) (lf 9372026955618059157562) (lf 1777863) (lf 1777863)) (node (lf 17114718399) (lf 7231862345302922264590) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1335443) (lf 3309873) (lf 7231916400593078714404) (lf 1335443)) (node (lf 88521357582479) (lf 819734300642738192) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377215173) (lf 6862999537914772619308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 950363984912433172) (lf 1925349) (lf 1925349))) (node (node (lf 13490135177) (lf 3195235) (lf 13490135177) (lf 13490135177)) (node (lf 1908913) (lf 9150359763266782461976) (lf 1908913) (lf 1908913)) (node (lf 44535388872717) (lf 131955220676686) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925323) (lf 8781280757807751200776) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854093) (lf 107213926793244) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 954857684640038940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178595529) (lf 7379562420672666271798) (lf 132505178595529) (lf 132505178595529)) (node (lf 8255332403) (lf 6272631652368769122316) (lf 8255332403) (lf 8255332403))) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (node (lf 855786745484361882) (lf 1008919572671741980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 8855365002464456196160) (lf 5973385241) (lf 5973385241)) (node (lf 1144050660901912768) (lf 8781587005880947834894) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 792727000690589738) (lf 11074084997)) (node (lf 123708011454617) (lf 136349106503696) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 105565196386356) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 114359947386960) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703019) (lf 7527082313574408159256) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 7527091336166825705524) (lf 1695823) (lf 1695823)) (node (lf 1679533) (lf 855771899257929736) (lf 1679533) (lf 1679533))) (node (node (lf 114908697059469) (lf 136350381572124) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148056213) (lf 819754091852234780) (lf 12148056213) (lf 12148056213)) (node (lf 8855446076609906966672) (lf 8855446061760190873654) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130791) (lf 765688910251900940) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671562903) (lf 1080971125167358006) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 105563719991326) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711884953) (lf 8855446073854818779212) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 801722105317441556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 8781587035567761784900) (lf 9597689991)) (node (lf 10773132750418740527108) (lf 7379562399781945344016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99135164195684672269221896) (lf 131953610063926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1044957720103157796) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 9371783742546483036184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191291231262545068174) (lf 7379562419573154644020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 8560054936911655288840) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6493974569610265067656) (lf 1008913529518686238) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499317) (lf 1008906378532012060) (lf 1499317) (lf 1499317)) (node (lf 118761551708356) (lf 8855337977568157040698) (lf 118761551708356) (lf 118761551708356)) (node (lf 2040055) (lf 936825696092291084) (lf 2040055) (lf 2040055))) (node (node (lf 10268893333) (lf 1008913531800387648) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833759) (lf 9150395795362336374814) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 950356287525617672) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 936839992696242214) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1071971071261786192) (lf 1106053)) (node (lf 12550627467) (lf 1117015865977405536) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1004417075508805644) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731907719) (lf 3359067) (lf 9731907719) (lf 9731907719)) (node (lf 11208532105) (lf 1008889885857382424) (lf 11208532105) (lf 11208532105)) (node (lf 5167996939) (lf 116561655005256) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 1044951124778221630) (lf 15638257865) (lf 15638257865))) (node (node (lf 113809185431687) (lf 1008913528579162128) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031319405306755432466) (lf 10603446300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 9371900851529957670964) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 6493920523659648335884) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 13422362659) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341803) (lf 918844280247222300) (lf 4228341803) (lf 4228341803)) (node (lf 2023635) (lf 7822320312737077985344) (lf 2023635) (lf 2023635)) (node (lf 2089185) (lf 8781415869095107444750) (lf 2089185) (lf 2089185)))) (node (node (node (lf 872488965) (lf 3277107) (lf 792723702155706404) (lf 872488965)) (node (lf 8191075032088930599054) (lf 86871082516496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 8264952087519248678956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 116009618112550) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380184383522) (lf 105563317338136) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249052440094493458444) (lf 131955623329876) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772246187) (lf 6493893499862860808200) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 100066497314844) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187621) (lf 12080021532) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556937) (lf 8265006136212335362102) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306045013) (lf 7674584201973245181964) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087250813074) (lf 17047249022) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959857197) (lf 1117009263874179100) (lf 3959857197) (lf 3959857197)) (node (lf 8120901705) (lf 8855392024062220468288) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 936836693356052500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 7674647272159237783600) (lf 13221601413)) (node (lf 1008911880453079184) (lf 7084360451406527102992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 116560312827956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 127557510103144) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 3020251149) (lf 9150395792063801491480) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465414) (lf 8855256909476329340980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 87970057977864) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 97317584773263) (lf 10603487262) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437512780695877238806) (lf 918833285130780700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 696403) (lf 9372062982216054931510) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 8560081960708442816524) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 1144021519950659638) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 116558836432926) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 8855446074954330406990) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 1071938082960162836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 8855301925681393827856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 109963645616186) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 950356289807319082) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 7822284261949826400280) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 8265006135112823734324) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341966) (lf 8781442887394336833544) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7674638256168252850312) (lf 878300894926897196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953510041) (lf 864793387331960860) (lf 12953510041) (lf 12953510041)) (node (lf 117112082825364) (lf 8855355991966666555450) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523833459) (lf 7674512145478718750734) (lf 8523833459) (lf 8523833459))) (node (node (lf 10268876937) (lf 1144021520621748288) (lf 10268876937) (lf 10268876937)) (node (lf 1144019871287689374) (lf 7822239229252087496734) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321693) (lf 950373879711924232) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 855777398426681386) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 6494001601647080685604) (lf 1597573)) (node (lf 1302559) (lf 83572547584016) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 112161729380396) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 122606285078542) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (node (lf 1908903) (lf 86871619387416) (lf 1908903) (lf 1908903)) (node (lf 15772262603) (lf 113263388508236) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 5239505895649074839560) (lf 16712016073) (lf 16712016073))) (node (node (lf 711647915559436422) (lf 13087473688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213615283) (lf 918821190502694940) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192721) (lf 9372026952319524274228) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145169) (lf 765699906978791436) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 1080973869248479260) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7600977398250670227520) (lf 1826967) (lf 1826967)) (node (lf 2040049) (lf 792711607527800846) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 100065222246416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 8264979109117012951084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 96767761342512) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3162479) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980293) (lf 136354475212896) (lf 13758980293) (lf 13758980293)) (node (lf 1974501) (lf 639585921662042120) (lf 1974501) (lf 1974501))) (node (node (lf 44533509398537) (lf 109962102112284) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 13422362652) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556881) (lf 9150485880549023481910) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 7231871351402665394188) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 4362510365) (lf 1144037459110920220) (lf 4362510365) (lf 4362510365)) (node (lf 14564368585) (lf 9150593972437638709312) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 6567779561946705330196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 8560172052492199690288) (lf 7231862348606289805445)) (node (lf 319523) (lf 9150395787665754980368) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 139650057355316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 950352990869733412) (lf 1876133) (lf 1876133))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 8264961083723387158552) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 7379535397975390371892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584177088541573222) (lf 7010501413119470108680) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 97316510998665) (lf 810737553727979550) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388631) (lf 1116991671687872540) (lf 12282388631) (lf 12282388631)) (node (lf 1990867) (lf 7822284280641524072506) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 7231979437793722482700) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 900827140743299136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705567) (lf 139648580960286) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 9150666041026793046100) (lf 1007691) (lf 1007691)) (node (lf 3293455) (lf 801730904363253796) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3539279) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8855355968876922372112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 131953878499386) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 950367284923760682) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369155862660481040) (lf 8265042148516679974936) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 44535523155985) (lf 7600959377255090946100) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856716849) (lf 8560226073697495678984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422773267) (lf 12080144436) (lf 3422773267) (lf 3422773267)) (node (lf 16711606425) (lf 1008908577555300380) (lf 16711606425) (lf 16711606425)) (node (lf 680007) (lf 9150512904345811009594) (lf 680007) (lf 680007)) (node (lf 2089087) (lf 855771899660582926) (lf 2089087) (lf 2089087))) (node (node (lf 7969714099905612644488) (lf 1080973874818842696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028272) (lf 8264979101420431556638) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 116009215295500) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 882802294725836848) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 7674611236765148987428) (lf 1597575)) (node (lf 10551960982613777367054) (lf 8855121781696298680336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 131952938975276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 122606285127700) (lf 942183) (lf 942183))) (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 1351817) (lf 6862963498122637312024) (lf 1351817) (lf 1351817)) (node (lf 15772246155) (lf 136353133035596) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 6493884492663606050824) (lf 7449960523) (lf 7449960523))) (node (node (lf 927828394321764486) (lf 1116982327987077144) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945163411) (lf 11543085084) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 7822257256844736544822) (lf 123709085573325) (lf 123709085573325)) (node (lf 16174948529) (lf 1044923083876270092) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 104466155454634) (lf 1008918473160097820) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002143725928598) (lf 9150503900445091135552) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1974465) (lf 7674728318260832927758) (lf 1974465) (lf 1974465)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 7231916403891613597738) (lf 4630683653)) (node (lf 106113677910161) (lf 112159850332176) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528711) (lf 8855446056262632734764) (lf 4899528711) (lf 4899528711)) (node (lf 1990819) (lf 104464342736958) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 139648178307096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 139654620758136) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974445) (lf 738678308946083848) (lf 1974445) (lf 1974445))) (node (node (lf 10035389090457605734408) (lf 123156241842204) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 15033171996) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178546321) (lf 9150512902146787754038) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147447) (lf 7231889365801174908940) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 864791194952532022) (lf 3691192343) (lf 3691192343)) (node (lf 1423172670513905708) (lf 94568603549726) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 16711950553) (lf 8265096218100487585864) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 8781415872393642328084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 8781695110963702595632) (lf 4764803079)) (node (lf 1368227) (lf 8264961079325340647440) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 112162400469046) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1004407181514620964) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234469) (lf 7822257240352062128152) (lf 11611234469) (lf 11611234469)) (node (lf 113813078204559) (lf 8264979113515059462196) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 7674593206973476683784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 97317584773257) (lf 878307491057238046) (lf 97317584773257) (lf 97317584773257)) (node (lf 16577388711) (lf 900819985864507420) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 9371810782835944980538) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583256) (lf 8781532961585907662860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056275853262868) (lf 954868685058244672) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372703) (lf 7527082316872943042590) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 116009215262728) (lf 1827019) (lf 1827019)) (node (lf 3522833) (lf 1071946882005975076) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 1324114368157466630) (lf 10200776728) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769540) (lf 112163071557696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 116009886187562) (lf 1908841) (lf 1908841))) (node (node (lf 43431850270731) (lf 9663963152) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686381) (lf 8855355973274968883224) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 8855355988668131672116) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 6051171644292049518604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 12482723875) (lf 12013723795) (lf 12013723795)) (node (lf 16711590041) (lf 900825483422728220) (lf 16711590041) (lf 16711590041)) (node (lf 974871) (lf 8855446063959214129210) (lf 974871) (lf 974871)) (node (lf 14093884494345342271550) (lf 1071944681774759950) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3959660571) (lf 1117004870861127756) (lf 3959660571) (lf 3959660571)) (node (lf 12953575601) (lf 7822284265248361283614) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 950350790235832332) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 855781796473192498) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p31483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447486d87af0682303417282991dd61ecc76483f51de644740038ee51dbe0a8477b8663105e440c3d588211152096475280af056220743d68813117209fc86880591d6608a41de8ef90dea0bdc36c8123098e04623d9d11d000e3b9476f829905423bdc331882f22061eac4108eeb05ea1bd477c87b305423bdc88e80071dca3b7c331882f22061eac41d87af0682436c614836d22524352417c7af0682447486d8c0d000e3b943508ef90f670b941decea504e61ebc1a0800705323b9412c90db1dd61ecc779838f07ea0ef46238ebb070205f40d547b38f5e0d048908353105d1ebe77887af04e209cc0038ee504b23b7c1508ef70cc63bc487c881d0f5a204c13f80591152436c12e897900560e44622820d07491ebe87c881f0f5e20b488e90db181a43041c587b2a1f33b7c1508ef70cc6001c772911d21b643e4895838b218144ae12c82af055a1884002800904fe4394187510384b2204440d827f000a0ac23e6c8e70f9943fe47788d6a1f3001c7728259072243e2454d12d225609c401080071dca096412e88a921f20e2c1c790ff064522a68968edf05423bdc331800721b644ac138897700423b9412c825d103a207c3d687af102622a413e90d106963acc1918327017a18c431b872307463bec32286230d423be4382910318a544b68958271000e3b9486d8ef10722311410783a4a2573b7c895866305423bda895c0ab000e3b9412c911d21820e2c156881d0f5a204c86d8c0d1dbe434475980b5068e3aec752911d22551ea63d4800ca257084c58f50c1a23a436c60680071dca0a64775834121823bc2894d11d21b60e2c1df482b841a0e82003c82b0d52001c138838b04ba0aea003c0071de20d0441551279de644961fa9123988e10147644007800e1ecc415c2df1055448675290db05323bac759816b024e28d288fc8d5107920be1fd878707e208a4764482ba23a436c60647b3851a3b7c12b90db068e3bec75d872502ea0c3a003cefb051a3b7c41587ad1026095c1508ef70cc609fc0308eb3017e001c41787b31156097432287250c461a6c16f82bca23b0b0c14c8eeb04ba0b541638ea51dca446e05c90f0a233197437a8684a22f233447388b2a22b156c2af8ef5222710342618436a2231024325855f0841443e2db856aa21b12dc2f4482991ca20a23f8c1e30f7f1efc3f848d18f0e0faa3dbc73703321edc468510b80de167a884c40d086d441e45e88cea1f7239c41150dba1b63bec19e90fb1d754416311881311ce229a87dc32d00a243da86ac25d21a9436e87d90db04ba0b7c77291051de20e2c196838f1de60d4c191817d1df60cf475d510585be3b9487d839121b543f64728810a1f7095c1468edea1b7436c77883331df520563d78814a1ef097487b48af8c461eec45750db865a097486d8ebb00a243ec13b862920de05f419690fca1ff0d4c77950fba1b63aec0be8051065a0a64775825d05860b7c77290ff051a0a8487d8edf1dee0d2c87c866320de206c40e881f0c6218dc31e87230f561eb43d78efb104222c440988a90c8a09fc00380590c4600ac350820f1df20e8c88182f50d0a0fcc3ab8ec903da0e22881c6f10f0e1ba2880c6a70bd143e614c90f91dd543fe16f90db1d7605f4196825d06460d2c87dcee5053243ec77550fd86e606aa87dc28d05423b7c77b866304fa204c3d6881d21f30b241728ea4a1ef195c13b42c9815e0b2415650f59026239c40e50f39dca43c635482bca1df1ecc41743bd842602bc16783bd055a439c41d50ed881a015432c8432a1d71e1c3d350e9881a015432c84348fcb204413e47b78f6e1f92873c8e51035439640990e391ce20aa870c1591d9106c600d84490362171424347d3912a1f4a86fc8d51011437635780c5057d436e19e8efaa1b302fc86bc6ad057943561918325002618a413b50d38b6a185a868c25900c209fa3ecc7d9219f23bc3fc50cd8ca61a6208fc5810ffa2374444411d823a006408f4acf9db60ce475d4a5794ae2b3c0408cfaa1970174331827ea19303142f450c7817e1aa416050c58e7a1d84861c3f711b6237442550c1858e0e4460850bf8afa078285ec8c710c142ee2ff85bd0a7a185a85ccbdd17ce1a0c5f2509d85e22aea23dc601213911be23d846f0b3d42de35686ea9c133824705859ea16b424411b90b3841200aa244c44708920a22241c4890b0e120a858c7850f4d42be35585e8a15b2264346c8eb10f91a2e34686190d1542ae10480c690ff17cc2b1821510fe42a646e87f6a14f17bc10a860b214b1fd44758898a147123425548759e260a6478c47bd8f7a21d284fc5bd0a4a111484d909f090e126c33586950dd115e62bf85790ef542863008445092a1474273509f8bfe149484ec44509d5426e22285ff0a4a139a377c6ad05811bb6377862f0dd942663fc88ef0fcd425e3bd90959002228447a50938d5e17a2848c1cd040e08da847c6b30d861902846d08d16ee0eac594508d875a0ee461b508b85e2143c06b813aa11317f40fd907ea10f1ad43628640a10b082c118430986120d32841c0a7090942062d9875ea0ff0f3483c507d814207da83dc5f70b4217ac30650798382086a83bc5f70a2e16b430850758bda17dc28690738b5a1822838c0b7017617a2837c17d064d41b612a826a9d4741b401c80331d4541b6796802f1db1) (ReplayFast.packedGroup 6 0xc8638e86c882e700841908172864b0bd407b43218586098c0038edb059643ca17ac4bb0bd10abe0038edb1bde37cc32786491dea3bdc88687190d9105ce003817d1d7606040b98029002600840388acf032e3bec0038edb007a0954326826f101622f43f180730331099e2238486832f084c76483211d4901ce6f78df30ab6157c77a86551de1002e0388403000e3b6c005826307260c9477d832302fa3aec19f826700e61d5c12a864d007a09bc40588bd0fc605cc15783890426076475282f5032d0e4e77d807107260f6e1538ef68727001c76d83551dbe0d2c133866309c620144728392872b05f402581aa8727001c76d82550fc90ae677b866304f90abe133800b00e2098c0038edb04aa0c9419186290c7a004c0b9817d1df63aec326803d067e09bc403880b11ce22f445987e3033206542ad855f03b23bd41c484350eae0a9c14884511dee3b7c331868884cf001c76d826304ce01c2005c07104c6001c76d800b04cf0b5c16582af1d49002e0038edb1df619341a18ebb007a0cb4038826304aa09bc40288e51022206c133800b07260cac1a5835306aa3bcc76f8283055f3b9416c80b905710a0e1c782af055a18740028282872700840098ec90643056417180ee85eb157c77a865500264452005cea506863aec1098267000e3b6c12a8efb0c9a0cb401e826f101622f43f1880911aa1f3c40388e71166201447288a500e2098c153829106ce3bdc76f832b0cc6004c01481730332156c2af8ef505ea189c34d8437086a128c22880e10d12002c396862285eb157c77a855b0426001c76d82550c9a00f4137880911aa1f3c19080e10946195421b426784c601c419683431d763bec31486370e460a4476f80071db60954326803d04de202446a871d101622f4467883d0f9e2014472881b10220c1c39b82f51d4a084c1e0832101c2128c36482db1dca0e541c7839304cd0c8605580af0ed90bd62af90c0820f112401540738e46001c76d82550c9a00f4137880b117a233c39940719dd60f6c083838b06aa098c0038edb00e201cc14482970cee3bdc77c86490dea0c8477283971de60b4417a432184c6001c76d8255058a1a84157881f11aa2024134826b065a00f48378eba80e70e2c0038edb001e00640368eb30aba201440388e511ce206c41180731dca02cc4544073800e3b6c16883971de60fd41798123024e3a9417080ee80e30e2c1aa82631bde37cc31883210e520c5c1448efb001e01cc038806d0b3e3acc3108ee5072e1ebc8934621800e3b6c3268255058a02cc156881f11aa2024134833f1d7607c40d5410787b60d547758263000e3b6c12a86210f56234c1608ee50dae18c439182891df6006c02c806d052e19341918eb31dee0cb41bc80b304d22014472881b0faa229445486a3071e3be4779870507d21bac10b84c7020d1b5e310826306aa1eac1608ee511a60c94195801b0512157414b83790cb619dc4028ef71df2239437a86a1116e0bd436b8ef30eee0faa3d5c2630c5e18dc144801b06551a8e350865d0f550bd62ae83f5100e43ec17a462186aa187e131801900420a24318832a87b73bac1ed88e5100a15760038edb05a23bec271c2550c9a0cec13443db9dbe3bac13180071db609541ed84e3065a0d0c75d82d1107622e47728c29071e3bcc4688ef90cca1a848814267800e3b6c12a803d04ce202c45e88cf0c9a37c46f6861f0562187431086a304fa09fc399873700c61cfc2ae834d0bba20cc47588908c3f001c76d864d04aa0014057827f1d4a187c33187371dee157c32890c19dea013c88a48d187f6234245cc6a9000e3b6c12a8eeb05a200f4133880911aa1f3c45c8ea50426210c75980bf058122e605c82c0908702b409380da9077001c76d82551dd60b4475d803d04ce202446a883d1dbe0e2c61488b91dc90f6e421881b1022098c0038edb04aa0d2c41d835304f6196c30c861d0cca3bcc000800500c23be475990c104d60ac44038ee511ce1ab405f882305820e2c1fa82f507b61bc43bb86e8a183001c1688eda89c73b7c7758263000e3b6c27183231df60b440038edb071609546148ee5072e3bcc1fa833b224530a640d8811055e0ab430e800504fd22e61c583971de60fd41df44e390363bac13180071db609540108013005205cc0c0817d1d7600f427188b9064a18a431b87231df6193419f826d101622f43f188d318520afc0038edb067e00f46f78df305c23a9410981990ab6157c77a8ef1a21a10da614c0071db600f412a833f0c9a09b440588bd119e206c77282b1015e3a9488a873691a7001c76d82c3058a0afc77248b9800e3b6c168838b000e3b6c12a82af1dca0e5c7798acf2249138e0038edb02fa3aec01e881b10223b7c77582550c36187413f800500c23acc271838b11523b941cb8ef3159e0b441fa826d1012235441e83be9153095416282ac89c7001c0be8ebb02fe008413183250c5218c43948efb09c60aaa3b6c2c11dc9138e0038edb067e1a6c6f78df305823b943508ef90e061bac271859f0eda1a6423785b71dea157c627483b800e3b6c12a834b06aa09f476f482f8b6e167a410c805000e3b6c01c906d000e3b6c3268efa8f77095413347b38c9241b23d7c0071db60cec77d4007851a001a3d6c7bb11a51eae158800b0c451b66107820d00550ef60368288800f)) (q (ReplayFast.packedGroup 6 0x17f4881515b873e083c86bc26121ad45663288640a2af06ec0ef456b8aa615aa83cc5fd07b241e28aac59b03ed214e85e87ec8fbf214c3ef486f91de21ba8a9c66b0dcd43c602180ee83cb098487841db83ca15d40ed514f8a9e16940c987310be61592778c5531de115a62a98568918b231c46245678bee453a213c4270acd443e2a9910ea1b31d4486c8ef6a2a3211c1fb512f8b4e44ba0d3c553034d453e89a912aa1b30f8c10590d9229145061eb90978bf6425a854c5b322811fae2fa80d70fd642a410a514da27a1d7a8a5c1a9034200aa8a4c60503a6082c11b514781ae08528a2c4950bd1450e3af833d03bd1db62d5907b0e621db28a0c1df093e1d7a84bd097043544fe34186fe9077181441d46b184361ac41fb513d8d1a2362046c097011a00aa89dc7310ebd43fe87f834c906323bc418513991b21d7a87fd0ff1061221647788850b0144de3a5874f0c8144d646783f6907f176c41f456b8b7615aa428c85310a144ce4798873918e21ca898c08103c544be0c781dea25b1cfc184512b8b5617bc30651298bee1cfc3b983d50ef622e430650d9a1b20e8a893c60507ca42120d3c1a70ad544962d791238d061d82304c5a90a221822890c1112141447e2ab85e8a23b41c4015511b8af611a2614c605185144562d485130c1530a61ee9084906717bc419489f908e213c47788a10ff2227c614821aa20720cc0dd88a30436200e4298802a1f714dc30b483591ba20d287cc5ef0b5a20cc879c1df21c3226c86dc8dd0fd543563a387430c81434e18383a0a183211c42788ef11421fe444f821b0b9e1832351c6a311d9234e46987f8a13716b42fb82051be2086a77dc4dd0dd51cae2ab872a9def180c1f287889deb04442734ef38aa615aa778c4230acd3b7e291849509893b6e2a985669d77228444f43db8d4a1c0c1ed4eb382fa0c8a6f9c7af0fd137c684c81de9bdf06ec40e4ded83a211242cf4c298aea1832567c31107411fbe2fd87ee91a723bc44b47ef8c1a225c47787f911da1fba468c209021208ba400c5a70a9e200241cc8531071233e44f88a1109d22e644b88b791de23b243ec5fb0e820f3c3bd485d8416181484283a1039a074c19348098326202242bc89720f520fe2fd874107b21dea41dc3e103a64212419c5ad0c1920862228486903b17f41e482050435206e43e881191d62172404c5f30a9e16842b290ad20f520062b281df0feb21f447587e88fdf086c2bf877a8fcb228440047af91d61fd23b6c75f0daf227c45088e08d631fe4351c8ef108d1a6e0e390848cf317fc869426b808209aa2b4c4230ad1190e2d981e28c43127484d461d8172435a30dc085102223943e046198cf619e42cf455d8d5a1ba224fc8e107f322843f743db8ca21b221dec2f3073b43ec40343938ce20ef2190c6770dd103e606185e881eb03d400880f88573447c40440f38d520aea039c06104aa0ae413f86190c3a09a403980f285730954408881311ca239c402881d04d2186c07942af8182137c156c117050701ac2cf4197917a20fa0b9c66b0dd103ce05982b080e308a41f4402d817e0af2005c02d06aa3b7c1a98ef3069601c4131800b02e63b9407982c307f2446c75240f381e620144728811000e3b6c12a82a7057103ce0038edb1d7600f40794173800e3b6c75d803d04aa0b2c14188e5100a03ca005c02d06aa3b7c1a98ef3069601c40038edb04aa002c16182db05c63b94752828311ca2082005c00b00e2001c76d8def1be6065c77a82ad1dca0b2c6f98def00e2002c0cb8ef5055a3b9401683551dbe0d4c779834b000e3b6c12a828311ca201407980071db600e475284c302e50ab632a839d0d5244341904197805a0d5476f83531de60d2c0038edb04aa193c02081971dca0b2c156880511ca0a0e408881b05050ab6003906d1db5065e131800b073a1aa46f78df3072505ce025819681c317a483884b901ed01ce8738804805b001c76d8efb0c9a002c1c5807104aa01cc107839d04163b943d782cb005a09bc40288e510360ab405780b31d4a3acc171814501de003c08b402d800e3b6c016804100723bd475284c305c603da039c07104c6001c76d8def1be601cc251910d05ea3bd4752864f00820f6c1fc80e107f2001c76d80410c9e10240b982550f5e0abc137855b101a108421bc89510ad0fe600382d71db503860038edb04aa03843e788d510121ebc13743db815602bc77282db21e10abe1098ebb1d920d0c0f681ae80e7002c1c58071000e3b6c12a807305860b6c1718ee51d4a02bc15680071db600e440f88d510120aba039c2631bde37cc03986a90727432415e42b3a1fa2012039c0071db63b941658073005a3b94005838b00e2001c76d825505223b7c157880511ca30a2157c07101e70f6c00387b31db501ce038800b1dca0e2c1598ea5055e001c76d80f31dca0b2c038800b07460fe41598ea5004a05cc1318def1d920c140a780c7093e1b243148655064e3bec1a18ebb0ade01cc1098b26856701c40cbd0e101f103ce7728071032e3a9487080f2832f001c76d80390596002c1c580711bde37cc157819722021b220cbc17300160e2c0388263000e3b6c12a86290c860c9c196834304de3aec404819711aa20f41e042af815e001c76d80390596095438486b70d623be415786a10566207c46a880904d5) (ReplayFast.packedGroup 6 0x1dfa90ed14d0ac947c60278432a3df133c8998778a17f436c8f8446b88d611a42af90be88cf16c42b7841323de119a90dc75107ce1e2290cc0fb046d470610291c0a42f019c05452118e7a484290ac01b0355484e43987fea4231b443bc520f8bea1ebc43382150bb212aa906c04b01dd482e3fa81daa413453c398914c86271d34189872aa40f133c902c5d70ef1480e2ed877aa403433c45b883f907e41e28ffc731032242a236ec49b0dba13928fec20b159d47ee39e87788f73153c24384830872104c3dc868d0ac147e68f2849f22e147de1058236a3eb00840d551f3817e435a8f8c7fd10e2231a8f7c57d03c547b62dc915f030a3b6c0ee841323d715f423351e98e7a1dea8f3c44509cd47960df81e29117222c45951e3809210c224bc4970bd1478618180a50d2a05c40b78483009e02d407b48cd83aa23328efc1bb03f608628eed0ad0ac1476e2f7860d03f6476644b90cf043122060528880a3af22e430648818b861a5c8cd486b882a158c254886b110146e62f587312371475607d84d2a3a7158c34688990c15206e2f884151036158a8e8c4cf0df61ef63de88c89023119440884a8a39f073401551cd846a472e117820b07d547262d6861088af218c22b85629f9310547e451c7819203ec0b451c5a27a15828e1c49509c944e62b288010d1a15fc89c51c18ee60f4c84b51bf891a13428dec5d909a146ee07d8218a373182c8568564a36f07340c151b58cee0a22477c5f5031e44bc20a88ee911b1ed444651b3a1b622242d99167225d46c60a48099115946be05c80f6a22b44548cec4130add462e02a865904ed44ae36b8610a2531a0c3b1511590be222434190f988ca15ec3b050c1891a133a85ac5ef2351429e76d8ef3035210ca6f6c49509cd23be3fa856291d712d42f448e98da2133a473c69709052396329842e91bb111423f48db808a01242b648d588563b6a466c1cf0055231e2fc919c917b17dc87c48b58bee430244fc5f7113d06c600781b0915b181485a487f8a9e21fa455c5f7214d229e2e2918a914b16ac89448a18bee4452135c64f04d522562fb912a859318146f640f384c203ca12cc259059108762fe821c84f7095c13d46118bee1842186c25b06190c3e12d830e84ff095c13f427d84ae09f2158c25905611076204841c883f102420f442188121082134c25504d109be12a826e89a317e426845658a9e15922b0c54f0ac1183e2fb860e8ef717ec3bd42198bfa086210fc5fd043d1df62fd877c8ef317ec3bc47818bf61e0226bc5f909ad13562fc84d4899f17e426744d38bf2134a136c25504d9216e450885a8f8b23543e2488b91ce222a449c8e71199201e473880690d7231c43547dd918e1f72431c8dd10c5222646e88da910f23ac443486791d6219a422c8ef1111124e42284929123211445a4859908a216243cc89510f11f5e44a87d68f8f22543e34775917a1dd23f1c8bd0fc5223e472888e8887239422147a991ca1ea23eac8e50fa91dd647487748c4722ac311488f914a188a446c8ad0c45222e45386228bbb224c2ee4889911e1772443c8910bb91606446858090c722242c0485b911616023dcc8870b01124e43184928887216c221400d8f7200323d8c7b1001946b639e91418ee608148a042818cc6095c14046098bee18228d5c1c1043717f410d51a98b5a182e2fb860a9de316dc778477f8bf61dfa8d3c73f210141fe2fe907ea1f717fc87d517d8b8a45f2759c2631d651a6e302869aa22300fc888439384be0e4a016c26100591876130861ca18f0984863448984be12228d2c677216d1bbe13086ee84ef097413b442f881a10ba21ac40d0869060e2ac81828513097c14446178bfe185a2b7c5530add15b62a9856c894310442504431881a10c2219c40d0865139e30084e6889f103c22742c184c20b0215dc26105750afe13082be857b098415e44e98c0213a2272c60109c913ae30084ea89db180427647898c061e22194c26306510cae131832a864f098c193432384c60c8a837c26320dd08d63028234845f181411750858c0a4212118c605046108ce3028232a2930f848a451a38e961caa86ec26121b942463029090a34307140fb42378c0a08da8cfc4470b3d467610c85d909a1466e2228529090d466624684a8a0e716b42fb81e321c241ca8cbc5ad20f61fc63f888a2a13706ec84d519591a200aa213c553084d45ae0c8916aa3271804222859e91a3181446848119022219a8c8c6cb0df5206e40d8464906717dc4194861918e15ec4308468a31f0424086802aa31b071c893460d8bee18328c5c53f014607dc2cd8486a313078c24f8760a30f08f441d51858bfe08f434d51838bfa06ec10d46a38d460fda8c0c1851de5217e46e885ea2ff43840ed517d838e08e405181f6a2f70eb460851798ec2235c476c8ef0bf623b43bd482d91aa20b28bbc7730bf60f543a0877aa2eb17bc3b981ff07ae1fbe3f785750ae6425a8b9c0d71e393bd630284450a523bd28b8c73f0ec1069e2dd81a6a2df03ac01545638a9e158a8b6c18d0be645ae3988800a2d3063c40046b18bfa1ac23fcc5fd07ee211c42588ef11ba1fe446d821b22cf15fc3b05165887611a28a3c5f5228d230e38088db11ba230a8b1c245217545863fc88ef11ae1d828afc5b91de51ed600688950f6945762f781fb2207))) (q (q (ReplayFast.packedGroup 6 0x21cc47453159db64c54779531986f2314298bcef31db605f498ac053035542561ec909524c54c4e29f8695090d424630c8288915b42449888237115a179c22684e6a623166c0e884e7093a00aa987c50f01ae3d32986c6a709414c2e2db8486a613116444253078c5e1a62982c04b009e15b28c7d1b7231e42ce8db82350466074485953038132023c01552c9809a4b22912d225225d4c068c582aaa5ff0c3c865834ea5fb16b430652eb814a05ba969c6871122203a962c4ff11d94ade14482aa89270e041bc8aa881a70e04069837909262aa2940c77311d949ae10582329a1b162c2cd848489270de424987a101a63142249c0d307060de41b6849319a206fc686929116ad44e694091aa8daf469c36b883289270de424980d3189d124e2d685f701a60de41b685eb227226c45a3818f25262f643c88cd30e7a4a4441981b7037206f444b88990f5e1a342b184050f3e30a46678493198144e60df80d306f24a445974d49889a043c2734bf1814a1202581c64920da0acc13f40d396062fc41c087a11602352406987310bd6064489c40d397e23524581838101a60db43b68a80a037029480d4d4981a62cf2581c0d307062ebc5f880d307060e045818d48a36f081c0e682309a930e0c1c08a9306da2dac2f585a1037e4b125f8c0d30f420e0c5f88bb4883b49ac20e4d438a7e05c268fc207236d301e0e68c2897e3034c3d08381151e034c3d0836d175a2fc40df8b6697e34adc8ff40d3980e034c5f887a107020de41b68b011a3e2ae40e0818d03be1fa4346914f1959347e56b8d4325a606ec0c692ea980f301c2f783810f42034c580860d11321a348a78ab6980f2fc456cc1bb2539034e5f8838307020db45818c0701a62b640dd88bc81a70e041c18c0716064a540694c0787061e8465b4bf1a5fa0e041c18d1f16061e841b68d49180e2fc445e4d499a920e0c3d08d1f07022c0c97e9295196d35261b683830f42347c1c08b0325fa35241d88d23080a30a40db88bca5fb347c069c38107062af2065c0d30195347e3d0838106da2c042028d1f06da0e043d08ab716021cc42f98193243a1e4495c4d1f831a347c39885f3229e4874346889910664ade3c892b69a3f06341d88cad117a06dc0df8bef1852347a97dc1bf25394be610385e8a5ef13742a352f5808603c2979c4f325e3123426952df87764a82904c5a5241144b689692df245d4bbe47b877ea5db1b443bf52eb8be620025f8c1bf17e12c0e5818baf03222a4a581c18d03262c0a8e7c1d1239d23a6283848d087623a2435c507091a21aa974c73f0e7a2db292ed25d0ec14b9e2958faea5cb16f429e8486a2d317cc0df9168a29b45342b0512d838244b2971c6370d914b8625085e8a5bf1f9441b512d87a644b296ed0df0f9d4b6e86382e6a0371a5429f84829e4f3c9c16882cb05ae3cea793cf271e520b3c80d4f27858e0b5479352d982f2075a823cf53059e411a96bd2d717860f5c62c52d787aa0f645e252d5814a120a969cd430e623332580c5ab160137c60dd8df123054b460299108a59f1d0456c52cd8b9a1832965c77f1172182a580c5a50b662c026e9cb030b5a374a801c867095d0ae615c8268878709a415c83c29faf3f5c80148ed91da182a7ebc3331fad4b2632b82e504ed4b1e0df912ca56706fc0ef5003a566400a962c1df21c21832961c5a525831cc42f8921ca57f10542b152bd8ebe4aee36b860aa5731cf439f8adaa56f1cf439f8d4aa56b16cc44490db0ec215fc0ef4bf183762fc2959c32f1fc13f5e19d8fd6a5630b840f252af8b9e173484b52ad856e190241cc83911ed3aa677e8ea902623dd2955c4450a4e121a954c5170c1d4a9e2f781fb05aa0852944d28908fd4a960c681dea15b0f6460748ed91da225a0dad0ad229d06be0da8013035d4a8e28680d711551a4e2e1869308fd4a862028c12a53f168c435529d831a22f2065c0d70196107494dc85900194a6602680ee8927102445b85f30a9e07fc3b98215108a1de401d80b1094a124a366c0bf0055124e36886cd09254a5e0c79295837e22f2949c1bb2523063c45e528f81720af2946d201112d4a2e1a688310fcd4a260249108a50f10442f452858dae41ea941c5eb0c151b8637084e4a503234c83d5095a12a1dfa93fc67f0dfd49f6040868323f149ee35780c5057949e641b88350fca49de478883ea4eb08141eb87730fdd49ce39e875e8d231a3c3488640a4e31a94320522d820248b4269526f82020862936c279069d49ae42c880ea4d31b943718640a4cf195421952658d0616bc39e848d08761b44267925f10e1498e0fd9078a4c307ec10d51c18382470289ec561227a1d6a903c87111e2481a92fc8890ec1497642d88e0a4b7218c4785233a466086292cc80311c54296852860ca4af04047bd52558d7a1adc2195253816a03ba928c599090d493e22284e4a49b488c44c524b8bae12ba924cebb0c1d491e2c4859d03ed49160278430a487040410e52418876430291fc5eb0b42141420a91d2a47b195421a523b80da0a2291cc31d0e55124e249800ca46f1964884476d8e7e1db291ac873113948ce2be84d0a46313cc860522f87a608148d5522d8bb20862915c6a50d9148a62098edaa44f1ebc10a5225a1c242d2911c0d7241d48860df912e91bb108c46e44ab882612aa90fc87311e6) (ReplayFast.packedGroup 6 0x1eb63d6880ea72718141b3860307e14e461029182a71f02149c6c7c710194e2e31786c8a7130b5c7165387961a0f345905385807202b49c1d36704dd4da60808e169abf180c302936927062fd4601cd5f18054e0e9b486030c0a2fb469a8d1987ae34628c4c1bb23114e069a48e40a6ff1b4459d537b86820e829a4d34926bf180c3028c8b26be4d8c9bd537d880e3902653c6010c0a29145e98101194d4dee9bc8bc7079e2f0a9bcc3d107b2316a9a4c6030c0a4d2463d83d117894d26301860507920f2c5eb52d78c06181496b8bd7269231aa9b1c5e1159d4cae1bc9362a1bf437c99553778e8247029bac4510a854dce2ff860526e30dec126536f8b52363a9b6c64d0e4a1cca9b4c60526d24dae1e883cf07962faa9b4c6030c0a2f5c1e68c6aa6cf4b7406d53658c0618141f8536386fa180c2ff93618d7e1e9a5fac3d907aa2fd29afc6030c0a4d766368bc707ae322a9adc05d2681357e1e98d5ea6b3048c08e53578c02180c376535586ce0fc29a9c6a105614b4e32486f50cba4b4c13453518dea1974343534f824603c299ac6030c0a4cd41f8534d86ce2f0a9a5c36718d54d261e98c7aa68f018413f53458c02180c38886eca687205413f53418cca09fa99ad33507dd32ae30086030c0a2f5c655810114914b5e30292d6a67f018499ec66304fd4cee38786eca67307ec2f78214a66f225c94153358bc24cd2941c5a125054cd618883a4a6671c1437653318c02180c997c6f10dd94cae01c87baa65318043029327817e01b40905321806641b298cc79f12914bfe35482db00594b3e32e864925a64aea77dc6a50cee1c1c77d52bb807241b23e4c08510b21f22957c5c1048a43ea955c43b09f2134294dc4ff09a5108e021814108454a362dc8eda8dbf1b7c22584e48227044c85550258b5213e43054a138b521842507c06d00bd281e2b8857d0c16234c10d43df83a60f7c11f82348ef313fc36889ff0ef215cc2bd860b246a133a4ffc8f311ea21cc75d84cf0ae2182a4e5c6d111d21d0490f40978b76025c0d281f688fb0124329847d08652526354865705be1b22490c9cb1242281c4ff8a131292409450752258b564894308523b918a2272912d32b113948362cc8589090a11fc0b08546a05740ac16382d1204140ae81582cb208547ae52280d7193941d616782cb1e5d3d067a082d7203d409628581bf244938de0a2815d09cd341e0088021035934062d5850b2579007600e801f226d33ee81e82cb204933463ef88a2827f035c09f4be79e2e0b2c7894bdfa0e248325a6d2bb0ec1295e838930501dd289633b923a937b1ddc95c92ce937711fc1548480936716ac306482586f200c61c08031155115a626984938b96182a03ec695255500c603e87a12632034c1c1837906da00c45128b57168e41d40df8e37169a209444d41fd8bda142c305407d80620de451a87a1263220cc44d90db1132219c01885ef080a16b424980d307060e041bc807d037e22f40f1818503fa26f44dd8be719f6295c2db85691a02035c2b684130852428c1fd8d07236e42cc08ac115022600aa0fec7a1263216b4419889b21b601f40df81e30102101424980d306f207f42d688331136436c0df81e301022f7c5ee49b1809e108e05a80f083fb06fc419889b0bde46042c585b71852335c452879119f901f63d093191066226443385ef01a60e0c1bc836d19a2108c0fe8cc701ae01f420984b280fb156c2f788331132226c4d889b303fa331c03e88dd830a15ba03ec0d70f5e01f491141fd9066226c86d885f0bde07f2211c4ef0a2e14342898501199e331c66288dd199107f60fe856f030a076c0408ef1198907f62d684130846331404091eb20e501f686d931f042a4ad40ed81b9037a07f4323807d01024a3283ac5ad0a26020430890e123c92f7e0df85b71de246045ef889b20e94a3694d841e9117222c3434e378b5a20cc3068611144a17b42898b4f1de22d32686c25f04ba0aaa449c0510add20fe33f8d0c904b16dc8c0455180a201542b644918c6618e437544438cd61a6417cc6270dd500c63c8803080bf0a243a786770f1100c61bc836d18860e0c1bc8c5506021e8498c85ad01a60de4946805f0062479486d883e80bf06fc45e8b2e8063048c2ad8b2f00621cfc0df85ad0bee17bc36b8833030e229444b8899113620c445b8889265a1d8432282f910c6102c330805f08b602143e087c308861ea444981fd0922221c3b7873685f34cb41f985d30aa21de471b82f9104a20b440a92fe9c6f101471b42f98dea0be2946c37918ad434e0e0873f0b560f649579079a51a183241fc89b10662cba249c36d06f2310c993840307f610143d093192642034c1bc873f092644ac9979329245e070439f8791107e33f466b83d924f241e41a681f921a520fe0e085ab0b6e3bc48c088f1113620fc30685ed1a054cbe39f912b038216ac7fa83d90f2233f42db8ef11a0617b4306889b2303436c8c0512b8b5614448959122a65b095c12d834ea657231437e53298b561ff48678889112e1d8437c8610a64f0de43cf8c52a64b0e7c1d09323841e0af2990c3790706315268ac5d1099d33ee277850d0a2e144c2808d011a2a33ec68388dd8d2a16dc46e52278ff6035c2fa9226a63f16cc0ef527d8b6649f28c0c5b323014c762eb84cea30346040ef531b91e6)) (q (ReplayFast.packedGroup 6 0x16162c285e8a79f19542b749ff93fe1dfa9e6c449090d4f2e03b816ea7930ad41d14089869a0d441878669011149de3fe9276a2831cf48a053c78c02111441751dd8b5617b439891dca78b346c0408a5a9a9b1cf46a653c38caa4b4270ec4451c394f0639f875ea3bb141420a91dd0c154efe27484ed088a152a9dec60321920e8a9ddc7310ac94ee60488482a76f17b497e53b5a1c24bf29ccc8db03ed1dee3bd8700a28306ec8a0536b8d06497a5fcc3cd0792349253cd36b14f22fe28b5d3990afe45aa9d9c00f0022045a410c5bd0a4a2082461c8c30ec1450e0dd873d22864ebe86788b7275d230610283c90d611dee45f88c1116e219c3bd924b8b9a492a8b5c5f122d5450e2d988d70fce450a9d8c5d920054ebe1e893ada3d2176c8c153ab87961a8c9a45099879206ec9c890990c854ea686788b7043a176c8f453a78b661d828c4c5b323114e7e246843b273d4e9639f873d1a694e8e20785550b3d4e86301855320e146862dd819f234125762d2895c83070c540c14f538b0616440fb4f0f9ea6157c7874183838a060a8aac1c900e933e667c86d119ed44ee2c3915497e7112403a4a7987922fca49ec487090224ee32991089263171405381f6925f169489d47638a1e142c27a8a788c4724ec49e802a811724c4497802a811343bc31140018112000404544178a0e105c254475d8eba15cc3b152f18da21dfc89992f0a38b17c42d28683082a25768e28762907f104c41f495b92b62574015514d8b5e17c420a87312299479e29491e6a73f1cf43b986d123dd4e763a8874b064d4e6e2de85250c2d4e662d9819125814e5e1e583c716d94bae29f92eaa72b17ec45b88852727174c8f453898a56185c2c3858b09ce179c11753878be24afa5f9c3c707962fca9bec5ef20f14a960df92a4a24716a489151f98b6647e28dcc5ab2371206e2d1881aa25316a48944e318d5238c25fac3cf17e9374e5808dd2a6e70f8c56753718b6645c28f2c5b323c9478630191e08227127408951fd87c247f2135c25504d54d8e394935f8c6e18c43758788a3a716842f591d29853071c61453558b6a15b2213c5b7084d4d263b983cb23d14d1618b91a2a66b1b4498e877ca6571824288889d118a1c02614c23b185120be2a9882e899f13e421d84cea64b082c30285e8a563082c1175243891a4aaa8f0c555081e171c3a2859e8ef31dcc3bc51c189da150a889c5b51db542b62088639081e18cc29590ac97e3103420785bd0a7a2fc2881c5331c89432e0538e5ea15b1ba427250838dd213b283ac0fb00ee059a7a0c9a71d271b444d74d018bda3402746c5eb11d939a629f8e449cbf103420785c50909397683a8f409cb31dec72ac57f04350e6e1cd85e89ca31a548414e3b8ea238ea4fdc3d7248527ce27786930d7a27ec279850513e527ee4fd84f913e13916206840f0146171424046e18822103c3704693881a103c3494e418b8e155420787491c77072c2cf4e3185b61b22716c9d9082a278a70ec10b093a139a435c5f50b62063c4354e13906622e48bb4e0b838208626fcc5ff0c0a092a6afc5cd0bb6440a655ccab058e0b4472c4cab9cba0b2c7384ca786f20a2a264c04f0caa444a203ca6d1b3614246c8428b8bfe18149b8932b04a2304c1458e3b07fe0b1c35b8e3487ff38ec16a8df88603180c2ff87a6851717841458301078a0e8c9a4836525ad0c061ff828b080e4cd41fe86010c0a385c180811c880f18043028e1d023a053c72043ffa68a101c1ff8ca70da21c742644ca784a2180c6458301195513261288ca70602321a1ffc2510c0232041ff937c880f0a2c749933507fa3952145d32b1c5a4bfc354934505764c9415e8317004a02e414584071cbe387470582d7268a3a4c30086031832308c26486d11d1a1c7c60f45959c260b5c73444078b2a38b4718932b268a1aa415d9325062e0af4012828b0172101c6af428b853a0a2a718d32b0c0618145df8c23215a0f5c9b18c108b2b38b49b9825126be3902145c6a904c2164c2ca828b0cae19f43204e2d8c0618141ff9354961b098c13083a48d6f02e4958425187e617fc1be91c1161a4cac2f086030f4e1af4128804d068203dc05c83a484a317fc1f9837b0c0a093412886b71c760b4471646b7961a17fc301837d07e60dec302824d04a21e9c35e86b70b0a4cac718871b23c2429c92287050e2a0cb471d8e2d1ca2393472a8e4508ba4b4a718c3f306fa17fc30187a7161a4cac35e80f49bc7095c865425186f60fcc19685ff0c0a0a9c152829105324e1c1288e311c5a378c728825700661924136880521fa432a9c3c37d07e6180c2ff83030f4d4e0e45a83f6a3830fcc301860507de47029c0c01501ed47069c183f3270138a62d09078961b0d9c5864d5fa71237e2586cb0d1c524cac2f086051abe0e841a193831bf238b470f8e4105ae47029c1c3f326e5470610993869abf38a41f985ff0c0a357c9b88e40961b38a41f9932b0bc217fc3028341068e0e848e08d5f1c8209341bf8b0ca3830fcc71485e106820e842ff860506d209349c04e81829e0472714c3f3272537f6392830e965b0fc41d04b2b9656381c1688dfc96570b5c16a8e5c964700e49c14b0d8bfe180c3d385930b2a165c2c28d5f1c1238a41098b0d05aa1c747404b0d8c0618145918b0d16562cb4590873d2381) (ReplayFast.packedGroup 6 0xcb49f88123042e0294138836707d2230257bcaf7164a49dc0fd8bb6959f2b3c1d483ad16a52b3e66f83b716ed23067ec8ec700661eec40687c7010a017402d8fe51eee0a5c512900725a64022358c8c10d6207ec5bb481d903a2b3c5f9caa9076e29fa5afc3b715992b3e5f9881d0eb61d5c5af8897159e507487f8c910f4d43fe86793a9043a07ec54a509b87722a72567cb5f112e433c3c6909b159e2aac8448a7e959f0c441f18acf0ea20e7c0fc85e70f12086c10e81b701f60d8c8f391a4a1370d9c1e68aaa97e720745f950998b560f34a21833328812fce5f98aac992303ec61dc30325d52fce1d68a7e97331e1c8024b97850a2fca5afc5ab112a41ec3068a8d0bda3bc4544481d8eb620745af4b7583764a7462b4b5f96be06ec2d5889b21b6455c5ba8b8f253a4a446274b8f965e064459e4b758b56226c86d915716e306148874b2784c609841cf481d8eb620745938b5fa76e225483d8b3d1de22ce2593c32d071606ec2d5889b21b6455c0c2910f28660d9c631929116612c9683f87fd15ef43fca19481d83762bdc1e4909907560eb440e88c1213601dc86782e9030a225c88793b720f62e745438b2695ef2bdc9db889520f62dc47788b7495ef06ec2d5889b21b6455c0c2910f16664a446394a878a6651323adcc9115621d6c0dd8b37253a31223adc75b15ee2ac40dd8a8725222cda543cc3b287e06ec59281fb112a457445e889711360f340c290cf21b608640f180fb00ee323c2b78a87097a130c0b44a87a1da2a1c62e4b2583762e4c5cb8b99171e1b1c3598b2505da4c245af83cd27054c26188937307c64c8c1cf4b8f971e4edc2f6850b112e226444d90cf10ce436c8ab81850ade104c87684a9150e176483f8b5e987706ec63783ab103a0eb459290cf112e4edc3638b8e8eb71d6c5ca86bf077230ea3adc71b15ee0c0c3ad8895112e226c86790db03f62ac40dd93caa27b03ec0b74af78b5616cc57b4a8786220d223adca87287e1e345cc445388a64af498488d688a716942a7875b227a235c47088851d76114c305547b9a921b624aed13b12ba1202a3cc75107c61e241b191a5074d51de8d0802a90a7195476d41e183c2214c8b24457a75a460c3f3887b0ffa115c0ee5475809606b243bc87710060862a39c88926e1456e1f193730622456c3c454718b661cfc92e4ded8a4637b2255c48d095551be57492931b1d51b639f912a9aeb059c06c82fd1825359e39f8c5a9ac3358428884f91ae935866b084ff1acd51a60509468a8d71cfc95e5469860605c2a33c42d09890a0e0378282a57f141c95f546580ce00aa9a0d1052681060e1068182a47b48f42625245897e4912a31c3cd03821ac2a30c5370cf1517e44788caa22f1cdc88b86868fb31f6410e50e584020184331830f21ca09faa19c1bb28654f2e10c81e301f64f2aa2ec18525692576209895ca8b70ad41d25459843e0fdc07d82e902dd515e3659424a8ab41c42505453879a2cc246dd1a70ff9154621488db260a154402b524189e24902a28c31126e60e7c13086d8a87f16ac1e8873d03764ebc6af8897287e425aa27c58d0bd151360768170a897147c30b54498b82185a215c42b2225511e1fa86fea8831cfc0e0834d106e3aec3f29440a88b02d40b85443a782235c47090cf1d76510683f943f8b9e183295ec5ab257950f62a7942d8e7e0704a1647bd8dfe1ef426a543b8bae12a284ed09d142d50e634185af111248a42bd9124a86f2cbc0c78aa8a86b0f4462b54338e7e0f348d351bf89e646faa18d2651b4534661ec8d18a85f1f7c441542d88764972a09c48d282515862d285f10ac14f760e493dca857506c2f45429814e01f2a13c753233d50963a883e30f11508e32a842ea80f111429285bd280e4a2289ec5a52279508640a87cea83f5054577486d87ee214443650c3a1861d7aa0ec3d1157d506e9de83a328331abc25050a389ee428aa0bc85f08c9505620a88e4a82713dc26854118d064dc21abc3570b3d503e2da8ef2820f103c083540d88b6218a95fc5f10d064afc40d868d0af62364892540ba4ce444aa04c8d722494a2629284450b7a4a2441054078caa194423f54058f9a1f0a914c85f24521192a01c84b07ed1f663ec813a91cb402c472900c90c3462443087eca80314ac6a453ff9b4e1a0c6c653fd8ca21a629fbc84b234f222486d883526e2469c98f8643069a0d44392817527ed4fee6f1805d0c354fde18790e51bc54f4e1e88cb8a5174fdc01550e39026438c18750ff879a1cfc0dd90ff067a0ccc945931ea1ff1cfc0dd91a721fe4f4a9d6d0cf116e4eb20efc73f0b66211c42588311112436c1a691a7066e077a9fcc52908f54b5629492d4a7ef2334142808f021e113403a53f5814a121a9f9c48d10de21142bb90c0a7e332141e48c74a7df178c27653ed8512112c33b84ec8c5b18b431a86988c5718ac3198698a10718cc20786390822420a9f5c5a524394fa6276870f09cd43fe19890fe9a87028c6a153e7916e1dfa91bc055246d4f9693c83d906994f8e3a9874d210d4f86316863b0d914f7e06282c0a7bb112441752e38c524b8a259c25d04c20b9a256c4ad0b9612ca6c1cd8307ae0f4c6a54d839b060f6469053db82fa0d0c19353d982fa0e829ebc4db0bd14f5635482c0a7a706ec85453d1820213426a6c73f1a99)))) (q (q (q (ReplayFast.packedGroup 6 0x226c86d889910ce17bc94888bd03c636646d789dd13c2062c0c3805b0a1602143e087a9019e123c2574a8780f62a1c6cd8d91014a16cc0dd910f030a2bf68ab8af78bea07ec3f387e9219e1ebc10c821501f62bda543c07b150e31f257bc0c91ae92a8e0dd929d188d2a1e0dd910f030a22f2540c1bb12974a4464148e9814a0bf454348378a0e23a4368848d087621c48f785d310c51fe6779856f0b6e43b23f7d00d0d630864153913c8ba313e46d345818caa442220bd3f11be10c2e59a807b8d6201ec18585d10b020edca0684170fde334c3fc92af0b82331c30b850724ca14ac66447f98de24f2a3f7c3730615105ea0683b70f1e0dcc20b8ccc8b031744185807b03f61ac42d785fd076e0ee41b987f90fde17043ce8617199e353468b852b03820f348448d05212e200c21d85d30b011fbe3f78d11199e434c68b47ef8fde1afc61747ef83f617bc44a88971132433c433908919a630941e892eb0fde03240768cc70a0a492a3fcc373076e1e3c3c68d1117f2333a367c051036517461bd830a887b1e7455d430b80f61ac42d781fb061610f42e886cf0d061fe41748837157e1cf48bc912511ae236446f90cf116e43fc43390bd04361dfc07d857d0da21bdc234807702de059c29b852b0192492c57e483783f616bc5408df1030a063ca078cb28d9f17443ce8abb03f616bc5408df1030a063ca078dd88ba317441db94348ba30f441e6934a887b0c2c3ab843d087f1bc43d3443d887a0c2c03d86b1087e17443678b0507721afc55146cf912a175644b90cf21122aaa2e8d15d15020eb457b8d4a887f0f34984443d861601ec358843d27a62ae40fd85af150237c40c683671a2510f621e915d06ce2fca21ed41d07a20d9c5ba430b8f1e10f4358830b00f6105c1d6843f281a2b5a21fc1fb164a319220bd12b0e76105a21ec78f0d6201ec1858751082e0d9c3ad44178d0607ec2d788950a2222748b388c5078a1e24365944686171e3c03d81fb0616105c1d6878d1a8e2c945824417861601ec3c68367076e3442185c07b112a225c867908906161e34633430b80f61e341db836718a501ee35885af164201ec7f2915b106e2d1c59f92af0b820dcc30b92d309de14ac5a781c10e7e449446b8831069a0c2c20b8ba3173610ec9ca441783821cfc89288d710620d4499688df217a236443388b70d0616bc2e89179272a1dfc2e685d70ee2102c21f843d082e4d022e8c6830b5e17f44a59323175617542e985c90ba24fcc8b284170d9e1994882935a968f1ac4590807b1fca20dc8ad8b55255e17041b9861725a614ac5b48b46969f2db45b0926516c52d1e5ac8b47169e272c5a84b6986f601ea5aacb211fca456c9e54837a2b616bc2fe8bb31776170439e83d106e6185c5b4852b03822ea421d9395106e235c1a693c106f60ccc5aa515b8f1e2cfa7f2c07b16421ac42d78fe52132496c341912b0a224ea42bd889b1112456c89487311679496e1b98b689fcb01ec3588fe522561cfc5988369165d456e2d785bb24513f9603d8b2106f62d525c7c28500e901ee53f86b100f62d14540c1bb0b5e17f439e83d1275e33e446b87e70baa176c92d876090831cf49d7940880f72c84358807b0f1e29fc59f8b410d061444509889b256a06145c782038a2216bc88a42018a22513203fc75122b501ee59086b1065a50cc540838b06ce51fc0e0873f079a51f4341912511ae238c867883110a24cb41fb82ed0782210453f81c10bfa47e403d807f23061754101820128e2102c3da4a81a8660d9c7f28a9115062a04917873f24b13f967f285fd037651f4341947f23f24dc403b88d711c6433c4289391230651645bb85d50a5651c421d8b72a8ff1e3c5b3547d8f1e2ecaa19c367168244ac39f8b30a75314443085393893e4492975c0a1060651a40b384ef01f6284c9d48896a4ab161c273485b9db63bcc0299254906f1cf441b883510b623c49c94b21a8fa50cc3c6837306f64bac8698b47076a1afc590525b8c8647a422d925aa8671e34a19947d8f3a2cfaa26c897142550ce5a2943f14fd50b630387a6a81b1cfc8449259a4b244929e5c7570f4d4ede1db8c56a2cf225c44d90cf1112459c10d5383875a31ea991c5af0bfa2db4a168baaa2f31cf48bc52ef876e314a7f2c3c9079a2d6a67cc1bb0b5e17f439e93af07a2425c46b87e72306174c3b08643281a1ff2662c313211d1ac63588fe50b821e3c3ce90bb0c2e14ac1b99383276e4c8c39e83d1198a42241db880319f24bba662c3b719894ede1bd86b0a7073f9485d8b36a6470edc67e4d4381461a5468685c5014630ec1818d43262602d40834183833a060a7f2cfe50d624c8c1bd875aa6473f9459f48ab830a22aa984c3d118d54bae5ac909916d94b4e1e683d116d93f9635883731fca0dec44a8897219e4224846c3b718853f96358837306f63f92804c5c5034a15427f2cb2f21322cc27ecc26304be0d8a66fc16702e203ec27784d099230edc66f4c8f879a31625fcd08911a622525a9c3d117f1230691d86fe903b0b4496946b18d6242ec55885b30d6242ec3c7881d166e07ec6f88185031e503c647481d87a23252358c81d1572207435888c0959f07ec0c68df091832cfc3adc3b718a11ac6358881d07162cfc0fd8b2506ce3192358c81d157220749f8875b03762b3c358908d0586) (ReplayFast.packedGroup 6 0x45346d994311b5d2ba603f85610b8201f43c7861709de14ac03d8ae915e249941bd8cea95e30dec67a4ae98ac201fc03d879d06f633c22b0c83f06161db403d849f19de2e1c6978dad0e7e158240dc1851035229e39891c490f716440e4911c8edb01f43b684512226503c029940a8edb0c2c0f0475d8896167a03ec07b00fa42ec63e430b80f61d7441f830b10f634a43b68d9890f70c2c3ae860700fa01ec43d41b5836a41ea43dd1dd19051d76303807d0b5601ec41f875d1a521cfc5c0912b1b3a1e349be8da08ebb20fc303807d08a216ac03d85050bda182c44d88890eba4e943b0868310f636ec83c8d3090f701fc42dc5bb10b51d762d585ed0c0e01f4282860b00f620fc44d88890f1a321c3418d670ec10c2e03d849f188d06c6368921f218101f603d8c85061601ec2d58ae9107e21ec41f8af10b56127c03d85ed00fa2bdc306889911361a34444914f03624df4696407d8bda085c03f849f15e220fc03e807b274a16ac5c4850b0c16226c444875c83634e944978db280fb1714051853f18761a5403e9469016a229c0d8812090f721ec6d04af18eae2bc43d34af799ea4df46614af180fe402405191a10606350a574c5ab00f6365441f8d2726fa2dfa41fc37300fd0c2e18581e08ac316940c992c0861701ec03f830b014631f2185c30b00f631fa185c5ab093e01fc03d85ed0f1a0dcc1858af1107e07ec30688971132433c3d78561030a4ce406480d918260bf40b8816709de03ec7058af68ac317b42d5860d1136222403f807b1262158439f8c47125e320a41fc49f00f62e24285883f030a2ba45c24af7998646e4696483f8b5617b4285860b1136222403f807b1262158439f875d969624bc5c245619136222444c868d198634b43988561107e1d72578cce71a4e364c6c7873f0e623402185c07b00fe0dcc2f685ab15e22bdc0c2830b03f6183444b8899219e21bc3d793390192036460982fd02e2059c29480fb043215f40e08d2b091a337a57bc56b00fd2bc62dd8edb1de6014c9334ae9a3722d2a551cc47150f0ec4636487b9a524df45c0449f86f601fa22bc3b31825078603d8c8480ff21ec0f0830b00f601fc29b867908ae320c5438c4688af01fc0f085370cf21e3c85d879d061607ec03d8c7d190617cc0c78367093e4de422b49bfa72644ba24fcdbb1a6a1a0c910849f26e1115e39e854f0b6606ec2fe84568acb063c2b2407f80fe07843ab86bd0f4d01fe0dd830b00f626fc03f8b05150e4a446774a87837645b203fc07b190a01ec0f0830b15d226fc03f86c7182617bc419889911361ebc44490db0f1a2a1c34193711a5a063c953932a950f34c49108dae80ff2ba418581e100f61d443638c1300fe2bdc419915d113a0f1446287890d961e3457883b31ab526fe4df807b06162a8c64249bf80f60c2c0f08ae90d8e2a1c03f878d190a1b0c359883322ba226c44e83c51112231464386830a224dc437d89c1137e1b2c89b8788950f01ec5748a8715fa3564697878d0e7e48bc92c8db495fb01ec1858afd15d12a1e03d830b15d232143a8883322ba22741e288c50f121b2c5438af18d06144437d4ae983c20c2c03d8ae918fa14cc052807b16422bc44198c84964301ec6414b059b5a4a746764af787663562578c18f0be606ec0fd88971132433c3d78219238e0852574c1e1150301ec7788c7c91cb0eec6094417802a009c0d541e180f6105c3ce90bb03c22bac5788ae90a0e1a0c3c78af511062bb42958679283d220e3418507091a10ec36891d083c301ec63f807b0616105c3ce90bb0f1e078463e85b3037617f464385070d06220c39e883715ee2a041b38b050a56239420a8d2d28e649da582c5b311de368a540c1af19da33ac0c792e69107141c6d9841510d623942958daa83c30c2c20b878f21761e7403d85b5110607846d08d9d0e7a2bdc5408ce895ef16cc0c6939322ad078644184170b6a1e3c85d81e11503444c32a90a683c301ec3ce81bb0b6619e4295830b2176078467593ff1b56063439e915715ee46220f0c5fd00f61e740dd85b30cf216d418584ef08762c1434181e1150233d20f0c5b303760782582c5b3037617f46dd8cf10e7a06348ab90a90fce221498b83331c7907860c6915703c22bde03b8af695031cf441b4883882e42ec43fc07b18f921ee03d8aae882f01ec557830b00f6105c43d8c8503760c2c03d894a90f701ec64281bb00f64a7462381fb037620cc44b90cf043203ec2a987570f4e0a2c38e871b0d7e05bc0b68099091f41c407b44178b6606ec18581fb00f6123c20b8a811b3636b40c78415270e21fc43d88830192036486787bf182608640ee82fd20e92a0603d8a80882f16cc0dd807b160a366c20b8cef031a455c3f687bf15ee42f447180770f1a36d434185072236449220bc07b160a105c3c68db50d06366c4f385b3037607ec59091571be21efc57b83c511c6023c04c937128a234ba590c07b1b36141c34181850ade0d9c2098d2f26e2236443382130959105e03d8b051b362c842d981fb082d2c862d981fb030a15bc20993f123061ff4444885f0f1a36d4341850721f12c1603d8afd9066226c0dd88bd030a080c543c78d190d123e2d981bb061601ec543848f1b3636446d680a5031e2bf2247c5b303760c2c0fd807b024620cc44b90cf043203eca378c3b1066)) (q (ReplayFast.packedGroup 6 0x4a7443b49bf837e4a448ff89bf183a469c60a884b21760fdc1788a32983319e437887770f42304c60c8c150a7a149460bca33060a0bc460b4c198f42304c33c84ef0b6a154c2ff873d0b5e1a0c6a58a9d287223c49a48c1118322efc03d83d114660bc48624c19838e082c66392b10bd21dfc26d86d11831352e33c84ef0b6a1cf44209439177e23c49a48c111076303c1e7877f0da23064295927d146530ee60e8c0f184230ec5df4d479c9239342f448b99a8622e49a44d438b561842698c86f116e1352696c185281d344627284e9089a045a680c0370426036a67ac74106a133a62f6850d0c1d337e0bd81aa999b08f40e391cb1999221e0538820827b144c09e457787e601f2265c5770996221a26ac4d509a615ec9024bf986360d54015827305552e060888bf890ef225c45b934911361cf40df83cf234d087e28084d1112e2e0443b421d843e08742be857f0bb2176c26b91330f01333e24684f7020217d406b81fb0432400c3fd4ccd838e08f411a4cc985be43da42ac12310aa364428a8db4982f308c6648c1e906f307c3c78c23182e42ec60a85070d06333c54e8837183214ac66648378b5e141c39e85fb273e10ec41b8c11036206dc0dd83c5210a2efa667d0bb182a170444186170a563062666cc15182e19e4a0a8c1a9993306437686d11ff5331e1e283cb210a3042661c6a90059323e1788c1e9877434c3c88c22984b063c6f84b9b8a1612a22bcc5ef0c1915c61e888b7219e15e2268c86f219e1342076c7ff01da21cc2b884d490ef183c30885cb10ed2a065408897173523562dc88d496a7034c1c44a7996a629e25fcc24127111eae3a692388b47168c9c346af8d5e4f7a30fc361072e187c3d582c094af16bc92f446b8b6211aa503c55314ad27ee0e6931091df169c477485d964e2172185c3d7040a040428089fb140e0c2a5f9c3d10da222d25d9c6770ab92bc60e08af09737040428088c70c22173c2e58571043a484c9e848778aea21da5c0c5cf0c1d21de080887709a5127e0808501118e183c1e288970f12433c43786cb093d2d569008b548af3087410f85db0af12dd62898a12918f14043078a81112d228628081010b52228421d8897061621bc4634b69a1e6184245ad0cf116e1df43bf85db1ca9213e1e88847109e22d445b8ebb259a15e25aac8970c1d234e469860e969f43840ee4b479e1204c47c94b218ab2155c1934b05a8be1cca57ec77f0af64cd23b6c44b09cd114e3b684531b251db6288876c95ef16b40dd83d90e8241e46af85cf212d2bc63a0909695d3492447a4a8190de433c080821f043a15f48de47b98b561ee2535c65704e21b222e4c5291c39116684c85c908b1031e24c80c692bb155494349338a2e1842497d3e7112d236653385011b19215642a8a670a2e364a43fc6830df5216e28984f914d52156289851114dd20fe291883d892a13a23f7c731278117262d581c1079a22d41fb873f05da172430686110b9e1be48b0907e8b931cfc0e088971136433c4188889245e087c1a88761078201843319343107911662d59443079a510439281c10e7e17f43f7860d20f618442e785c920fe1ff444488630ec211643228661222d1fbe1e6873f0382225c44d90cf10622224917907f043e0d4487287608f7317ac9dd46df83764c7a36ec7e310a90f261e48c8e8d7315642ab832a8d631254a2784ec8ba3154c2b4c60122891586216856c8a4316ac34193a90a22226ca2e9114893f127c280922c89a30404916849f8afa1352249c4950a3a493a09ec08102790c2e3ff90cf10e6225c24984d083c3148424a86df0c02111436e86b9223e1902085c48d020248ca076c7ff219e21cc44b856880fb01fc050807f00fa4abc0f0810b107e03b424f830b0b5e01f403d85d10d06158428885230d6207ec2f7860b2256225c2bf90cf0fdd1ac65c28b5d169617ac398946a8ac31a0c2b086b1036a44ac39f8d2c8d6316bc2fe8b8516ba50f45c145d18ba22e222b0c5af0bfa330c675943d19d9042e41f80ed061616bc03e807f00f616ec8d0856b030a06942b087b9126a24cc3588523092a352401580e702151ee603d807d061616bc076807f234215ac0c281a50ac216ec2f7860b113650e464346b18b5e17f45ae8b891706070439f8683087648a492e889b0b9218222b0c4ef0a22114c5c489eb13d212542b08d49019200ac085c10b02d1174667881b51b5d114e28885d081db127c18585af00fa01fc03d8539060651a40b780ed01f6304c1b9845303f617bc3068897219e08640e083bb1985114e03f849f06e60c2c2d7807b0bfa2d745a581c10e7e1ac45c2854f0bd61cc4229892e8d6301fc185845110b515862f790a526710c2e03f807d255e01ec185887f014614cc24f883f0d6233bc6978dad0e6216949e088d90d1a453c2b046b1907e127c03e887f0a6601fc051830b255e01ec2d5856103f617bc474860d1826225c44c90cf0f5e1ac40c29339077603246618169038246ea358c5c5014624c489d81b70d62121a3b6c4ff1b1915862e285fd16962d745c28b870e62070439f85a50bd648743dc81850cfe2572185ca8100fb01fc03d830b00fa16bc2b08d9b0b821e3c3ce86171b423674277852b0e7a365c21d86d126d6481a2b0c07d0eda01fc03d883f0ac217043c7879d0c2e4e94277852b15d2) (ReplayFast.packedGroup 6 0x15b2914c7451dee1e4c24852278c0a082c4ae521f8922509290ec7490c0a074c9d1521983f6489c93052138e921d443d3520b86f628d2903c3b118a543861d88c549a9b049c74c4c7b8366003c6a649b3837e4c7c87089b2915f31ec1d88c5684af095c33288aea40b0e8415e8637064d47ee27f86d11f8d0c261ea8741061245da8bcc68322f142161e781bf210a4e543f351518e7e0f340e0937724ee450c8d350bd810216c4470d13103c5237e17883cf09aa45420efc1bf0e7e0f3c9d581df07ed11a621d84fb0da24c748fd43f981021a0c28a912511be238485e83f908d1480e9d688d7274d414607d908a960b15942b1864b160920e630a9050861320e41844873a46e0aaa184c1bf0611215e4398856a3ff283c8fb51f3838249e467a51ef837e16b43088897113620c486d834d06624aca10ec50304392bf61098f1c89ab22dc43786d10a062bf210ec3d10da21354080821ca3c33c6443a82a705220a9478f8f151d32378c1599320a3bb0f44612488b8e5e1cb44454ccf8376333a3f9c1fb0fe6451a3ecc0fb0fb142fe08084fd087606ec85f9084a3b3035c77e45a38c0e090a09fc18f0102168ca17813ea3af156497c5093a1260e9a6f9cdf3225d15d600f802903ae4e8a10cc219112e15d430550d180a610c2612c1fb0b4e30923ebc5ad254907c60f881e70b3d1c260c887b8820707ec6f8406180c2434408187d7102d1b2635287090d91344611580bd1a220472070c04f01c1472e2dd8edaa38f006407751c582ba0c126fec1751bf946f6159935aa377012493351ad859e0b5c7e951a1a312468416a82c71e2d46868c48feb059e3c628c4c2c301e900fe2af803f0f6f05d439283370f6d21860dd85b30d06145404088612109077e0ef93f6a303091403e446988d242120efc1bf03bd419e120883a916b06fc8c0487387a222d23ffcef908c2419a26ac80311ee1ffc43981010da213528bfc06d0235224e02a8892a2db094c12781c723ed459e8e7859e9f8f3f1c94148f38b5613e48b392ab10de21cc44b88f30c1617348f451678b561cf42eb85cb11d9459690284ce8ac7063c2b1407f849a01fa8b0c3d122b924be49788328acb17cc2b2515b8be6063c10a486d90da12c2851c5f501ae428a233c467030a076a8a6d0cf24c1451610581c7047208c289ec1c704724ac283ac1c70472234483a808ca277334430747f382161fca899c1b724311aae35584a0a263436ca01511f8b86464a88ec599090110962f38533084a03ac262511b8b86121a4d8c4bf136120863c788210dd93ace1a28eb2a22f082c1f283a29f573eac7d084611d69412639e877e9dcb41242308ee49d4700d475150dda3c227ba71dd17f0c19323e39893ea983f437435480f9057d307609281dc983307eca314c1784c609841d34c158aae0ca2592c2f1148d2a76060811a94673c640928ec487930f245e183c7178911ce3018e3a889f51542f4406988e601a4227487b98da2f1c1e98c5a906f071443d424784564f5a121cc1d04862a7441b8247163e304c11e8bbf03f60914519879d183e0bc4a318373181d090e60e8837163e2c945df824318261e3c61183b7181a1e646108837164a2efc1218c13048228cc58f873d075a305460781bf079e469c425879d191e0fda60acb25177e20dc1218c13163e0eb48fe8c10964b2c7c3cc8c21106e07ec3c78c23254206ec8d69143164a30341b38c0e908316c495948378f3a307c3cc8c21106e2a743c787a11082308a41bc8370f32308241bc837182a28ca41bc79d255e20da60ac79d06e6303c60f87a118261e3c61183cf1832305c60a4c1985e2306460d85a5222b1a0c86245438caa12f42a19267085e4446029940ea20b04441ef50ff841208ba87ccc7507662cfa879c02b0db24f22872c23923193a061148e80a15307d40f4859ea14b071c11e92b0a133142c3075031a0fe07ec22c4fef8a3e20f27e3cd31112d227e2d591d72691213e423884f113e22dc2b9920288af0eb422b4fbba79e15bc77984c30b6e47c27dbc7870dd921663298434886f0b0c3644421871a0e447f740d181a20ce419d832f1f8d03460688331067a40c2068cfb706663eea067c1291e3103363948348801b0cfc2af82550c961024067826f019a00343d888590fc6444406c8198819b033406884210331033e2af8409100a202c40687a90fc610dc0cc80cf22210c36392830c9b4300d46d08084a12f26c42118480a10b16c489840938b8a041c0158093090141d60a69009840e08ba7f2d20b0b45042e43790cf03f6042a0e4c1c9047204341174e558e824f9236ec4f525e1108636e84209c7b0d4c191419582ea065270ec49b09d9382e00d8021023506c627a81b082ff0c8c759817f03ed37660bd82109b5f1b446984b9d8bd617b42f78b9c9b4707ec8ec860e9b434e341354b4d8b562d326ccc5ab23b5365e12090ba9b2733a4668ccd10275363e2ac8553036535d62dd81a52731359e07581709abf016c01781250109356605f82c09a9b004408d4d4b87ca082c301942a88d315d42be8468941f082c77b91f3074526fe02f8a0f03a208da2a8c5b70aa121066a58c131a9a30544208bbf137e2c7a6a6c777182f304c37890bb2736305a6a5c6f10eae331e3bb87a6937f1cf41d68c111076303c1e781bf137e306c60c8c1d1066))) (q (q (ReplayFast.packedGroup 6 0x6b410c40ed932e26ac0ee8607049613e429885390aea093c265894d01da1e8c7d244cb83ba14c430384f90aea093c3d189970996087a2bac4f912a914e63ca824e87af1d041eb453189f2265c29c81b70a62140430389551282368c4954539932e13e4298801f03ba009408c8e170b8e1d9c9d145318202255227cd2270409092e48b89ab040a489c12544cb8da2269a125c20503ba181c4cb80170052009400f811912823ffc12581ad09f2170c2658531124a25940c7895b1c3e1d1490f85748a6316b428086071282182c44b90cf081a005c0148025003e04040dd926f1ef23dac0fd86230abe3e0227cc5ad0a02182c44b90cf002e00a40d686070496007c05484f9037649bc45081fb127113e64b0892512ca12460408490899714c43494491831e3ae21ebc6d122c907760ee8205840a26121b8c3cf2669077642b83770c0e489c0ee8371049908ee92c89a683bb005c24880291ffe06b44cb86390c66077429c86e7125626bc4d382198da23ec411d891683bb005c24880291ffe06b430384f91282265c31c86330d7a1b9c1eb82191132226c3d790db03ba13fc7d7900f0da2132c49141dd923a077450243d787ae25344a286d1201d07762d081fb0376456c0c791db03ba032407d807702d113e6913849110ae265c00b8029124a25641b989151ffe25940d6818f12b6496429c896109f23eba4adc96b132e18e431986e7249225a24acd22710ae25641b8c37110ad2566492860712be09347208251076e256242bc491002e00a4012801f12b6215c4a6808b0c0e2504714923890af256c2488997138a1af442b49c583f6273c9259139079a1e6c4f748578c0e250420689d918ce1e6c368928d1382215c4e249d983f60f649be920115ee44e42d4889724c2440c4ec495b8922489c4cb80170052009400f896b12b642d43cd895ea16b181c4a083cf216a440c4b0843b09f2409444b886f116e1af499a89688923489c2488954a16b249448a8fff037e4a444b24fff881a4a32248c7930c0e25043ca899709225094469c98d125625f44d384d1a11213fc469421990664982076c5ef03f6140408080ed09a20862102c205135624ac85a88c70bde265c2d58fff09fe182c44b88b721961e444d750dd8b8a103420780a70901432e3b992109fff3ffc4d350b593421e8446350458b6e407e2068eda9fff1e7c4634fc789ee495a7d2ce9314293df67a08f7e9c7f411416890229c5b4104168901e95d30bc41fb49f58a0213fc48849f384e20aaa4b8ca1107a632824b3c1011f4917ae27f92831132219c2f5848d082a12a248cc1bf28e1243e2069112920b404c7be86d10202244a47ec9ab00fa255247bc41521450c2e20680170822009418548c7a4662632401c555081e16ec23947a584825182360c541048219e22b6c607049914d633f86832196275a1e9c40d002e1044012852f098a1b1c077430b8a6a131436080ee840b48cc4c687950f36081211dc18f133108164fa823b246624642d68205132e14043d2856d081a4a344f185eb25060c2c44b895f116e45dc4e0921d0b86275c1e989348ef310847ff456d92462844280894d03fe42d444c87af0996451c50083b30d8e25c2102c79b0409132e2068185031e15b450443d789f213fc49c925912890816102923325410f4e20684f9251a0f5a102c23b0f4a48cc4cb840d0ee60f4c4f38919121216b4102895f099627043a083d5126a250496289eb13e6496494683d713ad132e30289e703a6487491685c313ae13e449a83d793c6063c8e98e2d0d8e115a102c23b24660f4c48c87a5040a279a1e9c4cb13ea0f5c1e9877704761e944cb80170c7200a431987a30dce1de448288fd11f624440e9921d0c0a13fc368922d0b8629040d68549031e3f323bcc95512fa18140e983df134e48b407d84ff0da23f1c4cc44cb87ae0f4c4fa890312561e944cb87730b5a1d041ea8941258a1de40df85f903fe27cc8d48897113222dc3c084cb110a153c501823f07f638fa3bcce1312890f5e1e987a5134208161eb82050b5a460c8678803112e23dc4cb877d20f618444f9925a87a7245c11dc77921ba0f4c1fd823a87a71e944a0925f0ef2265c93a896724be49d41e987a50ef225044cb88c7121e23ec8ba8912918f48bc40188f722ee231c508496792ce23f44b5850115d149d63ca90dc87a70f4c1ea896aa1bb48cc4cb87a524be1de4484927512be071c86e89e70a022504574cae922ed49d64f3850107a62a0292fc7790b8e1e949198997004a007c1c289091382390490e895f0232093c9b44e5f814e1a5c72f423b804a007c11d81c7023608d2501c40d251a25924fac7a51341250692f89410be6280a3bcc7a5132e48cc1c2877893b3103494689f48ef310344f3928d13c617ac93a89d7220639a44ec89eb091a1de4950c78b13dd49d64f3840d251a278c2f592a1219e22dc953927512bd4a9e2e3921d038e27048bb90dca543279c27c933713c549d691792751382072c86e51d982024762943c24121f51e9691987a5131949961e5877ca4c34094307891b09de13fc349891ca4bf17bc2f59238a4b710349468a04a4b314fc349477d8ee61b443be524b881a4a345044a03881a280a924c6d11f61280e9468a02a473103400b8029004a007c9468622a4670eb4495522d8b721d249d1456d8b72) (ReplayFast.packedGroup 6 0x245c05481ad04a6124247ac9a71342263443f89930a6a225c86788c7130a01ec30084110aaa39044be9089264a255243fce5f13423ffc4cc907b1256226c86d85a1122e063c959837512f914764d584110aaa009400f851d0faa4c9408b451d934e13bc4d08d43113a231447d807b0822103c012801f244e1bec08b851d09da264c365913e8df726844d389950a1617b44958791131a183c44e88c5112e433c9138955211225f4a12878b0d9626ac4d3807b081a1bec37e887f0cfe23d496a899291f7263447ac9a705e2240a20fc461083d21ee05a814709ba45fa427c3d1109d0f261e4887a801b00f400648ed87ca283a469c5ef1b450c2e020830a914316cc959403f8c9600fa2b1c5a70ac5215e19a936c85a70b4c95d4803866e37f23f7c0771d451f960a389b08acb169c2b244cb83aa132a3ead08300f51e8e856807a8f2b0314a0c46e18dc201ea044c57d011117c62f884a88f2716c48f640cb8812032a3b3c5a5257d1ac639e93948c9f1804358462b838239522bcc20f277915d62f8929e8adb16943f745358b524ea227ec5ad22ad13e60529312899702545cb449f87a23462234c50d1b2510760e38097231d0f4e568818f16b10c2e327841d04d508ee1fd83ea8437013c26484c32616499a10cc4f314f508161308011004a02fc85941b18faa1f2a076d1270b3a3bda045c3dd022249aa03dc07b01161e7c4c6408b80f61e7403d808b134206c40768575135e50fc2658369122d06c635f81b1076e0ed449341b1925a0ee44b7408b8f1a01ee2ba80ed132e022c0d882190f22081450589eb128a01ec2f7891113ea127c5408751079a319a102c20504321e440d8808b0aea03b44cb807d0436279c49a89090b56087c08091db0d960704a1289c08437081410c8791036215d404580ed0c7201f44cb86331206140c375942513422a041e6897c8433269c4cb80ed0aea022c0d886390c661b9c49589af1342005c01485ab0af2225c43788b708d2132c4c98373208a08620d8c08b0c7218cc3c786e70362086c2ba821701da265c012801f0f4227bc368807d023224240808f7e84371e844f541b18aea03b44cb81b107e625144a6807d043a23ea0d8c6390c661b9c2ba821701da265c012801f036215dc08c891102023df20d8c57507e618e431986e70c0e085c0768997002e009400f807d023206c41e980f10436244c8ec89708437087448141b187e601f43ab862b120a1a0c4fc821d1215022e04581b10f1e26820d8c56d011610142ba821701da265c31c80250c66007c37381b11416285411d81f90c2a14d44fb8cf9123a091408c830b1222040427c41b18c7218cc373856d011610142ba80ed132e06c43688a110c2a265c0768575080a022c2b686390c661b9c0d886d11422253410b8757002e00a429a862b13f213ec341821b2302243c49181ad1412063c7e5421b8aea085c4cb8025003e04644b389128363085c0d88a110c2a13f429a89f883631cf41e8821d25da23d43f2873d042e1d5c3d38615047613f40fc821b230615f40d885351236242c95789f08adb022c2028575042e03b44cb86390c6627ac4f3878f13de1b9c368861509fa275c29acbf121ba092227ec75708a213ec341862b20d1022e2028575042e03b43ab89970c0e16ac2b687a709fa13fc30888990d1a022c49a85ef0ece270439f853516991d9e1b48803136e453c4f1408b81da16ac4cb8575040a101410b856d0c0e1d5c3d384fd09fe184444b90cf002e00a4012801f20621d9c90f808a8ecf03b42ba84050c0e265c3ab87a70bde234c90f820489fb27ac4a28895112e433c81889c706d20edc4dc413b81aa04ea265c97d21a626ba185c4fb099613f4486830b12211d1643888f108d117ae39f81bf110916fe0d5856e8ae745b493544f1912e182a265c4f709e2242a11dc5ff12b903b64d5879901da26820eec5bf250d03b64d584cb01da081491489ae81db08144d580ed03ba132c4ca899709e617b424685eb0ae61d044ff87410bd613cc2f685f90da21d142d681bf0c1623b444b85d3110a10ec11d47458c4616a427985ed0c16225c437924301f644f448b4623922e269c73489928ae713cc2b9897c8bd713cc2b983c50c4625f41e785ea8c4713cc2f6926b0d36245c07d85ad0c16225c4378d3124861b4411dc23b132517ae11f898c8ae718142068017005220ec90e836b229239040a885b90b8625e40d58917125626644c9818d1f9114e627985ed0ae615ec3059235218114c607d8d30899703b44ca89ab09961e2c4d3899712aa1e6c27985ed0c1e225c4c68bf3135d077607689ab132e240c0ee85310a721e4c4d745398a02255454083d10f462632298c99712061404303840d081e151c3cd85310202258c4b4895f14061e2c17885eb250625ac4b0889d0da2170c23f88c524fd14c63cd86070a8e007c0128119132e240c28086390c6614e43c586e71f4e1b444b58531140114e6303896913fa14c61278fc689f33d047d341dd93561e6c4c689ab01da1e2c102899712061404303840d002e18e40128633251a2e7407881dd0996151c37384f90c1e225c29889fd13860f3c26a45318a0224ac06b8f411ec913e600b802501e214045008a15129a035c7498f6489971e5c4d5424b8b8612120eec6051076390412940ed9356077407689028433)) (q (ReplayFast.packedGroup 6 0xa5c73d41479bca00cc31c880d0f8e188c70c851b028e1c8473d830b0f0a1c3497b47859cf63794338c0330c72201487e86711cf90c2e12a82c306151c860198639101a1f1c3118e19101e224440290fd0c924d4473e887b1bc639aa385ce6f04aa0b0c7008efb1cfa1bd496745eb82a238ca28dc70b0a363792185c4a3097e0c2c73b451b9cde17ac28d4671a6b6146228dc0330c72203c448880d10f21f1c3e9880521fa181c12a82c31bb615342a98e79026e135c73d87690a36114422f8e770ca62164217804f0946380438a93fd01ba196c338800504fe39aa28dc137006618e440687c7010a017428cc2971cd5135e09b80330c921be423186230d0e1a2c28c80850002146c32e86610cbe16cc24681bd10c621c426b470b9bca00cc12a82a7052218e473d8e6b101a01743e385eb1cf2118c05486fb85c63802349c55308a2118473b84bd284518e612a82c320da193473f46338cd61b822f5c6151c650cd62c1815d02b2185a136c5530c65095673f864d04aa1c2c6f28033054e39ec37d833504da203c448863904aa0a4473582a71cf61c2c6f28e7f0c9a00cc19a826d101a1f1c02e85eb060a048c04284630d2518e637886388e170a9412a46fb8cc61a161488e6a8bd709542008e32867f07cc719425584aa39ba19ac553065a0cd419f8e731c462c841b981ae84ab155c2ac82d10df639ec324870b04d2202c88382550eae0dd41be83271cfe215c739425585a2154c0698c1307ea39d412a8e7d0f0e168c38287a684ab1bec73d864905a2154c0698c1307ea1c2c134880f1122201412a86f50cba2074342872106ce0dec2d78ddb0a9a154c2d18785154a30f46338c3f037e41ec8cb889708b617aa3c2c4510aa61af438d94231cf2117473b47218b5e19742a98c2d12da30c473f872d0eb2168c447878d0d7a30bc34e8c3318561414746470b867639fa37dc2d10aa61da414b8e6b0552034c6f28c1307ea39d437d8e7d26b6204c40384e31cfd1bee38587870b461e9a2c2d3470b091b862ab85550ca249c2350c6a50dd51a4e73c81651c6518e6343872108c639e2319c45108c2118c73b92451cf1188e02d812b010916160388e188ae3178c2a98570855f04940988e191c660abc7374571a47a10c228ec51d1c65159602185550ab202d4a32451d8aa615640f581ac89cb154c26fc55928e912462c1858487fb453444b42b183da503a157c229029e0ff412482af06e60fc2157c3fd029e08a41278615049217047408785056218042f182ae8563053c3c38d111d0211ac3c3814f0452185427285e3056111ce31286270dd111ae300858d09be17a2158c2b1093a045a158c06b00de184c15843858d4a1ba2158c6010f0a167a100c45124cd04e63508138827b1a840578139a6b643d415840a9805e04cc04240299e1e3d2a00fc20b0741005e00b801f0f1a26ba00fc13d0052268410089ab0272263400f84ef117202a200fc07b002e04f42968411081e009400f811727d104f601489a1002e0e1423589ab0d26264c282813c88d70e1409c898d002e1b844d7841100f6103c273802913421bc435e89950a1a14144818623022250fc4aa4385802e1b844d78029134204e44c6807b081e104427380fb0d7a26542f68201135616ac3058897116e15c49a480a912a908063cb8016827b1af44ca41398f3e005a014c79d002f00a43c780168053005c01487a1131900a600b87a3003e00943ea813d022d005e4d3807b082218e420786331342005c014898d02721ba43ea89af09ca03ec088852912aa264c2b882008273268400b807b070a03ec0888955027201ec00b83850222255407d89a10052269c495878b135623f444a8d9902a2226c2bf90dd111244944c9438592560e1448b89a7002e00a44c689a1027a2554208807b081e479c4c98535112e433c3008555211225f4720847303ea23f21c2c9a7002e00a44c689a1027a255403d841123ce264c29a8897219e103c27385231bde1bec4c2413d92560eb4054d227130900a600b89a100f610440148955015214a48f38e4501f604e648b85ad0376476c49540a98052255400b86330c72269c4d0807b0822103c4c985110b521e4437487d5135e139407d8523132a17b483c897d1256234c1b781bb122d00a600b807b0222147200bc49110fe18cc31c89a7134204e44c985351136222428e80fb118e1ba44d7801713561cf489240179342240c4c9853511461f7c495889b21b6217c44c868d112e22dc28b80170052007c09e8385122e02a47ff8081133206b40c785651d7a1bd4235438580f618047208c2912fa45dc4c2413d827a0e1448b413b85de04ea463c791092121fe2488025003e045c28e4139934e240c24889a10a2e21fc09c80fb0a3921fe30785ef125504e62488139070626aa09cc491027216dc0694139934221fc4ca85ed11461f7c4d389030922145c206840f1256035c09c8077090a19fc3c889af0e7a2d3243fc4910c6618e403d84930f221ba228ec7910fa912464d389a11206145c4c684911356350c44d90db125614744c9887f122e0edc4bc9045133248841b3897c8a3b269c4d089030a2e12444d58d43113a2314463898511f601ec208840f0d061bfc365851d09c921fe24888c7130a147486e449189223ffc4cc44918ab621fc4c98903002e00a400f892b11ea) (q (ReplayFast.packedGroup 6 0x1c0c0b946998f5a1ce2192c01303020c92349c021002603ba345c2e9026e04ac5a3468986b6337c97046878a2e334483b46858dda11cc94444218ef210841c78fec8ce31cfc36b9371030e479402d87b10f6a43bc40b88031bc60d3a333ce0b18f519864418bcc8c730edc62a4619876231322f8c18f0fd644ba2c2c55f0bb208522b8c3b71889159643385f0871b1a0c28a86fe859b0b341db83a916f50b365ab83ad19c50aee15e927b0576083c2f44139857615e415e401f87ca007a06ec0bf023502a67fc8ec902623c7201ec29b097a00f201bc59f0aca16142cf8153028a052c09c803700a615c41538486806f154c0a9814b006e00f6874829d090d00de0a792ff0002128c091803d052600dc0578e4f1c560b341c687b2807b053c0a58ddf006e053c0a2815325fe000405784a30246186406e857108a238bc02e814f02a6048c724803d0151037601b92ff000202bc25180150c6638bc02e8e49007a393c23180a981ba50140544619894600f401b80af01ba1f2c87393531ca504e62c2814f0b3e054c0a2814b0c32005431c8ddf25fe051c00082930c6602bc71781391ca5197e547850b152118e62a99237007b38ac16692ff007918662a9893d0ae116160a781530b3e161472445eb8c4a4e2a2d8c0af059a04e22c2c59f0aca05140a985e3098a052c240814f1bbe390c22f84a7191915960a2814f1bed155601793fa88df194c237859f0d3216e421a431986321caa2a6c5b90b3d147628e8c9d0a22323228ec5050a1a28f228dcdd3160216842d38b068a334c540d744d78b6a4c5222bc00f24290e3696e80dc86c3064c0c68aee86b700448fa433f83924652198c61906c50ca60f680d0861b06445c2430b946a0bc462942f783da3bca157c55918290a061e78cbc84db0e2c863425b8abe2cf20cac2610aae1554354915882eb508499f4037807200dc71041478aa616342c1858128460124243408786c246d2038c4dd0e1e3eda01fc64d04dd00060008e57010e0d1c0a38e2300e2021c0008e570bca154c17284c91cee0d0414f82a11ce60e9473f8de51cf6099401f855f08c2115c6b1407180e2051e2a980d28283209c1794071810e000472b82750aa615640a081ad0002395c14f85530002395c71185e51c02084c04383411ce60e9473f803f1cee48dc25190e90e4a05d412d8037007a39bc16a832d1bca04c407187cf0f9620b4187830d071a0d2c73a814700e238ca0a3c03d1cde38046f281311c32016c05687a911f214cc0b54141807a39bc70082d5010e0cb40008e570bca16442c181d90282388c01b821306820da473983a51cfe05d40ca87250fc21f8c41487d1061e210c1c68e191cea0cfc03881f68283000472b8347010f15642ab85e5010e0e9419383530745021e01e8e6f0aae15641948e73010e39d41fa838d0282051c6f280011cae154c1508e7b04ca09b40698d50828315640008e570aa61b3c70085570ab20ca473980871cea0e34711821306622d22043c14106960a041ad8e6b1c0200f473780011cae0a8414f8e7b1bca04c4017808682830504700828180024b2472b42658aa616342c18485090e12fc91b414780020a7c72b41418002395c0a0829f1bc905060008e5702820a347354141805e00f4737813100ee000472b85530b1a160c0a080d3028e48dc8748255897a121a0a3ce7b0cc6017473b8461010a1f0471990fd0b09050600082a11cad021e02e80011cae154c14088170f8e0214228846121d239da01ec0010532395a000c001028e388a000c0010282386401e80871cf618e440290fd267e135a0a0c03d010e39ec324800104aa09942c6858302820bdc71981f30a3239bc31c880f11220b9c0218565242e097c22889bb1cd64d4418582af1cfa1bc430a92f68a330a9400042f7800200f415280010c720bdc26bc2951cd505060a5814105cd1006024858085ef021c73d80010092203c44885531cde195421a845108f20abc37c8e78855f19243318686828f0004022851c810f0aa4000c08700020a9c73740879bca39ec04384630d2639e2043ce7b028e37940198639101e224432480011cde146c12a858f05ee39e40438e7d0cba1a1c34486f10eae100c17187a71c020abc3c442f7828e37940008e6f04aa04cc37d40879cf6051c0918de5006618e440687c7000239bc28d82f71c32016c0438e3303b2100412942f7800239bc3898e7b028e048c28d858d0b06137497b8549097a12120a3cde5006600047378639101a1f1c17b8e790d26051a17bc463028f021402e8684800337940198255058618e44038823028e39e409b80011cfa1bdc17b40019bca051c73c8137006618e44078891101a21e43e38ddb0a9a146473d86490df2118c26b86870d16188c04280010b5a198c330865f1c3206f47358885144a235c3f3889706aa420498f883320f61edc73945199bca051c73c8137006618e440687c70aa619ac370825f002a39ac02e808508a2117c42c8e76828f37940198639100e208c40687c7100a43f427781470d2639ec33885eb1c32016c09580830b62146412a82c31bb615349a386690cce09ec17b81bf110a22fc8c845eb9bca051c3498e7b0ce21c34228851b09ba17ac2a446719bca051c34986711cf5051e6f280330c7220343e382e90c4638640a38e010262021402e8e6b0e16) (ReplayFast.packedGroup 6 0x1e2c1f9838907ca082c28d89bf112203744a280ed0292247a06ec51b07ca082c3c589bf1122445c60b855b01ba023c04c892100f6463c8d881cd12b503761f986871272019c06e495b8ab6029404c892100f642dc981918f0c4a0ad405c80c502c210d426285ea924304448fb926b0b36058448b892113f5146e28d878b059a0fcc28d878b12b6486c1c4495b84160f941f9866b12b620ec8a48253022242dc1d1495b87e6146c4acc78b07112556076891f029e094a28dc2a70a351a861e38c688a37146c3508944929b0eb46918ae5252e36024a2c3f304a603b449e46a18a361a8449c893d8f16250249cc3f304a6180c10591270d0e164427085e8923f24e477b451b8f16146c4a2893d02224fe49fe874f1299146e2ad851b141a247c0c7907b11360d9c86d92b31391251649e865100f61e2c4a286a9226e253677b8940928b1e2c88b8941875a31e249ec78b13521a84088866b0f164ff432885291dea42840528411245605ac0748787115924e61f2859d23ed0e9e1f2820b074d1a8633586a0926b16448384933875a0ee461c492f98824a4455349038ab6240a439c48910e5248e3188922925b0eb41db8a4c92570eb41db8ac2924f0eb457049259ac235fc6b08d651ac213ec6b949238c6e1baa48ec3ad155920fe088883e922f04446f64915875a31d2481c1930dc1236e5559139157121de6588ab711b6243443b8cb3179e450c22c8c4f06ce318a43bccb1156e21dc46dc78d046521de119890d122a1e740698cb3195a236c44a889710de21dc631883b229247f407d8c4f253a15f48df82530222328a43bc89b21b616cc952887684672434119837b11e923e608680748d0f0f942b94233995e2adc6588687121a08cc48a838b11f21e3c39f81bf19660f3c0ef83b7234e0bc44788a4120922e0448148f9979e11660fd873f037e0edc83f83cd08b11a1e55b8cb1121a24543438c6323fa23d2343cc63121a08cc3c78cb3179e450c1b38c4e846732bc55b8cb1122e243406988f9123a290412982f124fa035c2878c1903be244411988830d0e0f1407d8573179d08ce52084a31b7e30146ea820b01da449c1f282330b16166c97b909722e5247648b873f121a06fc1a588f90bea24441c58cad1066142c94e9073169a0ff444d8877234e01dc33f83c507722f3c1058cb31836313c4df82fd1121246e1d68d7a922f2adc658890d122a034c47c8cad122e1e9c6318a4110662274462850b05e2509436586fc922f32b447c8915122e318c8a480fb0222246c36594251205246e419889710de4bcc651491781a6093448680d300fa2fbc1b388fa922b244448649138bf21cfc34184fb224a10ec46b891910de3452488c3ad18e5109621286d8921b034c641490ba88a05ba484c017231d24160dd9218920732cc65186d1195d11a606b846891fb4efc2a3487b8e7a1a0c43d48f9995a236e09c8b3c910716ac44148d38c7600aa09cc13911a60ec41bc8c4e91a70eb4641413982722cf2463c239107504e609c8c7286df0bbc89d41f9876e332a09cc13903f232621b2c3b71a1507e64638c828273326409c836f0f3607e43c88cb283f330a45e7879f18c617bc3a0907921a642542d48dd70d961b446e084931b9904e659e8c7306ca04e446d88d306ca2adc09c86071932093447c86bd1066225c86787a7284a0f8c9b98b2703f22f3c0dd8cb1002e01f46628a410dca49bc65148f986ca2adc47a88f891f70edc5f148f999da2b645ff48d382722adc1b288d291eb0edc62748d391a6236e8fe8c4f076e320a469c36b0f16234c6d983b71a1d234e6419161179d233e27f8d3086cb2adc09c8c9906ca31cc1f9883b23fa313c36392de86cb0d945e78ad9189d22e6073916e91234dec155408b847e022a09ccc9901a6224459e88b918c604e46ab83b90d8e30d209cc139118f0ee43638c1a82730cb446389df13c636cc46783e5222e1b1c36186b3226e23b409c859123ed233e4f089dd037e20cc44d90db1112225c41885ad0c0e09345ff91db0f1636c436f807d0316290407e8670918f06fc419889b21b6225c45b88310b5a1d0464192b3079e078e43e892f03c633d40c3834d0ede438c9ad48b9951a2bbc1dc86c71541224659e8ab718c620cc44d90db0fae313a447c6d12535220e49988cf15d111661d688da87fb0f340e0845907fa2252351c6a310f921fe3ca839a90f7295c3a2486b96da34e46a08d3d1a8a21ac63348798b8208f40e381f688d701bc2c685e908d62a721b0c32701a10c361b0830d150921662828a1290af352424a880e905b16b471d48278e7e2d3240ecfb5067a40ba40bc553260a123a3dace2d05961ed2407c00f003203da401c2cb1dc11fae16582d106723ef23f0d30305551f462c385890cf914b6208852c8f973d2c167903e8f6f11842aa47b59c5a0b1c81447b18f620b2c1688fea8f633f541638fd28f5b0c5c5a947a98f520ec41d78b288f5330dc1dd8b768f0b405416390168ef30b44165903a8a5b103c296807a8e9b0d6c0108011262a15bc2db92668e4307ec0dd8df322b51c4e01193808e1f411c16a82c71e8d1c2e3858e07059e39c2385c2c705aa380a31fc5530bd10c7e31f874d00560c7c3954703982230341d88b1e8a5b14b427346fb8b761b3a370d437189d1b3e8c58eda8303060410841738d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337c34f83f3165907e61be836b0bde04e447d83650a16183c44b90cf211207e2268c2f11831126e1db8ad0883b06942b044178bde2b242688ac086d70edc68441dd8f32077217bc50f244507760ee802d083a0bdc20b836b12220eb451c81a722be06141d6928d082617bc1db83b90f2e309c67085172552226491186c719b10dae20b860507e6094c24d85530b72457c946805306d64c5466f8179045e171c3a4846b0b3d171e8af81850b8e0eb44bc45c7875a0edc94a8ac286d7457c0c283ad251a104c1b585c70d462b4c41988991136217c86d879718ce145c9118d1d1de2346c9e287928d470eb42f7929507721e5c54f8ae30a2e4aa444c92230d8e2b722e3ca5b252a286a24dc41712e20eb456f832d03c60dd463144178d3e105c1b583ad1a41105e20b891b075a24540df915f030a0f3c24d82f1217a1a8c1fb8d650bb6212477887af228e35b224dc7971afd105e1d68a6285ef10740ee802d082e071c2e3820b0c0a126c2a99227161a214c88090d50b3e11ac17b92b08937105c1db837f189d105e105860507e6094c20b849b07e6094c41d8c6289370fcc129820b0c0a1ccc20bc5530b72489c8af928d10e617a420b835b00a64c548e7801b2562046c235849b0b3e214c86a4733871632b41db81e306fa2b2a20ec02d083a23d43c58733034e1e02399c87f0f161ccc1b587808e671e2c8af81850e6523d63c583ad1af910760ee8605005a082c20e85530f16457c94688730bd2061420983b71a2629643cb84b70bde345c6818517249a4aa243fc78b1971125e24b90d48efb13cc4ca92f2883b1e2c65941dd8f320772206c3cb26361df2164c3cf139507760ee802d11ea0b2443f8927081a0eb420e837712f30edc660441d875a21fc556440d924e4a34206887f0eee0fcc1a583ad076e2b0c4da823907d61072493c87f075a069c5564915834e249a43fc87f22be4a34029820b244e071c11c81c9033e2344586802a90ff21cc4b242c983ba0b241d683b7122a078c622836b18b1078e419889b21b6225c45b88310b5a1d041e781bf03c64a52164c1d9005a23d42dc85530c0a082c913915f251a0b245869315262e014c0bc83a1074a214c886910124ce21fc86a93c690e7489c164c20b0aa6181443982c892e30eb44c248f586fa23d20eec79903ba00b43c5924b197232cc2a9915f251a014c4bc8239033e234c1bb897091a7071c11c88d10c0a082c3ad81c90bd2234c2504979a706457c0c282c906ea25e44c98ada8593082c58686050416154c2f4915f251a014c2dc81a124ce440442990d5059200ac062834307491cce4be8732932b48d43074993906616b444d90db18ae4a94635498d80aa120a4c2c3b719b91a86273807a83bb0774350497da52a0eb46924979a52a2afa4b8c3f307d626b48c746a1805a1a843c593828d43128c302878b04161a842a98873a21a4a32350c1391ba9060e2c5822e805b00b44b84177879e0f2c691413f8a1204fa016c37b065a00b41b386a118d102360c1913d04160434586808c805b00b435081771579023612281c711a22e0403d808c89f3028418184f920361a5443941a3a0ce0e22046c08d0056068c43c49718d4218e24b7c3d117a9223e65d888f195105de1d6817692db1714a14402d8d4200b465f496b879e28da325c5e5046d102600b802a82ef17ec2d3854f22d206fc9108741079e146c3f387e921b62214204864b106222dc3468cf5265a05dc1a646a18f2e1e64350475b822244f2350c75b196a4bbc0168cbd0b4217cc3508bd3252641e455d837718cd1a86350837f157525a61d68c768d43268c4d2802d197a1a841d68c6723fa31da4b1c3ad18891d6e1c3875a91b71d0484a475b91b6259446d89630eb64a4c4afc3b71781236e4b1895f005a2a5c0fd941d06d6236a4afc963005a25a44af896b25260dd45e1496b86d631924b4ccb925262f5a4b1c37d12c6259e1d6857092c70df44b18965876e2aa24b1c02d06fa4edc4af896307e642348a4883b01f6094c08883b723f631324b1c37518c92586a13908692bf063c0df88bd133e266c35048cb8d8e49ec99241778cd205da3c0c3ad076e3392399c3ad15cd1a7e1d68c908bbb147c8e141778e4a169c2fd85f30a9e2c14399877111961e04414869f061e05dc2ee46a18bf6153c0df85a70e8248843f38885079e20c467a866922d20d3439287e90d1a22dc2f983b70d4221f24aec3cf12b744c49104955879e2aaa4a6c1d5119a1b64a2d411f8e8217ec93181c1023d23be0df88ee8d431dc4582402d876e00b43c58c54805b00b41b4878f0d4125162af84b0927b08f48c649338772168a350c78b0d4224ca49cc3b9184124ce2f98cb70b42183444b90cf0feb31a48448bd48d4324f435087f5005a071c3c590e507ca47dc07d878d0b4217cc30688a30fbe291c65d908b0d8e327a497cb2519751fd63c58cb68d4300b43c58933038e0f948fb911711da49ec2c79324859b1a8463c402d8f1e1e3401640dd8caa120a016c02d0f162af45ea9293196d00b606e802d0f160d9c16640dd805a1e2c4a6402d87e603744aa83f30f160f9406e91170d5a00b416d83048a3717cc89787f50ac500b617e802d23ee06dc1dc892e81bb082c1f28c170a360fcc06e883b03a645241298109022204340a4807b28f224865fc90d881bb) (ReplayFast.packedGroup 6 0xbdc24d8bd68b73073c3c782f70b6a3b6c209940f0352154c2ff8427041647f465092670bd2365c2458c6b0bea00b445a88690b7229223fbc79d05ee1e4c2158bd3075a1e7463b8861005a1e4c17b81cf281e06a40c285b51db61e748fe926718ce365c45a87f711e221f48f585db0b9a0852430c3ad0f3a109c63b47938f3a1e3c65e42f7923a073c1b385b51db61fec17b8841087a104c55583cf156617d454b81fb11b630649008af10dee2194a1d42f7839e210421e85b51db6104ca0781a9030a1e748fe842724ce365c84e895507ee2acc50b82f71091109e1058792839f0edc43683b7039e243c4b287d712c600b46cb84270b6a154c2ff820b10c228d417881df12662c3462181d307c21eaca1392ad0745073e0e783b710db2594447842b1781073e01687d7076e25940e7886d111e1cf41d688cb07f24494526888917021d1466d488f876e2182436c02d10c21cf44368b8120ce31346248c4b0592310a436cc49005a0fe451a48618f1e315a3ebc79d25dd1e0651c83f918dd0f363a28ab4839f3bc43c0878f039e1e74487802d03ba25941db886d10c2315c1d6842b17b642e45f28957079a1f5c3a28be090c328c42158a5890831e3c55f47818f1e00b43ce81cf0f4a285c2a983b714aa294452c8683075a0f345268745041615a452941cf9de216d41f98123039e0924a25878f0f3a00b442083b710da1e0443083f90e7a2fa2436cbdd085633f23c0cbe5217e34120e7c86d0f3a00b43c7888f039e1e02465c3ad19ad223e495886d039f243c10583e1182e073a436c1dd07e60e22420c79d076e2a645668ac9043a2b423c0c7810e7a0eb41db8cd707f233823f9c4f70fe5191e1ec91f28167179c059441f8c8e107a085c4f70215159e2b3802c906f00cc3d948358e861caa2b1c5f30ac50b4e32482d29043034c5c2441d8b7610723fec895005907763ab81dc811315ec044475d9a1a2fe23a9c1bf234d1cce3ce88208d47165c41b42478c02091a059c5e32835018605980608c730644647412b9d5228cc0958d4c8c370bc45e945b981ae12c226bc107090d126e2da802d116a1ff4844442b805a16cc0fd83d11a5a37c2198d4351781073e2da85ff0aa64c5c26b87ab085608340e78330881b16cc842433189361d4c19843cd9a5a4ad2166d2691ded05de8c59112805b1ccc20686a3106a16e41e6802d059a07741d68d231ae23614a07817701ae143c1789113030a0fdc209920f109116e6166879d106a10341e68123059a154c2ff81dd125e186c31c940f2226061420985b9041617a4245875d1b9217d406b886c8ebb077464f80d70a1e483c42483f68b7320d41e6840d076e16e4166940f0352444c93381a7024607741f9875d04924e6c6058dcb1616333c6e848358ff60b323c9c5530bfe1b068869112881b1e3c16643cd83ba291c1e682cd0b6a154c3d28b81048201ec20681c7034e35d483e819f11a61e4a206c2cd079a1b040ee8cbb03ba0b341e6878f0f4a1b045c08d97081a186c31c85ff0aa6082c2f48795074a0c1c65f8abd0e8206fc1a6883511e24bb46544639879e32fa206c02d03ba103431c81dd005a05dc1d68d711aee35a44e58d8882ef0f1c0bb8d88881b319c69d8d3f1a6e353c2068d228c730eb46c243cd83ba18e40ee82cd17aa186c3c7940f030a42243fe90db03ba2af465f88410799186e016861a90ff22e40b547d78a6e154c24a85692802083445c94670db100b60ee802d19620b343eb87fb87721b1c2d147d7859a16d480f85530bfe07744d483b90b460eb41db8c790fae31523fac94d12c11f5e3d5940f03520c44889894d12c2499a3aec2cd03ba25bca078185157a2f544828c9e8c73069c31c47498c021d4c3ae473383ba00b465842cd859a1a8e35f81dd1271171e0e3823920f90b3616683b70b73077462a42cd805a077411981a7059a07742dc85c7157a07743518ad918a91a8e0ee8bd48b8f077455e85b9059a0d9c4198897219e07743fa42cd83ba0fcc3d381dd157a16e41f981dd005a08cc2e382530d4624bc41988a310a20b3430d81d307ce08d407d8cbb1066228c3ef83ad03ba29941dc908b18721b1c6b842cd86960b341fb46a38c0a154c105868701da449c0e885e90182138408d45c78b8e1a8c3c9820b0b721d240ee8605005a08cc2a988330e66225c8a4886f01f604442f4848b111e32fa3a4c5c70e921e4e0ee90e118f11d260ee802d0466489c3a48abd0e67171c2dc87330c351d261f2820b182e18142a981d31076452490d810d021204440a78149215e51e4375866b12411cce419889b21b607743eb8c548b8f07741f985c70f4d1a8e0ee8abc8c37077463445c7805a077411985c703ba25022e3c6050aa6082c1f28c17244e4d142f49117119649ec6a586c5022249a448f45b983ba32da2b0c2f11491126e849864083bb1e640ee43cda1121fec3d781fb079a2bc42e6821511b61ff486d91f303b601749ad802f0c350dae05288e686cb444c29e853724cd07763cb837503b907e61dc8c0c83bb0774016837d03f20d943c5915f251a014c1c3836a882f1b1c625436b830a154c66f836b093645845af9161082e0edc5604417a2c217bc1db8b55082e142c2b48ac68937126c56c929519a50dae1b583b717b10dae1db929515310d963c5915f251a014c2dc8387262e)) (q (ReplayFast.packedGroup 6 0x19fc26a87dd0d8e422c3628c97251232320d1c13f0f3a08f4852806903ba08cc0e389330346324c9cd837b0cce24c20d1c79d230a08f485285c10c2e11440d1944b048e073c72184151939068e3638544827f04fc1d681a31b2e31bc0d18d97037a04fc03481dd10ee0edc8338991131e1ac462e41a3834601a40ee8877037a0eb41db8c45130625fc358836718b1068e105922700d2077443b81bd0346063c09f879d076e17fc0dc91fd07c2074c8a481af061625d4624846b0b7a24cc1d193e305b638942cf41b9876e06e448088ff0d6228da0dcc02d031e17cc2d2873d0eee01a4178895d18ba24cc36386c518be035c28781b911862ba433f83c525121a141d18c6105b60b843688f50837b04fc0de8d97156106f648e879d213a068c09f802d00d2077443b85a5076e2ac45548a1723fa2aac4aa893311be431455a867f0d8e501a0d1c79d12d2068c03481dd10ee1e741db81db23fa314a0d1c79d04ae1e7409f8af91b2e287c1db8acd00d2077443b91fd1266427436381a2827f04fc5c0802d00d2077443b81bd075a0a041e6868323661d1463843cd85020eb43ce8c76850301a40ee8877005a06f40c7813f17021e741db906703b61a0c3b383b92366168c3a286c7192d076e63389a3134a1ac20dec13f17021e740168abb0e7a449444483cc827f04fc0de806903ba21dc3ce8933005a063c3638a450ece28fa09fc06903ba21dc01681bd075a063c09f879d0e7a0fe404081db1fca1fa43df868d11c624cc2b193a708aa103463391fd0d8e35ba0dec1bd1239095e1d68ae2837b04fc3ce802d00d2077443b85a523fa06f450f8a190d060f3c84e90c4837b04fc8fe879d00d2077443b87fb005a169484e8955222a068e63385d715fd04fe03481dd10ee1e744b28933005a1cf41db86c7061628d41fc813f19fd032e1db80cb0f3a068c3c781bd06f62fa20dec78f22c60edc0de8cfd011a16e20dec069255e00b41db81dd046609143c78ca1037a1e8c2e086170d06315c04683ad0a5613bc4e98d7920ea10ec40d8878839f478c8688878837b0dec25441a38f1e2f5c1d6878f01962e046cb806903ba1e74119854f005a068c0de8d8715ce35ac6bc86830bf210ec48c83671a4906f68fe80cb1702365c03481dd0f3a08cc3fd8ca1157e21ac4778c9483470edc0ee83f303463392065c78f01964e0a0dcc50f01ae21243d78867228e176425741a98be618ec01640cb81961e743c785611979032e1db80cb0f1e06a48c3836917d106a649980cb03520f141b3879d0f1e0edc5f48a591a2e082c41d83a30d8e0b6c1708ca10c2a4c3a0d4c0cb0f1e06a41db806906ce17fc0d78be907a6082c41d914907c2074c71383a10c2611ac1ac859e819724cc06581b9078a46140e741b989361e3c06581a918d61e742f9802d0b4a1cfc86183f710921b1c3d788671942035c0dc84af0b0a12b20dcc5c109de143c2158616819724cc06581a910821e3c52486c70f1e32843ce8c6b01ae17cc91081bf05021fa42f8850f2761032e06581a90c5e256c25540cb835224cc2f983f7019621242ec88670372256c3c78c6a83731e743c786c71612328406b850f095d032e2f9802d07ee212442587af0d1a436c12b818f0afe456c2b1912f03b61cbc0dc81bd01021e3c065895b1399095e42588891092219c3d7879d005a169412b93c10f1e1b1c5848ca101ae451c287855f0959095e3c78ada823f236c323866524ee222439e85a50ebe047c397840b00ca095c40c827e8baf035c1e785f3005a169439e90c307ee211c42488b70f5e219c43e85db0bae25148a346b1805a063c2f9857f075a169439e83cf12ba48840df87530fce1efc358851b11e2238c43e90490ec21dc437a865d08aa222a3aac02d0b4a063c8ab46f7893248f231dc18f0aff20042bf93ea8c5f1e3c51044ab8f1e29820d4c06903ba1e741194069876e01a40d481a712c512a63ce878f1a2d126e3c78a48885708f4604406983520dcc034442783f6312c62680d70a1e029c3ec909e86cb419430a9006839f1e3c5eb4069805a0fcc0d480692302073c37881a706ca0edc525830b18310d9603481cf05e230640d481a7211901a60d481a700d2257a17bc4ab26a901a60d485b50aa617fc0ee9227038e082c11e9187230a429449e8d750bd219e412380c100d212d425040698aa618bc31d86370eaa167c037806928ed073e0d4879d034e4bba0d4c2f709360eb42158427178a109c01685b5039e503c0c282f70fee126c3ed83ad121e154c2ff81a918b2074ca1389330626260484341a9839e503c0d484a904820d9433c44a9884e00b417b87f709360eb439e8780884f0bdc24d842b039e503c0d4890f0b6a154c2ff842709521fd437b89328feb109c01685b5281e061417b87f709361f6c2158bc28fb71cf42d981df079e22d495988f10f7e1dfc47186f5274d1bde188831312a21fd2254c5b5039e3b6c32a87fb214d109e0e782f7005a1fdc24d873d0b6a3b6c209940f035206142a985ff084e082c8fe92670bd2365c24587db147e28dc4b585f503be22d447888690efe1bdc25447db805a0bc40ef8c5f0a1e488c42487e90fb62ba498f908b078a44ca2dcc3ad1ad5126e3c793831266126c0e7940f035216d476d87fb24ce1e3c48785530bfe31ac1898311135a1fd224dc5b90f1e) (ReplayFast.packedGroup 6 0xe2c196802d011a308c0f191fd181d06f62c8858f23fd06a61dc802d0485047e01683b703f100b60168367035100b6034808d03b20fcc08f824d005a0edc0de807d178106f61db81bd0ffa226c86d8897219e06a41408751011a00b40ec81dd050a07ec1d681bb2526457427e8c450c8621dc1e28185002e28d44ba80810aa649bc62485790aa2313415bc8cd278d0a161db811f17810a0601683f300d202340ec811f049a0a0403e895e85030edc0de811f05860cc41e6411f83520d9c08f41b9a52221da08fc1a90d7e0d4490d81b9023e259a0dcc1a900d21afc1f9835124361b2c0dc802d011a0764129883b076e0c2c629892d0a2e48920dcc0690d7e07741f98cc7037201a40d486bf0502486c34f811f83a60f9c3a88fd90416452441d83a1222e04440848149021a053c18d82b700f6047c3754281835202340ec806907e6094c41d869e84af0a1415541a9875a023401681d900d207741f9828106a21e340d485ef0ffa226c86d825718b2319c166887725224a4c0c791b3036e2f0c416867f07ca01dc1e942cd92f60b342908bc318ba2dc436f42578ffa226c86d88890586023401685b303b201a40ee83f3252a1b5c12b9171244247940c283c50cfe191443b80770ade443c36390ed24ce3eec007805f05560ba417e8253042647820d4c01705020d443c6808d005a16cc0ec806903ba31d4632899d196a11645e883e5222e082c00f82cd056a26fc18a887724421fb43df87dd11c61b1c1389171193619fc0d4806907e6290c828868687a7082c89391f7137e094c0a78890859b489c9a28553210e1b1c362874f059a352a1a8c06903ba0fcc9b04281811a0764034802d076e0a043018c51188631142f787fd252a116444c81850dc22f04433856f0aa61e34363820b082617a46298c4b09162e6a140c3b7011a06f462b81e31885095e04687fd1136436c01691e500ee16cc44491710cfe06fc39f88971062159c1a882e904f227ca0e7c4950a46352443f409787722efa046c09706f6023204bc08d06e60edc0e787fd112e433c04b90891885025e1db80971781076e2af8232812f02340ed81cf06f600b42f7889f0ae2025c8a488c701f60edc51a825705d60fd41e642578772303436384691895025e01685ef113e15c404b83b90501025e01687fd113622242d592730e7a1d8410588a310a2225c45b8777038e08e4468875b228a44f412b81c901420f1407d83b707ee41248f486f50ee22c3404b8c4d0cba23cc4bb89731116313a140c281079b1ff44518851076e0fdc18586bf18190a061e7908c84af01ec088852d0fa908760508097812e51da0edc3b9011a076c1bd896683b702341b981cf011a076c3c6837b07e6439403486870ffa2264346802d03ba087412b8233229e28d212bd0e50416071c30285530b7611ac2cf801f0e9641bc779421d87e64394034868701f61ff445187df076e314c606908b082d076e046837b276d074600886f6839f02341bd81bd876e01a462841b980d232e2065cab10b6e4c5a046d09b011a032c03481dd0eee0fcc21f41a38da2233a065c6bf1575023648e80cb157e02341b38964811b068c016806907e602341268577037217543fe41b980d22b5c2688a1c83472a5c046c6f100d20fcc00f9117056a023441d9149284a094c0868111029e052403d90b70cd61d72046d117056a082c586801f07ca00b44df8965062a02343fe889b1112068c55585ab0e7e1d8400b867f04e206a617e87e08347445c15a806907e6094c34380ed224e16440e8811b09c24c92065c0cb1575047e0158273234a19ac15540cb8f1a2afa046cab900d300b40ee83f300d202342fe81fb0196460443b854f0b4a17cc0d1811f03760eb43aa8c2503521c848ee851b0fce1fb41fa872d1266433c462878f0d8e477c65084a5094e211437e87010d3a1dd434087591176221426686da823f047c01683b7011a032c1f9918106ce2aa208fc1b9011a00b403481dd07e6032c8c08877023e2aaa0dcc78f07e6023401680cb23022afa0d1c06903ba00b41f9808d0196460443b879307a2309421e40cb819602340dc80690346290408f83d1184a28dc1b48a168373068c1db8a34834706e41b381b9019602340d186f103ba01a4119811f07a230941bd8aaa8373032c046802d03461bc40ee8069046624cc17883d1184a08741db86c70e7a1ddc5548c4b084e035c2878c490d061dea0d1c7d7011a032c1e8806903ba1e741198c25023e319c1b48aba823f153c1e8802d03f6236c3158af10d3a1c9c08f413f8be617d464c40cb89361e4c09f8933111e1e3c37881dd00d208cc0658369157d04fe3c7808d0f260bc460c8c6a8197023439080d70d8e3282046c1b90b8200b409f80cb011a068c8b192af048a185c2958bc90cc22f2a0d1c9330372068c065813f0de207740348233011a28bc30d86c71796175c1b48bc2837304fc0d180cb011a1bc40ee806904660edc54b8953129e1ac49a641a3819602344af413f819602343ce8bd2811b0eb4046813f076e0dec622408d80d2077409f879d04661704016873d076e461485283c501f6068c6cb8b81255e02342e3818518a6312c3b386dd19ed068e0d1813f076e482a0d1c1a3027e429407d9185078a01a40ee879d046600b42d282f112664454178802d00d22ba48628847109a))) (q (q (ReplayFast.packedGroup 6 0x22c60383a30f36081406c86c70f2a18fc5a943df8a221a0c5a641a3847e02cc41d83df220a03ec21581a3095b481c63b41a3915e20cc44b81a30c3231c2215cabb07be03ec3cd91050bde2afc55a8abd09fe068c2d584f08373310c7098c44812f02cc04b40d9a40a0e8a059c0d906f206e43bc91fd08561e2c36380b30ef621da059d34507ca082c5868605244e18fc84380b30e9e1b9477b442b81b20de4303842b0f2e4d82215c1b90ef20de4a1691fd005a21cc37581bf129506e61bc802d037231b20dec271069106e61b3837d01b20de430381ff037a1de4419889b21b606e412984b108562284910818510ee443c2b786c70f1a14742a5842715f910ae419889910ce16b40168a71085621dc3c686c71b72367c28b92a301ae06148ce84ac896320cc44d85ad005a297421588770f1a1b1c6338d2908ce4a8c5b88d26885720cc44d90db11321ebc0c791470d8e1e020dcc7791066226c86d8889112e20c41b3837d01b20de40dc877b10ee1b1c21581bf11421cfc9b891e5030a19fc03b87f906920c1c17e926d055510ae06c81bd06fa0de41b381ff0ef21dec43b878d0d8e154c2d68605005a34a42158c66837306f43bc85ad03fe0d9c1be80d906f2181401681b90aa61e343638db91b3e10ae28584b104e20bf421541b9805a34cc0df81b8896303244558fba837b0d9c1be80d906f212c435f88331136436c444802d037a36ec69a8dbd282248844508d9516e221da258c37d06f20d9c2f7802d15e62b544528af4842b052412941bd805a384c62d40d981b21e340de40d98efa1dd410581bd005a0de460986050bde47f43bc8833112e226441888b70f5e219c3bd88770aa618fc35e856309160e941d18307078a036469a8dbd037e4e941a640d9860e03640df8741069903660168d331a5247a406c84b10bb6104c46e82148efb1e5c0dec77506fa1df488b927b037a4c923c0c02d244234a20dec3e503791df61bc942c8ef720cc44d90db005a488462d477986f201a23bac02d06f2304c1d98c6c8ecf005c8a546818de21a020c8c55b03211036181840c881f103c4fd42c5881e22b206dc02d28a500be01780da80e70b1403941d583aa2e3a2a6c8570a991bee01693968d3f034c34f4671834e1bea213c4c3084d102e33888a08113102c04446899b1e1a223aed22711a5125e2c784968eb3189484744f986e613e2192c021064918f62f6877c863f18f418f446b8b2611aa3aac7790f0900f601e92368ea71d4c2888d508ea713fc2858d552242354a3a4c1a91916320c8fd8c808e4f0f4439347459a5e00b45b3472f87aa2aaa396cc01005a2c6a393c847109e433c45b85cf0b9a396232fc65f15111c862d0936e874f098c13083a713a11c36289850d1b1501fe10b807e8b37044448b859b0469119e28a808110be436c23346f78e7e4822375c02d18b51b860928e1a850b0a1460946dd805a31fa36dc5b3159d1b5e0168a3a893f29e424f46b1805a2cca350c02d165d1a7e5ff802d16311a765fd802d16291a16533802d1451189e31393068d03078c64542838bca0a0a334cff51e3604c4763449f893e300c69a466194e229043988a4e893f127c33045c98b5e45e215bc5c9056d199e29b8d668cc32fd45f6465da84a452436591d48c8f1b4454543b9805a0ee2321c02d167118ee0168b408c5f04bc09a8e968c5704cc782461b805a2d0a2fec3d1161d17e643b88208baf00b459845d5805a2cda2dcc5b91e1604cc7d345c78066118c9c788368b7304b40928f6486bf06ec2d691da81eb130407a43218d4a0c821aec35d06bd161610c8a7c8aff06848874579844a093220fc035083d1046208893e8ae336e40168bb883231b84481819114fd159e3959086882300b44f241cd839a4022207c40f08221a822b1c6a9057515863a487948a9b003c8e342bd85860af21f9c70d07e515160aa92f485bb02e416e92988a5b11442a543f38cd60fca28dca3b005a288a0d4c1a916811386516802d14dd03be16180ee89ab32140168b3e855b12ac15644d186a60faa266c589223912be2a9854c876f0edc5a042b385664cfa255c60522cd12a68e782368203118431140e382022c3a06fc0df0006038a035c11900d6442a253c60109b60e6c6ac406b80d60462252c4510a89126e2868cb488d3114421944598246045a16cc6ad05b24a3a0f9c1f304a511560199367106d03d60ae82e301e910fe383922a86bf0d7c2cf4219843229da21ec005010910ae07c82e6884f19548f840db815a049406d40658cd2019413f440d814a406c34a930087e7137485b43d3966a2ccc1e38b30879b2cd41dccb3307962d121dbcb3505e2288a1d6d37f16890406511810116750d462ed8cf881f31aa435780f905810cde0d58cdf27b10cc63ce87a1060b0b0c182430b847e20ea166c523092a51ec2b44285805a035406c8a6885030cdc1a6425187b22bc20fcc02d1901078e64386d1190105e60bc931483bb00b464141a9805a321a08fc02d188d025e55483b1155902360168c8a80d32abc016c3f303ba01a404681d9005a085c0dd824d077206a4949915d117a21dc1fa818504263eec8f08f230c9a21d2016c11f005a025a08fc11f03520ee40f1802d22f5078e1dc820b0ffa226c86d8251005a02340ec81dd03c60d9c607922110ee445c93d863e83c7) (ReplayFast.packedGroup 6 0x3fc1dd8cf081ff145c1b740cb841618142a9846b0b3e1d3c3a580ca816702340d38068811b03fc04b802d046602346dc81ff036a33c2046c1ff005a025c03d851701fe08cc2d085ef0c1622643468231191101ee034802b08ce4394102402b811a01a404b802b027201ec09186bd016633a4286840c816704e435e80b280f700ac0348467012e00b49138989043900ae034802b00f625b409cc777012e181c3d380ff870e01a2059c0970db901ee04b802d190602cc09c81c920f622643468867112e22dc44d85a10a9e01ec015846700d2071c04b85f7005a320463f898713163224851873d229e106420d8c4723fa316c09d80fb01fe47dc1e291e90efe176c3b792a30312070a09dc097005a31fc44c88671902428c209889710de01a42e294130872394209cc797016701ec0e4812308ce025c2f7802d190231fc0f18c870a7212b203dc1c90056119c251813900f6428491385a10416025c016898903c2321c28b813a80f7128c09c907b11321a340348097005a01ec644914f06f6311a03dc097005a320425181390392048c23387770bde01ec62d8741095a13c203dc097005a45243cb80fb0e9100ae23380b3005601ec0c9802d012e1c342f7860f113201a404b802d18fe035c0c641938aa61254992407b80f60e84034809706f600b46418c7f188e064c91f407b8d7a00b404b80b30056119c034820b00f617bc39081c70276193c8a491f70d960f14965874118b504ee2f7860d11461f7c04b80fb0d8e00b4609813b190d01ee30386bd10a900ae0598097024600b422081dd00d200ac2f7860f113201ec1428c7e83bb025c01685ef0166048c220860f1132219c641807b03f200b463e88f718fd01ee35e802b88ce02cc04b8123005a11042f7860f112e21bc10587770c0a181c2a481dd0c7e122c01589db13aa27a434084ce8057119c10586050c7e17bc307889900f61ddc03481c7012e181c01686ed03c6403c3d3928d22be104c0c28053033e07ac9118ef918fe126446a84b90056125c2dc806f095d077630380970eee01a43d38377012e00b4390846700d2071c2f781dd01f6316c8fb8741078a134a0eec02d0eee1d22059c4670eee077419f80b30bde025c01680690eb6299c2d4820b0ba229a4282860b081b2264142c02d031a1afc142433f812e00b44c4846700f61ddc04b8069005a087405941dd88ce025c034802d0912119c3bb8069012e17bc016845303ba276c4ea890713d2409489e86810a62225a0eec1c908ce01a42a980970eee181c3d3928d22be0774029819f0eba08120eec1c900d2107403d84670416457c0cf833f040907263bb80b283871b540e1418d8b7615ac76d81850826483a059c06903fe12c4233818d0eb602ca0c6c097005a29045278661101102ce03480b30b8a025c303818d09f21e9a0c6c60500d2071c46380a3041607248be85c5012e063489e80fb047200b4474840d0e9102ce04b802d03ba29c45208a4f088202ca0eec09700d200b489e9145118e03ec1e281dd1912105c4798ce70dee349a258c09700d200b42338489096113c63cb8c868963025c0168a3b08ce01a404b913d01f612c2269c45303c64b2a258c02d0f2e1d2219fc1c704720cfa256c5a10c0e47ec36884ff01f64b2c1e28572843b28ec10581c7047223440e4821c83bb025c0ee41f9812e07e2244c75b1475023604b808c88cf00b404b81a318d9110642d88d8882f00b467586f71a5508c60168230834700b404b81ff03450e86016809718f908c68a78c46840b025c36b41ff86f601a20dbd0eb0b35068e1d88c46831b0a5c2449091090a014c6c740b3832646e204bc38100d1022e3a3919e80d300b404b80b300d220cc04585ad0345022e303808b012e094c41d80b3005a2a1a034c09700d102ce1028097812e209405983dd04164a740db8405046102ce1b680970b5a022c2f788331132226c86d80b3031a0ec49528a5b01a620b49e28ef10b6e347476d84130a1a488a059c79f0165032e91390868167032c04b80b3095a0e8438184410b5a31140ff92a3082d1106419889b030a034c233910f18910e861d98c448197022c0598a34812f1e4404b83dd041602cc3cd83a106da032c58592b901a64c5c3cf85b7161244ac57d40cb86da1e6c04b83dd04160e8405980cb0f3e2aea065c9bd157a034c89580ca83871b4c44681c30882218a045c4b10166022c2788388811712c40458605005a486c28e820b2292042408884f100d220cc44b886f09a61e3431f848b0d563bc4229865d1b52369c2908d8c89a712c4269802d09e201a441988990d1a063443b87b919111476045921b0d961d440e984d3096200b4278851d10660ec444b88991aba21bc346929d0e1215f46ab878d0aa6356c3a985211aa23bc42db91931aa643046aa451d896201a2278c78b0115134e059811f09631e4404541a39136436c258408b8346022c059811f005a1afc47242058166047a0d1c79f011708140d188331136436c2d6808b016600b462384b1a54a316a215c9170b1a15a2102c08b0352022c0d18833112e21bc0168205229220ec07d815102221bb434081f909fe134c74a848b26490816059808b037300b455141a3805a2abc045c2050166068c04588af1066226c86d85ad03720ec49528c58840b02cc0d18097011708fc302820b07ba)) (q (ReplayFast.packedGroup 6 0x2e1c5db8ba7172a499421d8daf06e22ddc07d91490e89133e4648ebb117e21bc9418bb1174a2e4c36886090b96133a308c611174e13ec5ca46118a2213fc5c844c58e0248ec308436b8d7a14cc6cb87a708820df42ed836a83ab0754220422f8b0a08ba0eac6bd03aa1e9c1be85cc87d720840158dac83ab097412085370c2e24242c185870b162344220868d09221314992822b011e07541f5468d8b9a162c468825d0bce08bc086868c8d271e9494687a6895f168425740c781ce082406346918cfa13c2262c60523ae097420485a300aa1312346c409068e0d0468f46718e861d1c1bb42c3968206a404b83bb1049090e16191c483d707ac1214017802e090a330c2c30d9d03c607882428cbf4b6c1214025804a090a04bc097048506f60de82428cbb0b0c87845678ace090a2b1c2c30ac50f6e16183da8c9f0b0c338443f858610fa322c2c3102d19061618a0683cb0b0c0f2448f8586123a312c2c30e251536161854c8c3b0b0c40745eb858617aa30cc2c317bd0aee16182ba8c1f0b0c349432585860c92306c2c3183d182e1618cc28bf70b0c91545f785861b22070c2c301c1176e161918a8ba70b0c47645d1858649ea2e6c2c321ed03ce16180f28b7f0b0c97145b985864f822a7c54f048513e616190d687b30b0c92943af858643621c0c2c30c390dde27c824286db1ad412142e585ca090a139c273048509de161827685c70b8c12142e185c2090a16fc2df04850b6e16d824284e309c412142ff85fe090a07bc2c301ed0afe16182be86171b1412142fd8d76090a173c2e704850ad617e824281cb039412140e981d2090a142c2b5048509461d58b78846306a43d08cb483ff07fc1188bd300d232d2118c63b0f42321a0ffc63b07022e220fcd0ff081106ee00082c70596396a0bbc3790702034c412836d05860fec202817723160ebc1dd87a90f2207e48db81fe830f061c16a82c71d39061e74f82cf1dc100a63878231050a00a206cc0970616082c06c41038d5a13c2044d14103f606ec2d9873d0bf60f64128920124ee49e408185d30ee21dbc46b818710c61d7c3b086450111005e00b8376822b005c08a42b7802e0ada2b3c0170acd0ab600b82ac859b005c16644ab802e12aa254c0170951073e00b81ce8b53005c3ac4425802e10922d1c0171171168600b90d48b37005c9814585802e473a2bbc0170d45024e00b80928abb005c945454f802e4f8a2a5c0171199152600b90b28a63005c348451d802e49a2280c017226d13f600b908e89f3005c84344f1802e1902269c6b71dcd04ee00b813a89730b1c76944b397fa00b458b445388a636446d284fb1b6912c600b859f0956089c85544ada0460b5c7a244a39cc2398c2f441f996fa07e458842198946086425684f70a02371a256c58509471d8c25184ff0a0629d2251c76314e6145c6e142199b9e08642868dc484ab16242cc82550909126682182d51e85125e35f8242891300b44a3425f8ea2097c13183e703a60d8a20cc41908d700b4494441988322622233c26104ba12cc793824288330fec20c826104c60e7c4c04419883225d2220c6c704850be631282f8883b005c13086cc823f047c597441b85ae408220cc097075e090a20bc4c103f910365ce860e87bb0b848d740d987ba0362121cb1f005a304c3cd8b1f04862c7c20685a3005a30ec609440d963e00b41b68c12848701a412143f98e7a0fe21eac73f2245045e23580bd00de045a1d3cd9b005a2e7a1d2c4ff0a16325a1d0c7910f1a06a21c1c9e9005a250a1bbc26125590dbe1d1835307490cfe26a8069165d0cde1dd83af076a2dba184c02d168615dc58742fb80d21352142c2c71e1a157c79f423185aa0b3c7de855f207d087682b8fc30abe4182107c2cf2079081678c82d11e2507fe44985be83fb46b45f341f995062bdc5ad41eb841e516a0f1cb5900d2344a078c023002a03c425940cb819629220f0ca2700d2297a0eec5cd04a1072639e873f18d506c604a93cc8197032c517408b8b86022a09dc6d90745032e1ec8a36812f1e7c3d08381104a0de41b68383027606c404b8069076231d204bc09707622fdc6c08ae10b662b3c3c88d82812f0ec40658791012d06c636387a1070220941b6838302761e440d88a8f03922dda0d8cb3303622dac5498309177906c62d592e903ba07846338b6116da17b428581b1250107862d5830917762e8c0fe81b1112e20c496341dda5d216ac3d0865f15122a542f6872f2501032e56c80ca812f2b845728a9b0b56025a0e4cb6706122eda0e1c5ad0b662ed20d8cb3116660f545a241a389ce13a4225855c83270d1c3fc418d8e524f6a09cd3b509f9009601280190022008409c4189a62e20ac98a413b87f6034c3cf82fb070220941bc836d07061b1c2028189263204ea0c4cfd7262e16dc0c4845727b60cdc318804527fa4ada0c4c6c70ade499c8dd800f00260c9c3188289219a0aaa09dc2730ff2337c1d14139964e43ca082c5ad03761fc497e40ff80ea102206ac5ad03762d3c97e4097812e2b9a065c06915362f6c97d8bea8167230430640978bde45d483c8ad2811b226c86d88990f5e225c86781fb031e06ec8ef8c1d22b501ee0d8810480d301a43c6802a80d302cc034808d0b7601ec04b802b0c0e119c872868701f6071c0d1802d074e17bc0658c1301aa) (ReplayFast.packedGroup 6 0x110411c83048e031e2c220878d0efe1e3c12681ed0ad613dc01883b507761c04381477f86e603fc3bf877d8882445c0f140ff8f1e1e342208291054a0a9c3be84190f02039c075815d028a03fc36284c309061e1422982cd03c51e161da86a08f0307f4220477f8f1e09323bec78d0ef70c14220458784c6161a1dcc3b926b91c4638890ea8ef31e3c37647778cf25124a3a4489891227b2348c6910bd10bee17d83d28bbb0b042808ef689eb329427a8c9a822f177408b8fee8eeb40a4197904e8ee332ac0dd86188edf02e405b8cab03760bd23b1c5570376098435484f08cc318fc248828b0cc232aa348c58f0d211a4e67d82c70d25055e18281ba80eb05140ab80748aef093c3d84539863a1eb2279c5bb260a15da15ec9090579126e287849a836713cc29c92bc835706ac8e581b287d700e41f5475f849a00ac12946418b124942202cfb905963efa04bc405012d150e32086cf0a7a14ac2a146cf88661902322c75d035110ce33c85b510a617fc3c781a9281e444c02986450766053c3ae86cf086612dc35986cc8ebb1bb42568681005a0eb2322c4c30c8919062da85ff0c821c3618283b28e032e1c94287008e072e2c1dd8cf28e032d742b686b489ef08cc38684f70d3e2eb41fe882083df07b40f7866887b302d41ec810d08110b4616882cf1f191aee82082cf1e991a8e16a87028933126435d4587869210622a4c6050986154c7dd8edb0c32161c48b42bd87b21522077c04d01dd025e04b86a301720af2201c70105aa0b3c7f543799bee0b5471c4097812e100c10283790d47100c351809686f30de4346475b9f2e3e442af8f6c8eb312dc25e910d0c7e00f491e47019e2e0b1c78c420f841e1c02023c0470b9916b62d68b688d2316342ab86908b9f09cc15542578b36095a0c8c191167907765aa85cf03b91d4e837856a8e9332140348b3486d706941b54747831a491a3a2c5ed104d12ce396850b09651c365d7802d1b6113de1198b64821713dc085470981864322173d101086d04a61318015004e04a207cc0f905cd1b960028da086570bbc1768a3a819b0d24066832a85ef2aec57684f515d507fe65a8c6703fe0ff42b8410b8bea035c3f9810b030a219417b46d78dae1c22342c0471319101e386840685a33c141638f0284cb0b4416a82d71cb500f6150868500aa19643728553246e16342c187450bb60dec14f872f04ca121c01e852f04a51d163428553088248da3a1c40306091cbe2c685830a664fd2390c24d0a7a0922342c58d0b060a7c342471f80020b3c1638e048d0b0a8424240d381a62bbc0168a8c807b154c2c685831bee0b3c16a80011c7200f414d92ff1bbe3854092829d1bbe390c2c685831c9e121423086848e270b2c6fd46eb8e26407416b86ea89330b3c24c4713859e1baa387c50b0a2e28aa36bc2d50f95083e36b820e8e131f2c1638f3e8d771aec7a14703858e3d1437a8f428e031b5c7a446eb9e7a0b2c79542d19c0a0b446fd46e5812e0de413b44ad895a0b3c1658f328c8f191c54a4381870213a225cc12f05a212e236ec0d1006112e625c8ed48db300041638e848daf0b541638f3c8da71be437986d28dab440417a84368da738fc165902c8d470de435146cfa14211cc23d46cd89ce13a422587110dd11b267c582cb1f1d1b1e8db81150a9111ce23985fa8d8b3fc41658fdc81ff16442c6855901fd01d62c3858b00e9086610c8d4681df41c4077441b88360b3c1658f308d7f1c7c1d946bb858e3d3a35ac6a116951aae0698cec8837106c7a142bd8d520af2351c6a305aa0b441638fd325923c5a351cfeb059e0b2c78c92c91fa91a4e168901c8d1b07940088cc88d1713cc8cc411f8d5210da018c031023d199e1f2926a8c5f17b484c4215a292085441d45fd972a443c5d640e38246038a2d4c3fb16690c563148314875f025c9b2425f84be0eba081c26102050af615e809687673c9c173418d86b20632192c55906490eb61d682c2862b00542d4417787e20e8a097c8031da904a60d68348824f0c5418d8388819f049c0678efd026a3dd2067c12f019d001e0bb8007076604a475743fb805a17f45a2417782ee0fea102c62f05aa0812317c20505ae3f521d9c3b30d16001a315cb8b00d236da308cde91bce17a2304ce871d1217a21d9c68b0c5d040e335810283c70cdc0f183b307562d2a26cc4d90d55172e305816a8a1b3c7416b8fdc899f3a3c748859e87c340d42308edc86c7074c1f08362825304bc0948e9e82ef04b40bb43fb968e04dc31543eba6ce41b21ebc1ed0499049e7fc8f1d024e3dea1e0c3c114da143c65a43c18a1a142c53743bf88a600b43084371805a2db21b5c19f081109d60168a9484a31e1c5d9423f80661eea0f1cb49005a33520eac3c1005a0efa0bbc68b168e04947a6410984a22e2206cc58511f21022063c109018d00ae015837907f608fc04b825d121246dc0bb801101b100ae0ea80470056090414c8666805707540f1802b005a09cc13a83bb19dd078e35e81d505860dac02a8693009a3b7c30881e307d62e1c5c68b8316fe4a0c8fd843b112e03ec43788b707ae4cd45ae91490799078e35e81d500aa013476f869306d60b0c1b884cf00aa013476f86bd058609cc13a86110dfa078c36883b516a1078e1da81e2899f0bb413943718c2222fc43788b7099e)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c1ea8b308017284c44d8889112e21bc1f28b27003e16bc0168789123e1cec3a5874f01f604440a8814922561d845d4800b08b646fc27e8ba083c3025c10681cb0c0e08c40db85af005a1e341298a2d0d06144450983b71136227444488c522e21bfca2b81e084a706dc10681cb012e00b41db8b75113a231444d88890b5e18ec341838d22e21b2c90d8b3084631ac4106c78f0351081e04b8c8883ff025c3588c6c839f025c28d4115812e0f94105842b0ad21a1c2c785590aae1e2408a83150a39072e016878b168506de2ea809718f906b619d90288357025c12941a9812e1d220cec7b52056118c25c4181964242a2001c649223222c445990e7100e4d4c00187b282af025c62d414b87a21c9c1fb412d8396071419340ff812e03fa094c09709a9042604b87a681b3025c12784028197025c59a40c7842637da049ce67206e399447540759bea0b5c7104027812e009c1be80748123056436240278d861af403a84410196009c04984c1098603ac073812d018e3bc424180a3012204a420440c7888201d435e86c3012604b406380cb0982036408486c50296168c2a683bf08a615c4016807d163904b66538559025a1b520a5c3830912104403e85110d3904263d384c1222e1b1408481b7107d04be2ac82070da9041e82682cb206d03663d380e701d613046538159028606ec3da86d5025a036411c9117044a041c084c9250756114a083c4c10a9204a416240d9849a08441b480d9059a20f48758b2681b30efc0ff8452818f032c04980e701d6130c25d84c1004e1b0c35986bd00ea329c2208607255e1e3c88982310252031c0ac814302aa06ec3da902b0da61b5409681cf0dd9031e0948617092204b420487770a9a0d24063821109a20af2063c53909e20a1c37687d08127032c35986bd08820ecc04985370f1e191424a86cd029e07f2049c44103fa110435e80cb01260ecc06380d90f4e018488b8107002a06ac361807502ca39741df8569107e1474112831305f61baa083ccb500d20422063c6bd08820ecc04980cb0d86031c21a8edf0c8a1e3c0fe81651cba03fe1df81a8818f03fc01680d90d7a11041d980930196031c76f91130e02018488b8337077e0422063c0ff005a036435e84410126009c20d81ab019601d465384b7097a44342a18e5d0f4e01840639117040e04241df8d4908121224341893681ff036404980270882106c0d580cb0d7a01d4653812f020e12dc25e910d0a86397422980611a92031c3158207081203fc1c14107812611041d980cb0d7a3b7c8898106825f1af422083b30126032c36184351dbe19143c7810788a60cda06cc37b00e9024e22080cb0a66009c0d586bd00ea329c052848304aa443404984930c8a1e3c3c481fd06f615e2049c0cb0a66009c22083b3014a120c25b81ab00ea1ccc38886eb06f60d9c030932505f5018612681fc804f0a9c06586bd00ea329c22083b3037608343b780eb05ea009c09685a30a9a024c9fe859b050e196c335866f0cda1d5406c837b06ce084403081ad086609343d840618766048c1a483990f120b0c3d88143020e1a0471f86c900c22cd464588db18b5041e17683fb19f5024e0758027025a168c2a684c30d663bc4049810728ea024424083490b7a1e9c04881070a620a5c1b3934501b20fa49b1412d994e05ec0964093994e024c0ce812d864a0d22013c0270c5a161c778811786f606b2065c0cb0d7a01d422083050f620dec12940ff8d062752065c441063a1af4220870d0f1e110435e80cb03520cac03a8ca70976130c307870101fe055c17a9071264a197418287b5025e1ec41118117005a08cc0c08a3a822f08941e68cfa81ff18643bb823d09c9032e3c786bd00ea329c22080ff022e0c141d981bb041a1dc43b7860f05ea0d2418287b50766047410881a90cba0c441cc832b19f604bc06583fb025a1a04364411781fe1e3c35e86ec81ff1e3c35986bd00ea329c220851f022e0c1437483b303761dbc31a8673089603fc9d982ad0c261ec207fc4950ed901d603a86bd058501d6018844102960eec20b92af088217fc3788031012e01d41d981bb01d60bd466f870305da2cd203ac441012e105c95785370bfe00c407f84190522095c0ac90fb28c201d40d785a3064a034212bc799071219143678b81035e16a406883530dd5052e20b844104ae0ecc0a583379cba05940fe414b84ae0ecc378809701fe1e9c20b803108821da43b583b507762e1c28884ff16fe2e0c8cd814b2141095e20b86f1012e03fc3d380310832110436184c109860cdc65581bb0f6a1b5412b85a30a9a0efc3b493b8866f025c25d84c1082e00c420c844102b20ed41dd8337170e15dc5c184ff0d8915de0758e370b1a0b3220bc031012e110435e84170aee1c0c19582c28e071fac40e44178d7a105a380d28d22261e9a2bbc7710765105e04b877a863b185420b420d89820eca0d5c001059e1c4a0c0c12d0eb503fe3c8878d0832110407f83b30ede06ec35986c30a021df40c0820d006203ac261860305ea106412b821103560b34068839926be0c9a12bc32502f60342106c77d01fe08320c0c77d01fe0604106c4410f1e15da0c0c41901fe0ecc220876f01d61df40dd860305ea06041f19425073e04ec106831d09fa19ac12b41819bb2060436e40ff81fe1dfc4ac87010f1a) (ReplayFast.packedGroup 6 0x15e30087430586015c130806101fe148c29481b7028a1ab415d82990c6611cc3c581cb0d06384416b8e64828b1d0c07f815300ae174430084ed0b1a158a07fc05725fe174430081a309ce13a4371858d057501862e8814502ba0e0202bc29900ae1d0c0ae8159006e1b1202bc743006e015c14e833680af1d0c16180ff0a4614a40a9816302ca14ac0db829908361a0c2dc81cb070e1e2c030811302be015c029915f2845015e946805682bf07342c2855d0461015e02b837d035d03fe01b82991cb9037606e862b059e3b92070c7990ba60b0a06ecf63059e413201bc0370662038406e81b7006e073c28a85130d7a32d2070c0dd036e00dc0e7850901ba06dc01b81cf0a2a1e742194037806e037418181b70586141c270403781c20c0c06e84ef0586057c0e880ff0ad212542c185910b1e163401b84e683a3038418182c302be0374277853905360744192429b866a0bd2070c5e50bc2038414d8563004d038635980e1064b0a640f2802681c3179c2f085e5060603740db84ef017a41c406190ab03a205a416180270c9e13ec126878f0d9a121206ec0dd01c207e614c802681c3037407080a5062a13bc19285830d5207e2192c0e106060b0c2b1815f8bfe1804653815e862b0974130802682bf1e140af83bb06a613fc18a415f86d213fc19240e181ba1af43a140dd81ba038438e814f839e0e0c24d802d074e1c3c27240e18662037618182c301ba42ec0ac815f0f1e038414c814f023e127a0a7c4ef090619542fb8e3107b212b2070c5bd0a0a0f6c8cd40dd86060b0c27783a501c2053c0af847b0bf60f6c06e40e1860618d416183a523ce179c2f184450c0213bc052888102d2072c07084b30306120231ac30305860e9408884b31102072a284c5130a120e9a316c4ef058617ec27483a48c573d747528f630a87120c2a1461d80ee059a292c525036d186e12281ce8887110c80246198f120422265c449099645541c443b99e623bfc99f8f2486230ee418886928c1f17140db45d78f6a13f41d243138626116c0c786aa80073fe4807900d1fe2000c7ee45d585524032259c2c300fa12ca2e9c683039510ae2e9842a8b9f163401e91c08a63383416b84a28497092c0db44f5a0aa118482d4485967600b412b43d98de6106a1d6c3ad005a10d20fece5d0c2a07f20fcc58d0aae14c4243416f890a06da097c12f07b205bc260861d01ee24d40fc43a5874a13d22d4c6b7004d168e65385cc857f025c10742778cae1aa415f860d0022329c13b459b844603622c3cfd506763ff2067c16d019e073a2bcd0c70765059e0b3812b039d15de3318b02823f1c54328811e8ae70d641a4457187ba03dc0ddccab037641c22a6c53f036d07e60e681f88a0b11449fc814f0a0900fe19d803e8a933ddc0928f1a8a8711840db426587662cac13285628a73154c360453584e20e2228dd1352391144622281b68a0b4e6c0db43c18cfe1a0c44381b68743447c0db438d8b7a06da1c1c3c1071a0e0c28b83a089ef1e2c0e5443388661424272cba1005a0e8219ecbab005a0cf2270c64306090bee11e9448812f025c17d44d5812e1c42203c097080d0ee604b83b880c3025c03044d1812e1d7a19fc097067d12e604b86608967025c25944b7812e15e224fc0970c89124604b875c8913025c27b41b9812e06e2232c0970e410bde04b82f6824f025c093445b812e1ad20bbc09702ed078e04b81e287af025c1eb4453812e1cb21e0c0970781090e04b82428823025c20843a7812e0e9a225c0970b5101fe04b807e8887025c24f4435812e1a020f9c09703e510ce04b84e087a7025c1e943cd812e0f32215c0970d0d0c3604b830c882f025c87543c9812e0f221f8c0970ae50fbe04b92128603025c18043ed812e33321f4c09716590f5604b90b0849f025c12743bf812e262a1dbc097130d0ed604b8988849b025c1264249812e09221c4c09707110eae04b8d348743025c6ce438d812e366a1c1c09714d10da604b8b8286a7025c675433d812e36aa195c09715d90c9e04b8af4864b025c5c3431d812e2d7218dc09715090c5604b8cee8627025c5624311812e0fba182c09718fd0bb604b8c84859b025c55742cb812e2c4a162c097178d0af604b83f0855b025c1f6428b812e322a12fc18708c21b5a12dc0970bb60954145910c84af025c64042558aa600f4874425384a63f8419e8fac84a70cec19c8fb28463025c8e640a3814606da0cec19d042b120c0db420d812e2dcc0168d5483c3029c0db41cb8c36081a08ac8391fe9043692781b680fb025c03e401f835e0342005c78f0352025c3c784d50016072c0db810d0d06144400f92831136227444488c5022a464490d41158d0616bc8b885d6803f007c01680d306e651b45b2401f8a221a0c00f410d8f1a18ea00fc5af005a44ac29a857b1136222442f92b52252096c232400b812e0e840e5878f001606dc1d486a1034e1354016852114fd002e3c7809709aa1e3411881e107ca08340e58757036e007c005883b24d603b407d81110d96110c1618683005a44ac803857b0e7e0fd43de8b628017002c00fc60704620f94593820d005a06dc07f85050a2204545d0400b812e08c40f090e5041a072c303801f222e1d5c0db8a131136222400582532292097c10a831b022204340a7841d088646942e74253805a)) (q (ReplayFast.packedGroup 6 0x1c11180b880d7024c01b805100ae00a40e7800b009a0b0c17780d900d6147c05c86bb049214540db888702e6124a035c0d900d6073c08e80068127024c01481cf00a200dc05d8615016d02ee305800681733b1405481331e31024e05c86050052073c02682c305de015c02880370c16001c0958093096a08942f486110dc2381205cc051006e00a405c400b80ae014401480370f1e1acc00580d90173093c05bc60b02cd002e12e86570a02002c01e80b7085609da05bc00b007a097432b85010c06445c0f1807d038e17142cf844709e20d04395407d8356100a02bc051009a00a40e780370cae252421b870b0e3e440402b878f00fa001c2cd91a080fb015c3c78051006e01344a4870b0e3e195c21b91010d4e17ec014854711fa01f4105921b048e0afa02bc05700a200dc02689490e161c7c32b843722021a9c2fd802900fa082c05b854711fa43e41238102816f014401b804d129201ac02b407d80a200dc026894900520364035c6150805015e0288037009a2524385871f0cae10dc88086a70bf600a40e78007017a468411180d904921e64309864f00ae48dc266924f00d501460149189009a00a40e7803700a24b2465384c101de00f436c81b70a2a0b0a02bc0bb01fd014601482dc809b013435e8037006a0992026c7150d7a00a40e780370f3a1c6c026800700a248dc32781ab0c16100a028c1cf090600ac17582d5080e18aa026c6bd006b4624014c029054200d4023c03704c900d601482a1005216a401a87150bd500d6014805702b6050c2d4803507b6194427486a70e2a10da01ac0350e2a0b0a01ac07d005216a401a805702b6194401b86f1086e16fc9fe86a90f32175a01ac0290d1e00a415085a9006e00a43288047006a329c964811f1955011e01e8762806b015c0a1802907b64fe40ad8651006e41c4247930d009a012c2a885e9023e1c543da82c30c5a0904122878f0f320c4401a8693057a0e641b386dc806b112c1fd823305ee10d40c784048053015c014815b02aa00d4261804f0436051c2c9848e806b015c0148155006e056c01582c7090606dc01a804700a2117c35b904c80a31adc825404782aa0b1c269403582aa0b1c0ad8483036e00d422e84630d6e3b8a01ac15502b61adc772402b890606dc015803509ea3baa01ac45d08c63ba2015c483008e06da014c03704ca00ac05280b7005600f401b846700ae00a435e853f0d0a120c0b585cd246e329c05c857f0b6e17a406084d6805302dc015803d0cae015c01b80c502a214cc294843f129210dc38581872202031c90686d7006a1264228812305861a8c168805b01c2014401487c9083d03862e6837d02121e241bd84b6818f00dc29989490e1600f432b843722021a9c233805700aa037423684750bb6069c23284b70962082c10783ef012d031605b802b007a195c01b80570d0a120c0b585cd194e02e412d82e68173088c1bd824c816f00ac01b846700ae17fc120853d0b7a1a142e680a50362120c320816b04ce02dc3ac84fd017a0c642128210816f02dc2e6402b836e00dc02b80b900c200ac0b0871b05861a0c0e5878b01760e1c26840bb836e43b44a4825e80570a7c01540618f3a0382015c0b90056018401b870b036e015c0b5818708c6031c02a90ed0eb21af411180e1049901860db80370c9e0284874825e805700dc233805700c21e7401585ca80c302e40db894901c20182023d05b008e3bb205cc03709321a3401b8499194e02e416a8e110ac502e601b8e870ac5018602b8061049a0dec346404788be415a015c04701420a3c653824d001600ac0f282090cae1aa44a480c50e0a1a4205bc193246d015e07a80b701ce079405b8057053e009a05bc0f500ae010c07b83dd053e00dc0dd405781ea01f405c805680fb0c54312405781ea015c2138037016e01f435e80f7009a1c5438d819c80fb015c0db82c30176009c08381cb0d0603d407585a3006e4b243618427025e0d1c0e5807d1f761a7c150821d058e3fca083c0f506fa4b2205dc0b701ea00dc07b804d0f6102de07a80370022039c2b880f501ce041c01b890b016e02d405d8057036e4b2432b8ca714d610fc88080010b9e0b1c3cc80e10c4e1822083c0370e36242a02bc0f5006e015c26184c9009e03dc1ee80bb016e12e202bc0f50172015c150810680af03d401b848309821adc3d8803d00ad041e01b87b081eb00dc07a840306f2158a081c069079a083a07fc657129210dc313849881eb00dc1ff40f38a923b1a06ec4bd0b01031e24180dd036d02e605c81e4812312fc88440378e3a00da030c00b005500de03081f9053200da02bc04d2592329c247403780c2015c01b80c701e603fc07a809081ff00dc02b8061018e0cdc079d1890a8e3972063c5eb00c2015c01b878f0f32031c8c481fc818f072c16184910486056485d81b727fa1a0c08340938c0a0fc430680758b22192a030c6b705320a942e881e50186004407986a925fe1d0c161806100ae00dc049816501fe0aec31f85912562040c1bd807506fa0c2203acd0700ea0df40e580c700fa0b2a081cd8f0f0a3d4c03a830d062503fe3018ca70b2a1e1421a409383ca030c2e884a30a620b5c707856280c31d0c16193570d5a0aec14c84f90186015c49182f902061bb416c80371c621cbc0db878b03961a0c04982d71c21) (ReplayFast.packedGroup 6 0x4034324803904de202c0cb81d50432098c883822581fa156c0548fdd201a19240bb8159202203dc39b872309e1087606780a90d8a0b8a0afc0a9043902060548fdd0c92033c36286830102013c0cd815f0ab6404419d869909c5066e06780a9004d020606780a90d8a3f7478e86552576202c40687e30fa6009c0548fdd0072033c7f880af0d8a11a40b180530092156c7d78ec90672084c68080810335087e06780a90d8a0bfa054c299015105a68068ec90a86402a054c001053e0b9405440cf8d6e3c741118fdd0a1a0b6c7fc80cf0152197c0b4880b032e086c10f416985a61752092c0fb024a05a2111c00105bd087e1c581d4843b3f7410dc33b202102a6054817084333fc41c89000826b3a647628171026a3b2205cc0b902e1084638d82c2841f10841cf81fe82b30564005815c841b074c1f3921b09ba08d20fcc38d03f108263ce82c283fb144408f84ea83f3031430b41f3818e03d4288815c83df057449d815283d73b6c0038fd683cb01dc0b741e38a22139a091c12309490776091852c83a3048c2a341198246046208dc1230235073e091824e8357048c0d541c1824609220b8c171039d05a60b481ce82db05b40e7412b8256073a08fc11f039d026e04d81ce837715340e740a5814a073a051c0a3039d06de29b81ce836714ac0e7415182a2073a0adc15b039d05960b281ce8287050c0e741b18a82073a0a6c14d039d05860b081ce813302640e741a38482073a0cfc2b5039d023e04781ce821f043c0e741118222073a072c0e5039d03a607481ce82ab05540e7419d8472073a0a4c149039d053e259814e832709842ee418b8bda06ca066c5730199061e0008566812f025c1e441798bda1a2a09dcb27027502362d3808c80ff01a403f4091809e02420bbc00106d905ae000830a82c71144217415f88a210c20aec487036d056623f81b682a712040db4147885206da0a2c527036d04ce23b81b6825f11e40db412b8a6606da08fc529036d026e04d81b6823b11b40db41078d2a06da052c0a5036d027e04f81b682071a3c0db40ff88ea06da07ec5b7036d03de22381b681eb170c0db40f1865600b454540ef84ea0c9a075c3710755039e23583b480ff039c01683b502ae0b140e081fb00fe00c456c82cd0b7603ac0e585ab112a1cfc8698d99112e226c14580fb219e20c444480010f1a46ac9e0876105860f141998683004a11048e58ef3069e06dc005836b04f2132a075c02d058a039c0ab878b051600043cb81dd0586110428584e080ff00b416283bf076e039c0ab838b034e0b3457b807f09ee0a2a03fc6071066226c86d8889112e20c41af81c10bde26cc03f818b039e03f420540e781ce0dd4075860700ad03ae000830b0f56181c01683e3284a1e2c1b98b270d961474103825700fe087c0e740e7805a0b12070c1b71b2e073a06cc58d27dd031e34b81b6818b06dc29e81ce817710ec34191d0816f14ec0db40a18142073a053c1cb012a34b4450409583b200b491085f881270004220408b8a5e06da035c75700af00740844055858600760008496800f002c000825d04aa48dc876801d00aa457c338837500ae3acc41a807d051a064c15083750f2e1e642db806b000e022a03ec00106ed01ae22880010b2e164c30092d7075e446c2a38e6d1bd6133c17281230aaa382202bc05506ea1e2c00082df00ae18142f0817680af000491b805503260a8412e867122be007487685b70016015c2368007105d01560008055092e0c0202ac001003a14d491b80550ff101360268ffa80ab48dc02a8193003a43b42db825504ba00041ad8457000e509c18f837680af00042db825d04ce159c1a2931680a305ac0e74047875a0b0a01ec3a90195007691b87f903da48dc0cf81a700aa196487685b704ba002c000803d003211241c382a1051a0a6426584d70fca0db424b830127ba007408492e5110e073c986863f008e082c08e404d9d9a04c47904047842208ac0f781b9079900f691b825d001600041b5829905ca0e1c0008167017a030424b83010c7d002e00580a7237500de81b833b20d500d6129803080530d641ab400b853e00041b6830b092e10048dd85530b6e11e4238800b194e443c1a18367014a00d41be8095054a1d9c0f58029105e4b6401b861702124e8407c40378412154c000836d03e6089c310844f0e120eca014c501006e0ab41248029088500de2ce8001041208ec11b84230cbd00d615280f08053092430b814e801746ec23884790092100420c85b70aa6000424b8ef30016153c01482b7006a0b0c3a68cdf074a12ac98683d71a8d00a620c80010052002e2db8ef30832000424b830b06da0e24052800b02f212ba01ac00106da17fc34440298a9e125c005882f0e9a152a005c5ff0bbe17843008df90431001e0bc87f88003001c14f803704ca1adc0038043005200dc01a80270982130c25d85a301de0a8c01e8001036e0b1c2f28e831d0a11743044007801600a48c4800b000e16a2005c047000f01440268029039e00dc16182ef0126061c035807d0016001c05c86bb016e08a428181330746083c106838f1e75002e0358051006e024c38f800b009a015c25a93250806078c30a84d106fe042203ec06b00a200dc04980570e3e00a40e7800b009a0b0c17784950ad24c940f180b70a3e04241bf807c816f))) (q (q (ReplayFast.packedGroup 6 0x2cf2043c017161d020e41a91a3021102060f69448805b005c01640738356000a02cc6150035012e0d5801a807b005c065402d85e2032a00ec39710b9005e049802d060a0074018803d0106005c02581a3007a01cc00e8799039616d401683b103fe0b3416286db078a0622025c01700b200f403986790f1e07e427781b30095005e0418081038200f4039801d0f3216d42a980010bfe06e4105816b0c7e0e241b787ab03a6158400b4081810e020c01e8073003a1e6433c8525076207fc1c4883b0101021e02c82c3010600f43cc81cb0f1e00b414583f90599020e01e8209010e05ac039803d011a020c2928678810f01cc01e8087011208f4040408d80e60ac401e4089810e1bc401e80730b6a154c2ff86790246503c889800b023a079c2cf874703d5021e378803d00e6186c3c7867903f213bc0254083a81e444c0d28468810300f4016848502160b12039c01d006200b4486803d027e00b43c7879903961bdc14581570e7a18e41b982cc803b0dec00e40718f3a1494161850f0005007601682cd00e200f4016801d058a0a2c1db832d0f32072c044836702ad01be36880ba80d300040cf404b890a1234161803d008e1e6405d81ca803b00f43cc804b007a007406281cb0b5e06c41618683036606dc277802d060a12142fa848d0876204420984152226243200ec04b007a068c1b3802d003a1e3c3cc82fb03f2185c16181cb0b1608c40888157008e0b34489848480c7068c30b404b812600b41828069007a00b403181850095018e1b3806306f6143c01e80730826444c034806e80e7035c01e920f0fd21e6401e802d059a029c0ab4069812613842f9855b00c60d9c016850f01ae01a40ab81bf00e617c203fc799039501ce01e85d90f32025480187e880e31e3c01e406f805a2432034c37b005a0b32031c2c300b31e7401e4023804600549a784668097503c486403d807a00b417681a9058a0b34025890d00fe07fc8ba828b034e0dcc3c5803102ae44b4103404d870e072a025c03d005a0b341c3802d05da00f41668207036a0dec018403d82520764034824d005a0004162915d007a243403f81b906ce0f2201ec1fb106622643d7818f011a456c0cf80c90bde0d7c06a80fb0c39009607b815c80430e2c32f401b80361c6c025401b80b20b0c111801b009a01cc02c802500420a84031402188060082014c3b1007900867f58fe3027a3c6200dc0590096059c23384dd0e0e0004138827305be01c433480870042006c1c6809303a1006e03887070d4a137400d93570102454c373867502dd008625e80068037083c0ff801b071e38d200dc4dd003600a4010808280530abc20480bd018217a200dc2af003601bc0148322810f059c38384dd0126048a040c78302760a0c1d14073851a0162032c4bd08d1018e09886f51e3d01660258167040a0ecc05f80591df601b4994865f0236116426d883b05120e4c318871b041603b41d9806302120df442e833f0c3e3f5a031c52500c2393c2f4405982ce0ecc02582ab07e6013402c8fe31faa081401291bd09c63ff202cc1670766012c15583f3009a081401281311e263c549ad8813100e138c7914025804a0ecc0438ec102ce012c15583f3009a1994762871705863a6416a8ebf0102201487e827f00b2018c032827d0ed20bc433f80bf1bba3784233807303963ae48fc873f24ba0b3406585a506d608ca043c167004a0ecc05f8ec51d320b540258efb00da013432f845910760e4c76586f5042100967628e9905aa09cc1508025051a3b02012cecb1d8a3a6416a804b05be3b0c16a816708ce1c6c16186f5009a13740388669071e07fc12c881f102a009499e80590812020e8db81188103138c76740739d32084c1558ebf0cfe0ce422d837d06ce0dec0e5831d23f20c6a025c003026a02e409b81708087094c0be8fd6804f02940b8400380063fe404082a7054a05a2001c0a9019e009c0258757010602bc17480a91fba020480580cf0d8a09ac40290e700861da400140438152033c17483b31fba086c0408073269e010c3b4816880e702a406782e907663f747f88019015602d44548f7b071e08640399005010e3f9a025c0a9019e0ba404180af0766041c00e8081201639247268093202241c49a7804b1f5e3eec0ed41078106032a057c0a9019e3f74040900b0d8a0ef413540838152033c7ee808120161b14135880d0f8e201487e801d058601047238e4b005a0bc410d845b06fa072c057867f05520a5c7648fe700ba020c032891904f502be00e82c3010240340b486830149020605480cf015e020426183b281030a9c04040af8102194c05480cf015e1c641d9804f08d2041a057c08108fa3b240af80cf01521b147ee8ff1015e0b8c78e8293047e3f9c40585b1032e403c0ea866b070a0e3c5cc40af810211f4764815f0ca6033c05486c51fba0ecc11f804f0992202c234855b032e441c08181d520220864326873704c61c8c03e4081819e02a43628fdd201a192404083b309921954261804f08d2057c134880b220e002c6868224810302a47ee900d0c92033c3628ff1043e0b0c040821d1e3a195405780390336057c13788051016203487381970fa607541c7822722124b44200800f00223ebc7648d01024a3dec08d851102ba0e3407a810917324d4c8074227819e02a43628f1d1fba) (ReplayFast.packedGroup 6 0x43c02a4109821201520dbc5c900a906d643d805483630b2402a41a99106015207fc0ff00a90696998805481f303e402a41a195d20152079c0f300a9067e46f80548337024c26c41998a4201520c9c8a700a906461018054831f230c02a418da24a015205bc0b700a9062637a805483030bc402a417f812612820bdc50700a905a637c805482cf1bcc02a41658a1601520adc50f00a9055e28b805482a71bf402a414f8d0601520a3c6ff00a901e603c8054828b0154287813c81bf032c06f402d8bce00b2051c0a3004d04f604984e0805300a401840218042014209ad35901c6037c15e8047265e3e72099c66703fd04963788124825f1bc430c412d8de20742023c6f1008d04ae1c58578824f1bc40a740978716025a08ec6f10911045e1b181fe82271bc4128410f8de20c82084c6f1176503261c580c881ff1bc423740f98de2105a07bc39b03fd03ce37883ee81db0e2c71e40dd87d207fa06dc7ab03fd03661c586ae81a347f40ff40cda31a07fa065d18503fd02f634d81fe816f1bc48d2409187161bba045c20b03fd020e1c582c080f31bc43744065862e07fa02fceaf1f2211847ca404f814a0852013c24d004d012e09484ff0909012630780a302a5010e1c68152806b0a140ff402d889a043c273401b815e437c3e74011814a0142007c049001e02dc29287790092003c05b8007025e04cc008801b0c2a0314292878f008e007e05390131fbe3b340198079052215dc7f4401d81da07fa00dc049001e02dc16180c5005a1494099812f000e0aac00d8553003e46943c780648037003c2ff8007009204bc09982ab01fe04741ae80b70586031401685250f1e011c3768eef20be40b483188370c920cec40580bd032e07541c586fb0476414a008c00f009217fc08e812f000e0dcc1bd80310022014c0f6811703e21d1c7eb4011825e03fc008861503ed004601881c5002218a41b0401183d216742c880c50a4a04bc43c9359006202dc04585ff01fe503c0689109012205fc09680110c6e248c25085e907321e2406f80f2802b036c0434013907607fa007c04901fe04bc00e805f028a004c0a380e70aa6013c0078601023a001c00a801b0d8e0dec02582db022612ac1be83d48037154c30080310086094a00ac5530356071c1bd859f00620fbc19487290ea5004e024805f028a180425e801d023a001c06e93c3002600540d5837306f60e1c018810901a24e740c04015897a4f0c0038035009e0124097801d097a4f0c1bd804b05b60374009800f00be05141618601023a03fc27780070826055c1b383490212072c88b80cd01961ae42cf80150c3208b4276848b03522ba4441884901ee15941d34015826a1354079400f8092017c0a28601097a195400e811d025e03fc00381cf009e006c16d808301ba4f0c0078011002a004c22c812702ae094c08480310a020dec1b381d70b3e155c28e80d8810704cc08e80ff1de6073c2a9804302ee195414880e706fa0d0c084820f010614043c3867d00f9010e01880431fae14640c681f0809f017c25e8655003a0124099811d025e03fc003804f01220b8c2a980f8824f1a9470e40f98c020aac3f2934f06ba006424e93ec80bf12f400e871b03a1007e26483b2803b012409780070266067c15581bb003a0df41b380f90692007c007804f0766187c02f8108803f001c00e80f9069201240978133033e0df41bd82ab003e03fc09381671de61322093c7e500da0ecc20e80bf024e4f5207cc01d009204bc0998007033e0aac02980f90fca01b41d9841d0342037207cc049025e007c0038133033e00741a1837b0556343408f812b0376059c072930d01f1045e2ac811681f3014c653808301f218fc26f85e881f305ec204828700f90076024812f000e04cc0cf82ab003e06ec08f812b023a00c400e825300623f5c0278d8f072a06341c3830103e100761d981670f2a19548639329264e01b441d820b051218fc31892d1003a034200fc049026604bc0038165003e0aaa032c0471d15007e02481bb023e001c0ad81650766469432a817708ce007c1c3837b021200c428087890c3e0ca200fc24d009206ec08f800702b605941d991a5025619543ca817708ce054408e80ff0c0a007c084891f032603e4008855301b9007e30285a106fa019401884b70c3e18fc00f406580ea167c11085e88093001c024818902b605940328053002212f432a81630766054409e93d50e3605a4084856b1de609342c583e523ed062625e8189027a077417e8162831304f4032842d02bf1c6c0ee40498e36012409fc09304010126049813d26ea0124027818902be04fc32a82db0d52058c0b3855309ba129c77985890c31062609e800700ca013c35f83b3097a07740cf41698caa457c0b1415f800e04fc0abc37d006904fe0298064822f154c08b8d8e80cb1954032413d897a1954234911102c504ee0818024826f0934001413589ba0742003c093000d04c6307838d049904960ee80c70211048e01d80b8802f005c591411b802e4e1208cc01707d5042e00b8190820f005c32340f7802e17f2071c01701c5037e00b844a81af005c0e140d5802e1152017c017005d032e00b83d28193005c1e640bd802e0f0a05cc017108502d600b8198815f005c06f40a9802e2cc2053c01714fd025600b8bb0811b005c5a24089802e)) (q (ReplayFast.packedGroup 6 0x11401d8f88808b013c0158021007f0524067402b8042058400582231fb600ac0108161002e00041708223007e3f4401d8f12807f088c0108161029a3dca015c2950043005c0c4800105c2088c16d867f004200ac00783e1005e00fc05b8109098e011423087ef1e5a3e1c05c80ad00b601ea022ceab1db23a6c3c381231dae1f4c1fa8140807f19fc155402f9df60aaa015c01703120004170822305b6013c33f802a8043005c0c4800105c2088c16d804f0cfe0084015c05100e640e2010c0170312000417082230cfe003c08f8021005602dc0178eab1db23a6c768803b807605d405c402f8cfe1fbc0178eff1f061edc7c3402f8c461f043e190fd0f9a02e41dc402b831240d476e8f8b1e6600ec311940501710086000822305b605441558efb1fbd005e00082e104460b6c027867f002e40a4007902700423b54230811f005605441558efb264e09b401f902c8057000400790271daa11847948f85005e1f3c3e28d5e8043000416d80170446013c81481611fa9005e00082e1002e0b6c0278f4d00423a7c0b08f188043000416d801705c2013c7a6800f1e9611846d0805b1e0a054478c401780020b8411182db009e19fc01c8017008a00ac775805f0caa20dc002880b101a065c3e380850042076c0ea805300ed0116000805f0156011202fc6490231011600082db001e02b40228f9102a23fda022c0ad000a19fc00082db002e003c022846100be054476240458002088c35482db023e36847578151055602dc99380831dde00fe00e8046802f19240008055009e000416d800b0102192400b8f9302c23dd200bc03900020b8411182db04c2053405f905d067600fc00b8805000a00244148067001a3f04022840902fa413c392812b061d020682a814d1f21013e0b4804f00020b6c11182e10102002c7a59027028a1924045811b1f2205247fb408b86764162040c00105c2088c16d816902ce13bc33f814500a201cc7a8902d1dde035400285c680e7088c00082db04c20aac0848677144a1e0c02cc355030d01560568118809f051422e84ef0cfe104c027401f887a046200ac09300620ea400a8059012e024c039813d02b6007c0c08373054a01540bb808a80ab020402a408b8bfe0bec43c83ed0196022c6c782470bd203040bf4081878a037a02cc097012600c400a813d003e00040c0879903960dcc0e48059013a0224889940f001e020204ec73125860ce481740598302000400a800705420a7c17280590055025e3c7801481270dec00f4073802a1e3c0394077903a0ce419d8fc480e7007c04e8015027a01cc0e3823d06f621e46ba879906e600c40c281cb03924b0c044407387f604f40ad801f002a060402ac38706e6072c02a82bd03ae0d941538114803f007c053402586ce02a200fc0150f320054039867f0396053c038801f027a06042d9878f071a05140008025275603240d0884700ee10e42be815911c2003c0f24077867a21bc02390c080e30e342928132804b04f400a81cb0f1e01cc0a78145004a034405e80a8804b070400180712676038c9ac80471efd007e09e81cb006245ac0448015039601cc0a7838d262e00c400a878f075200c403981cb002a053c1c6867f028a06041c480db003e009400181590eea07042cc828d022d00962928047266618547fd401f802a01cc0a7838d0cfe000414c82a5004a149402393330c2a007a012c419004a01f2039c0150f3200540a280a70f1e072c039873d011901ce0e585b30302063a00ac015035607d400a81ab009a04a40ab8d43113a23143ab8073002a06ac0c081a9078a008c33f814f03c205742cc812f0d96054a011cd43113a231444d88890b561d5c0a387610d96008a039c15f025a144400a8001001e06ac30781e102de19fc0c0812902ae0e1c0e585ab0385008e39d812e802b04a40ab80010302000c096815f001e144400a860f03c20dec0b78031054e0a842c340158252055c001815f0002003c00a81cb018e04b428880f502de01dc0118181010e052c09e85ed0f1604140774015804604a40ab800303021d5c2d58d43002a228c0798851027a17b40d083c5025e1b2c059867f014e021c09481571a86226c86d815f025a1444000800f0dbe041403b836702de03f40854015802a06a2011c0230252055c00180730126015c152818c80e704a40ab800300e604b2011c12902ae000c096802300e701cc10680970f160492011c181025200040ab8003001e008c0af812d0126015c0c6928d013e06ec36388a3078a21441fb418d82be0004096800f0a22092a099c51102b102f605e8133039504d618381bd006104ce39f818102521e3c04683cf03be067c0d080a7090a212c17d8889031a149205ec13d028a181c0e7889b111204d409283c5078e0f3c0e5808d00e602f40f681dc80e701cc0d5812d0266137400e41dd86f615ac018856d011104d61a58015024b06a40e54055826a0152049c05501260492097c12f00a902ee05d805483b7024c234415f8126057a0ebc3c100a904b602a80930259008e049802280df01bc02a41638126058a023c04700a90566049815883a3024c0f7400b8126002a093c093024e0152025c04b00a9047608e8054820f041c02a41cf8c5e01520e2c0930a89070e26280548227044c02a41bb81261032059c0b300a906e61ef8054821f) (q (ReplayFast.packedGroup 6 0xfc003878f020e03c400b80bb00fd0106003878f0012000c30b87990c36072c07780f1002e01ba01fc00903f2186c053403d8366000a01dc51b007900e60c5813c806f05e409e4035827a06c401e403387fa00f2016d151007900ae920813c804f48c409e4021a28600f200bc48d027900562f6813c80230fd401e400b879e00f2003c17b027900161e5803c800700f400a80170f16005c0088003033a068c0058001000a001c138928d003b04f40948089021648fa002c13d002e002c034801d02f600441be8031000200dc01c8189000a0ecc0748155027e0aac08787fe803b1da400bc13d0016005c20a81cb0022000c0ce81a30252029c0cc8088802f002c0e580110006068c09e85af029e05ec09485ed10b206e444d857b282d004609e802100170044034800301c2005c0b6802b0015005e001801103c6038424e85e70bc607f42888069003a119c028809b002e103c07a83a10eca056200ec0030022078c070849d0bce07f400080e9038a07cc00bc0f901ce12a2001c003010d00460018111010d002e0018453000203a40728019039a1044204802d045d000e001800900d1000e09e800b02f6004400487990006186c3c7808d007a072c0a783d10e7a480c053400b8022002c004838d014a1e3c09d8617028607f435280788023002c0088009014a07cc28882170002072c00b8159003a04c40938136802f002405281f30002072c07480570a22085c3008103004e04dc001860f002e050c2a981a703fa10643c184f30b3d009e09e8009000203a428882170c0205940938411049a050c024801703fa154c279878301fd004609e817b042e04dc0138002801704f40048217001600440bd8137014205c4013c13d07ae0e1c1b9837b0ad6072c08e8193006100460048217006a002c0b583b30002180428880270066007408180c7032a0ecc354846700ae1404854400b801200ec008803500761e3c00482170066186c03887990766119c13681730016179c081807d01b603740328388807704f401a83b302f6033c004861b007a1e640e58217014e1e3c1fd808d06a206da01cc1ad20b900d6003813d0012085c01c8034806700cc0b84039827a00f401c8009000200ec9aa87990c36072c01f82710062064c06991430f1e025201fc511014a010a01dc009042e093401d8511009100ee10b824d027a05ec1c383730396053c0948745015100e610b803907ae00e400080090c3609c488981ae807304f40048217006b05c4001817b0067028c1c68616805f073c09e402b827a0594001402182f6000a00fc13d039e225c43781650c7a430407d843900ea167a00ec60f03c2006e0ae800f02dd006608880190bce06cc92a8062803306cc088818300c5005e30781d0801b1dcc0db400b8a4a0432004c015007900160028021002e0004170804f00120034007800a801b013c00082e1002e008400280090c9201547b384e3100a201c87e8823267e003400c40098002192402a81891ed20cec004400b80020b8400580350042192400b800500aa066c0d2801b003a09ac402880721fa208c99f800d1bfe03dc79a401d9ec23cdc15984e28037000417080210c92005c0028055016e042408f878700363d5c7b0800d073a138a00dc64900aa09ac23088071046003400e8ea0801700040108649000a0154170804f00163d9c007801a8017008419d800a803700040108649002e001402a82e100160cb419c832f1e223d547b0817d04d603b44038f5b10460032005c00105c2001400b80210c92013c08d8269100a201c87e8823267e0024006801b00163cd200ec1611e35006e00082e10f0e02440d280d9021e030c6ff85e880333ce40898f58801b0fd4179400b84c2042433b87830122006402c91b4801300043248269101a1f1c08d81891eca003c7af8041001205840808ea6801306247904005802e06240048005029a05847bf8005000200240108099011e0534130800b006a10243248001001a0ae400081d4801b0ce4197833b1ee205f47cd400b800a0024010864902c2053400082e11dfa04640558090800b0004004800f002e0084324818905c2002c00680050036118441b8f071f46202c08c833b032e02ac04881d480370024002800105c2002c0078017029e00843248e971d623adc169833b1016006c88384150e71001600082e1002e06240108009001e002c0068649023e02dc00e8e971d5a00e408c80050aed00763248837006620343e3801f010a0174780400d8cfe3ad47d08fab1e161b9406a400b8002003c00b80210312088c16d867f017e00bc155826d0016053c0e58387251a0df401881af06720cec7e7400b80da0544062811f0242007400982890cf6092c02b4009802e0084324818900020b8416d804f0cfe002c028800d05a600e440687c70012007c0398ef88013005c0c4800105c20b6c028804f0cfe002403987fe8013005c010818900020b8416d8051001a0b4c40587e30c9204640048039009e19fc32a813f02c6014c2ad80731f9a0ce405a400d80020b84027867f00e63d92005c01700420004170804f04c2002c04780a5013200fc0a7864900023c247cf82d30232202c40680ab000a00240588fa9220e1f4c204800d067602bc7b7857502fa1cd43928f9880430084005801700020b84111804f00563cbc81982952032) (ReplayFast.packedGroup 4 0x5011a000c0438001000e00b401080250061000603f8000800b1e3c000400380021e3c04680090002068c03f801901c2000c00980a9006a1212001c00500190006094801106fa001c0008003001e00c4054800b0e8247ba000c001011900460008056801f00041ba8056800300240948007001e1e2c0e580d7005e226c44480a92782001c017889710620054000878b039626cc00880168003001c001878b039604a401d83c5004619fc0a780a500021e24365801c800300042c4859900350076001802f113a23140a94017800e00040c281cb0e7e06fc1a682810269003e00b80010006007409b800f0252001c00b8015010e04e40c283670ade042a00ec129000e005c3c581cb005e226c00f814f256a06140c883670039007e90d86cb03a60f9c3a880030f16072c301802b000e00bc44c8867112e21bc242801f004e00e407e857d011216b42af8036800713bc001804a802f0764003c0a7000e0024014861b0f1e51240d984850012186ca2481b300fe07e40308047002d00a6014808700120674066803280530dec014402b823e000a003c007014e00ac019c06b009900ae27b812906e600cc0544007801200ac2e0803d000d00ae01f878f001201040d9807f090a06d40464017836a16bc0158871111245c41b980ea800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31483 : (runProg 6 (evenMask 217) (s31483,get4 s31483 0) p31483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u118 Z3186 118) 126) 128)
  have u122 := (R u128 (R u126 (R u118 Z3195 118) 126) 128)
  have u110 := (R u128 (R u126 (R u118 Z3198 118) 126) 128)
  have good : Claims4 f s31483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7347 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),Z4648,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u92 Z1668 92),Z5272,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6050,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z159,Z3712,Z159,Z159⟩,⟨(R Z960 u20 20),(R Z4909 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1885,(R (R Z5544 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2633,Z6464,Z2633,Z2633⟩⟩,⟨⟨Z309,(R (R Z3995 u23 23) u87 87),Z309,Z309⟩,⟨(R u84 Z1244 84),Z5042,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2058,Z5629,Z2058,Z2058⟩,⟨(R (R Z2866 u54 54) u64 64),Z6887,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4378 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z5149 u78 78),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u43 Z2225 43),Z5744,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,(R (R Z7066 u16 16) u122 122),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7418,(R u65 Z28 65)⟩,⟨Z751,Z4750,Z751,Z751⟩,⟨Z1756,(R (R Z5428 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6174,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3763,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4960,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1939,(R (R Z5565 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6723,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4112,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1299,(R Z5090 u78 78),Z1299,Z1299⟩,⟨Z2078,Z5658,Z2078,Z2078⟩,⟨(R u128 Z2886 128),(R Z6929 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z495,(R (R Z4404 u23 23) u87 87),Z495,Z495⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z5168 u78 78),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u43 Z2243 43),Z5767,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7155,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,Z7572,(R u1 Z45 1)⟩,⟨Z812,(R (R Z4820 u23 23) u87 87),Z812,Z812⟩,⟨(R u43 Z1802 43),Z5500,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6264 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),Z4979,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u118 Z1985 118),Z5587,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2776 118),(R Z6765 u16 16),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z380,(R Z4172 u78 78),Z380,Z380⟩,⟨(R u92 Z1335 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2095,Z5692,Z2095,Z2095⟩,⟨(R u43 Z3018 43),Z6965,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4476,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5222 u23 23) u87 87),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2275 107),Z5804,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,Z7232,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7680 u122 122),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4848,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5525 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6326,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z272,Z3863,Z272,Z272⟩,⟨(R u118 Z1131 118),Z5007,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2038,Z5604,Z2038,Z2038⟩,⟨Z2821,Z6806,Z2821,Z2821⟩⟩,⟨⟨Z397,Z4220,Z397,Z397⟩,⟨Z1397,(R Z5130 u78 78),Z1397,Z1397⟩,⟨Z2176,Z5718,Z2176,Z2176⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7020 u122 122),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),Z4567,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1610,Z5240,Z1610,Z1610⟩,⟨(R u109 Z2321 109),(R Z5967 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,(R (R Z7305 u16 16) u122 122),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7374 u16 16),(R u1 Z12 1)⟩,⟨(R u109 Z659 109),Z4692,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5309,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),Z6070,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z166 u20 20),Z3719,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z988 u87 87),(R Z4913 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1889,(R (R Z5548 u23 23) u87 87),Z1889,Z1889⟩,⟨(R Z2652 u20 20),Z6476,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z328,Z4012,Z328,Z328⟩,⟨Z1255,Z5053,Z1255,Z1255⟩,⟨Z2062,Z5638,Z2062,Z2062⟩,⟨(R u118 Z2870 118),Z6895,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z466,(R (R Z4382 u23 23) u87 87),Z466,Z466⟩,⟨(R u92 Z1462 92),(R Z5153 u78 78),(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u107 Z2229 107),Z5751,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3263 u125 125),Z7076,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7428,(R u65 Z32 65)⟩,⟨Z758,(R Z4759 u78 78),Z758,Z758⟩,⟨Z1772,Z5433,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R Z4966 u23 23) u87 87),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R Z1964 u54 54),(R (R Z5569 u23 23) u87 87),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6732 u16 16),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z357,(R (R (R Z4134 u23 23) u78 78) u87 87),Z357,Z357⟩,⟨Z1305,(R Z5097 u78 78),Z1305,Z1305⟩,⟨Z2082,Z5664,Z2082,Z2082⟩,⟨(R u113 Z2934 113),Z6934,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,(R (R Z4410 u23 23) u87 87),Z505,Z505⟩,⟨(R u30 Z1520 30),(R Z5174 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2247 43),Z5771,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3317,(R Z7161 u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7612,(R u65 Z65 65)⟩,⟨(R Z824 u78 78),(R (R Z4825 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5512 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z6270 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1098,Z4984,Z1098,Z1098⟩,⟨Z2006,Z5591,Z2006,Z2006⟩,⟨(R u118 Z2783 118),(R Z6773 u16 16),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z384,(R Z4180 u78 78),Z384,Z384⟩,⟨(R (R Z1358 u94 94) u122 122),(R Z5116 u78 78),(R (R Z1358 u94 94) u122 122),(R (R Z1358 u94 94) u122 122)⟩,⟨Z2100,Z5699,Z2100,Z2100⟩,⟨(R u107 Z3035 107),Z6974,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4502,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1575,(R (R Z5226 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2298 45),Z5832,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,Z7834,(R u65 Z118 65)⟩,⟨(R Z905 u20 20),Z4860,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1862,(R (R Z5529 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6340,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3870,Z285,Z285⟩,⟨Z1201,Z5012,Z1201,Z1201⟩,⟨Z2046,Z5609,Z2046,Z2046⟩,⟨(R Z2835 u87 87),Z6822,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z401,Z4240,Z401,Z401⟩,⟨(R u92 Z1442 92),(R Z5134 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2203 u110 110),Z5722,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u128 (R u92 Z3096 92) 128),(R Z7034 u122 122),(R u128 (R u92 Z3096 92) 128),(R u128 (R u92 Z3096 92) 128)⟩⟩,⟨⟨(R u92 Z597 92),Z4574,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1619 u87 87),Z5246,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z5984,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3433,(R Z7317 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z7386 u16 16) u122 122),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),Z4708,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5420 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6082,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3735,Z174,Z174⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z4917 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u45 Z1905 45),(R (R Z5554 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2670 84),Z6612,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z335,Z4036,Z335,Z335⟩,⟨Z1281,(R Z5062 u78 78),Z1281,Z1281⟩,⟨Z2066,Z5643,Z2066,Z2066⟩,⟨(R u128 Z2875 128),(R Z6915 u122 122),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z475,(R (R Z4387 u23 23) u87 87),Z475,Z475⟩,⟨(R u30 Z1471 30),(R Z5158 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2234 107),Z5756,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7111,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7442 u122 122),(R u1 Z37 1)⟩,⟨Z773,Z4771,Z773,Z773⟩,⟨Z1779,Z5439,Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6240 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1065 u23 23),(R (R Z4970 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1968 u54 54),(R (R Z5574 u23 23) u87 87),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6741,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z365,(R Z4144 u78 78),Z365,Z365⟩,⟨(R u30 Z1313 30),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2087,Z5668,Z2087,Z2087⟩,⟨Z2962,Z6941,Z2962,Z2962⟩⟩,⟨⟨Z509,Z4421,Z509,Z509⟩,⟨(R u30 Z1525 30),(R Z5182 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2251 43),Z5776,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3323,(R Z7185 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,Z7661,(R u65 Z69 65)⟩,⟨Z828,Z4829,Z828,Z828⟩,⟨Z1837,(R (R Z5516 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6276 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z257,Z3848,Z257,Z257⟩,⟨(R u30 Z1106 30),Z4990,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2018,Z5595,Z2018,Z2018⟩,⟨Z2795,Z6779,Z2795,Z2795⟩⟩,⟨⟨Z388,(R (R Z4198 u23 23) u87 87),Z388,Z388⟩,⟨(R Z1385 u28 28),(R Z5120 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5708,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3044 107),Z6979,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4514,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R (R Z5230 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2306 45),Z5851,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3376,(R Z7293 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),Z4865,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1867,(R (R Z5535 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6404,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1221,Z5017,Z1221,Z1221⟩,⟨Z2050,Z5613,Z2050,Z2050⟩,⟨Z2840,Z6833,Z2840,Z2840⟩⟩,⟨⟨Z405,Z4368,Z405,Z405⟩,⟨(R u92 Z1446 92),(R Z5140 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2212 43),Z5729,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R Z7051 u122 122),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 Z607 92),Z4592,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1623 u87 87),Z5255,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2334 45),Z6007,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3439,(R Z7326 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7405,(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z4739,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,(R (R Z5424 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3759,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z4924,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u109 Z1925 109),(R (R Z5560 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,(R Z6715 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z348,Z4084,Z348,Z348⟩,⟨Z1290,(R Z5067 u78 78),Z1290,Z1290⟩,⟨Z2074,Z5653,Z2074,Z2074⟩,⟨(R u118 Z2879 118),(R Z6920 u16 16),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z484,(R (R Z4400 u23 23) u87 87),Z484,Z484⟩,⟨Z1504,(R Z5164 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z5762,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7122,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7476,(R u1 Z41 1)⟩,⟨Z808,(R (R Z4815 u23 23) u87 87),Z808,Z808⟩,⟨Z1784,Z5461,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6246 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1089 u87 87),(R (R Z4974 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1976,(R (R Z5580 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u118 Z2772 118),(R Z6748 u16 16),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4156 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1324 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2091,Z5679,Z2091,Z2091⟩,⟨(R Z2972 u62 62),Z6953,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u43 Z516 43),Z4456,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1533 30),(R Z5187 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2271 107),Z5783,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7671 u122 122),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4837,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1843,(R (R Z5521 u23 23) u87 87),Z1843,Z1843⟩,⟨(R u113 Z2558 113),Z6300,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z1124,Z4999,Z1124,Z1124⟩,⟨Z2025,Z5600,Z2025,Z2025⟩,⟨(R Z2810 u23 23),Z6786,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z393,Z4204,Z393,Z393⟩,⟨(R u92 Z1390 92),(R Z5126 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5712,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3054,Z7010,Z3054,Z3054⟩⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨Z1591,Z5235,Z1591,Z1591⟩,⟨(R u45 Z2310 45),Z5859,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3392,(R Z7299 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3694,Z146,Z146⟩,⟨Z936,Z4884,Z936,Z936⟩,⟨Z1876,(R (R Z5539 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z6426,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3979 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5025,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2054,Z5621,Z2054,Z2054⟩,⟨Z2859,Z6871,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4372 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u84 Z1450 84) 92),(R Z5144 u78 78),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u43 Z2221 43),Z5737,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3232 u64 64),(R Z7061 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u92 Z1656 92),Z5267,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3460,(R Z7337 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7351 u16 16) u122 122),(R u1 Z4 1)⟩,⟨(R u45 Z633 45),Z4676,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5276,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6052,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3715,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z962 u23 23),(R Z4910 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1886,(R (R Z5545 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2645,Z6466,Z2645,Z2645⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z3996 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u84 Z1246 84),Z5044,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2059,Z5631,Z2059,Z2059⟩,⟨(R u118 Z2867 118),Z6888,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z455,(R (R Z4379 u23 23) u87 87),Z455,Z455⟩,⟨(R u92 (R u84 Z1457 84) 92),(R Z5150 u78 78),(R u92 (R u84 Z1457 84) 92),(R u92 (R u84 Z1457 84) 92)⟩,⟨(R u107 Z2226 107),Z5746,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z3242 128),Z7068,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7420,(R u65 Z29 65)⟩,⟨Z752,(R (R (R Z4754 u23 23) u78 78) u87 87),Z752,Z752⟩,⟨Z1768,(R (R Z5430 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨(R u84 Z1031 84),Z4961,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1943,(R (R Z5566 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u49 Z2700 49),Z6724,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,⟨Z1301,(R Z5091 u78 78),Z1301,Z1301⟩,⟨Z2079,Z5660,Z2079,Z2079⟩,⟨Z2893,(R (R Z6930 u16 16) u122 122),Z2893,Z2893⟩⟩,⟨⟨Z499,(R (R Z4405 u23 23) u87 87),Z499,Z499⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z5171 u78 78),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u43 Z2244 43),Z5768,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3308 128),(R Z7156 u122 122),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,Z7573,(R u65 Z62 65)⟩,⟨Z813,(R (R Z4821 u23 23) u87 87),Z813,Z813⟩,⟨Z1807,(R (R Z5509 u23 23) u87 87),Z1807,Z1807⟩,⟨Z2522,(R Z6266 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u118 Z1988 118),Z5588,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z6766 u16 16),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z381,(R Z4174 u78 78),Z381,Z381⟩,⟨(R u92 Z1336 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2096,Z5693,Z2096,Z2096⟩,⟨(R u107 Z3028 107),Z6966,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z532 43),Z4484,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5223 u23 23) u87 87),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u107 Z2276 107),Z5818,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3352,Z7233,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R Z7685 u122 122),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z5526 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6328,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z3864,Z273,Z273⟩,⟨(R u118 Z1137 118),Z5008,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2041,Z5605,Z2041,Z2041⟩,⟨Z2827,Z6811,Z2827,Z2827⟩⟩,⟨⟨Z398,Z4224,Z398,Z398⟩,⟨Z1412,(R Z5131 u78 78),Z1412,Z1412⟩,⟨Z2177,Z5719,Z2177,Z2177⟩,⟨(R (R Z3078 u28 28) u64 64),Z7022,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4568,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1611,Z5241,Z1611,Z1611⟩,⟨(R u109 Z2322 109),(R Z5968 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z7308 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R Z7377 u16 16),(R u1 Z14 1)⟩,⟨(R u109 Z660 109),Z4696,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5311,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6072,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z167 u20 20),Z3722,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1016 84),(R Z4914 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1890,(R (R Z5550 u23 23) u87 87),Z1890,Z1890⟩,⟨(R Z2653 u20 20),Z6482,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,⟨Z1258,Z5055,Z1258,Z1258⟩,⟨Z2063,Z5639,Z2063,Z2063⟩,⟨(R u128 Z2871 128),Z6898,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z470,(R (R Z4383 u23 23) u87 87),Z470,Z470⟩,⟨Z1466,(R Z5154 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z5753,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7079,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,Z7429,(R u65 Z34 65)⟩,⟨Z764,(R Z4760 u78 78),Z764,Z764⟩,⟨Z1774,Z5435,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z6234 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3771,Z194,Z194⟩,⟨(R u84 Z1038 84),(R (R Z4967 u23 23) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1965,(R (R Z5571 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z6733,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,(R (R (R Z4136 u23 23) u78 78) u87 87),Z359,Z359⟩,⟨Z1306,(R Z5099 u78 78),Z1306,Z1306⟩,⟨Z2084,Z5665,Z2084,Z2084⟩,⟨(R (R Z2942 u122 122) u125 125),Z6938,(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4412 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1521 30),(R Z5177 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2248 43),Z5773,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3318,Z7164,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7613,(R u65 Z66 65)⟩,⟨(R Z825 u78 78),Z4826,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z5513 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z6271 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3842,Z249,Z249⟩,⟨(R u30 Z1100 30),Z4985,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2008,Z5592,Z2008,Z2008⟩,⟨Z2787,(R Z6774 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z385,(R Z4187 u78 78),Z385,Z385⟩,⟨Z1360,(R Z5117 u78 78),Z1360,Z1360⟩,⟨Z2101,Z5701,Z2101,Z2101⟩,⟨(R u107 Z3037 107),Z6975,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4504,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1576,(R (R Z5227 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z5836,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7835 u122 122),(R u65 Z125 65)⟩,⟨(R Z906 u20 20),Z4861,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1863,(R (R Z5531 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨Z1215,Z5013,Z1215,Z1215⟩,⟨Z2047,Z5610,Z2047,Z2047⟩,⟨(R Z2836 u87 87),Z6823,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z402,Z4252,Z402,Z402⟩,⟨(R u92 Z1443 92),(R Z5135 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2204 u110 110) u122 122),Z5724,(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,⟨(R u128 (R u92 Z3097 92) 128),(R Z7037 u16 16),(R u128 (R u92 Z3097 92) 128),(R u128 (R u92 Z3097 92) 128)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R Z1620 u87 87),Z5247,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2330 45),Z6000,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R Z7320 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7389 u16 16),(R u65 Z21 65)⟩,⟨(R u30 Z688 30),Z4712,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1731,(R (R Z5421 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u128 Z2480 128),Z6092,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R u84 Z1022 84),(R Z4918 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1913,(R (R Z5555 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2671,Z6620,Z2671,Z2671⟩⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,⟨Z1284,(R Z5063 u78 78),Z1284,Z1284⟩,⟨Z2067,Z5646,Z2067,Z2067⟩,⟨Z2876,(R Z6917 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z478,(R (R Z4388 u23 23) u87 87),Z478,Z478⟩,⟨(R u30 Z1474 30),(R Z5159 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2235 107),Z5757,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3295 128),Z7112,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7468,(R u1 Z38 1)⟩,⟨Z774,(R (R Z4799 u23 23) u87 87),Z774,Z774⟩,⟨Z1780,Z5442,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6242 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1067,(R (R Z4971 u23 23) u87 87),Z1067,Z1067⟩,⟨(R Z1969 u54 54),(R (R Z5576 u23 23) u87 87),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6742,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z366,(R Z4150 u78 78),Z366,Z366⟩,⟨(R u30 Z1314 30),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2088,Z5669,Z2088,Z2088⟩,⟨(R Z2968 u62 62),Z6943,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z510 u78 78),Z4423,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1527 30),(R Z5183 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2252 43),Z5778,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3324,(R (R Z7186 u16 16) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7664,(R u65 Z70 65)⟩,⟨(R Z829 u78 78),Z4831,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1838,(R (R Z5517 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z6282 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨Z2020,Z5597,Z2020,Z2020⟩,⟨Z2801,Z6780,Z2801,Z2801⟩⟩,⟨⟨Z389,(R (R Z4199 u23 23) u87 87),Z389,Z389⟩,⟨(R u92 Z1387 92),(R Z5122 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5709,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z6980 u122 122),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4550,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,(R (R Z5231 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2307 45),Z5854,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3378,(R Z7294 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z921 84),Z4876,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1870,(R (R Z5536 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z6406,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R (R Z1222 u20 20) u23 23),Z5018,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2051,Z5614,Z2051,Z2051⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨Z406,(R (R Z4369 u23 23) u87 87),Z406,Z406⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z5141 u78 78),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u43 Z2213 43),Z5733,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z7053 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u92 Z608 92),Z4596,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1625,Z5257,Z1625,Z1625⟩,⟨(R u45 Z2336 45),Z6008,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R Z7327 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7411,(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4740,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R (R Z5425 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u49 Z2491 49),Z6122,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3760,Z180,Z180⟩,⟨(R u84 Z1027 84),Z4926,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1930 109),(R (R Z5561 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6716,Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),Z4088,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,(R Z5068 u78 78),Z1292,Z1292⟩,⟨Z2075,Z5654,Z2075,Z2075⟩,⟨(R u128 (R u118 Z2880 118) 128),(R Z6924 u16 16),(R u128 (R u118 Z2880 118) 128),(R u128 (R u118 Z2880 118) 128)⟩⟩,⟨⟨Z485,(R (R Z4401 u23 23) u87 87),Z485,Z485⟩,⟨Z1506,(R Z5165 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z5763,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u126 Z3303 126) 128),(R Z7126 u122 122),(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,Z7489,(R u1 Z42 1)⟩,⟨Z809,(R (R Z4816 u23 23) u87 87),Z809,Z809⟩,⟨(R u43 Z1789 43),Z5476,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6248 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3822,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1090 u87 87),(R (R Z4975 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u118 Z1979 118),(R (R Z5581 u23 23) u87 87),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 Z2773 118),Z6758,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4166 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1325 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2092,Z5684,Z2092,Z2092⟩,⟨Z2999,Z6959,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4458,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1536 30),(R Z5189 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2272 107),Z5785,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R Z7200 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7673,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4838,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R (R Z5522 u23 23) u87 87),Z1847,Z1847⟩,⟨Z2575,Z6302,Z2575,Z2575⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R u118 Z1125 118),Z5001,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2026,Z5601,Z2026,Z2026⟩,⟨(R Z2813 u23 23),Z6787,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z394,Z4206,Z394,Z394⟩,⟨(R u92 Z1391 92),(R Z5127 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2155,Z5713,Z2155,Z2155⟩,⟨(R Z3073 u64 64),(R Z7014 u122 122),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4562,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1594 u23 23),Z5236,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2311 45),Z5903,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3393,(R Z7300 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z150,Z3707,Z150,Z150⟩,⟨(R (R Z957 u20 20) u23 23),Z4885,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1877,(R (R Z5541 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R Z3980 u78 78),Z300,Z300⟩,⟨(R u84 Z1238 84),Z5028,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2055,Z5622,Z2055,Z2055⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z6872 u122 122),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4374 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R Z5145 u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u43 Z2222 43),Z5738,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3234 u64 64),(R Z7062 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4624,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5268,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6042,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3462,(R Z7340 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7371 u16 16),(R u1 Z8 1)⟩,⟨(R u45 Z634 45),Z4680,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5298,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6054,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z970 84),(R Z4911 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1887,(R (R Z5546 u23 23) u87 87),Z1887,Z1887⟩,⟨(R Z2650 u20 20),Z6470,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z323 u23 23),Z4004,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1251 u87 87),Z5047,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2060,Z5634,Z2060,Z2060⟩,⟨(R u128 (R u118 Z2868 118) 128),Z6889,(R u128 (R u118 Z2868 118) 128),(R u128 (R u118 Z2868 118) 128)⟩⟩,⟨⟨Z459,(R (R Z4380 u23 23) u87 87),Z459,Z459⟩,⟨(R u92 Z1458 92),(R Z5151 u78 78),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2227 107),Z5747,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z3244 128),Z7070,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7426,(R u65 Z30 65)⟩,⟨Z753,(R Z4755 u78 78),Z753,Z753⟩,⟨Z1770,Z5431,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6186,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3765,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4962,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1950,(R (R Z5567 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6725,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z354,(R Z4124 u78 78),Z354,Z354⟩,⟨Z1302,(R Z5093 u78 78),Z1302,Z1302⟩,⟨Z2080,Z5662,Z2080,Z2080⟩,⟨(R u49 Z2902 49),Z6932,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R (R Z4407 u23 23) u87 87),Z500,Z500⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z5172 u78 78),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u43 Z2245 43),Z5769,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z3309 128),Z7158,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7575,(R u65 Z63 65)⟩,⟨Z821,(R (R Z4822 u23 23) u87 87),Z821,Z821⟩,⟨(R u107 Z1815 107),(R (R Z5510 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z6268 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,Z4981,Z1096,Z1096⟩,⟨(R Z1991 u110 110),Z5589,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z6767 u16 16),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z382,(R Z4176 u78 78),Z382,Z382⟩,⟨Z1341,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨Z2098,Z5697,Z2098,Z2098⟩,⟨(R u107 Z3031 107),Z6968,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4492,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,(R (R Z5224 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z5819,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3353,(R Z7236 u122 122),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7803,(R u1 Z104 1)⟩,⟨Z883,Z4856,Z883,Z883⟩,⟨Z1858,(R (R Z5527 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6330,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨(R u118 Z1140 118),Z5009,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2043,Z5607,Z2043,Z2043⟩,⟨Z2830,Z6812,Z2830,Z2830⟩⟩,⟨⟨Z399,Z4232,Z399,Z399⟩,⟨(R u92 Z1440 92),(R Z5132 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2178,Z5720,Z2178,Z2178⟩,⟨(R u128 Z3083 128),Z7024,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4570,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1614,Z5243,Z1614,Z1614⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3418,(R Z7312 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7383 u16 16),(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z4698,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5418 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3724,Z172,Z172⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4915 u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u45 Z1892 45),(R (R Z5551 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u20 20),Z6608,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,⟨Z1278,(R Z5058 u78 78),Z1278,Z1278⟩,⟨Z2064,Z5640,Z2064,Z2064⟩,⟨Z2872,Z6904,Z2872,Z2872⟩⟩,⟨⟨Z471,(R (R Z4384 u23 23) u87 87),Z471,Z471⟩,⟨(R u30 Z1467 30),(R Z5156 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2232 107),Z5754,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7095,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z7431,Z35⟩,⟨Z767,(R Z4764 u78 78),Z767,Z767⟩,⟨Z1775,Z5437,Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6236 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1063 u23 23),(R (R Z4968 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1966 u54 54),(R (R Z5572 u23 23) u87 87),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2720 113),Z6734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,(R Z4140 u78 78),Z360,Z360⟩,⟨Z1307,(R Z5101 u78 78),Z1307,Z1307⟩,⟨Z2085,Z5666,Z2085,Z2085⟩,⟨Z2949,Z6939,Z2949,Z2949⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4418 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1522 30),(R Z5178 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2249 43),Z5774,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3320,(R Z7173 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z7618,(R u65 Z67 65)⟩,⟨(R Z826 u78 78),Z4827,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5514 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R Z6272 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3843,Z255,Z255⟩,⟨Z1101,Z4987,Z1101,Z1101⟩,⟨Z2015,Z5593,Z2015,Z2015⟩,⟨Z2789,(R Z6776 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z386,(R Z4188 u78 78),Z386,Z386⟩,⟨(R Z1383 u28 28),(R Z5118 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2102,Z5704,Z2102,Z2102⟩,⟨(R u107 Z3041 107),Z6976,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4509,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,(R (R Z5228 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z5840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z907 u20 20),Z4863,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1864,(R (R Z5532 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6372,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1216,Z5014,Z1216,Z1216⟩,⟨Z2048,Z5611,Z2048,Z2048⟩,⟨(R Z2837 u87 87),Z6824,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z403,Z4319,Z403,Z403⟩,⟨(R u92 (R u84 Z1444 84) 92),(R Z5137 u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R Z2205 u122 122),Z5727,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨(R u92 Z3098 92),Z7041,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z603 92),Z4578,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1621,Z5248,Z1621,Z1621⟩,⟨(R u45 Z2331 45),Z6005,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3436,(R Z7321 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7398,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4720,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1742,(R (R Z5422 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u128 Z2481 128),(R Z6106 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u84 Z177 84),Z3756,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4920 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u109 Z1918 109),(R (R Z5558 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2673 84),Z6662,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨Z1286,(R Z5064 u78 78),Z1286,Z1286⟩,⟨Z2068,Z5647,Z2068,Z2068⟩,⟨(R u128 (R u118 Z2877 118) 128),(R Z6918 u16 16),(R u128 (R u118 Z2877 118) 128),(R u128 (R u118 Z2877 118) 128)⟩⟩,⟨⟨Z480,(R (R Z4392 u23 23) u87 87),Z480,Z480⟩,⟨(R u30 Z1475 30),(R Z5160 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2236 107),Z5760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3297 128),Z7113,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7471,(R u1 Z39 1)⟩,⟨Z775,(R (R Z4813 u23 23) u87 87),Z775,Z775⟩,⟨Z1781,Z5458,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6244 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R (R Z4972 u23 23) u87 87),Z1076,Z1076⟩,⟨(R u118 Z1972 118),(R (R Z5577 u23 23) u87 87),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6745,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z369,(R Z4152 u78 78),Z369,Z369⟩,⟨Z1316,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1316,Z1316⟩,⟨Z2089,Z5671,Z2089,Z2089⟩,⟨Z2970,Z6951,Z2970,Z2970⟩⟩,⟨⟨(R Z511 u78 78),Z4426,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1530 30),(R Z5184 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2269 107),Z5779,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3325,Z7190,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7667,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4834,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1840,(R (R Z5518 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6284 u16 16),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨(R u30 Z1109 30),Z4992,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2021,Z5598,Z2021,Z2021⟩,⟨Z2804,Z6781,Z2804,Z2804⟩⟩,⟨⟨Z390,(R (R Z4200 u23 23) u87 87),Z390,Z390⟩,⟨(R u92 Z1388 92),(R Z5123 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5710,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3047,(R Z6990 u122 122),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z558 107),Z4554,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1585,(R (R Z5232 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2308 45),Z5856,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,(R Z7295 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z139,Z139⟩,⟨(R u84 Z923 84),Z4878,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1874,(R (R Z5537 u23 23) u87 87),Z1874,Z1874⟩,⟨(R u113 Z2613 113),Z6418,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1223 u20 20) u23 23),Z5020,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2052,Z5616,Z2052,Z2052⟩,⟨Z2847,Z6863,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4370 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u84 Z1448 84) 92),(R Z5142 u78 78),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨(R u43 Z2214 43),Z5734,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3127 u62 62),(R Z7056 u16 16),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R u92 Z610 92),Z4600,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1627 30),Z5258,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2338 45),Z6034,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R Z7335 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7415,(R u65 Z26 65)⟩,⟨(R Z748 u16 16),Z4746,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R (R Z5426 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z6140,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3761,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1028 84),(R (R Z4952 u23 23) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1931 109),(R (R Z5562 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2692 49),Z6718,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4108,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1293,(R Z5069 u78 78),Z1293,Z1293⟩,⟨Z2076,Z5655,Z2076,Z2076⟩,⟨(R u128 (R u118 Z2881 118) 128),(R Z6926 u16 16),(R u128 (R u118 Z2881 118) 128),(R u128 (R u118 Z2881 118) 128)⟩⟩,⟨⟨Z488,(R (R Z4402 u23 23) u87 87),Z488,Z488⟩,⟨Z1509,(R Z5166 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2240 107),Z5764,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7149,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,Z7570,(R u1 Z43 1)⟩,⟨Z810,(R (R Z4817 u23 23) u87 87),Z810,Z810⟩,⟨(R u43 Z1792 43),Z5495,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),(R Z6249 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),(R (R Z4976 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u118 Z1981 118),(R (R Z5583 u23 23) u87 87),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6761,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4168 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1326 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2093,Z5686,Z2093,Z2093⟩,⟨(R u43 Z3005 43),Z6963,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z521 43),Z4460,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1540 30),(R Z5191 u78 78),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u107 Z2273 107),Z5787,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z7215,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R Z7676 u122 122),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4839,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R Z5523 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6304,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1127,Z5004,Z1127,Z1127⟩,⟨Z2032,Z5602,Z2032,Z2032⟩,⟨Z2816,Z6790,Z2816,Z2816⟩⟩,⟨⟨Z395,Z4208,Z395,Z395⟩,⟨(R u92 Z1394 92),(R Z5128 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2174,Z5714,Z2174,Z2174⟩,⟨(R (R Z3074 u28 28) u64 64),Z7016,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4565,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1601,Z5238,Z1601,Z1601⟩,⟨(R u45 Z2312 45),(R Z5965 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3395,(R Z7301 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z152,Z152⟩,⟨(R (R Z958 u20 20) u23 23),Z4894,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1879,(R (R Z5542 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2626,Z6438,Z2626,Z2626⟩⟩,⟨⟨Z302,Z3984,Z302,Z302⟩,⟨(R u84 Z1239 84),Z5029,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2056,Z5624,Z2056,Z2056⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z6885 u16 16),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4376 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u84 Z1454 84) 92),(R Z5147 u78 78),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u43 Z2223 43),Z5742,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3235 u64 64),(R Z7063 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4636,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1659,Z5269,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6044,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3463,(R (R Z7341 u16 16) u122 122),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R Z7372 u16 16),(R u1 Z11 1)⟩,⟨(R u109 Z657 109),Z4684,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1671 128),Z5304,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2435,Z6056,Z2435,Z2435⟩⟩,⟨⟨(R Z165 u20 20),Z3718,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z972 84),(R Z4912 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1888,(R (R Z5547 u23 23) u87 87),Z1888,Z1888⟩,⟨(R Z2651 u20 20),Z6474,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z326 u23 23),Z4010,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1254,Z5048,Z1254,Z1254⟩,⟨Z2061,Z5635,Z2061,Z2061⟩,⟨(R u118 Z2869 118),Z6894,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z460,(R (R Z4381 u23 23) u87 87),Z460,Z460⟩,⟨(R u92 (R u84 Z1459 84) 92),(R Z5152 u78 78),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u107 Z2228 107),Z5749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3246 128),Z7075,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7427,(R u65 Z31 65)⟩,⟨Z755,(R Z4756 u78 78),Z755,Z755⟩,⟨Z1771,Z5432,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3767,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z4963,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1956,(R (R Z5568 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6728,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z356,(R Z4132 u78 78),Z356,Z356⟩,⟨Z1304,(R Z5096 u78 78),Z1304,Z1304⟩,⟨Z2081,Z5663,Z2081,Z2081⟩,⟨(R u49 Z2911 49),Z6933,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z501,(R (R Z4408 u23 23) u87 87),Z501,Z501⟩,⟨(R Z1518 u125 125),(R Z5173 u78 78),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u43 Z2246 43),Z5770,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3315 128),Z7160,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7576 u122 122),(R u65 Z64 65)⟩,⟨Z822,(R (R Z4823 u23 23) u87 87),Z822,Z822⟩,⟨(R u107 Z1818 107),(R (R Z5511 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6269 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R u30 Z1097 30),Z4983,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1996,Z5590,Z1996,Z1996⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6771 u16 16),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z383,(R Z4178 u78 78),Z383,Z383⟩,⟨(R u92 Z1347 92),(R Z5115 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2099,Z5698,Z2099,Z2099⟩,⟨(R u107 Z3033 107),(R Z6969 u122 122),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4500,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1573,(R (R Z5225 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u107 Z2278 107),Z5828,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3357,(R Z7246 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7820,(R u65 Z115 65)⟩,⟨(R Z904 u20 20),Z4859,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1859,(R (R Z5528 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6332,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨(R Z1142 u94 94),Z5011,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨Z2834,Z6813,Z2834,Z2834⟩⟩,⟨⟨Z400,Z4236,Z400,Z400⟩,⟨(R u92 (R u84 Z1441 84) 92),(R Z5133 u78 78),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R (R Z2202 u110 110) u122 122),Z5721,(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,⟨(R u128 (R u92 Z3085 92) 128),(R Z7025 u122 122),(R u128 (R u92 Z3085 92) 128),(R u128 (R u92 Z3085 92) 128)⟩⟩,⟨⟨(R u92 Z594 92),Z4572,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1617,Z5244,Z1617,Z1617⟩,⟨(R u109 Z2326 109),Z5982,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,(R Z7314 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z7385 u16 16),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z4700,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5419 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z173 84),Z3733,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1018 84),(R Z4916 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1899 45),(R (R Z5553 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2664 84),Z6610,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,⟨Z1279,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1279,Z1279⟩,⟨Z2065,Z5642,Z2065,Z2065⟩,⟨(R u128 Z2874 128),Z6905,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z472,(R (R Z4385 u23 23) u87 87),Z472,Z472⟩,⟨(R u30 Z1468 30),(R Z5157 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2233 107),Z5755,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7104,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7432 u122 122),(R u1 Z36 1)⟩,⟨Z772,(R (R Z4770 u23 23) u87 87),Z772,Z772⟩,⟨Z1778,Z5438,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6238 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1064 u23 23),(R (R Z4969 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1967 u54 54),(R (R Z5573 u23 23) u87 87),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u113 Z2726 113),Z6736,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,(R Z4142 u78 78),Z363,Z363⟩,⟨(R u30 Z1312 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2086,Z5667,Z2086,Z2086⟩,⟨Z2960,Z6940,Z2960,Z2960⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4420 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1524 30),(R Z5180 u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2250 43),Z5775,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,(R Z7182 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,Z7637,(R u65 Z68 65)⟩,⟨(R Z827 u78 78),Z4828,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1833,(R (R Z5515 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6274 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨(R u30 Z1103 30),Z4988,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2017,Z5594,Z2017,Z2017⟩,⟨Z2790,(R (R Z6777 u16 16) u122 122),Z2790,Z2790⟩⟩,⟨⟨Z387,(R (R Z4197 u23 23) u87 87),Z387,Z387⟩,⟨(R Z1384 u28 28),(R Z5119 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5706,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z6977,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4512,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1579,(R (R Z5229 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2301 45),Z5843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7290 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4864,Z908,Z908⟩,⟨Z1866,(R (R Z5533 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6402,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1217,Z5015,Z1217,Z1217⟩,⟨Z2049,Z5612,Z2049,Z2049⟩,⟨(R Z2838 u87 87),Z6826,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z404,Z4320,Z404,Z404⟩,⟨(R u92 Z1445 92),(R Z5138 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R Z2206 u110 110) u122 122),Z5728,(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,⟨(R u45 Z3117 45),Z7047,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u92 Z605 92),Z4588,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1622 u87 87),Z5252,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2333 45),Z6006,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R Z7324 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7399,(R u65 Z23 65)⟩,⟨Z724,(R (R Z4737 u23 23) u87 87),Z724,Z724⟩,⟨Z1743,(R (R Z5423 u23 23) u87 87),Z1743,Z1743⟩,⟨(R Z2483 u110 110),(R Z6108 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z178,Z3758,Z178,Z178⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4923 u23 23) u87 87),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u109 Z1924 109),(R (R Z5559 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2674 84),Z6713,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4068 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1287,(R Z5065 u78 78),Z1287,Z1287⟩,⟨Z2069,Z5649,Z2069,Z2069⟩,⟨(R u118 Z2878 118),(R Z6919 u16 16),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z483,(R (R Z4396 u23 23) u87 87),Z483,Z483⟩,⟨Z1503,(R Z5161 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z5761,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7116 u122 122),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7474,(R u1 Z40 1)⟩,⟨Z776,(R (R Z4814 u23 23) u87 87),Z776,Z776⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6245 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,(R (R Z4973 u23 23) u87 87),Z1077,Z1077⟩,⟨(R u118 Z1975 118),(R (R Z5578 u23 23) u87 87),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2771 118) 126),(R Z6746 u122 122),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z372,(R Z4154 u78 78),Z372,Z372⟩,⟨Z1317,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1317,Z1317⟩,⟨Z2090,Z5677,Z2090,Z2090⟩,⟨(R Z2971 u62 62),Z6952,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R u30 Z1531 30),(R Z5186 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2270 107),Z5780,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7668,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z4835,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,(R (R Z5520 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6298,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨(R u30 Z1112 30),Z4997,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2022,Z5599,Z2022,Z2022⟩,⟨(R Z2809 u23 23),Z6785,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z391,Z4202,Z391,Z391⟩,⟨(R u92 Z1389 92),(R Z5124 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5711,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,Z7009,Z3052,Z3052⟩⟩,⟨⟨Z559,Z4556,Z559,Z559⟩,⟨Z1588,(R (R Z5234 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z5857,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3388,(R Z7296 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z141,Z141⟩,⟨Z934,Z4879,Z934,Z934⟩,⟨Z1875,(R (R Z5538 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z6422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1224 u20 20) u23 23),Z5024,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2053,Z5618,Z2053,Z2053⟩,⟨Z2850,Z6869,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4371 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 Z1449 92),(R Z5143 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2216 43),Z5735,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3211,(R Z7060 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z613,Z4608,Z613,Z613⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5263,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3454,(R Z7336 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7417,(R u65 Z27 65)⟩,⟨(R Z749 u16 16),Z4747,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R (R Z5427 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z6172 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3762,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4955,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u109 Z1936 109),(R (R Z5563 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2693 49),Z6719,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u87 87),Z4110,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1296,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1296,Z1296⟩,⟨Z2077,Z5657,Z2077,Z2077⟩,⟨(R u118 Z2882 118),(R Z6927 u16 16),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z489,(R (R Z4403 u23 23) u87 87),Z489,Z489⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5167 u78 78),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u107 Z2241 107),Z5765,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7152,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,Z7571,(R u1 Z44 1)⟩,⟨Z811,(R (R Z4818 u23 23) u87 87),Z811,Z811⟩,⟨(R u43 Z1793 43),Z5499,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2519 113),(R Z6261 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R (R Z4978 u23 23) u87 87),Z1093,Z1093⟩,⟨Z1982,(R (R Z5585 u23 23) u87 87),Z1982,Z1982⟩,⟨(R u126 (R u118 Z2775 118) 126),(R Z6764 u16 16),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4170 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1327,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨Z2094,Z5690,Z2094,Z2094⟩,⟨(R u43 Z3009 43),Z6964,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4474,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R Z5208 u23 23) u87 87),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2274 107),Z5802,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,Z7224,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,Z7679,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4844,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R (R Z5524 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6320,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z271,Z3862,Z271,Z271⟩,⟨(R u118 Z1128 118),Z5006,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2035,Z5603,Z2035,Z2035⟩,⟨Z2819,Z6800,Z2819,Z2819⟩⟩,⟨⟨Z396,Z4216,Z396,Z396⟩,⟨(R u92 Z1395 92),(R Z5129 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2175,Z5716,Z2175,Z2175⟩,⟨(R (R Z3075 u28 28) u64 64),Z7019,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4566,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1604,Z5239,Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R Z5966 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3399,(R Z7304 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨(R (R Z959 u20 20) u23 23),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1884,(R (R Z5543 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2628,(R Z6442 u122 122),Z2628,Z2628⟩⟩,⟨⟨Z304,(R (R Z3993 u23 23) u87 87),Z304,Z304⟩,⟨(R u84 Z1240 84),Z5032,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2057,Z5628,Z2057,Z2057⟩,⟨(R Z2865 u64 64),Z6886,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4377 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1455 92),(R Z5148 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2224 43),Z5743,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3236 u64 64),(R Z7065 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4640,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 Z1660 128),Z5271,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6046,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3464,(R Z7345 u16 16),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31483 ok31483)
