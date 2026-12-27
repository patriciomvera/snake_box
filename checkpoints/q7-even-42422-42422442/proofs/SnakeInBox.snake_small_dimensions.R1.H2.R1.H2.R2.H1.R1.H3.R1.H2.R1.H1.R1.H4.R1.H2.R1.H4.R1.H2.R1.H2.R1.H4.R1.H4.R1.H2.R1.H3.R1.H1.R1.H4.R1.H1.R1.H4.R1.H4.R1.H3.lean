import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s19017 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (node (lf 7010591510958326464662) (lf 104465953177656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 137453853360330) (lf 17249067261)) (node (node (lf 1171471) (lf 109964048269376) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 1153022671488221232) (lf 17114325151) (lf 17114325151)) (lf 1892455) (lf 3440961)) (node (node (lf 352291) (lf 9127583752) (lf 352291) (lf 352291)) (lf 13893214411) (lf 132507192058063) (lf 3416479)) (node (node (lf 3959775243) (lf 107761669537806) (lf 3959775243) (lf 3959775243)) (lf 1080987069898670280) (lf 2023655) (lf 14228676692))) (node (node (node (lf 7158066364012550996100) (lf 109961766567966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106115288604825) (lf 134155988795496) (lf 106115288604825) (lf 106115288604825)) (lf 12986944728738600517712) (lf 3195139)) (node (node (lf 3422724115) (lf 131955086458956) (lf 3422724115) (lf 3422724115)) (lf 1153027620231119024) (lf 16175145191) (lf 3408207)) (node (node (lf 10847144912192639614982) (lf 14966882372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14027432133) (lf 62129722499121) (lf 878301993096364056)) (node (node (lf 16040583345) (lf 15838576660) (lf 16040583345) (lf 16040583345)) (lf 729159) (lf 1153056760913526968) (lf 1080971125167358006))) (node (node (node (lf 2617368583) (lf 9371810767442782191646) (lf 2617368583) (lf 2617368583)) (node (lf 1581243) (lf 8707655926492527198244) (lf 1581243) (lf 1581243)) (lf 1876131) (lf 3375385)) (node (node (lf 10671546515) (lf 139654083887216) (lf 10671546515) (lf 10671546515)) (lf 8412634141899923931268) (lf 15906726091) (lf 3514795)) (node (node (lf 57727112241161) (lf 140752455188542) (lf 57727112241161) (lf 57727112241161)) (lf 8781650092016033906830) (lf 141303419117745) (lf 954870333990141982)) (node (node (lf 925745) (lf 93469628776486) (lf 925745) (lf 925745)) (lf 1728663) (lf 17114816755) (lf 1135012670153392192))) (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (node (lf 140200686117051) (lf 6567833617236861780010) (lf 140200686117051) (lf 140200686117051)) (lf 7852630117) (lf 3424553)) (node (node (lf 972878684850667656) (lf 9298059838636526469184) (lf 972878684850667656) (lf 972878684850667656)) (lf 99135164195684672269221896) (lf 139104396091597) (lf 3408241)) (node (node (lf 128104984289447) (lf 17180983304) (lf 128104984289447) (lf 128104984289447)) (lf 62128917192777) (lf 13724936101522781798484) (lf 1144021519011135528)) (node (node (lf 1089973376620322978) (lf 129753781469226) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 14564368537) (lf 16980549869) (lf 1135023667417153620)))) (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 130854232637496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241820749) (lf 17249067233)) (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (node (lf 1441187619047669808) (lf 1153035865627951152) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040927463) (lf 3547567)) (node (node (lf 1400995) (lf 11006533668) (lf 1400995) (lf 1400995)) (lf 8634004080183119200394) (lf 16175194319) (lf 3383707)) (node (node (lf 1053944578863022218) (lf 130851414065166) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1728707) (lf 16577781943) (lf 16107724912))) (node (node (node (lf 2483200005) (lf 123155906297886) (lf 2483200005) (lf 2483200005)) (node (lf 864792845495894168) (lf 17181818990) (lf 864792845495894168) (lf 864792845495894168)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 1243006692703223812) (lf 123159127523406) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1630403) (lf 15638241481) (lf 3473749)) (node (node (lf 15503515783) (lf 2097363) (lf 15503515783) (lf 15503515783)) (lf 61028331806735) (lf 13577312605488242360368) (lf 954870333587488792)) (node (node (lf 16040583335) (lf 93469494558756) (lf 16040583335) (lf 16040583335)) (lf 679959) (lf 1153055660596461752) (lf 900827140340645946))) (node (node (node (lf 13355786375) (lf 109962437656616) (lf 13355786375) (lf 13355786375)) (node (lf 1564735) (lf 8707691955289546227748) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3408159)) (node (node (lf 12282159239) (lf 9371783759039157452854) (lf 12282159239) (lf 12282159239)) (lf 5302198343) (lf 16846250155) (lf 3228003)) (node (node (lf 31338833158153) (lf 9126969352) (lf 31338833158153) (lf 31338833158153)) (lf 5436465229) (lf 1990771) (lf 1135014319085289502)) (node (node (lf 7583834161) (lf 107763280150566) (lf 7583834161) (lf 7583834161)) (lf 1630359) (lf 16846250171) (lf 927851487487967304))) (node (node (node (lf 7379454317793297612932) (lf 123157516910646) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953575583) (lf 7010591503803715354666) (lf 12953575583) (lf 12953575583)) (lf 7852564517) (lf 3391789)) (node (node (lf 1302559) (lf 7822347334334842257472) (lf 1302559) (lf 1302559)) (lf 114912455614601) (lf 1135039063399416012) (lf 3424627)) (node (node (lf 97318121808009) (lf 1153018270757289992) (lf 97318121808009) (lf 97318121808009)) (lf 123709085573325) (lf 139104664576213) (lf 13087719478)) (node (node (lf 1499191) (lf 97868346441776) (lf 1499191) (lf 1499191)) (lf 1777865) (lf 14093884496544902529118) (lf 1144037463741677664)))) (node (node (node (node (lf 1204359) (lf 9371810764144247308312) (lf 1204359) (lf 1204359)) (node (lf 35737953558553) (lf 17181425726) (lf 35737953558553) (lf 35737953558553)) (lf 778319) (lf 17249050865)) (node (node (lf 5435940873) (lf 113263120072776) (lf 5435940873) (lf 5435940873)) (node (lf 1441187619047669808) (lf 7674701319752812838968) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1908841) (lf 3293509)) (node (node (lf 92370051022980) (lf 14161362986) (lf 92370051022980) (lf 92370051022980)) (lf 59929625468997) (lf 9372026984762366017742) (lf 3506559)) (node (node (lf 7315267621) (lf 7010591488410552565774) (lf 7315267621) (lf 7315267621)) (lf 64327135043605) (lf 17248985321) (lf 17047249022))) (node (node (node (lf 11074084997) (lf 6863008537417445982238) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532957909018) (lf 1153012775078117412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140752589668568) (lf 3375377)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 55531042054213) (lf 132506789159081) (lf 3391835)) (node (node (lf 26940786663461) (lf 1071972720797663268) (lf 26940786663461) (lf 26940786663461)) (lf 100949364644900102929465358) (lf 141303419363505) (lf 1144021517937393688)) (node (node (lf 1071961176731336846) (lf 104464611000356) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 974871) (lf 8389615723) (lf 1080971125435793466))) (node (node (node (lf 2751668233) (lf 131952670539816) (lf 2751668233) (lf 2751668233)) (node (lf 35738356211743) (lf 7674728330355460833316) (lf 35738356211743) (lf 35738356211743)) (lf 1990819) (lf 3522847)) (node (node (lf 31337759285257) (lf 9298077847537477845046) (lf 31337759285257) (lf 31337759285257)) (lf 8486430125394151096454) (lf 68727060930637) (lf 3228009)) (node (node (lf 57728186064937) (lf 96766150443016) (lf 57728186064937) (lf 57728186064937)) (lf 6510223439) (lf 16443662515) (lf 878301994170105896)) (node (node (lf 132504104607913) (lf 17181229094) (lf 132504104607913) (lf 132504104607913)) (lf 5973385289) (lf 1711436586065756252) (lf 1135017070347386952))) (node (node (node (lf 1171595) (lf 105565599039546) (lf 1171595) (lf 1171595)) (node (lf 105015911309471) (lf 1153025969620500522) (lf 105015911309471) (lf 105015911309471)) (lf 15638241477) (lf 3227955)) (node (node (lf 10551960982613777367054) (lf 9372081002112122585152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 119311039013001) (lf 69826572574799) (lf 3309941)) (node (node (lf 128104447385737) (lf 1153025967338799112) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353743) (lf 139104664461525) (lf 12886237248)) (node (node (lf 34638441930791) (lf 127555160834096) (lf 34638441930791) (lf 34638441930791)) (lf 1007709) (lf 115457101795695841518534718) (lf 86871619387416)))) (node (node (node (node (lf 1335435) (lf 92369580261406) (lf 1335435) (lf 1335435)) (node (lf 12953526455) (lf 130855037943876) (lf 12953526455) (lf 12953526455)) (lf 1827023) (lf 17248952513)) (node (node (lf 149538950479886) (lf 138551887888456) (lf 149538950479886) (lf 149538950479886)) (node (lf 17248559295) (lf 1153029269497610302) (lf 17248559295) (lf 17248559295)) (lf 108807456308923179341512744) (lf 3457357)) (node (node (lf 1368103) (lf 14161428530) (lf 1368103) (lf 1368103)) (lf 130306155323595) (lf 62129856913457) (lf 878288798956634136)) (node (node (lf 12819243175) (lf 11408850964) (lf 12819243175) (lf 12819243175)) (lf 118761551708356) (lf 17248886969) (lf 918841538581725238))) (node (node (node (lf 13221798021) (lf 7084387480700872769566) (lf 13221798021) (lf 13221798021)) (node (lf 12550824107) (lf 6567833613938326896676) (lf 12550824107) (lf 12550824107)) (lf 1892581) (lf 3522833)) (node (node (lf 10268893331) (lf 131956428636256) (lf 10268893331) (lf 10268893331)) (lf 117111747322053) (lf 7315742763) (lf 3408225)) (node (node (lf 31339370061863) (lf 950367286265937982) (lf 31339370061863) (lf 31339370061863)) (lf 8781650092566125297862) (lf 141303419347153) (lf 819744752982736926)) (node (node (lf 401449) (lf 129753378816036) (lf 401449) (lf 401449)) (lf 1777863) (lf 17114833147) (lf 954870336271843392))) (node (node (node (lf 92919001325703) (lf 8855301938875533361192) (lf 92919001325703) (lf 92919001325703)) (node (lf 69823216705591) (lf 1153018272770555942) (lf 69823216705591) (lf 69823216705591)) (lf 7315726437) (lf 3326245)) (node (node (lf 119309428007049) (lf 9371810782835944980538) (lf 119309428007049) (lf 119309428007049)) (lf 44535120437257) (lf 8389501005) (lf 3162479)) (node (node (lf 101716168335525) (lf 127552476479496) (lf 101716168335525) (lf 101716168335525)) (lf 5436448841) (lf 68727329415253) (lf 918841537642201128)) (node (node (lf 11289920813158002606098) (lf 104465013653546) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 5973286937) (lf 16980599029) (lf 1144026468625399884))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (node (lf 140200551866527) (lf 8707664940288851722288) (lf 140200551866527) (lf 140200551866527)) (lf 15906676901) (lf 3391803)) (node (node (lf 122058542669966) (lf 8855365009061525962828) (lf 122058542669966) (lf 122058542669966)) (lf 8560262138234951729288) (lf 140203907735787) (lf 3187075)) (node (node (lf 8560118009301034123428) (lf 91268994875406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 132506252353737) (lf 8523800679) (lf 13691543628)) (node (node (lf 101717107957911) (lf 17181311024) (lf 101717107957911) (lf 101717107957911)) (lf 1007643) (lf 9445881521099733975230) (lf 102264782405656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116558433779736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925158) (lf 107764488110136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321749) (lf 141304359002353)) (node (node (lf 5301854223) (lf 112163071557696) (lf 5301854223) (lf 5301854223)) (node (lf 9371810785588751548574) (lf 8707718983484380266544) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7449944167) (lf 3473729)) (node (node (lf 417827) (lf 9530138638) (lf 417827) (lf 417827)) (lf 15772262603) (lf 16175194343) (lf 3473789)) (node (node (lf 10994736881380117200906) (lf 114358739402766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1080987069898653896) (lf 2023607) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 112160789856286) (lf 1409359877) (lf 1409359877)) (node (lf 12953526441) (lf 130857722298476) (lf 12953526441) (lf 12953526441)) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 12013723795) (lf 138552156323916) (lf 12013723795) (lf 12013723795)) (lf 1597507) (lf 15638257865) (lf 3440975)) (node (node (lf 12282306727) (lf 15839420524) (lf 12282306727) (lf 12282306727)) (lf 15906513101) (lf 62129454063665) (lf 878304192119652376)) (node (node (lf 16040468623) (lf 2097172) (lf 16040468623) (lf 16040468623)) (lf 974937) (lf 1153056760913395896) (lf 1135014320695902262))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (node (lf 2072763) (lf 1153018272636338212) (lf 2072763) (lf 2072763)) (lf 1990887) (lf 3424537)) (node (node (lf 12282159251) (lf 139654889193596) (lf 12282159251) (lf 12282159251)) (lf 8412670170696942895236) (lf 15906726059) (lf 3539297)) (node (node (lf 31339370061861) (lf 1062965524495695952) (lf 31339370061861) (lf 31339370061861)) (lf 1712209) (lf 9445818464107210014928) (lf 1008913529518686238)) (node (node (lf 4362477609) (lf 96768163708966) (lf 4362477609) (lf 4362477609)) (lf 2023647) (lf 17114816747) (lf 1135014321366990912))) (node (node (node (lf 756688309476966532) (lf 112162400469046) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953575607) (lf 6789194546121779052586) (lf 12953575607) (lf 12953575607)) (lf 7315693637) (lf 3162411)) (node (node (lf 972878684850667656) (lf 9371846814931498893376) (lf 972878684850667656) (lf 972878684850667656)) (lf 99135754527527676485877768) (lf 9298240007368016167116) (lf 3457393)) (node (node (lf 128105521160359) (lf 1153011673687425032) (lf 128105521160359) (lf 128105521160359)) (lf 6510223433) (lf 1675407238955302996) (lf 12214255651)) (node (node (lf 1089971177395601554) (lf 130853293113386) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15101272265) (lf 1153060609606975724) (lf 1144030866671910996)))) (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 17181376568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389369941) (lf 17249067201)) (node (node (lf 13892837519) (lf 131954281152576) (lf 13892837519) (lf 13892837519)) (node (lf 1441187619047669808) (lf 8707908134668730171440) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638257831) (lf 3178821)) (node (node (lf 1466531) (lf 14161313828) (lf 1466531) (lf 1466531)) (lf 1679437) (lf 17114718443) (lf 3408255)) (node (node (lf 3288686629) (lf 17181032462) (lf 3288686629) (lf 3288686629)) (lf 1990867) (lf 17249001717) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 6494001601647080685604) (lf 1531963) (lf 1531963)) (lf 141302345441489) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 131955220676686) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1663171) (lf 15638241449) (lf 3359063)) (node (node (lf 127005875298439) (lf 2097375) (lf 127005875298439) (lf 127005875298439)) (lf 61028197523471) (lf 13577312604388730732592) (lf 1008913529116033048)) (node (node (lf 16040386703) (lf 96768029491236) (lf 16040386703) (lf 16040386703)) (lf 778263) (lf 2056315) (lf 918841538850160698))) (node (node (node (lf 11208417415) (lf 113260972589096) (lf 11208417415) (lf 11208417415)) (node (lf 35738356244535) (lf 1153022670682914852) (lf 35738356244535) (lf 35738356244535)) (lf 1925315) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 9298023804341949300790) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6912860231) (lf 15772246187) (lf 3309923)) (node (node (lf 57728185999397) (lf 90169080578056) (lf 57728185999397) (lf 57728185999397)) (lf 53331750412361) (lf 7852679219) (lf 1144021518340046878)) (node (node (lf 12953460905) (lf 129753513033766) (lf 12953460905) (lf 12953460905)) (lf 2023575) (lf 9372081034555501134010) (lf 954873085252239432))) (node (node (node (lf 900812294652502150) (lf 131953610063926) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 17114341567) (lf 8560118005998136262698) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 9298086860234290741312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 128106595147913) (lf 1135037413930598604) (lf 3178869)) (node (node (lf 128104984289445) (lf 1153019370268934152) (lf 128104984289445) (lf 128104984289445)) (lf 132505178595533) (lf 16980549861) (lf 12483584058)) (node (node (lf 34638441930803) (lf 101166881374256) (lf 34638441930803) (lf 34638441930803)) (lf 14564270233) (lf 14093884496544902398014) (lf 1135039060579942512)))) (node (node (node (node (lf 1335431) (lf 7600977376260437671960) (lf 1335431) (lf 1335431)) (node (lf 31339772715033) (lf 114362363281476) (lf 31339772715033) (lf 31339772715033)) (lf 1040479) (lf 17249050849)) (node (node (lf 5436219407) (lf 116561655005256) (lf 5436219407) (lf 5436219407)) (node (lf 175926222979120) (lf 8707718987882426777656) (lf 175926222979120) (lf 175926222979120)) (lf 62129453998121) (lf 3342661)) (node (node (lf 125355601207458) (lf 14966669354) (lf 125355601207458) (lf 125355601207458)) (lf 12249124497688531386436) (lf 1974385) (lf 3539327)) (node (node (lf 164933992316964) (lf 1153025967741452302) (lf 164933992316964) (lf 164933992316964)) (lf 102762974726248130400632900) (lf 17248985273) (lf 878304194132918326))) (node (node (node (lf 13221568645) (lf 7084369466302363254814) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957843482) (lf 6567806592340562624548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 843877) (lf 3408145)) (node (node (lf 2080579607) (lf 131955623329876) (lf 2080579607) (lf 2080579607)) (lf 97926681079912863791333380) (lf 15638012073) (lf 3440987)) (node (node (lf 31338833174565) (lf 950360688256548912) (lf 31338833174565) (lf 31338833174565)) (lf 100949364644900102929432590) (lf 132507191877809) (lf 878294296917508126)) (node (node (lf 1071961176328683662) (lf 107763145932836) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 103367511432038938879508502) (lf 8389615675) (lf 1144021520219095098))) (node (node (node (lf 4899151881) (lf 138549740404776) (lf 4899151881) (lf 4899151881)) (node (lf 69823350956087) (lf 8560172045895129923620) (lf 69823350956087) (lf 69823350956087)) (lf 1597603) (lf 3178789)) (node (node (lf 10330573011789929414664) (lf 9298086854736732602422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1646665) (lf 8389533805) (lf 3309929)) (node (node (lf 57728185999369) (lf 101164197019656) (lf 57728185999369) (lf 57728185999369)) (lf 7583965263) (lf 16846315699) (lf 878304193193394216)) (node (node (lf 131954281685160) (lf 96768432144426) (lf 131954281685160) (lf 131954281685160)) (lf 5973385241) (lf 1711436586065690716) (lf 1144024269602144328))) (node (node (node (lf 1400971) (lf 109963645616186) (lf 1400971) (lf 1400971)) (node (lf 140200551866551) (lf 7674728333653995716650) (lf 140200551866551) (lf 140200551866551)) (lf 15638241445) (lf 3277107)) (node (node (lf 86441664369572064459407374) (lf 7600977402648716738632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 128107132035209) (lf 69826438324303) (lf 3342709)) (node (node (lf 101716705222793) (lf 1153029265873731592) (lf 101716705222793) (lf 101716705222793)) (lf 123709085556937) (lf 1135041812513980628) (lf 12885450816)) (node (node (lf 34638307680295) (lf 129754184122416) (lf 34638307680295) (lf 34638307680295)) (lf 761883) (lf 141304358985975) (lf 7084261376612771282968)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (node (lf 101717107875993) (lf 130855843250256) (lf 101717107875993) (lf 101717107875993)) (lf 2089183) (lf 17248821441)) (node (node (lf 1225023082331226120) (lf 139651399532616) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953526449) (lf 1153035866567475262) (lf 12953526449) (lf 12953526449)) (lf 13282128667113555558440) (lf 3490125)) (node (node (lf 10846928731713944436742) (lf 14966734898) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 14027432139) (lf 62129856716849) (lf 878294296514854936)) (node (node (lf 11879637135) (lf 11811553300) (lf 11879637135) (lf 11879637135)) (lf 134154915848402) (lf 17248755897) (lf 954870335600754742))) (node (node (node (lf 1105927) (lf 9371783745845017919518) (lf 1105927) (lf 1105927)) (node (lf 16845856947) (lf 6789194542823244169252) (lf 16845856947) (lf 16845856947)) (lf 1925349) (lf 3277077)) (node (node (lf 10671562903) (lf 138553498501216) (lf 10671562903) (lf 10671562903)) (lf 125908377215173) (lf 7449960491) (lf 3440993)) (node (node (lf 57727649128487) (lf 1062965523287736382) (lf 57727649128487) (lf 57727649128487)) (lf 8191291231262545068174) (lf 141303419347121) (lf 878301993499017246)) (node (node (lf 7583703081) (lf 130852890460196) (lf 7583703081) (lf 7583703081)) (lf 2023641) (lf 16980599027) (lf 1008913531800387648))) (node (node (node (lf 110511187370119) (lf 9298059825442386935848) (lf 110511187370119) (lf 110511187370119)) (node (lf 69823216705567) (lf 8560118003799113007142) (lf 69823216705567) (lf 69823216705567)) (lf 7852597349) (lf 3162407)) (node (node (lf 101165338640520) (lf 9298059835337991585850) (lf 101165338640520) (lf 101165338640520)) (lf 57730333745221) (lf 110016824881924623630630988) (lf 3244399)) (node (node (lf 92919941079177) (lf 129751499767816) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192781) (lf 68727329300565) (lf 954870334661230632)) (node (node (lf 102816619585683) (lf 107763548586026) (lf 102816619585683) (lf 102816619585683)) (lf 15101272277) (lf 16980599021) (lf 1008922877850550356))) (node (node (node (lf 1679499) (lf 131953878499386) (lf 1679499) (lf 1679499)) (node (lf 12819292319) (lf 7010591507102250238000) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 3350935)) (node (node (lf 999903581552427150) (lf 9372026965513663807564) (lf 999903581552427150) (lf 999903581552427150)) (lf 8560262142083443769480) (lf 132507192090831) (lf 3219847)) (node (node (lf 8560118005452542083208) (lf 93468018163726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1008921229322191048) (lf 8523800631) (lf 13691805772)) (node (node (lf 105015777091751) (lf 127555295051826) (lf 105015777091751) (lf 105015777091751)) (lf 104576584825608356753915930) (lf 9445881521099197104318) (lf 105563317338136))))) (node (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925142) (lf 127555697705016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321741) (lf 141304359002305)) (node (node (lf 10671480971) (lf 113262583201856) (lf 10671480971) (lf 10671480971)) (node (lf 1581121) (lf 1153025970023153712) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 3506497)) (node (node (lf 1351843) (lf 14966439950) (lf 1351843) (lf 1351843)) (lf 13758980235) (lf 140203907735759) (lf 3506557)) (node (node (lf 12550758539) (lf 127552879132686) (lf 12550758539) (lf 12550758539)) (lf 696403) (lf 16577880247) (lf 15033983072))) (node (node (node (lf 2483101701) (lf 113260301500446) (lf 2483101701) (lf 2483101701)) (node (lf 12953526425) (lf 134156257230956) (lf 12953526425) (lf 12953526425)) (lf 1585320401457348696) (lf 3285391)) (node (node (lf 115460667523219) (lf 139651667968076) (lf 115460667523219) (lf 115460667523219)) (lf 565315) (lf 15638257833) (lf 3457359)) (node (node (lf 100616656707719) (lf 15839518828) (lf 100616656707719) (lf 100616656707719)) (lf 15906480325) (lf 13577312605488510992464) (lf 900827138058944536)) (node (node (lf 12819194023) (lf 1044928579017981972) (lf 12819194023) (lf 12819194023)) (lf 729111) (lf 1108019664322756792) (lf 1144021519950659638))) (node (node (node (lf 10134560903) (lf 102265856147496) (lf 10134560903) (lf 10134560903)) (node (lf 2072769) (lf 8707664933691781955620) (lf 2072769) (lf 2072769)) (lf 1892547) (lf 3522841)) (node (node (lf 10671546503) (lf 7084387493895012302902) (lf 10671546503) (lf 10671546503)) (lf 8412670172895966150788) (lf 16846282987) (lf 3162467)) (node (node (lf 26940786647049) (lf 1062972121565462608) (lf 26940786647049) (lf 26940786647049)) (lf 53331750412365) (lf 9445818464107210014896) (lf 1080953531370700830)) (node (node (lf 62126769446953) (lf 97867675353126) (lf 62126769446953) (lf 62126769446953)) (lf 1826967) (lf 17114816699) (lf 1144021520621748288))) (node (node (node (lf 900803497552822404) (lf 113261912113206) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115691372703) (lf 7010555475006696325162) (lf 106115691372703) (lf 106115691372703)) (lf 7315693605) (lf 3244331)) (node (node (lf 118759605084296) (lf 8855355995265201438784) (lf 118759605084296) (lf 118759605084296)) (lf 99135754527527676485861384) (lf 1135039063399416036) (lf 3482023)) (node (node (lf 128104447402121) (lf 1153012773199069192) (lf 128104447402121) (lf 128104447402121)) (lf 7584096337) (lf 16980549875) (lf 12215148598)) (node (node (lf 1089973376418857106) (lf 134151828045866) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1843417) (lf 2089087) (lf 1080987068958376032)))) (node (node (node (node (lf 1597573) (lf 7600923333064909127704) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 129755123646526) (lf 1515577) (lf 1515577)) (lf 8389369933) (lf 141304358904033)) (node (node (lf 927828394254614662) (lf 138551351017536) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 175926223028280) (lf 8707718984583891894322) (lf 175926223028280) (lf 175926223028280)) (lf 16577781927) (lf 3195205)) (node (node (lf 1351717) (lf 11006631972) (lf 1351717) (lf 1351717)) (lf 59928551710789) (lf 17114718439) (lf 3441023)) (node (node (lf 7315267627) (lf 7010510423617259749390) (lf 7315267627) (lf 7315267627)) (lf 1728659) (lf 17249001657) (lf 16913031292))) (node (node (node (lf 4630814725) (lf 138549069316126) (lf 4630814725) (lf 4630814725)) (node (lf 34638576115755) (lf 6789149506826970382372) (lf 34638576115755) (lf 34638576115755)) (lf 1153045214564909264) (lf 3293449)) (node (node (lf 1243039678052057092) (lf 138552290541646) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1613893) (lf 16175145161) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 950373881590972452) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 100949364644900102929465414) (lf 141303419363565) (lf 1080971123154092056)) (node (node (lf 16040583311) (lf 97867541135396) (lf 16040583311) (lf 16040583311)) (lf 974919) (lf 8523849851) (lf 1008913531397734458))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (node (lf 35738356244511) (lf 8707718976887310499876) (lf 35738356244511) (lf 35738356244511)) (lf 1925283) (lf 3473695)) (node (node (lf 1253401) (lf 9371810780636921724982) (lf 1253401) (lf 1253401)) (lf 13893181639) (lf 9224444023324234301610) (lf 3178857)) (node (node (lf 57727112224777) (lf 91268592222216) (lf 57727112224777) (lf 57727112224777)) (lf 5436465225) (lf 111830139851395719213236274) (lf 11275624488)) (node (node (lf 16174686377) (lf 130853024677926) (lf 16174686377) (lf 16174686377)) (lf 9076798002143725928598) (lf 2072701) (lf 1008916280780783688))) (node (node (node (lf 900812294652502148) (lf 138550679928886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 140200686117023) (lf 8707691958588081111082) (lf 140200686117023) (lf 140200686117023)) (lf 15906709733) (lf 3162419)) (node (node (lf 10551960982613777399830) (lf 9298113881832055013440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912455598217) (lf 1135039063399366860) (lf 3195253)) (node (node (lf 101716168319113) (lf 1153022668803866632) (lf 101716168319113) (lf 101716168319113)) (lf 123709085573321) (lf 16980549845) (lf 13087752250)) (node (node (lf 31339772796967) (lf 107763951239216) (lf 31339772796967) (lf 31339772796967)) (lf 1777817) (lf 14093884496544365527102) (lf 1144046259834699888)))) (node (node (node (node (lf 1597575) (lf 8855355973274968883224) (lf 1597575) (lf 1597575)) (node (lf 35737953443865) (lf 127556503011396) (lf 35737953443865) (lf 35737953443865)) (lf 778271) (lf 17249050817)) (node (node (lf 5436219401) (lf 123158724870216) (lf 5436219401) (lf 5436219401)) (node (lf 12953575609) (lf 1153025970560024632) (lf 12953575609) (lf 12953575609)) (lf 13282160193960349040712) (lf 3424585)) (node (node (lf 1026913085091496068) (lf 14161412144) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 12249124504285802504266) (lf 62129856946281) (lf 107212584542232)) (node (node (lf 11879669927) (lf 11006148628) (lf 11879669927) (lf 11879669927)) (lf 134704738771141) (lf 16443580633) (lf 878307492667850806))) (node (node (node (lf 1351813) (lf 9297978755151535980574) (lf 1351813) (lf 1351813)) (node (lf 12819325099) (lf 6789167521225479897124) (lf 12819325099) (lf 12819325099)) (lf 942183) (lf 3457297)) (node (node (lf 3691192343) (lf 138552693194836) (lf 3691192343) (lf 3691192343)) (lf 97926681115941660810297348) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 22542605918217) (lf 1062965522348212272) (lf 22542605918217) (lf 22542605918217)) (lf 100949364644899552838074382) (lf 141303419347177) (lf 10940039198)) (node (node (lf 1450033) (lf 114360215797796) (lf 1450033) (lf 1450033)) (lf 1777875) (lf 8523833459) (lf 900827140743299136))) (node (node (node (lf 4899282953) (lf 139649252048936) (lf 4899282953) (lf 4899282953)) (node (lf 69823350956063) (lf 6789194543922755797030) (lf 69823350956063) (lf 69823350956063)) (lf 8929278100447367282850) (lf 3260709)) (node (node (lf 10330573028832560988168) (lf 9298113876334496874550) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 57729259987013) (lf 7584194637) (lf 3342697)) (node (node (lf 89462576903014139050622984) (lf 107761266884616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 53331750395977) (lf 9224480056519836713138) (lf 878307491728326696)) (node (node (lf 1466419) (lf 97867943788586) (lf 1466419) (lf 1466419)) (lf 6510288969) (lf 1711436585663037532) (lf 927853686511222860))) (node (node (node (lf 1663115) (lf 113262180548666) (lf 1663115) (lf 1663115)) (node (lf 12819325087) (lf 8560172049193664806954) (lf 12819325087) (lf 12819325087)) (lf 16443613413) (lf 3326259)) (node (node (lf 122056462221454) (lf 8855355999663247949896) (lf 122056462221454) (lf 122056462221454)) (lf 128107668906121) (lf 13503584177088541573222) (lf 3252619)) (node (node (lf 128105521225897) (lf 1153035862943596552) (lf 128105521225897) (lf 128105521225897)) (lf 132505178579145) (lf 2023543) (lf 13087801408)) (node (node (lf 105015777091763) (lf 130853695766576) (lf 105015777091763) (lf 105015777091763)) (lf 1007691) (lf 140204578889919) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (node (lf 12416639145) (lf 129757942218856) (lf 12416639145) (lf 12416639145)) (lf 1826975) (lf 9482770506746634698944)) (node (node (lf 149538950479880) (lf 116561923440716) (lf 149538950479880) (lf 149538950479880)) (node (lf 17248559289) (lf 1153051259730493502) (lf 17248559289) (lf 17248559289)) (lf 13282160193960348811304) (lf 3539277)) (node (node (lf 10847144912192706764834) (lf 14161477688) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 13758980293) (lf 62129722695761) (lf 10939990040)) (node (node (lf 16040468647) (lf 13153894420) (lf 16040468647) (lf 16040468647)) (lf 134154714497220) (lf 15638143161) (lf 1008913531129298998))) (node (node (node (lf 1006706695) (lf 8855301933377975222302) (lf 1006706695) (lf 1006706695)) (node (lf 16845856939) (lf 7010555471708161441828) (lf 16845856939) (lf 16845856939)) (lf 1990885) (lf 3293461)) (node (node (lf 10268893319) (lf 139653010145376) (lf 10268893319) (lf 10268893319)) (lf 125908377247941) (lf 16040960235) (lf 3473761)) (node (node (lf 31338833174537) (lf 1098994320306765886) (lf 31338833174537) (lf 31338833174537)) (lf 8781650092566125297806) (lf 141303419314353) (lf 878307491057238046)) (node (node (lf 532529) (lf 134151425392676) (lf 532529) (lf 532529)) (lf 1777815) (lf 16980599019) (lf 1080969474624847936))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (node (lf 69823216672799) (lf 1153022670817132582) (lf 69823216672799) (lf 69823216672799)) (lf 7047258181) (lf 3211559)) (node (node (lf 118757524684936) (lf 9298086856935755857978) (lf 118757524684936) (lf 118757524684936)) (lf 57729259970569) (lf 139104396091627) (lf 3285391)) (node (node (lf 101716705222823) (lf 130851011411976) (lf 101716705222823) (lf 101716705222823)) (lf 6510223437) (lf 1675407238955417700) (lf 1008913530189774888)) (node (node (lf 133603213631667) (lf 114360618450986) (lf 133603213631667) (lf 133603213631667)) (lf 14564368585) (lf 17249050869) (lf 1080980469741125716))) (node (node (node (lf 1679493) (lf 138550948364346) (lf 1679493) (lf 1679493)) (node (lf 17114325175) (lf 8560118009296671146032) (lf 17114325175) (lf 17114325175)) (lf 16443547813) (lf 3375425)) (node (node (lf 303139) (lf 9372081028500401651824) (lf 303139) (lf 303139)) (lf 1663051) (lf 16175194347) (lf 3375485)) (node (node (lf 8560118009301034123400) (lf 97866064740366) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1080978823360118984) (lf 2023667) (lf 13826023502)) (node (node (lf 135802505339063) (lf 129754318340146) (lf 135802505339063) (lf 135802505339063)) (lf 2056403) (lf 9445881518900173848766) (lf 109961363914776))))) (node (node (node (node (node (lf 1138821) (lf 131951596797976) (lf 1138821) (lf 1138821)) (node (lf 9076626847213796245654) (lf 129754720993336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389402717) (lf 17249067249)) (node (node (lf 10671480967) (lf 116561118134336) (lf 10671480967) (lf 10671480967)) (node (lf 35738356228145) (lf 8707746005082144538672) (lf 35738356228145) (lf 35738356228145)) (lf 7449927751) (lf 3522881)) (node (node (lf 1368227) (lf 116011227922452) (lf 1368227) (lf 1368227)) (lf 15772278987) (lf 17114734831) (lf 3359103)) (node (node (lf 15772115115) (lf 129751902421006) (lf 15772115115) (lf 15772115115)) (lf 1745107) (lf 17114783927) (lf 16107462768))) (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (node (lf 12416524441) (lf 17181802604) (lf 12416524441) (lf 12416524441)) (lf 1585320401457348688) (lf 3318163)) (node (node (lf 46730922074131) (lf 116562057658446) (lf 46730922074131) (lf 46730922074131)) (lf 1614019) (lf 16175145189) (lf 3539279)) (node (node (lf 15503646887) (lf 15973736558) (lf 15503646887) (lf 15503646887)) (lf 1062963875027697860) (lf 13577312605488510795824) (lf 918841536568459288)) (node (node (lf 16040419495) (lf 91270471270436) (lf 16040419495) (lf 16040419495)) (lf 680007) (lf 1153056760108089528) (lf 878307492936286266))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (node (lf 16913006778) (lf 8560118002699601379364) (lf 16913006778) (lf 16913006778)) (lf 1892515) (lf 3359007)) (node (node (lf 12282224791) (lf 9297996782744185028662) (lf 12282224791) (lf 12282224791)) (lf 1630279) (lf 16040943819) (lf 3195235)) (node (node (lf 57727649128485) (lf 78074452492296) (lf 57727649128485) (lf 57727649128485)) (lf 62127843434573) (lf 8892402629997261095088) (lf 1080971123556745246)) (node (node (lf 7583703081) (lf 101166210285606) (lf 7583703081) (lf 7583703081)) (lf 2023623) (lf 16846315707) (lf 918844288233209928))) (node (node (node (lf 900812293645844612) (lf 116560447045686) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 140200686117047) (lf 8707664936990316838954) (lf 140200686117047) (lf 140200686117047)) (lf 7852564549) (lf 3260715)) (node (node (lf 3959676955) (lf 9298077853035035983936) (lf 3959676955) (lf 3959676955)) (lf 110514274869385) (lf 1080994218402152652) (lf 3506545)) (node (node (lf 101716705222821) (lf 8707655911099364409352) (lf 101716705222821) (lf 101716705222821)) (lf 114912858317001) (lf 16443662549) (lf 12214362166)) (node (node (lf 8929061901273685835922) (lf 17181261866) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15101272217) (lf 69826975227967) (lf 1135030264486920288)))) (node (node (node (node (lf 1138823) (lf 9298023787849274884120) (lf 1138823) (lf 1138823)) (node (lf 35737953558569) (lf 130854635290686) (lf 35737953558569) (lf 35737953558569)) (lf 794719) (lf 141304358904001)) (node (node (lf 3288457225) (lf 139650862661696) (lf 3288457225) (lf 3288457225)) (node (lf 175926223028272) (lf 1153035865762168882) (lf 175926223028272) (lf 175926223028272)) (lf 15503777959) (lf 3260741)) (node (node (lf 10773348921001831055364) (lf 14966620196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 59928820162629) (lf 17114718415) (lf 3473791)) (node (node (lf 7315218469) (lf 8707655914397899292686) (lf 7315218469) (lf 7315218469)) (lf 1744981) (lf 16577798329) (lf 17046986878))) (node (node (node (lf 1122437) (lf 139648580960286) (lf 1122437) (lf 1122437)) (node (lf 34638576050203) (lf 8560036937906308562980) (lf 34638576050203) (lf 34638576050203)) (lf 123709958062288) (lf 3326217)) (node (node (lf 1243039678253408260) (lf 139651802185806) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 46734412161093) (lf 16175145129) (lf 3473751)) (node (node (lf 1384489) (lf 1004417077119418404) (lf 1384489) (lf 1384489)) (lf 100948774286038799349235726) (lf 141303419363537) (lf 1135014318682636312)) (node (node (lf 1071961176731369638) (lf 101166076067876) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 581655) (lf 8389615731) (lf 1080966176089964602))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (node (lf 69823350956091) (lf 1153025969217847332) (lf 69823350956091) (lf 69823350956091)) (lf 1990851) (lf 3490079)) (node (node (lf 31337759301653) (lf 9298059833138968330294) (lf 31337759301653) (lf 31337759301653)) (lf 15503843527) (lf 1941613) (lf 3211625)) (node (node (lf 31339370061833) (lf 93467615510536) (lf 31339370061833) (lf 31339370061833)) (lf 62128917192783) (lf 16846332147) (lf 13087604776)) (node (node (lf 16174817457) (lf 134151559610406) (lf 16174817457) (lf 16174817457)) (lf 6510288981) (lf 1711436586065756268) (lf 1080973874818842696))) (node (node (node (lf 2885804043) (lf 139650191573046) (lf 2885804043) (lf 2885804043)) (node (lf 12819325111) (lf 8707718980185845383210) (lf 12819325111) (lf 12819325111)) (lf 16443580645) (lf 3195187)) (node (node (lf 10551960982613777399822) (lf 9298239982621621616704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128106595131529) (lf 1957999) (lf 3277173)) (node (node (lf 128105521160357) (lf 7674701293364533772296) (lf 128105521160357) (lf 128105521160357)) (lf 132505178595529) (lf 16443547861) (lf 12885426211)) (node (node (lf 31339772796951) (lf 114361021104176) (lf 31339772796951) (lf 31339772796951)) (lf 761931) (lf 14093884494345342271550) (lf 1144052856904466556)))) (node (node (node (node (lf 1204363) (lf 8855364980474223640600) (lf 1204363) (lf 1204363)) (node (lf 106115288719513) (lf 129755526299716) (lf 106115288719513) (lf 106115288719513)) (lf 1843423) (lf 17248952545)) (node (node (lf 149538950201352) (lf 131954818023496) (lf 149538950201352) (lf 149538950201352)) (node (lf 12953575601) (lf 1153035866164822072) (lf 12953575601) (lf 12953575601)) (lf 13282160193960349040680) (lf 3391821)) (node (node (lf 125355399856260) (lf 14966718512) (lf 125355399856260) (lf 125355399856260)) (lf 12249124504285802504260) (lf 62129856946225) (lf 107212987195422)) (node (node (lf 12819243179) (lf 11140382740) (lf 12819243179) (lf 12819243179)) (lf 1098997070630109380) (lf 16443580601) (lf 900827140072210486))) (node (node (node (lf 1613957) (lf 9371765731446508404766) (lf 1613957) (lf 1613957)) (node (lf 16845889723) (lf 7010528450110397169700) (lf 16845889723) (lf 16845889723)) (lf 106994141370981130044981282) (lf 3490065)) (node (node (lf 3691241495) (lf 139652204838996) (lf 3691241495) (lf 3691241495)) (lf 97926681115943859833552900) (lf 7449976939) (lf 3375457)) (node (node (lf 57727112241189) (lf 950363986925699122) (lf 57727112241189) (lf 57727112241189)) (lf 114912858300559) (lf 132507057856689) (lf 13087522846)) (node (node (lf 4362477609) (lf 127554355527716) (lf 4362477609) (lf 4362477609)) (lf 1827033) (lf 8523833403) (lf 918841539252813888))) (node (node (node (lf 79791760605869319544422404) (lf 9371783751342576058408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638576148511) (lf 8560081975002093977638) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 3309861)) (node (node (lf 101715094462601) (lf 9298023806540972556346) (lf 101715094462601) (lf 101715094462601)) (lf 57729796874309) (lf 7315693645) (lf 3178861)) (node (node (lf 97318121824421) (lf 114358336749576) (lf 97318121824421) (lf 97318121824421)) (lf 62127843418185) (lf 2007157) (lf 900827139132686376)) (node (node (lf 11289668611578869858322) (lf 101166478721066) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 6510288921) (lf 17249050875) (lf 1135019269370642508))) (node (node (node (lf 11476787339) (lf 116560715481146) (lf 11476787339) (lf 11476787339)) (node (lf 17114325179) (lf 9003056036550084984874) (lf 17114325179) (lf 17114325179)) (lf 15906676933) (lf 3359035)) (node (node (lf 122058542669974) (lf 8855365006862502707272) (lf 122058542669974) (lf 122058542669974)) (lf 8560262142083443769540) (lf 13503521126143666995278) (lf 3449251)) (node (node (lf 128104984289417) (lf 90169483231246) (lf 128104984289417) (lf 128104984289417)) (lf 132506252353741) (lf 8523800691) (lf 13423370312)) (node (node (lf 101717107957927) (lf 134152230699056) (lf 101717107957927) (lf 101717107957927)) (lf 614427) (lf 9445881521099734106334) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (node (lf 12416639129) (lf 130857453863016) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3162371)) (node (node (lf 1204243) (lf 123158993305676) (lf 1204243) (lf 1204243)) (lf 17248559281) (lf 13282160193960214593576) (lf 3359055)) (node (node (lf 10847144904496058220550) (lf 14161576004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15906480331) (lf 62129722695729) (lf 13087473688)) (node (node (lf 12819243151) (lf 15570108436) (lf 12819243151) (lf 12819243151)) (lf 729171) (lf 1153056760913527000) (lf 1080963977066709046))) (node (node (node (lf 2617319431) (lf 9298023791147809767454) (lf 2617319431) (lf 2617319431)) (node (lf 1126004372998078634) (lf 8560081973902582349860) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1876163) (lf 3326229)) (node (node (lf 12282175639) (lf 138554572243056) (lf 12282175639) (lf 12282175639)) (lf 7822338331541218279556) (lf 16846266603) (lf 3490145)) (node (node (lf 57728185999399) (lf 140751649882174) (lf 57728185999399) (lf 57728185999399)) (lf 8781650092566125265038) (lf 132506789224625) (lf 900827138461597726)) (node (node (lf 7583834161) (lf 17181212708) (lf 7583834161) (lf 7583834161)) (lf 2023635) (lf 16980598971) (lf 1080971125838446656))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953575611) (lf 8707718977986822127654) (lf 12953575611) (lf 12953575611)) (lf 7047258149) (lf 3326247)) (node (node (lf 118759605084310) (lf 9298239979323086733370) (lf 118759605084310) (lf 118759605084310)) (lf 57729796874249) (lf 132507057873101) (lf 3375473)) (node (node (lf 97318121824393) (lf 134149546344456) (lf 97318121824393) (lf 97318121824393)) (lf 7583965261) (lf 1675403390463279188) (lf 1135014319756378152)) (node (node (lf 837769598262853778) (lf 127554758180906) (lf 837769598262853778) (lf 837769598262853778)) (lf 1777877) (lf 17249050861) (lf 1080980471888609364))) (node (node (node (lf 13691338884) (lf 139650460008506) (lf 13691338884) (lf 13691338884)) (node (lf 140200551833759) (lf 8707691961886615994416) (lf 140200551833759) (lf 140200551833759)) (lf 15369543845) (lf 3408193)) (node (node (lf 319523) (lf 9127485448) (lf 319523) (lf 319523)) (lf 5302231115) (lf 140203907735783) (lf 3391869)) (node (node (lf 8560118009301034107016) (lf 101164599672846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1080987069898670284) (lf 2089207) (lf 14228414548)) (node (node (lf 135802102669479) (lf 17181327410) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 9408965512754617893054) (lf 112160387203096))))))
set_option maxRecDepth 524288 in
private def p19017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a2b4c5710ad22cda5d7c419059a0f325d6c5e50b5a18742e884ad0aae1692584c41b0afe2c225d5c0c704090dce20b8373085d2ea60e38528974f1c1434dc6c10d352e962ab85a096c7105c5b14ba38afe181c5d0c41b161317145844425881e10925cfc369064d2bc620b8af0973b105405980ec97270d2c5c94af795ee0a422dec67d051d16ee2de85bb08a91a5637b8694971b16e41408b8c8e0f1c2420987070bd52cf630885b9083615fc59e4b9b8b6e104c12c857b0bd52cce5998b99874a0e8c5584b978b06087c2d34b7d882a2df25cac6df0a512e4e16482e287370f7c1cd4b918c022c762bf85a2954f105458e4689882a097455346398d1218e234fc7090d3d2d4e20b8b52971b106c5c6439b870e0e6a1cbc387072d123e1c3848e971f1b0c3438292971b180c28385fa8dc71b943714b41877a0f2c2d145e389c2178a184c4010bc62d0427083089717106c300857f0bf10e6e2b6839a971319f41484b8786de0cfa57dc41515f52e1612680b3051a2be45894b83962a19fa5c0c25b1563104c5584b1b88262c6a5bfc41d018e03ea5b7c3010801080e20784070b5a2dba100c2010796080a558cab101d918162c3860496e702fc1f080de8c0b106c3028b72964310745904b7d81da2be41484b7b95ee0a3a568c38715a12de61f580de8cf31c0433c46ab8e121aac1d94b7787f22c8a343c6890d0d2dd638786a58dca1a925b9c5b90bf12dc602980d481cb105412e80e496df17ac594842496d3105c5b4442187aa0d842104b6d80a6255a5b5ca9f00412da6063827b01ed2d9e2c185a296cb16b45914b6386ee10b2069c3af01a52d8602980d2968313742de85e281cb16b40728aa68d7f0f541b184228c8f19f434287090d82191c35f8b4101d92c7658e80b30d8603b4328c6890ca12d7e35d86438dee190a5aec5810afa1152585c28d0b6e039c33e8709161503960728b2295f72bec07646ff8e021bfc2e94b5b8cfa1a1438486c10c8e1afc07683f308492d661298b1996322c9257bcaf70e0d2d5e20e827501ed2d5620e8b5384ea2bc25a8c41b04da03da58fcb1f0c8d2cb62e185c108a90e761c3839c8c9f193c596828e969f0e1c1cd439785720e5a5a6c0b716252d2e23684e496930e1c1cb4b478d821afa5a2c0b3162501b620d82810a0e17f2035c06b000a01b25a1c5c50b72091a5a0c3a508492cfe2b3856f0a1b142c2868454967b141c2fb4b398c0e15fc20d85650ad616e459c4b3b8b66174259cc5f7166f13e427f8454966b0fb406f4b3388262cca58fc7090d6d2c2e2098b0a84cb10741328b1e9667109435b87091617191c3838b0a960b0fb45824b0f88262c3a598caa9051a2cbe35f8b2d8d821a12595c3e9095a169a588c41707ca2c42594c6b7164f1c243834b25882615ec12985ea9647104c2bd825d0bd52c861388b1f818e03da58ec3d708492c6e2f58b198e0e1c2433e828c961f101c5798b0f0dfe0e8c38086b908492bf620b8afc962f2b042e84b158e021bfa589c415049a039c0764b118c3610c2587c4130b5a2bcc2f58b0d8dfe1c043854b0b81da0ec42f54b0984ee17e2130c5c50afe106c30582610bf12bf61f28afc960f02ec06f4ac195821bfa582c0bf01bd2c0e041809a960315942b5845495ff1b043274afd8c2610c257dc28d15f3191c57bc7090cf92bd605f858704092bce2d685d095e302ec07b44ed882e13b2577c3df0b45123e15c8398891b123c24683cc809b041c247804c821f042457740fd81fa043a577c07303112bb62c18aeb87d212cc2d246918d6a1a42574c65b0ca51bd618f8400898701cc26146f3854a0e4415a4629849a092c40d404d809a04b22d4c6290de516862d083bb0b511b4637a86d08a5b14b42724ae788e62b4a30fc473022d000e30f80028c43188400146f18bb62a7a376c6ed0df61b3a336c2a508ce0e4415b46458df219b2315c0d50c561912338c561015a189e31386f08ccb19c437a8664822b041408a42c5854e0b12572c04d07992b8e34786ef8dba1bba570c54b0c4b1a3c31286ef0abd2b7e23e8add820a00d408a465b8df2196a4bac52d12e92b6e27184c1897e1304200412b88aa008409584550042162456cc0c904110446082803502212b5e05081d68ce718943394117820a045a569c10515a52b56082847d15a700d408b463d854e00e423f82c08987130c0c4411d81fe0472313c6270c79044e08284730225198e37c86628cdf1bec3374ad187ba0e6a567c55103c91b2601a8167099704140884079899601e40c446238c461b2421b44ed87b610ba274c4e9087613b2566c5db09c92b2e0808041023d2b263848646958f00fc242811e958b105c1c383db07992b0e20b83e50c2e10c219fc419067d131e2e485c708a91316082847f022d127e26384c508010c1e1838401098a0d0224ec3eb01c510ce24f843309392b0638086b8957f26cc0b389ec8beb106c1e685f508010eae1d883ab0bd52af620c82cd06020d9c19d433f859a0cfa55dc5c50bf52ae61808326956f17142a981e48c83035432387090c812ad610f8ab387da038a558c5eb01cb193c360871081b703941de80da955f120c25d84f6955b018417c4aab84a22a9a554c40f079e100c2124aa7816e03b2552c40f06ca0f5c2144aa3880a103c1ae8aa187ae108254fc0750801) (ReplayFast.packedGroup 6 0x27164d689c5026e27ea538c6390d85299e1e78b1e94c308b44f34a4f94e22a140c5818d149e309c54e4a45831e268251cc169099528ce5198a3914f2062c5224a39831a063c51c4a3394ce29840c88a3288f311e456e4c7d866231ee1f7842298f310142114c77880a0d6c211403980720e6261ecc3d084931d62038405114531ce26984d5114531c6203842298df0fd4196448f87ba123a636c0370731031607b80c1077a031407c839900e200dc0104c6b838227ca629c36318a531a61eb842498cf16dc3834c2d877a0f2417c4bbd985a2ef251bc191146d31962bd82029837306c15940c1818203da631c2ff066117ee1ff85fa978303145e04c61877a2d4262fc26d0bf1317626885b30ba5310604580f881e731040794c5b89de09ac2fe439388120abc1c94c5989b2174a62bc25904ba207262ac47d022d314e0298aa098a30fc42124c4f8af61c1e3838422989b11e408b4c4b86ca109a55cc4e11571312610c858318651c1e38386b6963f2c7c6184c4789c20c9a17bc3e9095a0bda622c00700c92d9e10c8b669887022c1a046b18d62126a620cbd7066530fe5548c3d8d121ada61dc36b067915c602385709873141c2fe4abb8a0e2aea61bc055013530d63618639013530ce30c8b2a9863100c2114c2f8a0a0ce2616cb1f155130ae135850f0bf9170e2448b2c83b70f2c07d41258246049410081db004117062fc85fd1846169c2e185c1091211bc22a4c2981ce096c2db8b32984f11e45694c25824605e2611c60b16391ace35986910565308606380fb035608225f5c08317d60cc260fc4b30b4d307604180ea97cf039c5f34145828a2a0260dc6930cb1306625785a0958f0b441e64699816e2b1a1c9c3930d320c5a5f8cbf101d5305e5a38424982b02f40334c138106260a608c5c50bfd303e091817a859b0b3419c4c0d87ea0c52605cb47084d302601b82be980f0fb41138c03180b0f2c06f4c0387da12bc11385a6810f0214043802095730dac55c4c018c0e15fc2d34bff8d9a125a5fec6010b722fee2bf85f68aab07742aa4bf987720f240704bf789561152162c47f05892fd61e580e297e702ec0714bf1875e0cba5f7c25701ce2ef25dac0bd17692fb61998331075e2fae1fb80ea878f0f1c1a046a38b72180c3514be984fe03da5f3c25b17392f9601b82c097c71a5c18b464b8c86192a044c08901e92f86038807e97bf0de41f1842e85cb031c13d80f685c71a5417040d385ca0b8c1c880d297bb0ebc06a42bb87ba15bc15d8b4897b7161c13f85fe958f039c5634bd98b8a17e25ebc6a50c9916ee2dd840097ab16b42f44bd384f61c025e8c3f50bd12dde1fc85ea8d972a7c03f468995922c9c5bb86888d47161c13e85f88c97192c35186ca978709745e18b22979f00bc03f800f00c92f361068208979701ec0104bc9892e1ac635886ce978f00cc15f4bc588ea1692064c47509c9030e06480c297871c4457f80f0885b0f9430b842c96530f94309842c8d532ca421246998d321aa25e0c0c100412efe2d685ea975b13442934b5f85022e2a5adc2af142d2b6623d82c095af02041648332959b0f942174ac78b6e095c558470987ee0cba380c123041104960928ad88df70bfc19646f987ea174a37bc12304011ba62c185a48dcb0b3417b46dd80660e6236cc0490799030e06180208dab17345d646cb88222d7a363c40f16b5191e2078646860f106418344c5806a131235fc40f0d7d1b0625f8acc8207040c56b46b582822b1a077c41501dd046e07f811a8853103c21441d9820607620ebc10303ad047e07f811e824303fc09041838202060a159c2a505650ad615282b4856f0a9415b432f88220cba1c9c3850725109e20784268bd7104c2f540f3882a03ca075c41501d503c620a80f08bdb104c2f645e9882617a22f8c4130be10cd6208833486671044199432d88220cb2198c411066118de36086368d631bec35846218df61882346c6fb0d191a6637286988cd71b9433546358dca18d22a6c6f70a991ab637b86ac8cc31bdc33046af8e021aba34bc7010d2d19a638086688cef1c2433b467b8cf61b52349c67b0d2518b635a862c8c771b7431d44378df210da001c6f900051b1637c86d88a9b1ba42a644378d8a10da359c6cb086d1ac6363843687f71acc1fd46af8d620fea1d9c6af07651ab635683b2970316dc0738b808843103c2104bbd816e03b620a80ec97770f5c211c40f08450e5e1ee8396977302ec07b45ef882617ba555c41515552e5e1f68b96976f087c582466d805619b2576c21d15d92b3e0858ace9577106c55d4ab782162ada161c2a7058515561c58554814b0e34052412d820e04b2218c417086110be20b842e885b105c2164399870e0e6215fc2a7057d0b0615382c08677106419d42d185520b420c4c10903110cf620c833c8673106419c434188320d022ffc41b0bfd17de20d85f68bf7106c2fd41e5821607920f3c10b03cd078e08581e283bf042c0ef41e18216078255ac0bf156903d620e80f481ef107407b40f9883a03e22fcc41b0bf117f620d85fc86e70f8c1b94b7f84e22dfa5c5c5b9171518161338604898704242614079821201e25dac021017203725d9c0c704f603ee20e80fa96bf03ac1fb832e95430f5c20780d516be2a825d8c3d7155218ae31586c2966f12b42cf4571805e)) (q (ReplayFast.packedGroup 6 0x141427f841b070e0f842b483cd00260b426b5c40715e5086e10d8bf6867b0c0419e4d6989a6359e2d984071a52359656085d29ac718ec3474d618b66134c2e94d5b837a0a4a61dc30118752dbe20c8b6e97e31a7c56483f907ea2fc25f5cd5b17d5357e34686ce97d70d445f54d5d81062fb26adc3af06650b36180836705993566029809a98f7193456486a50d6e31ec1974d5586a2101421186b715921a7c6aa4d5787e6108a133c58704ce17f26aac2ff01062fc26a9c0eb17d60fcc34f86b7177531f63268ac90d4a1adc63e4c2f86020dac61744cd869613346384bf584fa33cc1044b6b878202f45b542cf859e0f321ddc3bb17e935464df813113a1353e012846501f935361f7832c9a97013c0be4c8d991a22ca6a4c685168e29e26a3c647051d351623f82c2991709346454cef99de0e626a1cc170d093506126825510fd34fe0858107041520de12a88369a7b27ec2944d3b8c0616e42f14d3988ee11d45a446a78d4e19440754d3789a6281a69ac257154f101c5534d33804a03f2375c4370dd50af615e839c9a4f17146934d318d0e0a3a697c1c9051d193e0de828e81db193c0764d198a1a3462696c1230b0e09f41044d2b857232f266dc1c90106336a26fc369085d133617186ba830f115426f8303030e1332694c4070849349e2838d189a4b06fc6514d2389b2303455d41c5838a0a4a690c24d04a2217268fc2c90829231612e88c4836309bc09181cd0361105604182ff0829316658a85d084e7161c1398c109577103462c441581e22f5c55d43a983920a4a1d3c08305fe103420a80e7049a16cc07783a70c920ea43574abb86920cba48ec91d0801250e4a184008c1b183413b8aba87b70f6c5a7435986b2027268ec6310135346e34082909a33161c13e85fe9873161c13e8c389a2f18d404d4d1586be135418a43a7882a0bfc041834919f203ac1d386af0c9112c6258854691b316b42d988d895f702dc57d4ce585fe3392689c1b705251bfe33f83f90dfd344634882b4999f1234096452f889e112c1558cce86770d04297833a8a5707042954d0f80a62582686c43b087a172a160c2ed0dba0b0218bc24509d10c4e18983ef062d342e041832e9a13010c0314d079a0a281a42bc5b30b5a215a682c9a101a2256a681c0b3183934062c385fc99fb0edc2004cd188ea11dc1ce460f8c1e3342568cad119f90dbe02988ce867f0dbc19f4cff84d630e23d0c26510d51e7e3cf87a1004133f631e839c98f30d7463c4cfb87c22d3a464c3bb077a2fda41dc0b3170120de128824d119120c64188837107533e617f808301d62f5c1974b7d81ce09345be4c0d87e23032295c35f09aa0c5c295869b0dcd33de0c4843b022d33d61548389079933ce0ce81990bfd33c665e83e119df2b645a74bb5877a2ed2052c0b9014933b61da83c101bd30161dd8c04840f042c083820699d70954127881c906f093441b4c6d87c231b2674c04319cf00bc0334ce5870a10243574c6389e217bc5ba8c628e7709f42c380bf04361c0239cc7390e76008202dc0bd00b60372636ccbd169e11ec63682c099c709d407c433f8a120cfa5e1c3e306da10ba41bc24b049e20da47ac0b71785074611181d09073094c41c48f391e623d266ac41b19a933862d68b248ae3057c2b84a39806228e25f4c0c717d1337e1ed839898df13c463785ec99bb16b412a8b3299b7193c0774cd986960b241964cd7883a1f5266ac38905520fb42bf83cc99a70f5c1e987da973f0a9c1558b9e99a309ac1504ccf8b961002611c22507da308a666c419197d332e201870699930a9c15483eb05f130b6616849c998f096c662c5eb19870ec407641d183a212bc0be4aa180a22a82536ccc114da06445314cc18316063c53f4aad87d60a9c15484b1155932b62c38cac997f0aac1c487d58b7e10023e4c36b188d1f1e15385010f010d561a182f7188e1f1c1a283550f911f1e3ea834b0f8d311e15382ab188d32f61f08398997716e465cc41b196f0aac1c48400996b0aac1548c2e85ef0a9c15482f6996705ac0894cb187be0e62657c3ed07120aa42c18cad817e0f32655c2251669299e53380ec99531edc15787b88fb31f643e982af0fc5329e3038bfa975b0d7c5d64ca586de1b925fbc12304de0822252c4a517ed17560e08ca28b9f173c1f885d49947134c29346b587e20fe455345038a0613f422a40ff81fe1ad2650cae901f9327e08481890896008264ec90f122e062c4894c9b971e2aa2649c90f124a064448b417181ce2e7208ac47302e200c408a416582ca324a64cc53703a519963328102992f122c0964c95810624122a6c54d1081231612d88c49927122c557c04702590ca61948aae8d3315ec34c4c91880e30a2647c4690a961572418c25504a6093c4184c8d880630a241cc25d04b220e22a6c25711b10fee2a683fa9917095442b4c898082047a643c42708520fbc1d0832e98630f3c6184c85823e320e24c8c818cf6197a47cc3e7086101a61f483ed00d123de164834b065d23d647b88f5069623e2479c35b069e0d8447948f7868a0d5447b450187be15b45a443d18a020b3c19c403385de11c401982c287270f441c94c7f88da11d42cf4c7187aa0d2c2114b1f87aa31c253cc3d5085112ae25585a4943f00cc23882ef058127d651189f50a3e287a4fdc6e30d79) (ReplayFast.packedGroup 6 0x2cc320c2150c810b0667d8593058118de31b86848b3f039c5534489887212242b9859e85f70fa417d4d818216041c1004c81823e320424b441584aa02cc20a43ff8502022c2ff83ff06820f2407d449d80c212726afccd50f89022605e80889a6703740b980de87170e2c0f24cd1837a21660dc81c110b132b620d831b1686100264cc41b19591b6605e86d8992f11a46994c51864613a25b5c0b916d5190602883d30c8205c2079c2c9069a020c0794c2586a6357260bc02308b60b741c882b517cb357c24d46fb89e20d4c2d68bad0dbe1a7c59386fb075a17a25d0c2190b0608125ccc0bf0409122e21c848b0ae616925bbcd7b0e09170630585c0950b2ddc5428297052a2a02542cb77152a0a6c5424b77853a0a6414f8a7a82fb07340918c251b0205f25accd43051d2b8e1d18c168dd71bac2af442d843a34b20eac6b71592039c1268b13016207521b8c371085928362bf860917410cf61b4833c93470f94218491b880e0f5c6a18c14923309f45c546c78c1223e2359c281177119ce1f3842e8ce319f43638647164e0e8c5bb4667818e03da313c27b0c4d18961348bb88b3b08445ac45979732331c35b41db83b617fa29bc25518a216f2266c3d505921332251c46d0b4111c615286b287bb15fc2fe41d999a20e745a7832507ba2f920cac4670a6d058e25185fe80b711c4161404d861e0b64159404b82c6163c026811303b2016c6e58597091616642ce81951256012c0fb89ad031e275202dc05b1b9514de1c886f315c6158a0fdc3910c4a1bca02dc59703f6122c492891b08da14dc0fb84b5192e016c14d82288b2f24640fb8d8283f716742cc848b1b92012a0ecc9a302c6163c02681131b9607ec0ec44bb8a96028433841fb8b3206546e341d9814232640cd8987124a248c24585970b3a289402581e903f607645068673032a067433389e1144612ec037822d0305326614d8c989b9716644e849a38b32268a6e4c1f713fd01362cc89f880970134096804b0799344632b83911a21058e0ba81631385371e4f3818f137d3716007800700cd370e007800700c537066848043177202326dfc0d905ea01aa0ecc54b03b1369e234802901f9117e22f80fc98c704cc07e4c4194220a5c4fc4c158422369a5b8c3d916e129861348c408c4f031c04580fa89db037c60a80da858333ec65e847b07c2036c16084ec868f0d1c6314561942229844ff40ab81420e442a580ab0c4e15826dec01b001a01fa6ddc019001601fa6dcc47b17c936de2788db09b5729c404c4da19b4236aa5a8c0bb16a136d613482a09b67116424282df0a3a126233bc45d01fe0acc346865c8bef0d4468544c989920622118c41d196d075635b86c30cee1a1c118828d03aa17da5fbc583043a2fda6d8c69f164e0eba10bc21716e535ce2c0857d08aa2c046b94daf8a0a16e46534dad87da168a523ccb10ae504ee51d8a47027628b26d5c9ab135e05444db4da19b42051c0a18a049b4327c40a589ea9ab30e4444e4ac7937a26541c889b2891b12345634b758a061512372c54f1a1a15ca1b3c3670dc91b9e202835d084d0e8636f86e70d3e2d1c213842907de0e8419646a786c635621d7c33306620eb45e8433586a2357435b8da10d4d03be07880ef075e0ec41fb83f9066a2dd42f84d578d6e355a6d4c25316f633826d3c24b051936961f286090861368e2bf860718052e3e0e48b8f189526262788988875709541d54d958b7218042878bfa9a7700240f24207817e160c1034c2b8c1615fc6154207843e081a68ccb2d1a312ce659c8d3a894712a42518b2c9733039c2db8b9908510eae5938ac9075535c61ba84ad09c2150a6b0c6111655355e07880ef074a355a6aec69f1592357261bc1c3186d31f63268c7d0d4a0e8419946a7884e10a41f786a69a17101c2134bed81062b2434f8d71049217f42778bec97af095441bc351106335c42b7c6b717ad0af62b782bc8b0b20dc41845558b0a155202dc3eb00b52f8e2048be2861332dc184412584de0492069c3d901a533762038cdc98bb103462e4cff8afe182c67f43c7878e17f263dc3d506c6020c63d4b67880e358230ac3df0c2a15b45b34cc781ce2c9c56485b7198d2f5e04183511b2a10a41f983ef074203bc5eb8d0a8d4f0e943534da187e6109a353c0830d4e0cc26cfc50f1b21367637185d497d7020c1a88d95084e092435b85ff15921a7c2778bea9b3334c43614d8b8d12362a63dc2c918f5365e12a85ad1b3234a41d185eb1b2e1c4a1d5c0ef01e20fe41d54a7986c629e26cdc3511ae1366612a86c31b2f1a1c3274d9586a2109c6b886b69b2709441478d710cf9364613b8c109b1f0d3c6924d8d895e169a628cac9164e17b42f783f919851b1e12a867d0d0a1b1c5938b4718a20eaa6bbc21d1aed362e35b84269b1311d42b94d8798aa0af408b4d858b5a174a6c1c38d0716078a6c0c03118a935fe107829098df17bc1d68c6e9afb141c6534d7b968e34a255ecabd03460b32109c051042535e65a38aff18d20fcc5ce4ab187ae02cc12e857b187a1ad41f98ab08dab2cac1f486d49aef160c25788c90b49302e60587108427084c06a4d75810623d26b9c4a70b4135c634f8ac901061c2607880ef075e1c226b7c0b301e135b61eb8d288c07100c44e45f7841a08122b4c36508510b462dc86030bee))) (q (q (ReplayFast.packedGroup 6 0xcc0bb82ef19f601aa054c46d0152135c014802f097604340fc807f0a72003c23b82ed0e1201920fcc91306160c8418d85a908020e44336868f15c218ec4ea80ad0476154c04f81e4815311b40178913097607d403f8321063610042a785d9148e11bc054833683eb244c03d8a9f0a9e176405489df143e11bc52340a98bb200a40a580fd0ca619140548135048e27541158237020607ac4ec40a9853e279a02dc0411901012e0c7804b01522662025c191031e274c14d804b02ea074c29e89e68097133c086804b0b520cdc02d84d703ea136423441f585ba0534012846505661a4432b8c9682f7121424189c1033a278a02dc18f03e9012e0c78191099e012c02d846d01a2275c0bd89e503eb164c4f3417b8322063c4e984cf0976012c02d846d01a2275c14d80cd1226369c329865b058627541ca817b108e08a442981f903ea2e2c12180f713b2322c40c4395806e1734123823b06132a7c200831d00fd0b0e2678191031e012c2368da70cb219ec32a86ef0c76016c06889d7004a0284056838f191e134c4f382c30b32277a161c03708660b4c16f82bf064227720bdc17502ba0cdc07f89c080b7063c4cc818f08ca133c02d41358bb208ec123405b806e009402d80fc809705340a4813513be012c4eb405b8caa195c31d862d00020b4c057838f00b60afc19b8321061102a6086855f0292353c32b862d0caa18ec02780db01a200a40bd82c30003015c00080a88587063c267802901a205246a786550c76135c1618477006e1bbc16983950642277416f89df00b60f6c2ed439588ca1ffc60484d9071e158a161c391015d05ee2af80d10292013c06d87f51a9e195c31686910052063c0c889d308ca133c0bd89df08de05844e0803f00ae0b0c2d4804d13ba14fc40384d3101217744f342c385a636e401b82c306420e5421789dd0bb70d8c402417b809e036c3fa8029092205ec2ed82d305ba0b7c23b89dd064236e22edc057007a066c4bd45a988ee26ca2afc9af031e275a275c6930c5e015a273c68d0cf60acc26a849889af27940c78a24897724440c7892288ef285c0c789da88db29144cc446988d20b740a68c970caa1964377867b0aba10d424d433793be063c50e430985be2772162c65b01fd076600b82c5193a076423b846d098213ac27385df0de2176c2f0807f0612100401789f90316252c047809512ee0cdc4da446d88da11de48a818b121511b626b84770abe11d422b843d08da173412186f100fe00240f285a9031627dc25d89e88b5326f425d89ac8abf26cc0c589ec89af266c0c5899488db11d423684570056135c4fb89ab13e214e44a8814d192e0b746884539872200ac017807f001e14e46d3812f1b8a370c16980cd0de6358c0574539872200ac32a86570c761a4405786f3019a0b4c03244d789d2062c26b894b005e14e226bc09509ad14e60c584e900fe01c44bb809309af26d429c89be83b30b1464e80171222274c4d48999005213040ec84eb08ae11b423a847713be27944ed8147072203f432a86570c761a4405786f3019a0b4c16e8bcf129d07664cc8911048a1bc42f0807f13ca076401b89db072206f444342c5984e005e26b8ce7124a248c4f0818b137200d44d086cb00fe315400b8a2515a233c416289fd142e02842a58467072200ac056863f0b52157a673c191031a26a44898911006a01fc4cc86cb002e315456889e508c233c44ea8ce709b22b4c44e847f0722276a678c23b0aa60792673c99915a2279425d82c513b5135e4e989f3122e24540c789ab006a01fc4cd86cb002e33c467384d71a9112ee1c8802b0975352601a8ad318aa10f423f89f713da0e4401584bb13d208ec0f24cf189b2339e4cd803515a6315423f89f715a235644f64ba5838635fa380c5830e01086e05f821a8e1333c415f43af8ca21c4c32686a5010613c41d746a18d42192438446b387d2160c10e8c1e8b77022c454457d805e0192199c0e701d903861f080e0865f0b241a6833285fb2c342f641e194e230da042c62501090226201840711690216044808503c21acc45e41e1810a02ec1f680dd009e2cd4113820d1b9a03d40408bb904921acc457888f10aa0d440e1809b0c6a1a0c144408581762cd4113820d176e37345dc824904ea02144428865109621d40e18ba4810b2ee413a8ce7010a21c41a88bb710be339c5cd870b0e222c545a38c31110e0e6c67d888d0aae35aa042cbb904ea339c12380bb01ea02145dc827507da03740218b35041a2edc0408249083a0e6c01782fd03c22cc43bf42fd96621e020f0c3ed00420e3405281e1087a110c2be85bb079a0bf40de82c7051619f434f8351065d339e05d8b35044e08345db80891772222442781c310d2092413a8879174b2bdc5cd45ef895a2e921a3cd490521022604486c71b9e2bf446140899b9e19cc1a188f9017603d40408bb90492185c57e88bf068e226404488ad09e20b2419986a50e1e17b42f785b70af621f4590886c81130f9c05d8089166a03741138ce6868f0dcc5e188a3115a0bfc2788347066215ec352886d0e1e2c842f685b710f9373e58885cd177209d41234dcd8176022c07a4bd197a233625d3c57f17b117ee5d385d2878f17ec1e342fb89660bea6e5c1c30135372601880da8b8309ac11283ed0b81371e1448af91689346e3218d1a9b07) (ReplayFast.packedGroup 6 0x291c21c843b087e11044df829f0a82162c12381d3195a04d4092816b0c3a26b41b481ed0a222194435886f09e226ea053c5d900971b2c18d840080770b5c1568cb1135626d44df85410bba22cc26988b4804726ac4da8491158e0e742d0803b013a0a7c2a085a50c6a221c0e985830d060a3c0b581f110cd005e00182d505b60b5c16e8463055a00040c684cf15aa008c1c8804b12a20444097815b002e270c18584850cda1a3c34886ef0da6158c26984968097124451c80db12a6240447f895702222b4c01980cf0076027425586310aea1aaa01dc5a107be0f942a088b111660274538856880670e74401402393ee28e44af4003800206340108023000604444d54003804604440014029808e15c40968067017e2de2001c0230002008400189a7009600ec0cd897700de118c25c8199033a26c44dd8515090600a41878311061a26d407c80330d16198c362818309ea26fc127825b053e150441e4033932a26ec24189b1121224341528101006602a405786cd0d8a10dc05385b509e902be4a589bb090612640a989af015b0a6c0e98541137d02a62418909121a243c485802f0d9616ac05386cd0929029e08086630d8a10dc0c184f5045a08bc2f383fa8053118c01482b28097008400189a708c60c2c0ce89bb005200ec1594029890614543488028807b0a7c4df40038042000c4a581410095000e01e8485004200040118491014e26bc14d80a512ee074c01781f50232243c4858463097203d44ca800306160c3c03f86cb136a01d46e2853305e20ba40d983cd03fa17d404fc2370505000e020806f02320a94080847105661524345865b00062b2c090809f014227140f481e2814b00bc0388ce903460294166807e814f00bc2428491055a083409f811f159625dc0388ce90086342403f83eb160e0d9c046403d804200ee0158994804700040108023004e00ac4ca803b02d202b201dc18d00762542011c001031a008401e8435090a029c4d589c3006a05640ad8c5513d6254401189f6814f00f42428435004205ac053816702ae271c01a8c550046273a053c021007a1214241816e807b04bc000818d004200f44d5803b006a02b462a89f7182e266a01ec03d015e04bc23180a702ae25e424d803500e21b3c03f868d0151029e010803d015e25dc02bc19b134d00f6097811f08c60a940008101004201bc565817b0d9a1b3c369868d0c5a0ad4159830b03b205ac01e80570006029c4cb8157132905ee0978463093505be4d3819d137505ae0b5894d02ae252a0b5c15f02d2269a08fc4630cba139c32f40af825e012c2318001031a0084056803b015e0c2c5f282b2807726ac0188c5513ee00ec4cd40af82d225dc0178be0815b252c01a8c5512be00ec4a4404b890a0b7401384630cee03fc26a8c82807700ac2318033032a07ec34884d3086a00a636984948047118c013815300460acc26c84d50aba1bb421940238d1e1a4437786d30aba134c21940018046275c01489db004226a4088816d02ce253c0008998804700a401180211352083401d84cb15ba00c42398999129e30b44ef815301a21fd201dc12f0052276c01089a900762b546598a3902ae27944ef894f1382121460b8998807700844d4802913b6118c01182d3025e274c01a8c5513ca2b4c23989df0a3e10cc367868d133200ce01586f28053008426289a8804700844d48023098a276a011c021135200a4011803b02ce05ac4ef894f05ba00ca01dc021022226a2019c999129e275c06d80d10ff9008e01089a9006a132c01089a9006a00a44a789990002276c31e8d871a890006011812f004226a401a89d318aa279423080330d1e1a44349863b0da618bc01d89d701a2000416e8ae713bd00ee097815902de27044ef848505ba147c24c4033804600844d4803518aa279423086f305ba187c4ef4029804226a42678031022a277c22c802913a6147c62a89e5006604bc0ad89c1090a125c36686cf0cb61a34644897b0086005c0328cfb061635144cc866d13b500ce01884ca8053008451c89a88043133c25d819108ca063c48989d30096253c017803302e607d4010806700d600ec024804701b20f344e0846d0052163c19b8137090a328408f4021805e274c0b981f50536074c289891309760b4c0bd807f157a008405289c112f602b44ef8dbf015d07d602280d700c502960cf8dc0804305cc0178107008e15c406b80d9199e07dc0ff80a519ea00820bdc2d313a605cc14d81d30a26244c25d800f00e2370c4bd80d701b202bc19b80ad1382087c66740af85d6163c1e640ad826e12140208c8481530c2c1594033821a157c0c8818f13a6012c4a7802f08ca133c25d846d005202a44ee80af006616a418780ad0cae1a4415982d305ae277c2ca817709da01aa056c02f01fa318c097814b1382277c0b280470ae202fc03382f501bd00ce014802f122600cc05685d9061100ce07e8c63029627044ef81650ae22dcc01940ad8caa18ec23d8029005e244c0fa807f063a10042a78573071e02b404f80a113aa08ec56740af831e133c232819113a6012c4a7810d0abe02a44ee846d005202bc0fc83370296147407e86590cf605ec24b40af831e133c26b84650322274c025894f015227742368029021a16a41ce8391061e0adc347869113ce18ec32b829f015e369c10a888683f3)) (q (ReplayFast.packedGroup 6 0x6043ac41f7849a02cc3f581250c821d7a0f2c2a70a021e320ecc2a70fc614043f741d78aea160c3d2824f0bd506563e387e082df06540b7824d01ce2a9c6d2878482df05bc39b4177819a003400f801b002a032c0bb81d70e72246c3a141d7849a039c5c28aa704221e720cac16f0afe106c066801f002a0654065803f02ee0f7c3b4824b19761d243f387e10333039c5de419592321e320b7c57f019a1df400680151b4a06540cc8cbb0fce1e8c0b783e900ca01b43e8835100a606ce1c08956834709fc5c54199832a3694115878503461df40cc840b0b662aa435c8b150ba6133c0ca8da50afe0334006801500da06cc0b783e900ca0e040e288f312ae2e3c02987ce838b0a9c155832683672e3c435406d8afe01b20d1c20d0afe0a04227801f03ca2eac3b441959b4a06540d1406d8c0e01b20d1ccbb0f1906660d189a3034606640d98cbb0fc106ce3ed8cd30afe246c694879b0d6e031c0b7827f0d3e0fa468087cb01f613bc1a58ad6834706642bf86010c0e18243f087df0fb6334c48d8d290f361b0c0b786870b36033c3ad819d842a07120ccc19d0c1215fc1ef816f054e14040cc419d8afe0f7c0b783df054e140421881998f1a1da40cac91b0f09064620b8cb68307160c0bb418186ee311a0bdc417197d05de20b83e519e905d62c1816f883a031c67a416d87aa2e4a0b5cdab084505a62608b4a82c334a41d18bbe82b7050c52c415981160df20abc1c904a6047c5c44153826629f2092c583043a04920a3cc35085105062c38bf4826b181c61c412587ca185c6c64121998e16f208dc3530235047e593869f09e20d4c637411d84320a8208dc25501dd040e05d80f481df13c41d7808301dd04060d181a101f103fe5bd85ec81b32ba407f40d184d203e2067c0c70b062f4a057c3d916c102b616484148153020c1a682c90166192c5b8403980723152052cae50919028660184af039a35cc26e84fd0a89027e12f82a080df073c13182a080b7020c63d8d9b1aad015e2c084a10b4d01360e78db4808f0794102403388de00ca020c1cf0c1d00fe00a801f019633d201ecd1b16e100de52d814714a900ce2bf83dd0b8617e2014c57f0b81009e1eb8023816a084a010c2690189005e0418d5d1a39000e1448b2f186100060108003004e242c48789b3008e00f41238001046e00ca000c021004e011c01e8247000626cc487890b000208ec01940018042009c4d88047007a091c1158001002e06344d5855f000626cc4ca8037097226b411f81eb00822d0c08180710cea01fc33d8321136a26fc566861d0a2614f40118459136d008e30e853d0a6226dc4dd8029007e008a01ec021004e00040c6803d135501064d8822d0081011e0108027000626cc487890b023a00ca020c97700de26c40f586650305008e4a58483008225dc052812f00450106241894b008205ac4d38329008e1b6c03386d105a61252020c485027e016a014c433092e0b7c2408485129605ac01489a6804f005c0018001031a13144f680271426280c01a8c55133a32cc490891f1472255406d80d10b42150440384d509a61ffc404831b0bae1002013c111031a27b46598a15025e05a40ab8955004e2722011c02317fd009e0268db2802f000c000818d0042005c569811108fe2afa00bc01708b226ac4d98037004e26d4190807f00ea01c402080ad025e05744d3848501fe197c33d805705a6126a02bc2bf15b20f6c677838306f60ee42998340808326d44a582ed013d009e01b890f1216015c4a5817303ea009c4d380470ae2019c06c82e7079a07fc667402782e60a6c05281d3006e07d428e8343121e242c22c84910972133c02086cd01420b4c035806701b21b64013858d0a8502862428494808325dc020848500de196c33186c50242060c0508329137502861158507034226c407d883904ae092c42040578a3a116416f809112ee00fc0cd89a700ae068c4dd405789061264026c2c50d9900fe0a08056804f14c44df4017804e005a019c0370611009e36484c513d9000e000818d0042000c01380170d922b9c4f84017935626dc14d8175002e074a013c0a9009e000c000818d0042033c4d5855f136e036c01389a702c2066c4bb8091136a14fc0574027932a03440138463055a0a9401f813d006626d416c84eb009900ce4ca80d1121e242c05089ad02022b1c019410188de154452382431a76029a050c13d0142040401f81ed0236197433786210302075a08ec5d7137d033e054800315ce00d462a8a21140a013c156899f01b603441c880328153000c000818d0152033c4a88cb312b1033e08a8a3913e102a6010894b0042000c4db8001031a26ac0bb80a9015f00f40e940a9800600844db8001031a26ac00bc53d137d000e000818d0042000c16982dd05ae005c04fc09f0222059c0b68950813f242c48789ab129626d414d8173005e074c0358dc500ce33a40fa853301b201fc023804901ea06cc36c831b0bea07f404f840080770f845a4401780060b74000818d0042005c4ca89491472266a011c65b025e05ac24281ed0239005e0108001002e000c16e82d7031a157c16d82ad0046242c48782d7136a0b740c689ab129600bc05382d3055a00ec15780a900fe2f3c6398dc5180a22842a08c02815326d418d890b121e06344d5894b005e029c03d84010a9e) (q (ReplayFast.packedGroup 6 0x25c40f9896a83eb0fa4153800d055230cc256822303ea0be20fec123034203943dd877d008e1cac006801500ca1f341a68053036733fc0d940f384323082075c60b0afe106c62d87430e5602cc073808301d6193437186a501e6086419787cd07d2312435985a70fca1d742488353175103ce39587430166039c3ce803f04ae0fa407987cc83b31cbc02987d083431df407281230f2206843c28351080e30a409e87370eea09943b441a18f1a065607282450ee9016e0738d02808f016c227804702461df4153843f197a09142b98c230c4a06543c288370e6d065612b82590e95016e023812301ca1df415387bb06a2016c39e80bb1abe16dc2bd8259197a1ee41e78cca82ef0fb400680150b1e12bc256806701c504f66058b9a80b71eec1a882571061011e1f680e50efa006c00a80470f2a32bc0ba873d011a3252023c123008e098c02d40ef80c212cc664405b84921df4006801f003600543ce83510329011e023822502461df4006801f00360054077879d06a204f430c8da3155a01343d287970e72096c02d413d8efa048c02380ef0f3a0d44112800d0896007c00d8445002a21ac0fe873916a202ec3d28511093a13c41c08a1a81df089405f8700808f0894115844f003e03bc30c8177009a011c22280150ea204b4091879d0efa003400f801b002a023439c813d04b633fc3d2413d81060d444c8898d1b3604f409c8d1c82ef03bc30c822502461df4006801f0036005412482630f3a0d440bb83cb01762cac39c805b0f2d05de077826302461e74124877d001a007c00d801519aa1e942db81a100ce0bdc1ba879902ee101417f83510822039c04186a11aaa0e7c35741a1844a2aca077c3ed024608ac3be8389055206843f2879d06a632640ba81d90fd21d0c12480ee834308941f6822b0efa003400f801b002a06840ec886b0ea20d4c0e381fd0e722d4405d8bf301f61e94027808109e236c468e41fd90620cd412d84ef0f4a07a630583dc83b30894227801f008f02fc2c18046834309243be800d003e006c00a826310d60d4c0cac83102ef09a439c406f8c320894037416d834217e2091c0e516221dd2072c1230e3e05dc072816d082e32bc57e87a282ef03940b68177032a048c0ec86c715fa1a643f741d983d20f9420b803f0afe1a6439840e582da05dc0ca81230efa0394073824d074e1c9c0fc8cdb0e5903960b68177032a1df407280e7049a105c65788f90c2e336c43540e582da05dc0ca80e70efa23e40fe80e503b107f6073824d19b5076630486170fd905b60b6878482ef05b4091822b02ee1cac0ebc3e5083a0e242188afd0c1214ba0bbc16d0f0a05dc115844b089e2bf40eb41958efa05b43a181230e3206543a380150036003400f8417195e1ce412582850456112c22286c70e96144414181d589e2283a0cac61711f105b60ca816d0e6d05be12781f682db09343be81d502da1e4466a80b116262b242b7416d849a1df40ca81d503b2165c614834f02de100c0b641d98b66101c0ec8737049a039c599879083b333540588737080e16cc12680e716260ccc3248679162a08cc0c685d283ab0654091877d0e32039c0ec85b3080e3374398857f03fa1adc0ea8ac915561c820fecc7103fa109a0eac27d03a9076609181950e32039c12682a70e5e076428085970e521cc45338b8b016e09f43904195824606540bb871e83fb1c941a1834f05ee1cb20cac22b0896113c0ca822b0896113c0eb81230efa0a9c1518501010a1c5439887290b6e093c1e7840303b230c462787070d6e1c842bc8577164e05d40fb85ed07d21cb427987250c2209ec54c82af05621c9c21b84e10dae136c54e41d98efa0d3c0b7872c82ef02ec66a416f8efa0d2c1a1835505ee1f420b6c2a70fbe14043f5412586f20bda091c16f0efa04940ec8791049e07f409180e7154e1e12091c1ff042a08342d9859d02ee093c15187170e861ccc1eb8d2904062c3c35b86bb0d860ec42bc85770aae2c9c34a86430d0e2bb42f681f7051e1cfc2798747036a05b409184af1a9507fe12785b3170a0a3458d87430d0a0e8c6bd41fd871204942e6822b02de105c2974177801a007c00d801502ee1ce42ba883a83f30f9430b8b6283b3113c0b7822b089604940cac5cd03ad04960b7822b0896113c09281950e92075e2e58230832b049439b82a70a02075c127877d15fa334c0fc87130d862e6c0fb81d9032a1e743e683e902e9065615385011552065421441d9854e140457e8cd30efa07641a5842883b30b4c57e877d0f3a0d340ec41f98d0e075c127864e82db0b241a5816d01aa0b8422e82151791076657e80cd001a005413d806500a625c44b786110701075e092816f0e961fbc0ec8afd0fd22aa436186870c72075c3f683550c9e092412587a5018e05d407d83e901021f4c61b8761019f087406741d782de2bf43f481d70492092c3d280c702ea03ec1f481c901021a9c3e941d782de0724148820d042208543d280cf0ec104963be816f049a2d1456486510d6e1c4c0f2812503ae07dc3f48aa90fc507de2db84f10bd9075e5a28ac90d6e07940928cd30f0a2aa421487e1032b0d543ef4181842a2e12092c77d02de1e441f2841703ca2d14328871301ce093405980e9019a16dc41d86990bda075c1d684f1007e06540fb8b2906861e2467c8d83024a) (ReplayFast.packedGroup 6 0x143c04583c707fe17cc0ed403f869e0e846c7401b803603ac39b401b80361dd4588809e8037027c023877d007e006c04687b3015a04d43d840ad8c12105c65787230b06020c1a981c917da18c404d805100a61d4c35987a8811b006c0ab87908037027c20b803f008e1df4096801b0eda023465f87ea811b105c657812503f205ec39787d7015a1f4200dc12d013e00fc20b8caf008e1df400d87230f6207e409287ab015a1ea200dc5ad04aa179404f803f030602c4075877d00360054046808301e2194438985ed04de264c30b80e4825b046c3be403f813e011c3be800d003e006c00a803f0f2604b43cf815702361e920abca0d013d04b6096860d0f4904b60fc8799024a1e5c30b82c9082a23e4390403f850a027c07580470efa02dc128812d007e0a0c0ab81f9024a1eac68f87a882af011c3d9877d089611143d8851103a900fe1f284170afe182447c803e825b027c506809f025a2bf43c6412d8f2233843888aff04a202dc3be808301e1027e04f878481df00044f940eb813e1e1407580ef1b4a1e42077c1d70bca2bf41f281750efa112c2228b5501de144c288812d0f46048c397412d8392003400a86fb025a0dcc03284f103920d4c1538a1912ba055c390872504a60b7408f8b9482af014c0918796825b1c9c3cc81238422055a077cac30f1103ae0758b1115860f940ba80470efa1e9c3ca87bf06a62bf43e181910b5617143e281f309e2367438740eb813e1eec04f804704821eb204fc09f1b79032e6c881c909de0e845d640a78dbe175204fc0cb01d61df41a881b3001a007c00d801502ee020c5db873901de1cfc05383d502461d1c6238749080e108c35b8b2717461d2c0f78ce1013e1cf2091c3d50ad21adc34f8b27024606643a541238af6072a077c77d02ee020c075801f001a005400d81b306a22edc39c844b088a079c07787470e6604b40e381990e96144427883a1139a14a409f81571412089439e40a783421df40bb808301d60d440d9841f0e7e0e040538ba30e95029e1ea801f001a005400d8bb70e7215ec0f7809f0e7a094c0918203014e1d2204fc1cf0c32027a0d0c77d02ee020c075801f001a005400d8351176e1ce420d874b0342079c39f81b103df083411282270e7a1ccc12981c3068d06c61e28b348343106c3a5877d089611140d0874682ef005400d80eb011a1df40d98905195e05dc0cc81b10f4a241465783511062262c19a825509e21e5430c886a836305dc00a801b01d602344828caf0efa0d444c1841f088a06c41c080ef025a25e4418825d04a207c43e2822512fd06c60d8898a814f00341c485bf014e178a0d8c3510c3220c412e82510f8905de00a801b01d602344828caf054e26041f6800d089e007c39c81fd19aa33d40d881f503ce05dc39f898505ba251c033822712fe07bc0f1897c83fb005400d80eb011a2414657801f001a1ce40d980b1033207d600a801b011a240c3be84110e9615ec0d881e70e7e0b241ea83b30d561a9435b88f707de1afa0d8c74b0efa112c22287470a222622091c1e70c221cfc3a483d518c903ae5aa81b281971c7c15380eb1962032c0d983d70efa0d443bb812304ca031c5bf808108522fdc36186390d4e06f40dc875482471df416481b3082229e40cc83d704821da435d86430d6e02d45b8812304220e143dc4123816a0844355857b0f8903ae06581e703661df42258445033214440cc82ab0712335c20f824101d5032e00a801b011a1df41a881b3083e00342258445033207f403280cb0a220e0460981f481970f5c1a881ff0106048c64a894709de32fc02980cb0fa21f4c2038c3d03621e5a0ffc73f00a6255c4b086190a821cf40de895083fb112c0d98199088a079c2888015003602343be82ab071210fc0fa8083192a32fc20084e5130e08f400041f586a21d2c3a384f10742249c2ea8cbf0e9103ae30e80ea83e713c42bd85e883cf0dd417b41cb89e22f420d9c0470ed906862788511124d06662e28cb8832b01446e541238166020c1a88c7d1aa503ce58685d281d728a4072c78909e21e42047c24b0331018e04080f4808f03943ba8063008e1c7a031c08f008e003400a806300ca0684305877d01d60d44091822b089e007c079822319fe09ac69681b30702079c029879715362a5c0f58a8e81e7003400a80650efa0d4406581b2811f018c0d0860b0afe111421f83bd03e6169c04781f48197014c0288756811f048c02381a1032a03ac031857f0c16032c0f983bd0b4e023c5a08557001a0054032877d06a212bc1c080f312ae2a940ec86b90b66101c62c408f89de003400a80650c161df41a8872f0e4a07f4257838112ae072c5448b1f011e1adc34f832e83fb111421f81f599fe12d20f9c0b1008e003400a806300ca1df40758351032a0684091820d044607d40f987250e3601540d941f5801a0054032877d06a2101c0ec81b283e72a84629875681e70e045b687ce80c70684305877d01d615fc20d8047054e0034154801507d233d40fa80f300c60be424880cb09de1e241a883a10a52071c3a740cb803e005413385fd04da032a079c3e903fd03ae0d0857f008e048c072822b0efa0034227801f002a1eec395860b01d609b41ee80f303ce07f41f481f300c607fe1118c1e83e70fa43ce82a70552111400a82f909661d74096805112ca))))) (q (q (q (ReplayFast.packedGroup 6 0x36121dac5ad105609540de828f01fe19f433f84ef15922c9c58a8bbf15760ec445080f10102020c19e88aa8747018c2e6861707ca0e8c1d78bc309be13a463983b5072a30240e48da9077321844318b5b10cd0ed6186895b0fee014c43043af90d60e9e0de8da8874716b41d1886b105635d445543a387460c3440d43a382360c34432439f970631721caccfb0b26036a1b7c3af100d09de14280630b9a091a0a2c2770465018e3098063028a018c30b86c7117e230c55a82c502df20b40df816f051e1a2433e416f837e05bc698869c858b094c12a883482df19cc1a1811b11a60db41b488cf18da234446a84d5058903ae1a98db680c7184c1cf8617074e018c45f8b2101d6048e108886c81d72b341a181bf01d60a4a08fcacd068603ae075809b8d0618d404c4063874e0e7c1da8609159a0d0c46181c9023e048c5e18063042208541ca824f1a5e1a0c31a809b00a6027204dc85b019e233a031c11f02462f0c0e482930d021a0c321863502de236c0298b71013602c4031416f83920a4c34086430cfa2c9c12785b717362c6c1d883a301aa2da41b7412391ba16dc2ce8b6911a5047e091811f0cfa34bc124824f0771047e593811f02de09241dcc667118d0ed61d3839f0c2e237c30488fd0b6e0ebe2ce8b6910d50e9e304839f074e0ebc46143b380a6256a1d7c82d037e02cc12a8537023603b469784ef07e60fdc33e867f15921a5c6b78d150102228c19e88ac875707241ce43a78c2e22fa1cfc61310110e760598340872b2da446341df81ee0ef421740a38146077a007c00f18890e4623a84a282db15fc0b68bfa83f70e1c0fd438b88861222035cbc101e9019e033806b07da1b621c0c08f10d50dee402821110d10d06073834086f31a644354377881a36121bac4d309b223ea16cc43d089213920a7c5b705b21c2c0a7403b9a7208d201cc3e1098a00e401d40d18b1203421b3c36709a61354473436791de1364472435790be09644384201841a0802075c08119c5039612680e4813f0d8c075402b8056027a055c02b015507fe14d81fe85b70aa416d423f8b8a08fa1aac4ff09f2141400d8454869b110c245434b878a2daa0b1c57f02c502ae23380aa830f131c2818186868f131466f42db887e113c16d42e785520aac1734341849a03b2050c61101410be617c8d908067181c01943398b260f6a19bc505194d0b3e5b785c9098e2d741674333842a344a198c3871a722b6a11ac4c109c9048612a8120840b08d411c8204865f2be45d2432990862e6c42242f785ee21a216dc2db0556310c00d4321819e213a18ec39109990c5625683e919490c4e2c18b98862322f45cd886882b708440ad40d38922034a10dc58304350c3e0e18850861b07246d443099a2e1a0a11fc279047d0bfe58b8d2885f3143c00d850c85ef083c42742f584a202dc076403388362e5c1038caf04fa00cc0fb42f18a4e1b7c370869f162a1be4198401789e2005a177c26317410bae66386b70ad20e941d18b8082cb093c0b241f7843e160c6d6413183ee312a01bc131006d06c623981b085cf0d0400d42e186ea12c216fc3650ba9056e12983d7051a0b7c2ce409587ae2c94108815b016a1c343888643168e035404a842885bf0fc46a141f783923662050c227014105962d6840707ae2c3c69482030d6e1ae42bb8579164e2c542f68d8508c212dc375415b964a084457b414f84b607da0a2c3e70176037209cc44d088214b2099c9e5137a062c4fb4131827205140b28133150204c452e41338266056a09cca4b1486053c09c896302ca28c20a4c1451496290c0a78962828b05144b6814312d105160a4814485bb0aa4155833900350b6e284801b0a050b662088ce4856335444fc418d831a0ac208ec1cf04c6047216ac073193d0b360008a06857f021c07c42b1856228ea15ac2b5057d0b261ab82c5855e0c4a08ac001058a04544f942c58002278208ac18b137100c6018811518aa168215bcc190bc20ada15fc2bf147906365368a35031a2922161c4c908010afe541818f14c90ade2b2856b095e2dd215ac2b5149a062c53742b5831a28da159c3c1077e0812158ccc114c50a96513829f13e50a8e1b28c351549099e22084510ae5097e2bf85f88467171411f4231851e19f43428161964e2d1c0b0422f81ce0934323828c845b0fa42bf8607166d08ae1df849f16b9084e11184a50b4107fe14e89f883fb0f6434a864317ba0b820fdc3df079907e61fb83f90bf60c520facd65084507c60738d348013002403341ef8c52348440e41e7967e164c68041e1843e2bd20edc38d0715075e666801a83ab330c5df41cb8b6e093c1468b1b15c61a120d9c2ed178d06c623e85a48343195c348866c81b3036422f419183da1d920c4c3b519f9060e1d586b682f7014c4b9417784aa19c20bac24d0b2d055e09d8b3882a718446b84151996a006a09fcb9f003504ee3e4801a826f30cc36a412b9b0204aa096c3890a5d049e12a88c4824b27ec61840eb83c21afa072c0e7080e351a068c127041102b62e38554813f119c0fd4037806e027c09d8139027e28fa01bc0ad006e050c0a58a56815b28b45158151145d027e098813702a5001e56e84cb0876001c0c4407784d2034403c80770992107407b83c1080102364fa808d0a2e146450e408d93e614544f840478502) (ReplayFast.packedGroup 6 0xac2e6805909d2009402780130076186c56688c1082e20bc4528c73039203ac49189f3049209440e98173005e012c437823b0ded0166009880b00560c34022803b00260094027882f115e02cc0e484d306a6020c07186310c662b245f88b15183a0fcc2e9403b808a00ac01d8025000a0dcc009887f114a0e7c19c40458c2e004c460403b8026185c0158025000a0dcc2e684e9037a0dd45e1801b06e6186c01289f303a6017c13a8dbb057d00ae00986131185004e309801300562f0c1f384df0c2e0114339802518da13a40d9805901760ebc269803b0dfa2c9c67083b880b32edc009402b8202004c33980250c2e01641be82ed197a0ba4179805d05a6006c30d85e5008a0f9c20b8bb70b0a0a0c01580df180a16943728267069500ae06b858d0b260f3449e81db120e24e449b854b0055040630b8013004a19cc02c837d00c206f430d81d309d201740228417176e02ec1d7811b09a6047c49a82370d95016602c861b048d016600981010036185c0228bb702360ebc26981bf0ce60f9c30d84170636314402c823708020f0449a8d3303a50166339831b004a00bc26983e70c36105c08f893b03a6057c0b9840100b234cc52f8a93047602e454681911795047e0df84d31505046e12a8253103504060098617008a2edc05dc2c502de22fa024c0bb071a0f342c68b06808b0214009404386120a3a009c61b048e0114021861700260122022c617159a010c0098025008a0c341b68bce809309542d6864f0cfa2c9c2f583b101e20ed2022c3c71055010e30b8013004a013c41688bf04aa046c07588ad061a228a009c025000a0f8c5ef8013085e0d0c2d682f0802700940028bdf164222fc00981231011004e0df8013023e0a2a009c25310d9003e02280491589001600280150af900162be800f000a004c021806a81d706fc1af828f0c6e0272071c353160500ee2d68abb00750366073814e80c7223c12e80ea80773614205889c804b184c588861700c6009401d820d01b613a41b3820d1a0e1fea01dcb1100c6185c44586131622185c0318609159a0d0c1f284df082e0364447888d09a603ac01d888518d613c40808a2281b3018c58886090c260f9426f8acd0686009410680db01c60dcc0e080d911e2238441f88eb00a6005a06cc063004a2c44304861307ca137c30b8acd0686083406d80e301b20dcc269812f01d609dc471412f8c262c4430b802507ca083420b8347007631ac0e98c0f0b220f6a075c5ad09a602a42ea86df0dc21a7c5938b150bd236141d683ef08160cb447440d9911e221406c888c81c7204440787f3101a0cf4278836e81bb221406cc5ad067a1b7c59380eb03e6020c41940258c12009403186171622222a012c617162200943098acd0686018c06e81b5048e338c5ab808100e2022c00d833101b103765668c51038207e44f940d9911e02a429386df01d62212012c613004902a62788884804b038c58886170b32018c0e08acd18a2009410f821d02d100965668c51038203740548229025e27cc0b3815d1372256c50e89cb004a036206ecacd18a20f9406e822703a604440a6836709a604fc03e807b0f822ed20a6c8471516259c0a68a4082d302a40e989f281530d9c269883f0152203a071c1690382185c1218acd01c608dc20b819709d20c6448e41698c2605a20cbc9eb032e0b320b4cb11048d02a61b9836911c202a447540e39622018c30b841701c62ee40ef80f701f210ac1e083cb06ae090c0b480711a6e1f0c3e0880f1782341c03e836686af038c5888063111e199c1ab8a0086630d9c269807d0f822f0212ec353110907e6269888c824f049c2a688cc81c7280458881f900c60cc444782431622018c30b80e304ba13a41b9830d103e220444280a90ff509760e982431a6e097437b82390599038e1f284170776038c55a83c104ba34dc0b4c169178a08d212ec83f04ba232a01dc387007507e6588806306ed049e09381f886ef207c438888f04b62802198c1c113d50afe06082be83f320e441940f189a606fc69780ed07e61bfa031c0f100c6173414286170c1223040e481f9159a0d0c19882468673021440583a91a5e0844124866710dd0cc6042880b164221bc05a8211052619fc3408697162a190c6918b71114a0dcc44d41f981e2182441780630c1203c419888b70816185c2e68acd068623040e484d303f20dcc186889b115e09dc4058ab51b2621ba13bc05318a2256a0fcc8c109a60a142e68acd0686072445284e903f20bd44378ab504ee3414405433181e2185c30488c100c6173420b8387072a202c269833106e60af444d823507650cc6304839510160f9430b841706620ce4683436f984a1b7a13bc9f304ee281a186c369159909de10e81d281e309dc03186170b5a03c45668343010a0bc61b78b21061a1da43b2827519c6072426980c50102022c4338865081613c417840f187462ad4078433d89e20d4c2ea41d589a20dda078c61700c60ed42e683e5078e072407882550fe2134c26f8bc309d20ecc41040f18b5a0a3c07f867d0cfe13bc5648b27162a03c455d84df104503c65df83b10b9a075407883f30102361419e8c72878f16b40e483c704aa209426984f106a6175436f86e10d3e2c9c58a85e91b0a0eb46a643c78b5a0a3c07f867d0cfe13c45648b15104a20045ce84d307e6)) (q (ReplayFast.packedGroup 6 0x56120888b048622fc2038d97118217142bf8014803f0e6c459401b912e34ac45040159b3e2fac455400d801a1e14055837100350036055813b010e025c3da83630206014c00f800d002a019400d82a712aa255c1b58cb11951025e099801f001a0054055813b00ca040c08b809702b2343c39f409782060f5c09681331a52045c3618639015604ec0ac801b05560aa419d80810e7e014c1b18096826704b40438133080e02ac09d810300360aac15487d30f8a014c1b18b1f0d6e1b0c564863902a20cec04086a702b21d2c0b982871add054609980ab02761f4c081801f001a00540328d0e826704b4203801f001a0054055813b00ca040c043801b089e114c21f8607066e05441aa85c506860b9c1ee808104922eec35b8ac91ade04cc687873f0f522fa448d8796825b04b40558183003e003400a813b00ca040c00d82a7033214046d786110fb205ec3e94199803e003400a80ab0276019408187ef0fa2181c687418380360a9c1548ab9185e1fba096c01f001a0054055813b00ca006c153812d15720dac3e881d905ba07141b18974825b07943bd812d0156060c0ac87408307040c00f800d002a02ac09d8065054e060c02982af12a9060e05587770277006c15383148267056439e412d82060f5c0558087022e1f0c09d87b718f21adc5648be703ae1e9a08bc3d704aa35e435a87110bda13bc16e82e7068602040c184288207007c38f40ab810e1dd400287850f12007c38f844f087e112c00f80ab001a005455286c30d0e06741d48d2f041a08443a78769020613942b9878d15da134c0328d06820709240eb8b8b0eda093c3c840ab854e32c2043c241048a006c20c812d1856006a00fc01b083232bc227801f03c636f4225843f03e60aac1c4801b0832021c3ea84e5080206641f684df048208f430e803a810f006c0438419025a006c6158246810f36f4043801b071217645b740879b7a003400a801f05aa006c1f684df010e0a9c65e843f001a045c2e680cd054e040c113822503a6334409989e9133602ac4f6410387da006c20c8caf17221da43c087370f0a30fc3c84087801a007c2298087020507ce00d836b0a120b720bfc30309820c9a060c21d0181048e057825505190086530801b0041030605688c90245013630c822300990186060808701f100e61108061007205fa0f6c1df0525079e203822e8237014c53c83630235077e33e86850d3e2d1c64341c7937e31040c589e68367210c40c8699108906b61f4858305de076c5d741978af2065c5ea419f918621b4558882c832f121c3564191880a180a0bbc051012d05ce1eb80b30c5631a2068c0d11a3105be2ab805c8023207440d8101105d0026008800882d710841b084931a7905a650589ff03da27420b3c051038e0a8a08fc16706b6047a0b3c815069e204a0b0c35d0091057e126864e812b094c04a415d843e0c4a0acc45305b5053e20c82ce829b184415b413797be04da09fc27d03cd04be1e1822a824f16041a64123894a1692043c08b0036021a08fc345102d047604080fa823707f435d40af84aa02ba080c6a9173503ae04083510329038e0968bca81bb00dc557814881b3073c15040d78dfa058438240bb8c320472057c67d02ee2b2459383f307e23312054cd790d0a0a3a046c5cf0aae2d02038c24d065e2d32031c2111935017e20184d31aca2aa202ec40705fd012e203804a80b330c44fd8ca280972ddc59d4049880a05aa022c053063a02ba021c6e715821b9c1ae86b90d2e348a01ec1bd16b100ee0008a26804b09346e34005800a268a00bc1bf13f1004e0298358801f084405a824b00790016304800500760b0401d8673000a004c30d86170c26003c02c8bb7111e220c446881f1116075437e8b270085003e3098617001e00ec33983e7000a004c30d8025082e01745e182f305d2005c5db888f1106049c02288d91116075405482fc808b235c47788ed11d6036441f40178036040c5dc8049035a067c0438441089a1ef4271808c801f009401d8673000a06cc1a183e70026186c1218617001e0db4445801704860d9c1a18b55103e220c5db8881110e0abc5f1870b111e010e5b2885e802f0d9c27488ed11c2239c0e08409055e14ac54383930922074c0b98557180a1692007c2430026186c002861706ce13a401d8673004a105c1be806100ba21640e989350d9601fc11b807115e2263c4428083103d0016007861b0026001436387fa800b186c00986170c26001401d888b004a2edc447867306d2005c07480dc802f19cc1b48343009e23ac0e080168077003c009861b0ff50016012861b0026003c0028085103d001600287f2801f182401d83e5001e03340128acd008a2f3a01dc00f0c2e00ec06680130c360094445804300c50116176839880872f0c5e7400f819a00941f280430dba123c032800f0b160f6a021c6090c2e186c009888b0c36004c01d830d00c500ee309803a800b0dcc002403b8c36004c446402b848620b2009c609008a010c01d802b002620bc43f81c901ce0bd4025405982b2040a021c085005500ee01d86170056004c012804f118220bc02188a500b203aa021c0130c2e23040e4803b105e00ac3398343004a013c18688af0106010c02cc25100972edc437403b96a600ae30b8013007600ac460880b105e0eac43f402b8c2e) (q (ReplayFast.packedGroup 6 0x101c41383cf021b0904008410b801600a2084cba3048d032e084882302160014414801b06b6207c26a81bf01962ff41cd84ef104e049429340cb8afe207c41682470196367c41240cb800a20a41ad80ca82172d0c6be410999fe007a083c1bd11190416002837b1111040e0cf8808814309f41ef8cb1169e11ec050856701a103f6121826f0c3a2a52060c86d09b2218a006c00d0181034600680d080d7003403540c9801a061a062c00d029d030e006814c8157003409740a1801a04fa04bc00d014102560068bc080530034014408f801a058a043c00d018501fe00680c480ef00345804075801a2cb2039c1a5006d016e1f685a4806b36145b3887e805b09040028879117a096c12c882904ca21a200cc0190482130a00ccc27003e0c941918035003203245a584e508ae007c185802d13da26ac4f789eb00b627c2016c01f061601d403b818b13ba00b40398a6a805b062c0a1802d00b62692016c02d00b603f40d08a7680ef26d400d8523136d01d603a8a5300e6294203ac18b14ea29cc039c5230035006600f8325064600d400c8917122a05fa00cc4bf097a309c00f8325063e0c8c01a8c9d003e05fc488818b0036006428d893080b711ac016814b05ae306c22f4035803e0c7c03982d91b120a7c1c886c1006a0e4402d823480e7007c1928cb080b706241df85a28073076c2004035876e0f0c2d1401f848a006c6398317003e003402d811115aa2b4c21d843d0016084c122807318ea016c0888ad308e6006c639810d0c1600d445180390d7219a403a403980360d6c122842118ee30c444c83d7116a00e44044035848a31d402d801b18e6043401a88a51b0a1c0c33580758382064a01ac01b06b6091402d811115aa2b4c111803518e60c5c00282411a1a01dc03f838300ea25144a1407795d60efc1e186ca80e7016c0888ad515a610ec21e8245003631cc2628005113e22ec039860b117a07541208cb10dfa1c1443c88b1164e1a6c1648b9b112a2bb44344073801a002c1094065848201da02dc317048a006c639805b022a007664989230039016e122801b18e60c5c00fc1b5054900761208014803324b44978400802f3724626401580f201cc161400b80161dc400c80170ed600543c7801d0e6a039c6148cdd08061e2c1cd877e803b005c3b5805b002b005c3b58065002a1cd400e80850eca305438e4015802e1dac00a8019020a111c043878b003e03940f3871d036a08343038da3040e03743a64087967a0052032c0170ed6021c39a824d00c9021e00b876b002a006400e80850eca1c7448d8b8d0f15019600680190d0a2d1c554877f0cfa2b2400b876b002a039c6bc8b13169a191c38e80b10eca10142038cfb197a161c3bc878b05720b4200bc065002e1e3a032c01904861e2c0328d970e690196121878b00320424085823f010a1e3c38e85ad07ae34a435b86c3164e1a1c592876504e236041068d5a802b006c00a876b00ca00640478735010e1e3c12a8026811f006c00a876b00ca0064084810b047e02143c7871d07ae056c69487650d8609bc6c08687041a0ea2013c407004d021e2038109021608cc124802781e206fc1d28b58802f04240858144802b005c3c580150032021438e891b004d005600c8735049a019420381310029019600b878a803f093400c859f0f15005e00f8065002e00643c7801b05d61cd2032c01f002e016e3c7805b004f009c3b2405b810a1c742db80950031009e063858304f634fa00fc2430ed5005e3008b090b7205b45c5827d16be00641cd80170e8a21ac3d7808f0fb900762c38107021609fc063820a803300143c1400b803e0a6414f82450212041c0058139035d002e006844d003a007c14e800b00321104228829902560a7c08481050216063451982b503d61d9200fc00d089a0074013829b001600642208451052e04ac00f8764804f0414083802705621d32013c223054209240828109038d007e083810b02d1006e00a80051171005600a88c100ca20ac013888b0036201c00f887b049e16dc04a886b018e189c13d80cf01f622ac428808106a2070c10a81df0521007e013888b002a230400d8807003e056c435401f802a2304032882b004e222c00d880707ae189c0678b7f115621440408351038601440a34015804e222c00d8807002a20ac140804716be22ac45f85f706a21b0c31c801f10d6031c06780fb10a202040ca401f802a20ac5af88bf004e222c02388ab0bee1b0c343801b100e08446ad4015804e222c00d8807002a02cc43d8b13049a2b242cf86b7117e2aa400f401b804e222c042882b002a21ec03288c100b622fc0728087003621aa043c73b061d016e013888b010a20ac03288c1002a21ec1cd8b8b116609f41c04027810e025c02d882b0f42201c1eb8d290d6e2c9c013860b11822e6c120887a804f201c02d882b0f420f5c69486bb0c86009c4288223080e090443d8101009623042ab8c611639016e403805b002a21ec43581f1012f091445f405b900e005443d83d700ca230430288bf1a521adc564805b185622aa00dc0851056005443d80e704ae2fbc5de8ac911661adc3738a790035021e00680851056019446087870051019600a887b00ca222c6148175080a100c45088b3091e0d8c44b4065802a21ec1bc8065002a21ec30a8c8c80cb005443d8c91117d) (ReplayFast.packedGroup 6 0x14c2028085073621f403181cb019e00aa02ec39b0045014e042805d00a6031c1cd806280bb03a4011405380a60e6c451405387ae021420e839b1962123c03182ad1132160c1b18a7900a607ec35d82c705c5010e042841d01d2002c121804300ba202446188a30046018c15e838707be031c2c18271018a32c424782ad113202945e6811a80bb010c042841d01d2002c030880b114a008c1c383df00ba01f42d58401060a02545ab4061810a03a42d6802307be01743ff807d001609d4030405d87ae017402fc557169d010e1218085050a010c40488c307ae018c5bf8081020e0582026c01104aa09340f7887f0d4621f2022c00b004202143fd83d705ca217c632824900fd008e0088023010a0164022805f0ff6200c3fc824504ca100c40487f71ad2006c30c804d0fea06e4036880b173615ec12c870b18ce2a1458a8363041a2bcc2f787fc80bf011402f8065018e0994447827f01f6020409a801b02ce10b4423406580be011403280ad111d0196042805900be002c122808b10fe09b4305857f03d2019462f8c6100760e2c63f8074811709a4122806501ee00040518d670ac2182c461405f808a017c43b8887048a0994044809f10cd017e022808500b2017c0478aa90d8618e435b8b2704ca21c42db8247011617ac1d8827b0b06031c07d80810182033c42340c195521b0c31c80510372059c5d886a7003608346b088808117031c12480fb0102022c0678885108e0d440bb405f8806011404f8871048a2aa443e86b9162a017c6c2409f810a0164080408f90be2174122886d1ace017e0328000808b021402c804500be023c0ad885d10ce093c01ec4030079023e02f8045050a023c04f886f015b2d7c123409f88060844598824b10fe01b45c7801a811f017c022886710ee22dc48d8b5f1169017e02280850fee1fe41258803080601640988101003601b44054045808a160c063808500b2002c02f880308062aa4067827b0d861fd407d8687038602045ac8293013e093c10687fd101608241f481a30356202404785b30159017e042804500b2017c0de8aa90d8618e420180c716b2326c124824f042a03ec04086a7018e160c10682090016033c0d5885510922f6c0d183e9011e16ac01580ad82de1ba202fc0c70c4e033c13d88a7109a03ec1a88215038602040f64059879e0f5c4014045810a21dc55486c30c721fe40638627019e09ec43a884501d603ea011c0110192032c02c824304822234011888f04f215fc6088bd90c0e13bc056801a8047090c1208085111a16b442f857b0ff602d43b7877308060f3c1c2840f1552017c02e86b70d721aec00d85590ab62c9c58a864317aa065c6c2802309de12dc31184cf09b2211c36d8883039a13dc1708045110101660de8243010a0164069806308060f3c07080c104922d62070c0851b521fda060c05901a6090c04280630b5a100c1e7815b1ada326c02f805d10d61adc35c86c3041a08542ab8b27162a18e44218d85095e073426780c101c20f2c2ba80fb17aa020427786a705c22182070c1370b4a21841de811d0d4d018e404815b10d90166042824304f215fc5ec860700b2006c404886d037e018a069c085101621bc10881bd1935016613c857f18222f6430384ef003606fc02c40cb90ce09041218085110e22d4401821102b635b445b86c304f215fc5ec86070d0e0ea400d40c996420042056c1c100b30d9402c402b90a608544044011800a20a4065881f021603842ab8cfb104e0f3c1f680110b06087c2d281f70056091c05680bf105a101c0058043007a2aa441182490d7a0824371812701a6187425380c881c3004408580bf019600ac123821f07da0014414882d080e002c0218823021a209c1c38cbd1a560af407082ad1042031402784cd1049043600288290022032c40f802b048e20b41e78aa900ba1af42d686e301a620ba085c0cb000a00ac416881f10521fc46b686bd0dc61b0c34386b9162a0f5c2038011048e0ccc6ad803d1032083412480d3105e361437b82390001034e6938273003613bc1b28d248197004400288290056032c10c85830fe20f5c120881d105a101c6b484250096006c35d85571866186434a864310422bbc2d0805306c6034c41340cb805620b400880051052090440e8217104e0f3c6b4806f003500ae122802b0fe22edc008402b802200ac48c882e8057207c01586c30d0e0ccc40c8243001633ac1468d2f051e083400d81b5018500ae00288291552042a008c0051052206c00887f10056207c10880cb105a090c0f78b3102170e6c41340cb9036001441480110fe200ac40f815b105e08442e68d6d048e1b0c343828d052609240df8ba70c0e006a015c00510520914008802b105a101c3f883d7021900ae122882d000a20a400887f107ae098440e8cff1ad2006a008c00b021600440158cfb197a11ec2bf856d0ace0be4123402b8022042c40f881b000a20a44138aa90d861af434386e3005620b4123864f1ab6092410788190afe368c608801b09de0b7a015c0cb103e002c12181ef1a5e055c00d40118216207c40d8005105220bc2bd82530222209c1e78403040600ac00841119036042c40f8253000a20a467d8557161e0e6c416410b90360914416810b105e04440028829080e090467d881d18ae155c06b8b3a822300144148245105a)))) (q (q (ReplayFast.packedGroup 6 0xc1c0878001181a011c2ce88bc801b001400180071112090c13c88bb19c222f2003c00d0c32001c006c003000a0032003c00300220a6c1208007002633fc0164013928224fc00a8a4e8023004400180410059004650880078006001413488290492001c402824110f205c4328826b04c61c4c1884007800a000c003800d848a003445d40078c32089406c829507da301c06f8c0501b633b41e28b2b005e019a001c0130006005c4478019111a001c00880450045001e00980030032223420380070d7e1b9c6348aa91102220c3fd8d2b110d001e0038003002600644468407002e223c00586b70d721aec3448b150c86217c6c28af304de160c26c84d30aae220c00d8d770002211c11c818502ba1fec1eb80b300a20354106820500fa021a00cc243000d005e0038ba30036000c009857f000e090c44684d3080e1dbc3b98d911b3e13bc442834f1a160e8435b86b90a4a328c34f8b150376174c2e783f50b6216bc22d8cd9065a0b2c35840138482001a006c2450036070426981ff00320a92003c003001a004c0038017003a221c001888f07363244446401d8806000c0038017111e004c614800c802f001c0098003002e2e2c6ca8249106e221200bc247000f007467f801d039e1864009800d0176007c00b8021000e088c25782a1006215140d481d0800f001c56f8113149e0a542d04021801a004c00e80bb003e03a4010802503662152012c1cf0c32009c014893f1282005200bc00d0026007405d801f048a133c00b8479004a130c0134029852a01ca013c1cf0c32293c14a803702920374094802f00d2015a00bc4cf0176007c12280e90446008426280171962040c02c8d66804b215442988570652101c0794021839e186411184af02f20a840d281c6803f095c12d886e803b006c122801d0042007c00c40218c16106c010401d8036091400e801f003224ac010c929002a00ea00fc1c103fd007600f8245003a002c03e8cab078a02f405c80e2803b091414e8019053e0a6400f801b002603a403e807b00420454649801d00f2005426484d300720acc081402199ee0704077401380260174123400d800621c4006887f0026008400d80250ff22ac405d885c804b000c43880210036073c30c8245002621f4006887f0b5a101c037885d13f223d40498d8a8043000c4388245002621f4006887f0b5a101c26980350dfa1c143818b27168e1b8c210887318d22c8c3fc885d017e06b419e88748027002c0088021004500360018871048a21f4203800b04d6182c0148cff1856097c3fc801b10ea16ac1eb84d3069e07d2001c1bd001a000c00980110016009407380e506820a3c09082f50162191c461886d01420222012c003004a21f4006801300220a3c05788c30afe367c41b88ac804b00340098011080e08c4054828f16b219fc342864707aa2c545a383f90ba2342c01285570ff2202c02c87fd045a0e5c2bf8d9f023d009600980111a520f541d28aa9080e0034118828f01da19fc1fc8b150ba2155c67d88b7112608b4013801a80130ff42c183ed03c202fc64c8ab7175e00245fc400d801a000c1428246801b004c008825504a2000c006886f10da15fc5d18d911b3e006c277803f10c90036009801104aa09240018285000a160c00680251016086c10f80bf040a010c35c8b15007a155c6d6805b0226187429a853d0229010e5548b73116d00f600188c30002173a012c00311860a146b686b90d862c54343833310aa2fdc10e8025003600ae6bb84af02f90096002851309a61874046400d8b06000c5d18d911b3e006c277850b037e00940068809115a0f5c1a783a10852149c361868700020a4c0d38239040100362c1800b080e134c01f880118d21ae43618b150d0e173c1998557001a212a012cba3003606fc2c18d9109de0a146cf8b430006004c008800b07da086c0f0821f017e0774068814103620094203803f109605ac44884a91b41009619a88ac8007090c0098011000609245c58d4080070e6c001801b037e090c0098011051e19f43428ac9168e35e4554880310ee2fbc5db886680070e6c0098011005636bc00184e106d60c041e8803d008606f4024820d16fa009405b880b043e21ba024c00b009221540c0807110162c1443740498c223064257807709f6150a021c03d00260044057815e807b090c01e88768007004c00882430b9a01340158daf0016012c009801104861734026802b1b5e064461488b7079e2294308800b037a0d7463c850900060124361880b010218e404b8b87013a215402a889a80572cf4015819100261734121804d0022002c021804b90fe02bc091828f041a06d40db80c31089010e00985cd0486013400880e7185208bc323820d051e06d40db80428057004c008802b007a22dc5eb88a6807b004c2e68243009a0f3c01e40438016030c42a402b8016055a009c0e9004600ac005828100fd000e1ae8aa300061b0c10882150c7221bc42a80130d66226a015c0e900460214025880b00861fe4127802b080e002c0e58231161e035c10681b50aae361426782e50fee319409e820f07aa0d0c29087f50ffa006c15d8aeb096602ac2a3404b87be00ac025838f0086056c17287670ec6059442e404b80560f5c021887f00be012a015c0e900560174461402b810a00ac40480e900b900ae07480230086) (ReplayFast.packedGroup 5 0x22241268011100a02fc2c1821f0026006c00788bd19b622a4287827d1a5a00242ff400f800600140068879000220a4003800f1111004e0018005001a21e40088805000220a40038889006622f4007c24d1615003600180050022201400680bf0b06087c00980071112090c45d8001105209bc0ae82090476003c00d84d3002a095445e841b19e629fc49986f509d100560078003000a0044402800d04de057411d821f017e160c1048013000e29ec67980fc801f000c0028011100a003410f80bf0b0609bc10481190436213c1028013000e2224007828b152a29ec53486810a8214ec0cd866115222a4c4c88091031e0552006c0050006001c444824311760004414886904a2005400d8ba3001900560018005000220a443480b7000e222412880168023005400d8003000a00044148007111200444348251019a04140598b8510f2005e12180f1117500560018005000220a4003888900220334082801504862e1443c4015800600140008829000e2224008886904a2033408288bb002a003645e85ad0019005600381088023000c00280011052001c4448011002621e45c2820d042a213c0da8003000a001c444800b037e091c061801a802700140018007111206fc0db801b109e087401540118006001400088290166001c444839d10f2090c45d8011117a09542d680ff051e03c4277867d0cfe006c5648b151ade2aec040889f1876020c4544011800a000c0008829000e22241ce8879048622ec693801b04e613bc28788a9184a0d4c053400f800600140008829000e222412a824d117a349c43c4001800a000c00085bb000600140038889001e006c0e483530002020404d8003000a001c444800f003607240428805052606741908104801f01b40018005000e222404282e510d2041445e8253001e21e42db800c801f000c00280071112090c1d388ba8003000c0028007111202144028001020a08541904001800600140008bb310d100360018005000e222458c88bc8003001c671824700022e340018005000e2224042880519c621e412581bd05121a0c31a867d164e003c44a8247016a000445e84130af616dc19f85f111520e6c27788b102a60e141e9889f0d560d2419580988003001400180071112006c0e48085100a03e407a824901620f240638869020a0a2433e867f0d022c9c58a8643001a2dc443c889500020044027805105f6213a008c005000602144028b71112a03541e988b10736123c45d8c5d113d0006005800100fa01ec0354001800a000c0038889068603e407a80c710d2021440282490036072408282890cfa2c9c006867f0d2e0f241e0889f06fe)) (q (ReplayFast.packedGroup 2 0x1c44481c9000220a407888bb0486003a009c0050006001c4448001001220a4006886905ee094405b84af0036005c0028003000e22240e480011052003e1a08878801b000c0028011176e2012004c003000a000441480071112003443c824d01ce002457d88688013000c00280011052003443c80e7000e) (q (ReplayFast.packedGroup 1 0x94405b800f0036004c04b88ba802700140018009041a004c008880507da001c0008829001a21a405b888904a2003c00d8c01074e22f2007c0050006) (ReplayFast.packedGroup 0 0x1600140018007111200044148011100a0024006886905ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19017 : (runProg 6 (evenMask 217) (s19017,get4 s19017 0) p19017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h87 h90 h94 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19017 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4984 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1407,(R (R Z7354 u16 16) u80 80),Z1407,Z1407⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R u124 Z3291 124)⟩,⟨⟨Z300,(R (R Z5608 u26 26) u90 90),Z300,Z300⟩,⟨(R u87 Z1618 87),(R Z7651 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2575,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5967 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z1918 109),Z2819,Z3875⟩,⟨⟨(R u22 Z1050 22),(R (R Z7061 u16 16) u80 80),(R u22 Z1050 22),(R u22 Z1050 22)⟩,(R Z2100 u72 72),(R u124 (R u107 Z3033 107) 124),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5238 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1456,(R (R Z7390 u16 16) u80 80),Z1456,Z1456⟩,(R Z2456 u64 64),Z3319⟩,⟨⟨(R u1 Z414 1),(R (R Z5628 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1676 u80 80),(R u124 Z2659 124),Z3682⟩,⟨⟨(R Z962 u23 23),(R (R Z6268 u16 16) u80 80),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u70 Z1982 70),Z2856,Z4076⟩,⟨⟨(R u87 Z1183 87),(R (R (R Z7184 u16 16) u74 74) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u43 Z2212 43),(R u124 Z3100 124),Z4500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z7430,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R u113 Z2510 113),Z3432⟩,⟨⟨(R u107 Z551 107),(R (R Z5649 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1780,(R u113 Z2713 113),Z3763⟩,⟨⟨Z999,(R Z6628 u64 64),Z999,Z999⟩,Z2048,Z2886,Z4232⟩,⟨⟨(R u22 (R u8 Z1217 8) 22),(R (R Z7307 u16 16) u80 80),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,(R u107 Z2234 107),(R u109 Z3143 109),Z4582⟩⟩,⟨⟨⟨Z187,(R (R Z5589 u26 26) u90 90),Z187,Z187⟩,⟨Z1602,Z7567,Z1602,Z1602⟩,(R u49 Z2527 49),Z3510⟩,⟨⟨(R Z615 u74 74),Z5759,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1859,Z2774,Z3827⟩,⟨⟨Z1022,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1022,Z1022⟩,Z2066,(R Z2971 u26 26),Z4312⟩,⟨⟨(R Z1302 u90 90),(R (R Z7328 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2272 107),(R u94 Z3202 94),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4989 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1411,(R (R Z7359 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2334 45),(R u124 Z3296 124)⟩,⟨⟨Z344,(R (R Z5612 u26 26) u90 90),Z344,Z344⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7677 u64 64),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2602 113),Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6233 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1939,(R u87 Z2823 87),Z3881⟩,⟨⟨(R Z1093 u86 86),(R (R Z7065 u16 16) u80 80),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u109 (R u107 Z2139 107) 109),(R u107 Z3045 107),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5242 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1460 u90 90),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R (R Z2460 u16 16) u64 64),Z3328⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5633 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R u113 (R u65 Z1720 65) 113),(R u124 Z2668 124),Z3712⟩,⟨⟨(R u87 Z981 87),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2006,(R Z2865 u64 64),Z4100⟩,⟨⟨(R u87 Z1192 87),(R (R Z7294 u16 16) u80 80),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2218 43),(R u124 Z3104 124),Z4520⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5343 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1572,Z7449,Z1572,Z1572⟩,(R u113 Z2515 113),Z3462⟩,⟨⟨(R u107 Z558 107),Z5662,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u43 Z1789 43),(R u113 Z2725 113),Z3769⟩,⟨⟨Z1003,(R (R (R Z6748 u16 16) u74 74) u80 80),Z1003,Z1003⟩,(R u8 Z2053 8),Z2893,Z4248⟩,⟨⟨(R u8 Z1221 8),(R (R Z7313 u16 16) u80 80),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2239 107),(R u109 Z3151 109),Z4596⟩⟩,⟨⟨⟨Z191,(R (R Z5593 u26 26) u90 90),Z191,Z191⟩,⟨(R u87 Z1606 87),Z7589,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2531 49),Z3528⟩,⟨⟨Z724,Z5768,Z724,Z724⟩,Z1870,(R Z2784 u86 86),Z3837⟩,⟨⟨Z1027,(R Z6828 u64 64),Z1027,Z1027⟩,Z2077,Z2978,(R (R Z4424 u26 26) u90 90)⟩,⟨⟨Z1360,(R (R Z7332 u16 16) u80 80),Z1360,Z1360⟩,(R u124 (R u107 Z2276 107) 124),(R Z3232 u64 64),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5020,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1419,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u45 (R u43 Z2393 43) 45),(R u124 Z3301 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z5618 u26 26) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7742,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2628,Z3639⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z6242 u16 16) u80 80),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z1960,Z2834,Z3885⟩,⟨⟨(R u22 Z1108 22),Z7129,(R u22 Z1108 22),(R u22 Z1108 22)⟩,Z2175,(R u124 Z3089 124),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1489 u30 30),(R Z7410 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2484 u80 80) u110 110),Z3392⟩,⟨⟨Z512,(R (R Z5638 u26 26) u90 90),Z512,Z512⟩,Z1745,Z2673,Z3735⟩,⟨⟨Z990,Z6338,Z990,Z990⟩,Z2020,Z2875,Z4120⟩,⟨⟨(R u87 Z1199 87),(R (R Z7299 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2224 43),(R u45 Z3113 45),Z4540⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5348 u26 26) u90 90),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1578,Z7468,Z1578,Z1578⟩,(R u113 Z2519 113),Z3467⟩,⟨⟨Z579,Z5685,Z579,Z579⟩,Z1833,Z2748,Z3795⟩,⟨⟨Z1007,(R (R Z6767 u16 16) u80 80),Z1007,Z1007⟩,(R u8 Z2058 8),(R u113 Z2928 113),Z4268⟩,⟨⟨Z1245,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1245,Z1245⟩,(R u43 Z2244 43),(R (R Z3181 u30 30) u64 64),Z4616⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5598 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1610,(R Z7611 u64 64),Z1610,Z1610⟩,(R u113 Z2551 113),Z3557⟩,⟨⟨(R Z749 u16 16),Z5788,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1881,Z2795,Z3848⟩,⟨⟨Z1031,(R Z6862 u64 64),Z1031,Z1031⟩,Z2083,Z2989,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨Z1365,(R (R Z7338 u16 16) u80 80),Z1365,Z1365⟩,(R u45 Z2300 45),Z3237,(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5195 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u124 Z1446 124),(R (R Z7380 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 (R u107 Z2419 107) 109),(R u124 Z3308 124)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z5623 u26 26) u90 90),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u94 Z1655 94),(R Z7802 u64 64),(R u94 Z1655 94),(R u94 Z1655 94)⟩,Z2651,Z3675⟩,⟨⟨Z936,(R (R Z6250 u16 16) u80 80),Z936,Z936⟩,Z1972,Z2847,Z4056⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z7175 u16 16) u74 74) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R (R Z2203 u74 74) u110 110),(R u124 Z3096 124),Z4484⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1497 94),Z7423,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2506 113),Z3399⟩,⟨⟨(R u107 Z542 107),(R (R Z5643 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1768,(R u49 Z2688 49),Z3759⟩,⟨⟨Z994,Z6602,Z994,Z994⟩,Z2043,Z2880,Z4206⟩,⟨⟨(R u22 (R u8 Z1213 8) 22),(R (R Z7303 u16 16) u80 80),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,(R u107 Z2228 107),(R u109 Z3134 109),Z4568⟩⟩,⟨⟨⟨Z175,Z5378,Z175,Z175⟩,⟨Z1585,(R Z7511 u64 64),Z1585,Z1585⟩,(R u49 Z2523 49),Z3496⟩,⟨⟨Z611,Z5716,Z611,Z611⟩,Z1850,(R u22 Z2754 22),Z3818⟩,⟨⟨Z1017,(R (R Z6774 u16 16) u80 80),Z1017,Z1017⟩,(R u8 Z2062 8),Z2952,Z4284⟩,⟨⟨(R Z1278 u26 26),(R (R Z7324 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u43 Z2251 43),(R u94 Z3191 94),Z4648⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5603 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1614,Z7639,Z1614,Z1614⟩,(R u113 Z2555 113),Z3591⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5819,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1887,Z2815,Z3866⟩,⟨⟨Z1037,(R (R Z7054 u16 16) u80 80),Z1037,Z1037⟩,Z2092,(R u43 Z3016 43),(R (R Z4438 u26 26) u90 90)⟩,⟨⟨Z1389,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1389,Z1389⟩,(R u45 Z2311 45),Z3260,(R (R Z4980 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4985 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1408,(R (R Z7355 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2330 45),Z3292⟩,⟨⟨(R u8 Z309 8),(R (R Z5609 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1621,Z7663,Z1621,Z1621⟩,(R u49 Z2576 49),Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6105 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z1924 109),(R u87 Z2820 87),Z3877⟩,⟨⟨(R Z1068 u23 23),(R (R Z7062 u16 16) u80 80),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R Z2101 u72 72),(R u124 (R u107 Z3035 107) 124),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5239 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u124 Z1457 124),(R (R Z7392 u16 16) u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R Z2457 u16 16),Z3322⟩,⟨⟨(R u65 Z446 65),(R (R Z5630 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1678,(R u124 Z2662 124),Z3683⟩,⟨⟨(R u87 Z967 87),(R (R Z6278 u16 16) u80 80),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u70 Z1985 70),Z2859,Z4080⟩,⟨⟨(R u87 Z1184 87),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2213 43),(R u124 Z3101 124),Z4508⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5340 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u78 Z1555 78) 94),(R Z7433 u64 64),(R u94 (R u78 Z1555 78) 94),(R u94 (R u78 Z1555 78) 94)⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨(R u107 Z554 107),(R (R Z5652 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1781,(R u113 Z2714 113),Z3764⟩,⟨⟨Z1000,Z6658,Z1000,Z1000⟩,Z2049,Z2887,Z4236⟩,⟨⟨(R u8 Z1218 8),(R (R Z7308 u16 16) u80 80),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u107 Z2236 107),(R u109 Z3145 109),Z4584⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5590 u26 26) u90 90),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1603 87),Z7568,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R Z616 u80 80),Z5760,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1862,Z2781,Z3829⟩,⟨⟨Z1024,(R Z6792 u64 64),Z1024,Z1024⟩,(R u8 Z2067 8),(R (R Z2972 u26 26) u60 60),(R (R Z4421 u26 26) u90 90)⟩,⟨⟨(R Z1304 u90 90),(R (R Z7329 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2273 107),(R Z3205 u110 110),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1412,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u45 Z2335 45),(R u124 Z3297 124)⟩,⟨⟨(R u87 Z346 87),(R (R Z5613 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7678,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2605 113),Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1943,(R u87 Z2828 87),Z3882⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u109 (R u107 Z2140 107) 109),(R u124 Z3079 124),(R (R Z4462 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5243 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1466,Z7399,Z1466,Z1466⟩,Z2478,Z3339⟩,⟨⟨(R Z483 u26 26),(R (R Z5634 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u113 (R u65 Z1723 65) 113),(R u124 Z2669 124),Z3716⟩,⟨⟨Z982,(R (R (R Z6292 u16 16) u64 64) u80 80),Z982,Z982⟩,Z2015,(R Z2866 u64 64),Z4104⟩,⟨⟨(R u87 Z1193 87),(R (R Z7295 u16 16) u80 80),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2221 43),Z3105,Z4524⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5345 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1573,(R Z7452 u64 64),Z1573,Z1573⟩,(R u113 Z2516 113),Z3463⟩,⟨⟨Z559,Z5670,Z559,Z559⟩,(R u43 Z1801 43),(R u113 Z2726 113),Z3773⟩,⟨⟨Z1004,(R (R Z6764 u16 16) u80 80),Z1004,Z1004⟩,Z2054,(R u49 Z2902 49),Z4252⟩,⟨⟨(R u87 Z1232 87),(R (R Z7316 u16 16) u80 80),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u107 Z2240 107),Z3153,Z4600⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5594 u26 26) u90 90),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1607 87),Z7592,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2532 49),Z3531⟩,⟨⟨(R Z746 u16 16),Z5772,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1873,(R Z2785 u86 86),Z3842⟩,⟨⟨Z1028,(R Z6838 u64 64),Z1028,Z1028⟩,Z2078,(R u124 Z2983 124),(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1361,(R (R Z7333 u16 16) u80 80),Z1361,Z1361⟩,(R u107 Z2277 107),(R Z3234 u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5029,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1421,(R (R Z7377 u16 16) u80 80),Z1421,Z1421⟩,(R u45 (R u43 Z2394 43) 45),(R u124 Z3302 124)⟩,⟨⟨(R u8 Z363 8),(R (R Z5619 u26 26) u90 90),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7744,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2647,Z3641⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z6244 u16 16) u80 80),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,(R Z1966 u6 6),Z2840,Z3886⟩,⟨⟨(R (R u22 (R Z1121 u6 6) 22) u30 30),(R Z7151 u64 64),(R (R u22 (R Z1121 u6 6) 22) u30 30),(R (R u22 (R Z1121 u6 6) 22) u30 30)⟩,Z2176,(R u124 Z3091 124),Z4472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1490 u30 30),Z7412,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2490 49),Z3393⟩,⟨⟨(R u43 Z519 43),(R (R Z5639 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1754,(R u124 Z2674 124),Z3737⟩,⟨⟨Z991,Z6454,Z991,Z991⟩,Z2021,Z2876,Z4192⟩,⟨⟨(R u87 Z1200 87),(R (R Z7300 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2225 43),(R u45 Z3115 45),Z4552⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5350 u26 26) u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1579,Z7469,Z1579,Z1579⟩,(R u113 Z2520 113),Z3488⟩,⟨⟨(R Z587 u16 16),Z5691,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1837,(R u22 Z2749 22),Z3799⟩,⟨⟨Z1009,(R (R Z6769 u16 16) u80 80),Z1009,Z1009⟩,(R u8 Z2059 8),(R u113 Z2937 113),Z4272⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z7320 u16 16) u80 80),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R u43 Z2246 43),(R (R Z3182 u30 30) u64 64),Z4620⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5599 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1611,Z7612,Z1611,Z1611⟩,(R u113 Z2552 113),Z3559⟩,⟨⟨Z750,Z5789,Z750,Z750⟩,Z1882,Z2801,Z3849⟩,⟨⟨Z1032,(R Z6868 u64 64),Z1032,Z1032⟩,Z2086,(R Z2997 u90 90),(R (R Z4431 u26 26) u90 90)⟩,⟨⟨Z1371,(R (R Z7339 u16 16) u80 80),Z1371,Z1371⟩,(R u45 Z2301 45),Z3238,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5235 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1447,(R (R Z7385 u16 16) u80 80),Z1447,Z1447⟩,(R u109 (R u107 Z2420 107) 109),(R u124 Z3309 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5624 u26 26) u90 90),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u94 Z1662 94),(R Z7807 u64 64),(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R Z2652 u60 60),Z3677⟩,⟨⟨(R Z957 u23 23),(R (R Z6252 u16 16) u80 80),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u70 Z1973 70),Z2850,Z4060⟩,⟨⟨(R u87 Z1180 87),(R (R (R Z7176 u16 16) u74 74) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R (R Z2204 u74 74) u110 110),(R u124 Z3097 124),Z4492⟩⟩,⟨⟨⟨Z88,Z5267,Z88,Z88⟩,⟨(R u94 Z1499 94),Z7424,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u113 Z2507 113),Z3417⟩,⟨⟨(R u107 Z545 107),(R (R Z5645 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1771,(R u49 Z2694 49),Z3760⟩,⟨⟨Z996,Z6614,Z996,Z996⟩,Z2044,Z2881,Z4208⟩,⟨⟨(R u22 Z1214 22),(R (R Z7304 u16 16) u80 80),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u107 Z2229 107),(R u109 Z3137 109),Z4572⟩⟩,⟨⟨⟨Z176,Z5388,Z176,Z176⟩,⟨Z1588,Z7526,Z1588,Z1588⟩,(R u49 Z2524 49),Z3498⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5723,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1851,Z2755,Z3821⟩,⟨⟨Z1018,(R (R Z6775 u16 16) u80 80),Z1018,Z1018⟩,Z2063,Z2963,Z4292⟩,⟨⟨Z1292,(R (R Z7325 u16 16) u80 80),Z1292,Z1292⟩,(R u107 Z2269 107),(R u94 Z3193 94),Z4676⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5604 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1615 87),Z7644,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2556 113),Z3613⟩,⟨⟨(R Z776 u77 77),Z5834,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1888,Z2816,Z3868⟩,⟨⟨Z1039,(R (R Z7055 u16 16) u80 80),Z1039,Z1039⟩,(R Z2097 u72 72),(R u43 Z3018 43),(R (R Z4440 u26 26) u90 90)⟩,⟨⟨Z1391,(R (R Z7348 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2312 45),Z3261,(R (R Z4981 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4986 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1409,(R (R Z7357 u16 16) u80 80),Z1409,Z1409⟩,(R u45 Z2331 45),Z3294⟩,⟨⟨(R u87 Z340 87),(R (R Z5610 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1625,(R Z7666 u64 64),Z1625,Z1625⟩,(R u49 Z2579 49),Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6108 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1925 109),Z2821,Z3878⟩,⟨⟨(R u87 Z1082 87),(R (R Z7063 u16 16) u80 80),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3041 107),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5240 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u124 Z1458 124),(R (R Z7393 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2458 u16 16) u64 64),Z3324⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z5631 u26 26) u90 90),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,(R u49 (R u1 Z1688 1) 49),(R u124 Z2663 124),Z3684⟩,⟨⟨Z970,(R (R Z6280 u16 16) u80 80),Z970,Z970⟩,(R u70 Z1988 70),(R Z2861 u64 64),Z4088⟩,⟨⟨(R u87 Z1185 87),(R Z7222 u74 74),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2214 43),(R u124 Z3102 124),Z4512⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5341 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u78 Z1561 78) 94),Z7440,(R u94 (R u78 Z1561 78) 94),(R u94 (R u78 Z1561 78) 94)⟩,(R u113 Z2513 113),Z3439⟩,⟨⟨(R u107 Z556 107),Z5653,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1782,(R u113 Z2718 113),Z3765⟩,⟨⟨Z1001,Z6660,Z1001,Z1001⟩,Z2051,Z2888,Z4238⟩,⟨⟨Z1219,(R (R Z7309 u16 16) u80 80),Z1219,Z1219⟩,(R u107 Z2237 107),(R u109 Z3147 109),Z4588⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5591 u26 26) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1604,Z7570,Z1604,Z1604⟩,(R u49 Z2529 49),Z3521⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5764,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1863,(R Z2782 u86 86),Z3830⟩,⟨⟨Z1025,(R Z6805 u64 64),Z1025,Z1025⟩,(R u8 Z2069 8),(R u124 Z2973 124),(R (R Z4422 u26 26) u90 90)⟩,⟨⟨(R Z1305 u90 90),(R (R Z7330 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u124 (R u107 Z2274 107) 124),Z3211,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5014,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1413,(R (R Z7373 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2337 45),Z3298⟩,⟨⟨(R Z348 u72 72),(R (R Z5615 u26 26) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7708,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2616 113),Z3633⟩,⟨⟨Z883,(R (R Z6235 u16 16) u80 80),Z883,Z883⟩,Z1949,(R u87 Z2831 87),Z3883⟩,⟨⟨(R u22 Z1099 22),Z7087,(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u109 (R u107 Z2141 107) 109),(R u124 Z3085 124),(R (R Z4464 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5245 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1477,Z7401,Z1477,Z1477⟩,(R Z2482 u110 110),Z3357⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5636 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1731,(R u124 Z2671 124),Z3719⟩,⟨⟨Z986,Z6326,Z986,Z986⟩,Z2017,Z2868,Z4108⟩,⟨⟨(R u87 Z1194 87),(R (R Z7296 u16 16) u80 80),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2222 43),(R u45 Z3108 45),Z4536⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5346 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1575,Z7464,Z1575,Z1575⟩,(R u113 Z2517 113),Z3464⟩,⟨⟨Z565,Z5671,Z565,Z565⟩,(R u107 Z1815 107),Z2731,Z3793⟩,⟨⟨Z1005,(R (R Z6765 u16 16) u80 80),Z1005,Z1005⟩,(R u8 Z2056 8),Z2916,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u87 Z1234 87),(R (R Z7317 u16 16) u80 80),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u107 Z2241 107),Z3158,Z4604⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5596 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1608,Z7593,Z1608,Z1608⟩,(R u113 Z2549 113),Z3553⟩,⟨⟨(R Z747 u16 16),Z5777,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1876,(R Z2786 u86 86),Z3843⟩,⟨⟨Z1029,(R Z6847 u64 64),Z1029,Z1029⟩,Z2080,(R u124 Z2984 124),(R (R Z4428 u26 26) u90 90)⟩,⟨⟨Z1362,(R (R Z7336 u16 16) u80 80),Z1362,Z1362⟩,(R u124 (R u107 Z2278 107) 124),(R Z3235 u64 64),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1430,(R (R Z7378 u16 16) u80 80),Z1430,Z1430⟩,(R u45 (R u43 Z2395 43) 45),(R u124 Z3303 124)⟩,⟨⟨(R u8 Z372 8),(R (R Z5620 u26 26) u90 90),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u94 Z1652 94),(R Z7747 u64 64),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R Z2649 u60 60),Z3654⟩,⟨⟨(R Z933 u90 90),(R (R Z6246 u16 16) u80 80),(R Z933 u90 90),(R Z933 u90 90)⟩,(R Z1967 u6 6),Z2841,Z3898⟩,⟨⟨(R u87 Z1175 87),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2195,(R u124 Z3092 124),Z4476⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5256,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u94 Z1494 94),Z7413,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2496 49),Z3395⟩,⟨⟨(R u43 Z522 43),(R (R Z5641 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1755,Z2677,Z3756⟩,⟨⟨Z992,Z6478,Z992,Z992⟩,Z2022,Z2877,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨Z1201,(R (R Z7301 u16 16) u80 80),Z1201,Z1201⟩,(R u107 Z2226 107),(R u45 Z3117 45),Z4556⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5351 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1582,Z7502,Z1582,Z1582⟩,(R u113 Z2521 113),Z3493⟩,⟨⟨(R Z590 u16 16),Z5696,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1840,(R u22 Z2750 22),Z3800⟩,⟨⟨Z1010,(R (R Z6772 u16 16) u80 80),Z1010,Z1010⟩,Z2060,Z2942,Z4276⟩,⟨⟨Z1254,(R (R Z7321 u16 16) u80 80),Z1254,Z1254⟩,(R u43 Z2247 43),(R (R Z3184 u30 30) u64 64),Z4624⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5601 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1612 87),Z7613,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2553 113),Z3561⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5792,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1883,(R Z2809 u23 23),Z3854⟩,⟨⟨Z1033,(R Z6873 u64 64),Z1033,Z1033⟩,Z2087,Z2999,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨Z1387,(R (R Z7340 u16 16) u80 80),Z1387,Z1387⟩,(R u45 Z2309 45),Z3250,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5236 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u124 Z1448 124),(R (R Z7388 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u109 (R u107 Z2421 107) 109),Z3314⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R Z5626 u26 26) u90 90),(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u94 Z1664 94),(R Z7814 u64 64),(R u94 Z1664 94),(R u94 Z1664 94)⟩,(R Z2653 u60 60),Z3679⟩,⟨⟨(R Z958 u23 23),(R (R Z6254 u16 16) u80 80),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u70 Z1976 70),Z2852,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u87 Z1181 87),(R (R (R Z7181 u16 16) u74 74) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R (R Z2206 u74 74) u110 110),(R u124 Z3098 124),Z4496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5273,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1501 94),Z7426,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2508 113),Z3418⟩,⟨⟨(R u107 Z547 107),(R (R Z5646 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1774,(R u113 Z2708 113),Z3761⟩,⟨⟨Z997,Z6622,Z997,Z997⟩,Z2046,Z2884,Z4216⟩,⟨⟨(R u22 (R u8 Z1215 8) 22),(R (R Z7305 u16 16) u80 80),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,(R u107 Z2230 107),(R u109 Z3139 109),Z4574⟩⟩,⟨⟨⟨Z182,(R (R Z5587 u26 26) u90 90),Z182,Z182⟩,⟨Z1591,(R Z7530 u64 64),Z1591,Z1591⟩,(R u49 Z2525 49),Z3500⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5736,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1853,Z2762,Z3823⟩,⟨⟨Z1020,(R (R Z6776 u16 16) u80 80),Z1020,Z1020⟩,(R u8 Z2064 8),(R (R Z2968 u26 26) u60 60),Z4296⟩,⟨⟨Z1293,(R (R Z7326 u16 16) u80 80),Z1293,Z1293⟩,(R u107 Z2270 107),(R u94 Z3197 94),Z4678⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z5606 u26 26) u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1616 87),Z7647,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2557 113),Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5871,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1890,(R u87 Z2817 87),Z3873⟩,⟨⟨Z1040,(R (R Z7057 u16 16) u80 80),Z1040,Z1040⟩,(R Z2098 u72 72),(R u124 (R u107 Z3028 107) 124),(R (R Z4444 u26 26) u90 90)⟩,⟨⟨Z1393,(R (R Z7349 u16 16) u80 80),Z1393,Z1393⟩,(R u109 Z2323 109),Z3262,(R (R Z4982 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4987 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1410,(R (R Z7358 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2332 45),(R u124 Z3295 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z5611 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1630,Z7669,Z1630,Z1630⟩,(R u49 Z2587 49),Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6202 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1930 109),(R u87 Z2822 87),Z3880⟩,⟨⟨(R u87 Z1083 87),(R (R Z7064 u16 16) u80 80),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3044 107),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5241 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u124 Z1459 124),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R (R Z2459 u16 16) u64 64),Z3326⟩,⟨⟨Z463,(R (R Z5632 u26 26) u90 90),Z463,Z463⟩,(R u113 (R u65 Z1714 65) 113),(R u124 Z2665 124),Z3688⟩,⟨⟨(R u87 Z980 87),(R (R Z6284 u16 16) u80 80),(R u87 Z980 87),(R u87 Z980 87)⟩,(R Z1990 u110 110),(R Z2864 u64 64),Z4092⟩,⟨⟨(R u87 Z1187 87),(R (R Z7293 u16 16) u80 80),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2216 43),(R u124 Z3103 124),Z4516⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5342 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R (R Z1567 u86 86) u90 90) 94),Z7448,(R u94 (R (R Z1567 u86 86) u90 90) 94),(R u94 (R (R Z1567 u86 86) u90 90) 94)⟩,(R u113 Z2514 113),Z3460⟩,⟨⟨(R u107 Z557 107),Z5661,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1784,(R u113 Z2719 113),Z3767⟩,⟨⟨Z1002,(R (R Z6732 u16 16) u80 80),Z1002,Z1002⟩,Z2052,Z2889,Z4240⟩,⟨⟨(R u8 Z1220 8),(R (R Z7310 u16 16) u80 80),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u107 Z2238 107),(R u109 Z3150 109),Z4592⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5592 u26 26) u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1605,Z7584,Z1605,Z1605⟩,(R u49 Z2530 49),Z3522⟩,⟨⟨(R u45 Z634 45),Z5766,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1867,(R Z2783 u86 86),Z3831⟩,⟨⟨Z1026,Z6825,Z1026,Z1026⟩,Z2076,(R u124 Z2975 124),(R (R Z4423 u26 26) u90 90)⟩,⟨⟨Z1306,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1306,Z1306⟩,(R u107 Z2275 107),Z3229,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5019,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1418,(R (R Z7374 u16 16) u80 80),Z1418,Z1418⟩,(R u45 (R u43 Z2383 43) 45),Z3299⟩,⟨⟨(R u8 Z359 8),(R (R Z5616 u26 26) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7722 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2617 113),Z3637⟩,⟨⟨(R Z907 u26 26),(R (R Z6236 u16 16) u80 80),(R Z907 u26 26),(R Z907 u26 26)⟩,Z1955,(R u87 Z2833 87),Z3884⟩,⟨⟨(R u22 Z1102 22),Z7114,(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z2155,(R u124 Z3087 124),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5246 u26 26) u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1480,Z7406,Z1480,Z1480⟩,(R (R Z2483 u80 80) u110 110),Z3359⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5637 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1742,(R u124 Z2672 124),Z3721⟩,⟨⟨Z989,Z6328,Z989,Z989⟩,Z2018,Z2874,Z4116⟩,⟨⟨(R u87 Z1196 87),(R (R Z7297 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2223 43),(R u45 Z3111 45),Z4538⟩⟩,⟨⟨⟨Z141,(R (R Z5347 u26 26) u90 90),Z141,Z141⟩,⟨Z1576,(R Z7467 u64 64),Z1576,Z1576⟩,(R u113 Z2518 113),Z3465⟩,⟨⟨Z568,Z5678,Z568,Z568⟩,(R u107 Z1827 107),Z2734,Z3794⟩,⟨⟨Z1006,(R (R Z6766 u16 16) u80 80),Z1006,Z1006⟩,Z2057,(R u113 Z2924 113),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R u87 Z1236 87),(R (R Z7318 u16 16) u80 80),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u43 Z2243 43),(R (R Z3180 u30 30) u64 64),Z4608⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5597 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1609 87),Z7608,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2550 113),Z3555⟩,⟨⟨(R Z748 u16 16),Z5784,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1879,Z2787,Z3847⟩,⟨⟨Z1030,Z6857,Z1030,Z1030⟩,Z2081,(R u124 Z2986 124),(R (R Z4429 u26 26) u90 90)⟩,⟨⟨Z1363,(R (R Z7337 u16 16) u80 80),Z1363,Z1363⟩,(R u45 Z2299 45),(R Z3236 u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5038,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1445,(R (R Z7379 u16 16) u80 80),Z1445,Z1445⟩,(R u109 (R u107 Z2409 107) 109),(R u124 Z3307 124)⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z5621 u26 26) u90 90),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u94 Z1653 94),(R Z7758 u64 64),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R Z2650 u60 60),Z3672⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z6248 u16 16) u80 80),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R Z1969 u6 6),Z2844,Z3906⟩,⟨⟨(R u87 Z1176 87),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R Z2202 u110 110),(R u124 Z3093 124),Z4480⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u94 Z1496 94),Z7415,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u49 Z2505 49),Z3397⟩,⟨⟨(R u43 Z531 43),(R (R Z5642 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1756,(R u49 Z2682 49),Z3758⟩,⟨⟨Z993,Z6502,Z993,Z993⟩,Z2026,Z2879,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u22 Z1212 22),(R (R Z7302 u16 16) u80 80),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u107 Z2227 107),(R u45 Z3121 45),Z4560⟩⟩,⟨⟨⟨Z165,Z5372,Z165,Z165⟩,⟨Z1584,Z7507,Z1584,Z1584⟩,Z2522,Z3495⟩,⟨⟨Z599,Z5715,Z599,Z599⟩,Z1849,(R u22 Z2753 22),Z3810⟩,⟨⟨Z1016,(R (R Z6773 u16 16) u80 80),Z1016,Z1016⟩,Z2061,Z2946,Z4280⟩,⟨⟨(R Z1275 u26 26),(R (R Z7322 u16 16) u80 80),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u43 Z2249 43),(R u94 Z3188 94),Z4644⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5602 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1613 87),Z7625,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2554 113),Z3589⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5798,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1884,(R Z2810 u23 23),Z3861⟩,⟨⟨Z1034,(R (R Z7053 u16 16) u80 80),Z1034,Z1034⟩,Z2089,(R u43 Z3011 43),(R (R Z4436 u26 26) u90 90)⟩,⟨⟨Z1388,(R (R Z7341 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2310 45),Z3258,(R (R Z4979 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5237 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u124 Z1449 124),(R (R Z7389 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2435,Z3317⟩,⟨⟨Z406,(R (R Z5627 u26 26) u90 90),Z406,Z406⟩,(R u94 Z1666 94),(R Z2654 u60 60),Z3680⟩,⟨⟨(R Z959 u23 23),(R (R Z6266 u16 16) u80 80),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u70 Z1979 70),Z2853,(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R u87 Z1182 87),(R (R (R Z7183 u16 16) u74 74) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u43 Z2210 43),(R u124 Z3099 124),Z4498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5275,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1518 u77 77),Z7429,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u113 Z2509 113),Z3420⟩,⟨⟨(R u107 Z548 107),(R (R Z5648 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1779,(R u113 Z2712 113),Z3762⟩,⟨⟨Z998,(R Z6626 u64 64),Z998,Z998⟩,Z2047,Z2885,Z4220⟩,⟨⟨(R u22 Z1216 22),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u107 Z2233 107),(R u109 Z3141 109),Z4576⟩⟩,⟨⟨⟨Z183,(R (R Z5588 u26 26) u90 90),Z183,Z183⟩,⟨(R u87 Z1600 87),Z7542,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2526 49),Z3506⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5748,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1856,Z2763,Z3826⟩,⟨⟨Z1021,(R (R Z6777 u16 16) u80 80),Z1021,Z1021⟩,(R u8 Z2065 8),(R (R Z2970 u26 26) u60 60),Z4308⟩,⟨⟨(R Z1301 u90 90),(R (R Z7327 u16 16) u80 80),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u124 (R u107 Z2271 107) 124),(R u94 Z3199 94),Z4680⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z5607 u26 26) u90 90),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1617,Z7648,Z1617,Z1617⟩,(R u113 Z2558 113),Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5965 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z1892 45),Z2818,Z3874⟩,⟨⟨Z1041,(R (R Z7058 u16 16) u80 80),Z1041,Z1041⟩,(R Z2099 u72 72),(R u124 (R u107 Z3031 107) 124),(R (R Z4446 u26 26) u90 90)⟩,⟨⟨Z1395,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1395,Z1395⟩,(R u109 Z2325 109),Z3263,(R (R Z4983 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19017 ok19017)
