import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1974465) (lf 8707691958588081111082) (lf 57349)) (node (lf 101716168319113) (lf 1008918479804039244) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 900819985864507438) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004406082405629994) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3162431) (lf 8781713133058793504830) (lf 92919001325701)) (node (lf 4228243471) (lf 8264979098121896673304) (lf 4228243471) (lf 4228243471)) (node (lf 5302231115) (lf 8855337975369133785142) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 7674611221371986198536) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1116992771199516702) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 8265069192104676802624) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 7010564465713276665868) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777367054) (lf 1116987276527599660) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 8265060171711282511912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826967) (lf 950352988990685192) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3178765) (lf 7674674294856513683506) (lf 1335435)) (node (lf 129205167038635) (lf 1144037461594194016) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172896167502018) (lf 927847081589604398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1071972722139840568) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 925743) (lf 8855364980474223640600) (lf 925743) (lf 925743)) (node (lf 100344827939109294114897932) (lf 9371954895824997842998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 8707709954294892953608) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3691241495) (lf 864780748853870616) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 1080973869248479262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 8265060189303468556360) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194641) (lf 8707718963693170966540) (lf 7584194641) (lf 7584194641))) (node (node (lf 3020234789) (lf 927841584031383587) (lf 3020234789) (lf 3020234789)) (node (lf 12953559213) (lf 918828887084220460) (lf 12953559213) (lf 12953559213)) (node (lf 16711885013) (lf 950362884863918092) (lf 16711885013) (lf 16711885013)) (node (lf 16712114361) (lf 7010528450110397169700) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 7674701319752812838968) (lf 11074084997)) (node (lf 59927477723179) (lf 1143997876691779608) (lf 59927477723179) (lf 59927477723179)) (node (lf 40136939708425) (lf 1144026463994478638) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1099000918584492112) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497675) (lf 3440993) (lf 2080497675) (lf 2080497675)) (node (lf 102816619585683) (lf 918826688060915742) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 9371846811632964010042) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 8781289767206029213708) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84122774184073) (lf 13086605342) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 774711497971826728) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400632900) (lf 8265069198701746569292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 7674674275065304383502) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875314855) (lf 954870335869190202) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 9150422824656682041388) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 950357387842568212) (lf 1826971) (lf 1826971)) (node (lf 16846315707) (lf 8707691955289546227748) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8560172059089269456956) (lf 10134610055)) (node (lf 103915460010125) (lf 837753097467314200) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959))) (node (node (lf 122893) (lf 3195245) (lf 122893) (lf 122893)) (node (lf 7852154901) (lf 1116987273641295902) (lf 7852154901) (lf 7852154901)) (node (lf 8191291231262545068174) (lf 9372026955618059157562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 9002749775282748817420) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 139648916504606) (lf 1269899) (lf 1269899)) (node (lf 1116998273120665752) (lf 8855256902879259574312) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 679959) (lf 9150666037728258162766) (lf 679959) (lf 679959)) (node (lf 1117027414004498644) (lf 8707601874500905631764) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 57728185999399) (lf 1008913531800387648) (lf 57728185999399) (lf 57728185999399)) (node (lf 139650796044470) (lf 7822347323339725979692) (lf 139650796044470) (lf 139650796044470)) (node (lf 1827023) (lf 1004417077119418404) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 7674674288259443916838) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548875) (lf 3162371) (lf 7674692304856976687146) (lf 548875)) (node (lf 828755251310133384) (lf 1008919579315667022) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734412128261) (lf 1116992771199516718) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 950373881993625642) (lf 1876163) (lf 1876163))) (node (node (lf 756688309476966532) (lf 3506497) (lf 8781713142954398154832) (lf 756688309476966532)) (node (lf 25841409253391) (lf 7379562404179991855128) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 9150503894947532996662) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 8781451894593591590920) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268876947) (lf 3416479) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 954865381221548062) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965261) (lf 8265096213702441074752) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017742) (lf 7010591487311040937996) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1843393) (lf 107215269134382) (lf 1843393) (lf 1843393)) (node (lf 9224218816401005428890) (lf 8265069178910537269288) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002143725928598) (lf 1004406080123928584) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466164312) (lf 7674692292762348781588) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 7674692309255023198258) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 1144046257687216240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172895966150788) (lf 1116998268757737518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 950373883201585212) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 7583834157) (lf 9150539907251877609496) (lf 7583834157) (lf 7583834157)) (node (lf 130305886871749) (lf 7379562422871689527354) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 8707718961494147710984) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 954870333587488792) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 1080976068271767582) (lf 1515577) (lf 1515577)) (node (lf 1008921229322191048) (lf 8265069196502723313736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194349) (lf 8560226075896518934540) (lf 16175194349) (lf 16175194349))) (node (node (lf 125905424130181) (lf 1008913531129298998) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244535) (lf 1080958476085477420) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 1098994316951322636) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 8781415881189735350308) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 9002866893062316474424) (lf 13221601413)) (node (lf 7315234853) (lf 9150341748868272947224) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 1117005965339246638) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3539297) (lf 3154370575) (lf 3154370575)) (node (lf 1089971177395601554) (lf 1116985074618007582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100949364644900102929465358) (lf 7822347331036307374138) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 6789068428839538032652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876937) (lf 107214866432030) (lf 10268876937) (lf 10268876937)) (node (lf 66524816023577) (lf 9150359772062875484200) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704738771141) (lf 9150539935839179931724) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 8707709957593427836942) (lf 16846315699) (lf 16846315699))) (node (node (lf 1035927981128999074) (lf 1080971125435793466) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307647519) (lf 7600923344060025405484) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 1004417076045676564) (lf 2056395) (lf 2056395)) (node (lf 2056381) (lf 8560136017098110894116) (lf 2056381) (lf 2056381)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 8707800054874742849596) (lf 13356032135)) (node (lf 1062952877763674276) (lf 954846689523777560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 8855274924974350483510) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 6272631650169745866760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 106505) (lf 3162479) (lf 106505) (lf 106505)) (node (lf 3825508373) (lf 105557411610654) (lf 3825508373) (lf 3825508373)) (node (lf 1712209) (lf 7822320312737077985344) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 8707610877302113878028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269909) (lf 1008913530189774888) (lf 1269909) (lf 1269909)) (node (lf 33539064487979) (lf 8264979106917989695528) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 9150593983432754987092) (lf 974871) (lf 974871)) (node (lf 8121147495) (lf 6789167512429386874900) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046766629) (lf 1116999922857476160) (lf 7046766629) (lf 7046766629)) (node (lf 4362592313) (lf 8265096202707324796972) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 1062972118612672548) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114718399) (lf 8560136018197622521894) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 9002857878166480322602) (lf 1204357)) (node (lf 1044936279962468488) (lf 1008922877850550356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117111747322053) (lf 918836583665713198) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1071972721200316458) (lf 1892547) (lf 1892547))) (node (node (lf 900812294652502148) (lf 3195205) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 8855301930079440338968) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 8855364996966898057270) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 7674674271766769500168) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295441557) (lf 3441023) (lf 14295441557) (lf 14295441557)) (node (lf 135802505339063) (lf 900825483422728222) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096337) (lf 8855446067257749012544) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341966) (lf 7010609501709550452748) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 319523) (lf 123158389325870) (lf 319523) (lf 319523)) (node (lf 4094124077) (lf 8855446054063609479208) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 1044957718224109576) (lf 6510288969) (lf 6510288969)) (node (lf 13872496542763149099064) (lf 8707800032884510294036) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 9003074055346641010738) (lf 4630585349)) (node (lf 3020251173) (lf 83565970964504) (lf 3020251173) (lf 3020251173)) (node (lf 15503794375) (lf 1008916274136809518) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 1062972120223285308) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472331) (lf 3473749) (lf 13758472331) (lf 13758472331)) (node (lf 925737) (lf 9150666008041444212760) (lf 925737) (lf 925737)) (node (lf 114912724033677) (lf 8265006138411358617658) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301641) (lf 1080971123154092056) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639543) (lf 1080980466318344222) (lf 8120639543) (lf 8120639543)) (node (lf 1080987069898653896) (lf 8855392028460266979400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 8707908114877520871436) (lf 16175194321) (lf 16175194321))) (node (node (lf 1026913085091496068) (lf 1080971125167358006) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211759) (lf 7822239236948668891180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007709) (lf 950363984509779982) (lf 1007709) (lf 1007709)) (node (lf 8523833451) (lf 7010564478907416199204) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 9002947957855609290808) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 7084324427007554584600) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 1117009263874179118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723245044522893318) (lf 3309923) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825623077) (lf 837764092583575582) (lf 3825623077) (lf 3825623077)) (node (lf 114912858300559) (lf 8265096210403906191418) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 9002677717688710758412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12416393353) (lf 112163272884254) (lf 12416393353) (lf 12416393353)) (node (lf 101717107875993) (lf 927833887449923624) (lf 101717107875993) (lf 101717107875993)) (node (lf 972894631594852500) (lf 9150666036628746534988) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131093) (lf 9002947934765865107470) (lf 8121131093) (lf 8121131093))) (node (node (lf 1384489) (lf 918839888039215168) (lf 1384489) (lf 1384489)) (node (lf 96114251527134608856891438) (lf 9150449846254446313516) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6510321749) (lf 1004396186398179364) (lf 6510321749) (lf 6510321749)) (node (lf 1941693) (lf 8560145024297365651492) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1677795333) (lf 3424567) (lf 8781713131959281877052) (lf 1677795333)) (node (lf 1062952877763625100) (lf 1143997876691910680) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 7527136373262611120182) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 7674584199774221926408) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023080049508360) (lf 3457393) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7852236837) (lf 123151745138718) (lf 7852236837) (lf 7852236837)) (node (lf 5436465229) (lf 9371846814931498893376) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 7010528436916257636364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220749) (lf 864785697394393132) (lf 1220749) (lf 1220749)) (node (lf 105016045559979) (lf 7822284270745919422504) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777863) (lf 9372062998708729348180) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 6789203541226405904404) (lf 16712130803) (lf 16712130803))) (node (node (lf 7046897705) (lf 927851487487967304) (lf 7046897705) (lf 7046897705)) (node (lf 12953575609) (lf 8855446056262632734764) (lf 12953575609) (lf 12953575609)) (node (lf 1843417) (lf 1004403883113906214) (lf 1843417) (lf 1843417)) (node (lf 2089185) (lf 7674701309857208188966) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9003056036550084984874) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 1144030866671910996) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 1116994970222805038) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1004407182856798264) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3457353) (lf 10403029131) (lf 10403029131)) (node (lf 7583686701) (lf 9150485864056349065240) (lf 7583686701) (lf 7583686701)) (node (lf 100344237589254090412032012) (lf 9150539923744552026166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063144) (lf 9002839845076273135624) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237015) (lf 107212584501272) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1008911876090232862) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 9372026958916594040896) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211053) (lf 8707709956493916209164) (lf 7584211053) (lf 7584211053))) (node (node (lf 1368227) (lf 139646432993326) (lf 1368227) (lf 1368227)) (node (lf 12953559227) (lf 9372062974519473537064) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 1004392886252634124) (lf 5973286937) (lf 5973286937)) (node (lf 16712130745) (lf 8560036937906308562980) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 8560136028093227171896) (lf 4630683653)) (node (lf 33538124898341) (lf 954846689523646488) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503777927) (lf 954875276826345518) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1044957721847988286) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 92362064068638) (lf 3959873587) (lf 3959873587)) (node (lf 936861435992506508) (lf 7600959380553625829434) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846250155) (lf 6936615359831718608908) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560988180) (lf 92369915805726) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 1144037459110920222) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 9371954905720602493000) (lf 1990867) (lf 1990867)) (node (lf 16175145169) (lf 6936714440123032567822) (lf 16175145169) (lf 16175145169))) (node (node (lf 88859811120685952419553314) (lf 864793393975787578) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956079) (lf 7084387488397454164012) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007643) (lf 1071979316391034894) (lf 1007643) (lf 1007643)) (node (lf 2056427) (lf 6936804524210208047140) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 8707718990081450033212) (lf 9597689991)) (node (lf 103915460059301) (lf 8855211858086892765208) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 1144037459110920238) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 6936615357632695353352) (lf 16577847527) (lf 16577847527))) (node (node (lf 13825597578) (lf 3228009) (lf 13825597578) (lf 13825597578)) (node (lf 4094058517) (lf 927836086473162782) (lf 4094058517) (lf 4094058517)) (node (lf 113813078204559) (lf 8855446063959214129210) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177957) (lf 6936714439023520940044) (lf 16175177957) (lf 16175177957))) (node (node (lf 7969822186296669536392) (lf 123158389325854) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614182553) (lf 1116985074618056744) (lf 136901614182553) (lf 136901614182553)) (node (lf 729159) (lf 9150539936938691559502) (lf 729159) (lf 729159)) (node (lf 16712114405) (lf 6789140490831622602772) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825541159) (lf 954870336271843392) (lf 3825541159) (lf 3825541159)) (node (lf 1144019871287689398) (lf 8265042159511796252716) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778319) (lf 950362886474530852) (lf 778319) (lf 778319)) (node (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 8707800055974254477374) (lf 79791760605869319544422404)) (node (lf 7449468971) (lf 9150404799263056248856) (lf 7449468971) (lf 7449468971)) (node (lf 8560262138234951729288) (lf 8855301946572114755638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 7674593206973476683784) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 837769590141796382) (lf 1499191) (lf 1499191)) (node (lf 62128917192783) (lf 8855355995265201438784) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 8707628891700623392780) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 103364428988556) (lf 954857684640038947) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015911211163) (lf 9371810772940340330536) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 9372063014101892137072) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 8707664924895688933396) (lf 17114783987) (lf 17114783987))) (node (node (lf 128104447402149) (lf 1117002671837872200) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 9372026947921477763116) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1044957720237375526) (lf 876647) (lf 876647)) (node (lf 2040049) (lf 8781451913285289263146) (lf 2040049) (lf 2040049)))))) (node (node (node (node (node (lf 90117) (lf 1843393) (lf 9002839863767970807850) (lf 90117)) (node (lf 128105521160357) (lf 1080976073842098252) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 954863182198259758) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 950363986388828202) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3350935) (lf 9003074061943710777406) (lf 110511187370117)) (node (lf 7449600047) (lf 8855274908481676066840) (lf 7449600047) (lf 7449600047)) (node (lf 7181279307) (lf 9371846809433940754486) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915945) (lf 8707628889501600137224) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1677893651) (lf 3539321) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407855638) (lf 1144014369366392862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 8855365002464456196160) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 8707664920497642422284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86441664369572064459407374) (lf 1116999921515298860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 8855355982071061905448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023623) (lf 950360685572194312) (lf 2023623) (lf 2023623)) (node (lf 9372063017957968363702) (lf 8707691946493453205524) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8707691962986127622194) (lf 1597579)) (node (lf 129204227498123) (lf 1144037463741677664) (lf 129204227498123) (lf 129204227498123)) (node (lf 7822338331541218279556) (lf 954868679756480558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1071979319209607224) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 9150512885654113337368) (lf 4362444841) (lf 4362444841)) (node (lf 114912724082885) (lf 9150666024534118629430) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 8781496930589865377800) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 1117002666804314142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 8855355999663247949896) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161873) (lf 8781505939988143390732) (lf 7584161873) (lf 7584161873))) (node (node (lf 88255274378863047984037892) (lf 927841584031490102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 927836086473179180) (lf 1581245) (lf 1581245)) (node (lf 14564368537) (lf 1004406080392364044) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238713) (lf 7674611236765148987428) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 8560145035292481929272) (lf 13221568645)) (node (lf 59926403964941) (lf 6346436649659320827928) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 954876376337989678) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1099008065611399276) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 133603213631667) (lf 927833887449874462) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 7822338323837052616762) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 6051198665889813790732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893321) (lf 100066497314846) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 7084324435803647606824) (lf 8120639529) (lf 8120639529)) (node (lf 102762089264516544363790356) (lf 8855365009061525962828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 7231970431693979353102) (lf 16846332147) (lf 16846332147))) (node (node (lf 127004935774343) (lf 1008908582051905594) (lf 127004935774343) (lf 127004935774343)) (node (lf 34638576082975) (lf 9371783753541599313964) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 1004403881905946644) (lf 1728715) (lf 1728715)) (node (lf 16846250171) (lf 9002839860469435924516) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 8707746011679214305340) (lf 11208351879)) (node (lf 130304812884133) (lf 864774695634190360) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 7600896327959819272246) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 7010429355525432049672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122889) (lf 3244397) (lf 122889) (lf 122889)) (node (lf 4094107685) (lf 1144008871808172062) (lf 4094107685) (lf 4094107685)) (node (lf 8781650092566125297806) (lf 9372062984415078187066) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 6272640659568023879692) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1532059) (lf 139651063988254) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 9150404808059149271080) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 9372026966613175435342) (lf 778263) (lf 778263)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 8265069181109560524844) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1044951123033391140) (lf 2089183) (lf 2089183)) (node (lf 17114816759) (lf 8560118003799113007142) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560136020396645777450) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 1080977173353726030) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681079912863791333380) (lf 1144014369366392878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1004417077522071594) (lf 1876131) (lf 1876131))) (node (node (lf 900803497552822404) (lf 3522881) (lf 8781713156148537688168) (lf 900803497552822404)) (node (lf 61026049810471) (lf 7527136356769936703512) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 9371864823832450269238) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 6936804508817045258248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 1080966172666970142) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 7674674273965792755724) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15101075609) (lf 112163272884270) (lf 15101075609) (lf 15101075609)) (node (lf 9224227823600260169882) (lf 8855364989270316662824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 950373879711924232) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164280) (lf 8707709960891962720276) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1089541) (lf 3375385) (lf 8707709977384637136946) (lf 1089541)) (node (lf 8633913990596238000266) (lf 1144046259834699888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1630279) (lf 1144019866924613678) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004417078730031164) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167751181) (lf 3539279) (lf 5167751181) (lf 5167751181)) (node (lf 925741) (lf 8855446045267516456984) (lf 925741) (lf 925741)) (node (lf 112713566560397) (lf 7527136375461634375738) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 8781505937789120135176) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 1008895936929988632) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 1117004865827602462) (lf 4362543159) (lf 4362543159)) (node (lf 1080978823360118984) (lf 8855365006862502707272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 8707800028486463782924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774711505958748292) (lf 1080963973643681827) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244527) (lf 1116987273641312300) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 950352989393338382) (lf 14564270233) (lf 14564270233)) (node (lf 9187586568371679461560) (lf 9002776810074652622884) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 7674728341350577111096) (lf 11074183301)) (node (lf 4094009357) (lf 774702701878804504) (lf 4094009357) (lf 4094009357)) (node (lf 99135754527527676485877828) (lf 1144027563506122798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301854223) (lf 3162467) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376418857106) (lf 1144006672784883742) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929432590) (lf 8855364999165921312826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749316948012) (lf 6936642381429482881036) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 12416393365) (lf 105564055535646) (lf 12416393365) (lf 12416393365)) (node (lf 66524279021593) (lf 9371720700947792756776) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704738771093) (lf 9371900864724097204300) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8781505941087655018510) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035920284480454790) (lf 1116999922454822970) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672815) (lf 7822284272944942678060) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 1062965520469164052) (lf 1663131) (lf 1663131)) (node (lf 16846332141) (lf 8707709969688055742500) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 9002947960054632546364) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 1008889885857529880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 9150422830154240180278) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 6789140484234552836104) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435924489) (lf 3211631) (lf 5435924489) (lf 5435924489)) (node (lf 7852204069) (lf 109955994992670) (lf 7852204069) (lf 7852204069)) (node (lf 44535523156041) (lf 8265042170506912530496) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 6567806579146423091212) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269901) (lf 1144021519011135528) (lf 1269901) (lf 1269901)) (node (lf 34638576115755) (lf 9371783751342576058408) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 9371954912317672259668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 6936741465019331723284) (lf 8121147447) (lf 8121147447))) (node (node (lf 57728185999397) (lf 1144019869408149568) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575929) (lf 8855392013067104190508) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348696) (lf 1098994318561935396) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 8707709970787567370278) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8707718980185845383210) (lf 1335429)) (node (lf 1044936279962452104) (lf 1080980469741125716) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 125907840344261) (lf 954865381221548078) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1071979318270083114) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3227973) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 9150449835259330035736) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 9150512902146787754038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 8560117987306438590472) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 918839882200645662) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 9150593972437638709312) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983758) (lf 7231970430594467725324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 352291) (lf 131954482479150) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 9150593959243499175976) (lf 4362575917) (lf 4362575917)) (node (lf 8120967257) (lf 1071972718918615048) (lf 8120967257) (lf 8120967257)) (node (lf 16712130805) (lf 9003074038853966594068) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 7010609525898806263864) (lf 2483134469)) (node (lf 4094009387) (lf 819738698689265688) (lf 4094009387) (lf 4094009387)) (node (lf 13490512007) (lf 1080973869248479278) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 1098994320172548156) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3539285) (lf 112711552835723) (lf 112711552835723)) (node (lf 925761) (lf 9372026936926361485336) (lf 925761) (lf 925761)) (node (lf 130306155323533) (lf 8855301948771138011194) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987))) (node (node (lf 31337759285257) (lf 1116982327987077144) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 1144030862041055262) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 9150539933640156676168) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 9003074034455920082956) (lf 16175177961) (lf 16175177961))) (node (node (lf 1026915284114751620) (lf 1144014369366392867) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211743) (lf 8855256905078282829868) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 1004407180038225934) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 7674647265562168016932) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 3326247) (lf 8707908139066776682552) (lf 1105927)) (node (lf 59927477723173) (lf 7379472332187444281368) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 1144030862041055278) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597698182) (lf 3342691) (lf 9597698182) (lf 9597698182)) (node (lf 3825623061) (lf 864785690750451742) (lf 3825623061) (lf 3825623061)) (node (lf 131405666967751) (lf 8855392020763685584954) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726093) (lf 6272631652368769122316) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563877001) (lf 113262784528414) (lf 14563877001) (lf 14563877001)) (node (lf 136901614297257) (lf 954855485616799784) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098997070630109332) (lf 9372026965513663807564) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712114419) (lf 8781695092272004923406) (lf 16712114419) (lf 16712114419))) (node (node (lf 2751782949) (lf 918841539252813888) (lf 2751782949) (lf 2751782949)) (node (lf 106115691405495) (lf 9371810775139363586092) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 950357388916310052) (lf 6510321741) (lf 6510321741)) (node (lf 16443613373) (lf 8707718976887310499876) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2751668233) (lf 3506487) (lf 9003074060844199149628) (lf 2751668233)) (node (lf 3154468903) (lf 7084369463003828371480) (lf 3154468903) (lf 3154468903)) (node (lf 8560262142083443769540) (lf 7600923349557583544374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 8560027915313891016712) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 7852236821) (lf 131948911902750) (lf 7852236821) (lf 7852236821)) (node (lf 53331750412361) (lf 7600977398250670227520) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 7231889365801174908940) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1548437) (lf 864785690951942188) (lf 1548437) (lf 1548437)) (node (lf 103916399648939) (lf 8265006128515753967656) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 9150666047623862812768) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 6936777493816350752788) (lf 17114800375) (lf 17114800375))) (node (node (lf 7046766601) (lf 1008916280780783688) (lf 7046766601) (lf 7046766601)) (node (lf 1581247) (lf 9150593961442522431532) (lf 1581247) (lf 1581247)) (node (lf 1843409) (lf 950362886608748582) (lf 1843409) (lf 1843409)) (node (lf 2089153) (lf 6789203553321033809962) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 9003074050948594499626) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1080987068958376032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 1144016568389681198) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1004417078461595704) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3375437) (lf 11476770955) (lf 11476770955)) (node (lf 385065) (lf 8265060162915189489688) (lf 385065) (lf 385065)) (node (lf 100344827885064449117683724) (lf 9371900852629469298742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855486620552901755048) (lf 7231970428395444469768) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080579607) (lf 107212584632344) (lf 2080579607) (lf 2080579607)) (node (lf 135802505322675) (lf 1080969471201902622) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595529) (lf 9372062987713613070400) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211049) (lf 8781496932788888633356) (lf 7584211049) (lf 7584211049))) (node (node (lf 1400995) (lf 139651063988270) (lf 1400995) (lf 1400995)) (node (lf 12685107373) (lf 819749693805674540) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 950352989259120652) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 6567806592340562624548) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8707709980683172020280) (lf 4630814725)) (node (lf 24741897609229) (lf 1008889885857398808) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 1008918473160097838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1062972120357503038) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 7717969971) (lf 837761893560287262) (lf 7717969971) (lf 7717969971)) (node (lf 1062963875027697804) (lf 8265042167208377647162) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15772246187) (lf 7010402336126691033100) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560988168) (lf 94568939094046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 1117024657037197342) (lf 4362543145) (lf 4362543145)) (node (lf 1728659) (lf 9150666034429723279432) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 6936723447322287325198) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88859811084653856798556166) (lf 878307492936286266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 7822257251347178405932) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 950349691261059092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056379) (lf 7010591500505180471332) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 8781505966376422457404) (lf 10134560903)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 1117024657037197358) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 7010402333927667777544) (lf 16040911047) (lf 16040911047))) (node (node (lf 13825597574) (lf 3309929) (lf 13825597574) (lf 13825597574)) (node (lf 7852236851) (lf 954857684640038942) (lf 7852236851) (lf 7852236851)) (node (lf 131405532717199) (lf 9150593969139103825978) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 7010501415318493364236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269787) (lf 131952334995486) (lf 1269787) (lf 1269787)) (node (lf 864792845495894168) (lf 1144006672784932904) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974937) (lf 9371900865823608832078) (lf 974937) (lf 974937)) (node (lf 16712114389) (lf 6936714443421567451156) (lf 16712114389) (lf 16712114389))) (node (node (lf 2751782921) (lf 1008911876090232867) (lf 2751782921) (lf 2751782921)) (node (lf 1144019871287689398) (lf 9150485875051465343020) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1040479) (lf 1004406082002976804) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 6936741474914936373286) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 8781587032269226901566) (lf 92919001325703)) (node (lf 4228243495) (lf 7084387477402337886232) (lf 4228243495) (lf 4228243495)) (node (lf 8560262142083443769480) (lf 9150449851752004452406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 8560036922513145774088) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 864791188308672542) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223439) (lf 9150503900445091135552) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 9002776796880513089548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960965571011592206) (lf 954857684640227372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 8265042157312772997160) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 950349690455752712) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 9002812830075578630164) (lf 16577880247) (lf 16577880247))) (node (node (lf 101716168335497) (lf 1144024269602144328) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 9372062976718496792620) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 950357389318963242) (lf 843811) (lf 843811)) (node (lf 2040033) (lf 9002812842170206535722) (lf 2040033) (lf 2040033)))))) (node (node (node (node (node (lf 90119) (lf 16712081601) (lf 7010609518202224869418) (lf 90119)) (node (lf 128104447385737) (lf 1117004870861127756) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734143692805) (lf 1008906378532012078) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 1004407181917274154) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3375425) (lf 8707908152260916215888) (lf 110512261111941)) (node (lf 7449468943) (lf 9150422813661565763608) (lf 7449468943) (lf 7449468943)) (node (lf 5167996939) (lf 7822338321638029361206) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 6789203534629336137736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704425491) (lf 3187075) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091763) (lf 864793387331960862) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 9150512907644345892928) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 9002812825677532119052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1581209) (lf 102265520603182) (lf 1581209) (lf 1581209)) (node (lf 9224227824150620029082) (lf 9150503887250951602216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1630359) (lf 1004403881100640264) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3293453) (lf 9002839868166017318962) (lf 1335443)) (node (lf 837764100167843978) (lf 1117024659922944112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412634141899923931268) (lf 1008911876090232878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1004407183125233724) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3408207) (lf 11476885643) (lf 11476885643)) (node (lf 368681) (lf 8265096191712208519192) (lf 368681) (lf 368681)) (node (lf 130306155323595) (lf 9372026953419035902006) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 7674701293364533772296) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 918841536568459288) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 1144024264971190302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 9150503904843137646664) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 7674728317161321299980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95119098552453) (lf 927848737836482614) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 954857684640055340) (lf 1548461) (lf 1548461)) (node (lf 15101272265) (lf 1062965519932293132) (lf 15101272265) (lf 15101272265)) (node (lf 16712016089) (lf 8560054952304818077732) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 8707718987882426777656) (lf 10000375941)) (node (lf 4094009381) (lf 7084306412609045069848) (lf 4094009381) (lf 4094009381)) (node (lf 44535120437257) (lf 1008919572671741998) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 5239505895649074839560) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497671) (lf 3490145) (lf 2080497671) (lf 2080497671)) (node (lf 837769598262853778) (lf 1008898681950502942) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465414) (lf 9150503897146556252218) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144652) (lf 6272559594774731063308) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12416393367) (lf 107214597963806) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 8264916056523206393896) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632852) (lf 8265096220299510841420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7674692289463813898254) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005875298439) (lf 1008913531397734458) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705583) (lf 7379562415175108132908) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056403) (lf 950362885400789012) (lf 2056403) (lf 2056403)) (node (lf 2056437) (lf 7010609514903689986084) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 8781532987974186729532) (lf 13355835527)) (node (lf 130303739076749) (lf 900803493190025240) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 7822257256844736544822) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7674512142180183867400) (lf 1908841) (lf 1908841))) (node (node (lf 5435940873) (lf 3309933) (lf 5435940873) (lf 5435940873)) (node (lf 4094107669) (lf 100059182383134) (lf 4094107669) (lf 4094107669)) (node (lf 8781650092566125265038) (lf 7527172407557188288576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 6936723446222775697420) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627475) (lf 954870334661230632) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 7084387486198430908456) (lf 34638710399027) (lf 34638710399027)) (node (lf 974919) (lf 9372062995410194464846) (lf 974919) (lf 974919)) (node (lf 8121147507) (lf 6936723450620822208532) (lf 8121147507) (lf 8121147507))) (node (node (lf 3825541157) (lf 1080971125838446656) (lf 3825541157) (lf 3825541157)) (node (lf 35738356260921) (lf 9150512896649229615148) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 1044957720103157796) (lf 1843297) (lf 1843297)) (node (lf 17114783983) (lf 7231970444888118886438) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8707709972986590625834) (lf 1106053)) (node (lf 1044928033423917192) (lf 1117005970372755534) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115941660810297348) (lf 864793387331960878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1044951123436044330) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3547567) (lf 9003074085033454960744) (lf 900812293645844612)) (node (lf 34637770743823) (lf 7600923333064909127704) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 7822347328837284118582) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 7010591485112017682440) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1116994970222805022) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796814) (lf 8707691942095406694412) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15033958552) (lf 113262784528430) (lf 15033958552) (lf 15033958552)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 1004417075240370184) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466033208) (lf 9002857866071852417044) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 9002857882564526833714) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1144050657881211000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302198343) (lf 918844280247222318) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 1044957721713770556) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3375445) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532521) (lf 9150593950447406153752) (lf 532521) (lf 532521)) (node (lf 130305886871693) (lf 7600923351756606799930) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603))) (node (node (lf 819738705199775878) (lf 1008913529116033048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655849) (lf 1144026463994478622) (lf 3825655849) (lf 3825655849)) (node (lf 1080987069898670284) (lf 9150512912042392404040) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 8781587004781436207116) (lf 16175194345) (lf 16175194345))) (node (node (lf 1026915284316102818) (lf 1080963977066709046) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 1144008871808188460) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 1004396184921784334) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6789203550022498926628) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 8560226100085774745656) (lf 13221666949)) (node (lf 7315365933) (lf 6715389545532692463640) (lf 7315365933) (lf 7315365933)) (node (lf 99135164195684672269221896) (lf 1008922871206674478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 6936606350433440595976) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3195235) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 94561087356958) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644899552838074382) (lf 9150512904345811009594) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148748914294828) (lf 7010429357724455305228) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14563877013) (lf 107215269134366) (lf 14563877013) (lf 14563877013)) (node (lf 106115288719529) (lf 864783491727212584) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704470204565) (lf 8855446073854818779212) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 8560226076996030562318) (lf 2007157) (lf 2007157))) (node (node (lf 8486322021408760414342) (lf 1144016570873266234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 8265006130714777223212) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 1004393987374891044) (lf 2056347) (lf 2056347)) (node (lf 2007277) (lf 8781496945983028166692) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1122313) (lf 3359031) (lf 8707908141265799938108) (lf 1122313)) (node (lf 1062952877763674252) (lf 1080947480969199640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 9371783759039157452854) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 6936714436824497684488) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 663565) (lf 3244399) (lf 663565) (lf 663565)) (node (lf 7852204053) (lf 112155286683678) (lf 7852204053) (lf 7852204053)) (node (lf 53331750412365) (lf 8855337980866691924032) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 6789167508031340363788) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1548443) (lf 107213926809644) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 7527136365566029725736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 9150666041026793046100) (lf 1777875) (lf 1777875)) (node (lf 8523800691) (lf 8707628896098669903892) (lf 8523800691) (lf 8523800691))) (node (node (lf 57727112224777) (lf 1144021520621748288) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 9150539918246993887276) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1099000915631702052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089209) (lf 8781496947082539794470) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8707746001783609655338) (lf 1597573)) (node (lf 1400875) (lf 1080980471888609364) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 1008908577555300398) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1098994318964588586) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3342661) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585039) (lf 9371810764144247308312) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 8707691939896383438856) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295408773) (lf 3506559) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 927847081589604382) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 9371954901322555981888) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 7674692288364302270476) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 136352529055790) (lf 417827) (lf 417827)) (node (lf 1423172670715281452) (lf 9371954888128416448552) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288921) (lf 950340894631034892) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554745) (lf 6789149506826970382372) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 7231970454783723536440) (lf 4630618117)) (node (lf 3020251149) (lf 837753097467183128) (lf 3020251149) (lf 3020251149)) (node (lf 15503843527) (lf 1117002666804314158) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 950373883335802942) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988677) (lf 3359063) (lf 11610988677) (lf 11610988677)) (node (lf 11216124835161132335144) (lf 9372062965723380514840) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 130305886822541) (lf 9150449853951027707962) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 1080987063388209182) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 9371900862525073948744) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 6567707501054132387854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1368103) (lf 1144014369366499382) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 9150404810258172526636) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 1004417075643023374) (lf 1007691) (lf 1007691)) (node (lf 2089211) (lf 8707664933691781955620) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 9003074058645175894072) (lf 2617319431)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1080987063388209198) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863))) (node (node (lf 113259295359110) (lf 3178857) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852204083) (lf 900814488306286622) (lf 7852204083) (lf 7852204083)) (node (lf 114912858267791) (lf 9150539925943575281722) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726061) (lf 6567779557548658819084) (lf 15906726061) (lf 15906726061))) (node (node (lf 14564139161) (lf 116559171977246) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 1008898681950552104) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098995421161226388) (lf 9372062994310682837068) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 6272631656766815633428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866551) (lf 7600959372857044434988) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 1004400584444756004) (lf 6241820749) (lf 6241820749)) (node (lf 137455329968316) (lf 9002866882067200196644) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 4899151881) (lf 3522871) (lf 7674728344649111994430) (lf 4899151881)) (node (lf 4228243499) (lf 8264961083723387158552) (lf 4228243499) (lf 4228243499)) (node (lf 7969930299079227113608) (lf 7822284278442500816950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 6789149491433807593480) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 136347495284766) (lf 7852040213) (lf 7852040213)) (node (lf 62127843434569) (lf 7822338327135587500096) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 7674611223571009454092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1548429) (lf 878307491996762156) (lf 1548429) (lf 1548429)) (node (lf 103916399583387) (lf 8855301938875533361192) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777815) (lf 9372026976508780085344) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 7010564470111323176980) (lf 16712130791) (lf 16712130791))) (node (node (lf 101716168335525) (lf 1080973874818842696) (lf 101716168335525) (lf 101716168335525)) (node (lf 1581245) (lf 9371954890327439704108) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 1004406082137194534) (lf 843877) (lf 843877)) (node (lf 17114800369) (lf 6936777505910978658346) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 6936804531906789441586) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 1117015863829921888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747289221) (lf 900825483422728238) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1044957721445335096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 532527) (lf 8855355973274968883224) (lf 532527) (lf 532527)) (node (lf 100344827939109294114947084) (lf 8855446061760190873654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 7674692286165279014920) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3691192343) (lf 878301993096364056) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 1116998268757737502) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353743) (lf 7600977402648716738632) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 9002857861673805905932) (lf 7584211025) (lf 7584211025))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 837764092583591980) (lf 12685107373) (lf 12685107373)) (node (lf 15101272277) (lf 1004396184787566604) (lf 15101272277) (lf 15101272277)) (node (lf 16712114409) (lf 6789167521225479897124) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 8781496956978144444472) (lf 9463472261)) (node (lf 59926403964965) (lf 1080947480969068568) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 1080976068271767598) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1071979319612260414) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3375457) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7718002739) (lf 864783491727163422) (lf 7718002739) (lf 7718002739)) (node (lf 1062962225558880396) (lf 8855337977568157040698) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 7674485122781442850828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560971784) (lf 107213926793246) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 1144046255204073502) (lf 4362543129) (lf 4362543129)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 6936741461720796839950) (lf 1990771) (lf 1990771))) (node (node (lf 88859811120682653817520134) (lf 900827140340645946) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 8264979109117012951084) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827019) (lf 1004392886789505044) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 7674674287159932289060) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 9002866895261339729980) (lf 11208302727)) (node (lf 130303739125925) (lf 9371720692151699734552) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1144046255204073518) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7674485120582419595272) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3342697) (lf 113259295359110) (lf 113259295359110)) (node (lf 3422855189) (lf 1008900880973791262) (lf 3422855189) (lf 3422855189)) (node (lf 131405532684431) (lf 9371954898024021098554) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 7674584201973245181964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959676955) (lf 131954482479134) (lf 3959676955) (lf 3959676955)) (node (lf 1116998273120780456) (lf 7084369471799921393704) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 729111) (lf 8855446074954330406990) (lf 729111) (lf 729111)) (node (lf 136905641205973) (lf 7010501419716539875348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7046766631) (lf 1008911880586788928) (lf 7046766631) (lf 7046766631)) (node (lf 139650863194298) (lf 8265060173910305767468) (lf 139650863194298) (lf 139650863194298)) (node (lf 778271) (lf 1004407181514620964) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 8707628905994274553894) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110511187370119) (lf 3522875) (lf 8707908142365311565886) (lf 110511187370119)) (node (lf 3154436111) (lf 7379535382582227583000) (lf 3154436111) (lf 3154436111)) (node (lf 8560262142083443753096) (lf 9371810780636921724982) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 6789167505832317108232) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1008906378532012062) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965263) (lf 9371864829330008408128) (lf 7583965263) (lf 7583965263)) (node (lf 110621361574202983892762670) (lf 6789203536828359393292) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 8855337967672552390696) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 6936804515414115024916) (lf 17114783975) (lf 17114783975))) (node (node (lf 128105521160359) (lf 927853686511222860) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 837769590141796398) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 950360687853895722) (lf 942187) (lf 942187)) (node (lf 2040001) (lf 6936804527508742930474) (lf 2040001) (lf 2040001)))))) (node (node (node (node (node (lf 548871) (lf 1144050660901912768) (lf 7231970447087142141994) (lf 548871)) (node (lf 128105521160329) (lf 954876383787122766) (lf 128105521160329) (lf 128105521160329)) (node (lf 55531042086981) (lf 1080963973643681838) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 950367284923760682) (lf 1990885) (lf 1990885))) (node (node (lf 110512261243017) (lf 3440961) (lf 8781695128555888640080) (lf 110512261243017)) (node (lf 34637770743847) (lf 9371783742546483036184) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 8855355989767643299894) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 7674647250169005228040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5704458261) (lf 3219847) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 918836583665713182) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 9371873836529263165504) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 6936804511016068513804) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1843353) (lf 107214866432046) (lf 1843353) (lf 1843353)) (node (lf 9224227824150619963546) (lf 9371864816135868874792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023575) (lf 950362884595482632) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 7010609506107596963860) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 3293455) (lf 7010609522600271380530) (lf 1597587)) (node (lf 1053944578930204834) (lf 1117024662070427760) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670170696942895236) (lf 1080969471201902638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 950367286131720252) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 532525) (lf 8855392002071987912728) (lf 532525) (lf 532525)) (node (lf 114912724082829) (lf 9372062982216054931510) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 8560145008904202862600) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 954875276826345502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966728) (lf 9371864833728054919240) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 8707745985290935238668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125905692598437) (lf 1008906383028650038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1008900880973807660) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 1071972719187050508) (lf 16711950553) (lf 16711950553)) (node (lf 16712016057) (lf 8707628904894762926116) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 8781505964177399201848) (lf 11074117765)) (node (lf 3020201997) (lf 8264898033328603856920) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 1080977167783411758) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 6124949611188743929864) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723143) (lf 3514795) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322978) (lf 1080956277062172702) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100948774286038799349235726) (lf 9371864826031473524794) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144620) (lf 6567707499954620760076) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 101715094462601) (lf 102265520603166) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023593) (lf 8855211866882985787432) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974708232082422267924) (lf 8855392030659290234956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 8560136005003482988558) (lf 16577880243) (lf 16577880243))) (node (node (lf 819747502366670982) (lf 1080966176089964602) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705567) (lf 7527136367765052981292) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 1004406080929234964) (lf 1728667) (lf 1728667)) (node (lf 2056429) (lf 7674692301558441803812) (lf 2056429) (lf 2056429)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 8560226102284798001212) (lf 11208417415)) (node (lf 846771849111306380) (lf 927825091356901400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 8264979114614571089974) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 6125057697579801018376) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 663567) (lf 3342701) (lf 663567) (lf 663567)) (node (lf 7852236857) (lf 102258474074142) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092016033906830) (lf 7600959383852160712768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 8560036924712169029644) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 1008898686447255592) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 7527109343968265453608) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 8855446078252865290324) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 6567806583544469602324) (lf 8523817079) (lf 8523817079))) (node (node (lf 2751766537) (lf 1116998271643877440) (lf 2751766537) (lf 2751766537)) (node (lf 4362592317) (lf 9371873825534146887724) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 1062965521542905892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114783935) (lf 7674692302657953431590) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781496949281563050026) (lf 1138821)) (node (lf 8560118005452542083208) (lf 1144027568137027662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943859833552900) (lf 900822184887795758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1062965521945559082) (lf 1990887) (lf 1990887))) (node (node (lf 900812294652502150) (lf 3178821) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123585067) (lf 8265006119719660945432) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 8265069186607118663734) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 7231952413996934955016) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876933) (lf 3408255) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 1144016568389681182) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965257) (lf 9371900858127027437632) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 9002839847275296391180) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 303139) (lf 123156241842222) (lf 303139) (lf 303139)) (node (lf 4362575931) (lf 8855392010868080934952) (lf 4362575931) (lf 4362575931)) (node (lf 5973385241) (lf 1044951121154342920) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 9002866873271107174420) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 8707718984583891894322) (lf 2483101701)) (node (lf 1417261) (lf 774702701744472088) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 927851479636181038) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1062965523153518652) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988683) (lf 3391829) (lf 11610988683) (lf 11610988683)) (node (lf 7583834153) (lf 9371954879332323426328) (lf 7583834153) (lf 7583834153)) (node (lf 130306155323589) (lf 7822284280641524072506) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 1144027563506122782) (lf 3825655833) (lf 3825655833)) (node (lf 1080987069898670280) (lf 8265096218100487585864) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 9002947933666353479692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8412490009117514285188) (lf 1080963973643788342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 7084369473998944649260) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 1004406080526581774) (lf 761931) (lf 761931)) (node (lf 8523833459) (lf 6936777502612443775012) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 8707800052675719594040) (lf 13221798021)) (node (lf 7315234829) (lf 6862963498122637312024) (lf 7315234829) (lf 7315234829)) (node (lf 99135754527527676485877768) (lf 1080980466318344238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 7010393326728413020168) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094107699) (lf 819749693805658142) (lf 4094107699) (lf 4094107699)) (node (lf 131405666967755) (lf 9371873833230728282170) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177963) (lf 8707529812508821061644) (lf 16175177963) (lf 16175177963))) (node (node (lf 101715094446217) (lf 109964249595934) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 918826688060964904) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098997070630109380) (lf 9371954907919625748556) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131123) (lf 8781587005880947834894) (lf 8121131123) (lf 8121131123))) (node (node (lf 1035927981061849222) (lf 1144021520219095098) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216607263) (lf 8855301941074556616748) (lf 69823216607263) (lf 69823216607263)) (node (lf 1126021966727823514) (lf 950352990869733412) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2007229) (lf 9002857874867945439268) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1677795335) (lf 3408183) (lf 8781695117560772362300) (lf 1677795335)) (node (lf 8707709974640019669132) (lf 1116976278525034520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 7379562420672666271798) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 7010501413119470108680) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 663561) (lf 3342703) (lf 663561) (lf 663561)) (node (lf 4093943829) (lf 116553870065694) (lf 4093943829) (lf 4093943829)) (node (lf 62127843434573) (lf 9150485886046581620800) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 6936741460621285212172) (lf 1957999) (lf 1957999))) (node (node (lf 12684845205) (lf 864785690750451747) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559987) (lf 7600923341861002149928) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827033) (lf 9372026969911710318676) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 9002776801278559600660) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825541129) (lf 918844288233209928) (lf 3825541129) (lf 3825541129)) (node (lf 12953575609) (lf 9371900847131911159852) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457315920) (lf 950352991003951142) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089201) (lf 9002857875967457067046) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8707908131370195288106) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 1117009268907638868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377215173) (lf 1080966172666970158) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 950362887414054962) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3424585) (lf 9597722763) (lf 9597722763)) (node (lf 385069) (lf 8855337958876459368472) (lf 385069) (lf 385069)) (node (lf 59928551661581) (lf 8855392018564662329398) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 8781478916191355863048) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954846693886673028) (lf 3539327) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 954868679756480542) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 9150666030031676768320) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 8560136003903971360780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351843) (lf 139646432821283) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 9372026945722454507560) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 950349690724188172) (lf 8120901705) (lf 8120901705)) (node (lf 16712130793) (lf 6936723459416915230756) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7674692312553558081592) (lf 2483200005)) (node (lf 7315234859) (lf 864774695634059288) (lf 7315234859) (lf 7315234859)) (node (lf 13893165191) (lf 1144024264971190318) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1044951124778221630) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472325) (lf 3359067) (lf 13758472325) (lf 13758472325)) (node (lf 1466419) (lf 774711497837576222) (lf 1466419) (lf 1466419)) (node (lf 1062963875027697860) (lf 9371810782835944980538) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 6789041407241773760524) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573011789929414664) (lf 1144021517937393688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 1117015860944044062) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 8855446071655795523656) (lf 1728707) (lf 1728707)) (node (lf 16175177937) (lf 6936642382528994508814) (lf 16175177937) (lf 16175177937))) (node (node (lf 88858040197222780681601030) (lf 1144021519950659638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356146207) (lf 9371765739143089799212) (lf 35738356146207) (lf 35738356146207)) (node (lf 614427) (lf 1071972719321268238) (lf 614427) (lf 614427)) (node (lf 2056435) (lf 9002812838871671652388) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 7231979464182001549372) (lf 2617368583)) (node (lf 59927477723149) (lf 8264916047727113371672) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 1117015860944044078) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 6789041405042750504968) (lf 15638257831) (lf 15638257831))) (node (node (lf 113259295359110) (lf 3211625) (lf 113259295359110) (lf 113259295359110)) (node (lf 4094058533) (lf 918828887084204062) (lf 4094058533) (lf 4094058533)) (node (lf 131405666967695) (lf 9371900854828492554298) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 6789140486433576091660) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007049) (lf 116561319460894) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184537) (lf 1080956277062221864) (lf 136902151184537) (lf 136902151184537)) (node (lf 729171) (lf 8855392031758801862734) (lf 729171) (lf 729171)) (node (lf 16443662549) (lf 6567779561946705330196) (lf 16443662549) (lf 16443662549))) (node (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 105565935583414) (lf 7822320301741961707564) (lf 105565935583414) (lf 105565935583414)) (node (lf 794719) (lf 1004403882979688484) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4899282953) (lf 3359035) (lf 8560226103384309628990) (lf 4899282953)) (node (lf 3154468879) (lf 8855256894083166552088) (lf 3154468879) (lf 3154468879)) (node (lf 8560226109437932765320) (lf 8265006136212335362102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 6936723444023752441864) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751540088852) (lf 139646432821278) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 5436465225) (lf 8265060184905422045248) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 8560054939110678544396) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12684796045) (lf 918828892922937388) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276715) (lf 9150449844055423057960) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 9372063005305799114848) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 7674647256766074994708) (lf 16712130743) (lf 16712130743))) (node (node (lf 92919941079177) (lf 1117002669690388552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581241) (lf 9150666019036560490540) (lf 1581241) (lf 1581241)) (node (lf 876645) (lf 1004407181648838694) (lf 876645) (lf 876645)) (node (lf 17114800321) (lf 8707664936990316838954) (lf 17114800321) (lf 17114800321))))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 7010591508201761865778) (lf 1204363)) (node (lf 102815948431499) (lf 1117015865977405536) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377182341) (lf 918839882200645678) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1062965522885083192) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3440973) (lf 10403045515) (lf 10403045515)) (node (lf 7583834159) (lf 9150503878454858579992) (lf 7583834159) (lf 7583834159)) (node (lf 100344827939107644646129676) (lf 9150593966940080570422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579047833768) (lf 8560136001704948105224) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2080563219) (lf 878304192119652376) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 1144019866924613662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 7822338331533634011208) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194665) (lf 8560145011103226118156) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 1548475) (lf 864785690750468140) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 950360685840629772) (lf 14564368585) (lf 14564368585)) (node (lf 16712114393) (lf 6936741473815424745508) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 9002857885863061717048) (lf 10000343173)) (node (lf 33538124898317) (lf 1116976278524903448) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259987013) (lf 1117004865827602478) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1071979320820219984) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 900812289282998302) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062963875027648652) (lf 9150485882748046737466) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 8559928838321111941132) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 10939121694) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 1144050653250650142) (lf 8120705081) (lf 8120705081)) (node (lf 64327135043605) (lf 9372062992111659581512) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 7010591488410552565774) (lf 7852679219) (lf 7852679219))) (node (node (lf 100616656707719) (lf 927848738104918074) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576148511) (lf 8855274919476792344620) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 950352989795991572) (lf 2056415) (lf 2056415)) (node (lf 17114816699) (lf 8560118002699601379364) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 7674728343549600366652) (lf 13355786375)) (node (lf 130303739125901) (lf 819738698689396760) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1144050653250650158) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739465) (lf 3178861) (lf 1006739465) (lf 1006739465)) (node (lf 7852154917) (lf 1080958476085461022) (lf 7852154917) (lf 7852154917)) (node (lf 8781650092566125297862) (lf 9150666026733141884986) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177933) (lf 8707601870102859120652) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269907) (lf 136352529055774) (lf 1269907) (lf 1269907)) (node (lf 1116998273120780440) (lf 8264961092519480180776) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 974931) (lf 9371954909019137376334) (lf 974931) (lf 974931)) (node (lf 16443547861) (lf 7674584206371291693076) (lf 16443547861) (lf 16443547861))) (node (node (lf 31338833174537) (lf 1008911876090257472) (lf 31338833174537) (lf 31338833174537)) (node (lf 139650863194294) (lf 9150503889449974857772) (lf 139650863194294) (lf 139650863194294)) (node (lf 1843423) (lf 950373881590972452) (lf 1843423) (lf 1843423)) (node (lf 14093884494345342271550) (lf 7010591501604692099110) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 110512261111943) (lf 3195197) (lf 8781695118660283990078) (lf 110512261111943)) (node (lf 7449468967) (lf 7527109335172172431384) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 8265042165009354391606) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 6936741458422261956616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1080963973643681822) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 7822347334334842257472) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 6936777489418304241676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 7822338313941447966760) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 1004393985495842824) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 7010591491709087449108) (lf 17114783927) (lf 17114783927))) (node (node (lf 128104447402121) (lf 954875284275494988) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 864791188308672558) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 950362886877184042) (lf 876611) (lf 876611)) (node (lf 1974497) (lf 7674674290458467172394) (lf 1974497) (lf 1974497)))))))
set_option maxRecDepth 524288 in
private def p35126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e8c28e81045e0e6473280f7032e44dc1628eb505f245bc74882e71d3a09841318e511d62024c353821d10aa215c405880f10ba2134880918da1f609d418b8ea4a2033a4407b819705961d2430d82c50096074488081f9062e3abc752871f07d20ad2880c2f91b16363473c81b700a6015c01491011cb945be740822f03a245ba8c2c3991cca03dc0cb825904ba461489b82cb23171d243ea518584ba3ac412c8e9d034e08bc07b804b03a2065c1bb837f06fa087c1108ea507ce461430d874500523ad402982e71d2207d41018e791d5e09ec326871f0376462615a91879096241442e51859d3a3a941f387d522fb065c8488ea501ee012c6c58d8d22fa46048c1c3ff0b9d460630e8029038a1874014878122ff04ac193517d832e424407b804b1b1636340fa834d06120c2c1a88e79022e09ec2a589890b12187421c80288733074408083991d0245b4117825904ba096c74e8eb105ca0bcc7488eb503ea080c73c8eaf0e3e45f41bb8ea504f60f9c15a885f101e21fc1ca517d832e44dc07e8178a2f7007c10f82caa2db065c8b686050c0e191475a82f31d3a0dcc165801f045545b60cb81b3001e00448b682cb0c2a08aa8b6c1970366011c080837306fa05e28aac0471ca2003c0cb824b049e3a74758914f86e645521ccc19722da0e6488dc235046e39447588047229d0e661cc82f922da45d475a82ed1d22080c757821503ea43ec73c81d1032e45ec30386410c8e06a488d82c91d623ab424a801f092e02f4728517ba2ea3ad432682f31d3a065c0d980110056011c0278e511d5a448c8bcc4970fa23ac28bac1970c8a1d140d98011059145b610a822f22da3a440fa820321f63abc8ba8eb10d4e188438f821922ef215440588df217545d61318e9d22e70bcc8b8c7cd1d690e6610a81d1073208bc8b68e9122df07d41018e7921f63abc32681b9109a203c42b9121a242086472886a704ca3ac28b6c2e505da45ae74e87cf1d690e668b48e9105ca0bb474e83991d6945a610a81d1032e07d41018e7921f63abc32681b9109a203c42b91211ca2011c0d986411d621a9c11b8218a243024c11a8216873307440cb86450e8a06cc00880150056011c02791371ca23ab41b78093046a3a9413a821710aa215c405880f109a448473c81f51d220fa41cc8b9ea24306e4324864f2242187475984970d563ac28b3c84d22cb241c42b5135a2623ab40cb81ad226a06aa8b1c6b1045145863e98eb0a2bf065c00781b2a2bb065c0d9515b87f6013c3238424a2b30fec0278647084d455e1bb8710a2ab1ac41155153832e18ec0d65151920a21528a7c641036545360b88e50a2970fec21480292293122c25d5147803210cc08b85ab08f5451686c8178a28702b447288bb104945062cf8552a27f087489dd13b10a9208e411913d91ea224a89dc80b224144e600c801f01a544de3a282caa26b012c73280471ca200ac00783f9032e181430f86410c8a3ac475a84970a7e103c4498811104608a47408093048602b2899c197035544c60cb804f0c8e06ba897c8e3225b23d4423497792ee0b4c16e8e911ce206b40fa8ba0a2571aec053822aa2530dcc74e51278c8a1d14165801103654496050897703661814114512381264484405884b10aa06e410b82f905720d8c1628e86a24320840564ba19cf225dc5d0911fa1f609f413f8e5d1d66028488ec6b70451446e30f86411d621a9c38f821922331b2442a890511bd445e16282c70022181c0d951159ca2038472e51138326015c14481ba81b7243441b40d981b2005c06d51118e8a1d82887c30506bd44367388e9d05de3992885c19d02be058c165510980aa19340dd51078ade15b4882c1612207029c2e75101813e43fe05185cea1fb15bc2b6809902c205e255fc6ab0e2519b63368abf164619ac590489991e6226287dce7904e63a02350c01d001a190c213466d8cda2b243348ac68cdb19b43378b3a8d3f1a84301869ea1f30acc87bc29d14d943d61508297179d43ce2ef85350b3a1622878c1dd03a639ca877c5df0a2a121c27050cf8bc2433a232c46508aa1622876c6b70e1943ae0ce83770596185411350e98d7208a2829c7230e42414a873c6b30e1143963e187c10c3911f62188433039d11de23e857108ed438e1fd854d0c8610a2870c1970c8e06ca86fc7e7100d1ace35a86b30b9d437624685cf0d66139a86dc5ab02b143660af81610051435e45f867b921222ba33cc67b0bea19e286ac4810931083e0cb8199041d1f8e2f185890fc6173a2b1c5690ac61f6a869c5e1085e121c28984e0a1a3177c28c90cf885e1392866c7bb0fa9432e24384b68e231adc116470f8e22183438750c9906e243441550c78efe0f72862c5dd02ba1ecc0bf90c38fb6430641f88c7122942fe1128229217b058c35c83838d76173a1c0c3830b9a0e0285dc6a70d8d42e60078228a16f192c35486faa16b18dc34b50b3867e0e3c1f650b18da61b9430e50af8daa1b9c30e50ad85720c0a855c08708f142a62cd83390f19429e1d9909ea14b175c2c585d10bd5428e2e985070bd94286850833d065e31ea850ca93065629e284fc12102f942762e985070931426e75987191d6142662eb85110b2a17ba84bc5d30bae141c2f3c5950bcd026604c809d0b9d425630c86052127012c0d9509181ee0b22847c18f0345) (ReplayFast.packedGroup 6 0x874003838f03a20d8c0cb84dd01ee399417982e51d6a3a443a281f504060b1c73c8eaf05f20c1420744dd843a001c1c781d106c6065c89b82c51d6a0be41738e9103ea080c1828e791d5e103e752864d0e3e09ec89282b4872b2414425421d832e06440c981951cf23a04743821d03ea3a441ca81a704b23a7417282e707d6399475a80f7226e1d1410f822106ee0dfc1be917c872b064473c821d03ea3a440ca8e8703263a040cb916d1cca012c07b81b30c0e19141658eb506e60b9c74e421d83263a040cb821d0352190412e81ac843b065474381931d02065c1179155035506a6079839503523ad2003c197000e087411781ad035619040238eb1049e394210ec007032e087432081ad0362098c0258e9d22e6399210ec00707de3ab40cb8eb101e63ad415d839503523a0410e81b10056011c7288093092e44fa10ec00701e63ad41ca81a91d020aec758862907de3ab40cb86070c763abc38f821d1ca2098474e82db05e63a1c73290bb2122237c8c6880b10aa448210ec093092e446410e43ef832e013c32381b0872b03cc75a8eb1032e44c40d681ab1d5a180c00680470096394425f8e65092e0b841768ba11d0e3a4418381ce857703cc75a8eb1032e1a8c3538e81035242e40d541a99d62065c12c825b1d3a394417382db05e63a447438e65009606c4303863b0c8e42447578ead097e0c1c18284971cf20aec75240f39d62065c32281ad0362004400a802b008e013c0258e511d5a12fc7328497035203cc35186a50d4e3acc74082591d3a0b9416c8e911d0e1d1489b82c90c3a0ddc18386511d4a39e475782bb83ba09ec5a741a99d621c5438f909b1d5e19443ce869881e73ac4315849707f2191436488e311ca204440a8893104a103c29e80ad01263a0412c8e9d05ca0b647488e870f424442003c3951d0e001c74882cf05aa45aa003d0eb072a3a1c0e881f5040639e4757864d223606a40d2873f04b2097412d8e9d1d620b6416d86210e3e399475a82bb01e6001c1fc85ff03763ab442590e31016125446f86c8857717f415d81b9061f212c40588df0d8d03ce1018eaf1d621c7c3108e511d3a07d473c864d03a2362c6c683ef0372212c426880b101e21744698869119a0ad41a882bf0c020f9c07080f30d4a3a9472e81171d660c3c18884dc87df07d473c82f906020fbc75248d390ba23548cc473f8352446c1018eaf03ea39e432690eb072a3a1c0e88e8122de448415d8857101e21340dd80070e7e3ac431088d28e7f06a41ca8e8704c63a7416d91708353446c1ca8e870e7e011c02781a90096399416c82e11d3a44a475a5123a246125c8b051298fa625de7568e511d6212fc24b89768e7f446c1018eaf03ea39e432690eb072a3a1c0cb81b30c3e190432386451d623ab475a83f90e7e0b6c1708e9d1cca234c74081772229449643081b9109f20444275115832e06cc3238ead0c823ac472884bf092e449488a48d3a2d21a9c42d8601102e234a88dc197045e44a488d8e80a25308bc1018eaf03ea39e432690eb072a3a1c0e88197223e44a475991850366181430f86410c8e19141158eb11d5a3ad412686a507f21cfc74e860106e22334752880f060221340dc5185872a3a1c023804b1ca23994127824b05c23ac474e87d31d6944a688f822f032e447288fc22f032e003c04d81b31ca219041278eb0a1d70e54743819721d608bc39e8e9103ea447c73c473d832e0b4c16a8e650e7a3ad2875c3951d0e065c1cc8e8121f607d40fc8e911d5e0b3c16982d51d3a399475a804b0c8a06cc13082631ca23ac404986210e3e1a9c10e88551016237c364854b892a125c8718eac8733065c1cc8ea5119e3a440fa8e7904fe09f47598e5d0d6e028411683711d3a0b6416d8e651d6a152c1f7c3ef0f42465a467c197059e0b4c16a8e9d1cca3ad412c873d809619140d9454b8c8a0e6475281971b1636341b8837907aa0dec74e82cf05b23a4473281f504060d4c1878311009639e40d9827f04fa08847598e5d09ba1d84307871309b6173a26ec54b0a9a162423b83fd00ca137432d843a8733065c141827b05023acc73c8e5d0d6e07d40508e9104520b3c12c8e9c872b065c1cc8e65009603dc39e90950366181c31d864121220b2c7578eb10e3e233c8948395231a08a487580a11d4a0a0472e5129846e093443fd1291d010e560e882b510ba217c405880f10aa21fc8b48e8106e60e5474e51698d4e0862467c3991cca065c025873d0366181c84882f90c8a3ad407b82cb119e3a741b9836f1d023a948b483e91d21233e17383e71d220c14752473d8732399407b804b03a2065c11791851d02463c8c88e9103ea080c8b78e7921f63abc17c91210c9a424442a885710b2183c30a861b0e7a1d143e0880b101e204475a885d11aa213446786230376001c029860100521aa435381671d663ac413183872326466615a867307c61e148cbc14b06bd464e38a87e90e1546468c783991cca065c8c890910e8a3ad41739192a32346441318e9d05ce45c28cac6ad0d5e173a8c8d1851d0246348908857101e213442a880b111e217417c918f073239948c8919387363a728c8ceb1034e08bc0e882e707d63ad415a87150e3e426c757865103f21e7473c90b5222206dc0dc843d0a7a153400080070bea10347565121845e44828c6d18d1d01)) (q (ReplayFast.packedGroup 6 0x23360308588910319443854289812a0a2410d487f8eee217e2d486950f55215618e8588909702841144847800e443239fc19d0e8a0b22324c395108517d60ce8607059112b625685ce885310c423d43d182e6399210bc4ab0b9d073e329861c836f1c5c1e841b38e2e1cfa0d6c433005100ce1fc853f081900ae0038e710056074c73c81d1060e06740f481ac805706dc2148363060e06740038e71005600cc0e381cf03fa19747578eb30c4e1c6c10b8e8106e60ddc74e8ea5048a0a0c0d94217833a001c738818f046209e4354821910b223d442381a3006e42447324033860e067400c82c880570d8c183819d0c1e1d140e78eb500c639740158e8106e62332015c0071ce218c40c782770462025410b885911ea211c01581a31d3a0bd40194429836e0c1c0ce84290c1e2e840e74429833a0c1c16341b380560f9c42281b3056906de0ce8e79036e09f487d827f04f639747598ea50142455a0dbc0071ce2063c0db8905108600ac74e86490bea10a40d145f5800e39c431885f51d6919260ce80071ce208bc1238231049239447408eb10136453a2fac0071ce218b48b04429806e00ce0198e6502ee3942015c0071ce2063c1c6824505e23ad40158eb10c5a068c8868033229900ae0ce874512ee001c738818f1b16363431e802b03464434319862721223ab4757830b07f601342a68465084d00ae31e80071ce200ac01d803700663ab47328e5107f6153421441b79cf206dc43f43d18d4a1b1a0dbc88110aa212c0ce80071ce2063c17c9093060a06dc32485f50bf2193c7528001000a015c7598e5d2136068c10d88451d02241c35b80a110be08b41b183731d3a0f9c15a83d10e2a1f5c385509b833a001c738822f048e09141188e511d3a3a0404d8373044921fe73c819d000e39c484d82c505921d1475a887f000e39c41b1818f21723a041b982f11d3942e642a884b0432085c2fc80050375426e42a819d000e39c407b8e652172426c0038e7121c621fe122823110fd438e1b180071ce2063c10c90eaa173001c73880f710aa212c73c818f0bf206ec00290b906c6438c875ce8106e64432871c18f0462085a85cc0071ce203dc732819d21370b1c3a282f51d69424e0038e71031e0be41838e7903a606e25d0c019058925de18480fb0591239e38a869891b3167c2c448d380d20732467c04d21c523360cc80071ce23a7488682d705e23a1c75a83070e8a4242449c8f511b121a60b381650051219e48688f690af2164427911290132024005480d901a002a41ac64b104b1c6c33948218d72173a40cc3fb085312d42144817832e424a254c4a90b9d20564828866902304ec407c8191069202e2e484ba8e7f1a94325873e8363065c0d8473f8d8e180446f8905119506c631d81b08e7b1904314c197036117fe03285888a970fec214439980d2162215dc6510d3106ae0cb804704c206aa10ec063039506ce483885e835b072432b8eae83531914079c1970359001e0cb821d000e0d8c0d98399045e06a40d8801105763ad4079913704ba098c7438e8106d23a7215dc1b3032e06a40d8804b1cca011c728802b00220e6411783ef1d5a0874003836305c20bcc7438e9d058a0964131918d1d023ac415d8093092e44ec10d41a9873208bc0d9821d000e065c320864503523ad4740854b1ca2098474e836905ce3a1c2ff8e908a970e6411781b30c8206a4740863b1d5e3ac438f82bb0c3e0fbc75680350126125c8a186c8873344d40d9c21d000e0d8c0cb839903663a4439e8e87057a3ad41768628857b065c89341b38732074410e800706c6065c0fa82031cf23abc32682bd0c8a06cc008802b008e013c02591371ca23ab47328e8705b23a742a58e8121f608d4891454b832e087400383630c8a06cc00891371d0e012c73280471ca2013c007822b0d623ac41278976857b0e6410e8007032e3ad415e8e870a963a742ff82f31d021cfc73242bd84063abc31181f51cf219341cc81d1043a001c0cb82bd05720b84732804b036619043238eb11d5a0fe439f8e8121f61a9c0dc8601109a241c466473fa12a012c10e800706c6065c115809b223e44522a5c399043a001c1b18197081e152c8b686299cca012c07b81b30c0e0b2a2a5c399043a0be41018eaf1d6a188c0fa8e790c9a07440cb8e8121f606e4425880b1042237c2a581b30c823ac411b871f2175152e0158047009e39447568235012645e4056440f832e445a1ccc21d000e065c11783991d02152c743840f1d2207d410190fb1d5e17fc74e826104c6394475880930d4e188438f9177043517fe1b183671d4a0c1416382c50e8a03dc75a82f31cc9103e2a58e87043a001c1b18197081e3ac41318e9d05ca0b9c7328eb50bfb03dc89b440f8652152c74383991d0208bc10e800706c6065c353840f1d3a098472880930bfa3ad41768e6501ee0b148c6821b10aa215c405880f10ba213488045fd845e152c743840f0bf9152e1cc8e81045e087400382b906d23a7413082631ca23ac404986a70a963a4416a8eb5043a0e640038e8106d217f63e78e9c8a973a040e881f5040639e487d8eaf0c9a06e48b3821a8733069411781d1043a001c12e825904b63ac474e8e51081e3a1c16c88cf07320b6c15c8e651d223ad40fa82030a9639e4757864d0372188438f88530d9a137640b88e6881f) (q (ReplayFast.packedGroup 6 0x48ae3b38b418f6605745a041bd832206f2914c12102fb17740be45e98bae17a2913c01f059548963a280fb06120b22893c59f224d1f7e2ed87dea1531dac85450a78bba429a8bec19d22f9426e29a909a92ef064c4bb484b8336212a43fc35310fd08760cc821c9d63066c75851118c8a444289bc19d226d11f60cc847ca447197487650e9833643a2388c19b0e2110861fd8420884f0fec213474b8a721d2a07fc53b01fd06be0cb81ae839b06640e64225833608920e5c199039507260cc81c8838f06640e345558a6a15522a8c5350aa1124e1ff849288470fec211442587f61092270c5e109c110ee1fe843a845b066c11642278336089a115c19b045508a60cd822889c7178427144df8bc2137a272c5e109c9139e2f084e68fd7178c3f54e71800e39c2743c02b1d0d0b2e0ce82ca859b067416642c9833a0b22162c19d05890b1e0ce82c6a123067484851998ef24662732c19b1cc944ae0cd912aa443010c044521f8d7e1004054849723222f1a90ec107027148462188588916b05ec2db84c68ad722f448688b50a6615ac3b792108bcf16542eb813b2346179a90dc4870975204640888c8a337046c8cd516f8a6617448b751c1807a0222849c7cd097d153e29a875f0a9d154e3b385350bae424c2a9874d178e47043c6482d820e20b290cc7672379485e2f0842f0b11485627d8bc8a4270bb417a8fb888bb11742c452118fea2f4a907c63b0d35483609381588bd7175c2f5520b82763a943c752098a2a12da903c5dd023605f2902c1012325480e3dc87b70c3948062e687d4912f23f444b51ffa34604d28fec3ad07562b328ebc5db0f66475a8fdc78f11ee242e48685db12161f6a8fcd0eb0f1d47de3d985db07821dbc3ed5161a2c247d62ae855b156d47ce2c987b3078e458219bc33723e31dac3c745438a66150a416c751105947be216844ea3db032c5e450b98b4242e28f5c3cf173d47a68698bc890271bcc5cf400b801622ec40951298bba44a288ec19b2239479e08d8138a38714d48e151e580e604ea84fc5dd079a427a8f1c0c9173d47863b1876b0b12458e0938bae906322644184829911a20a2451c90d114504f60cd9162826b04f42ae8134a323148425f50b98a6a42e2893c5352321438e29a9092a18719bc2cb8077085a13dc22748f191e623c22a7c4170a9d42e63ad85529697146c8674b498dbe1f525a3c5dd21c52d161d6811b16870fb485c9118907f20fc0c48b4296830f1c55bc5db21850c862cd83209487474c3c648c78bb6449a41fcb4316962d145a38b490b262d0c3b38ab7030a290c08d8b41106f175c1e780c9106e0604486883f117a231c2f589150b621f6a8efc4870b9d47760858028918b231c4629098a3b711fc2e751c9a3921e328ecc0b702f146f62c991bc906f20dc485817d0b721f6a5a1cb41053a2d0a190c1391d4a1e3218fc31f0b0e0c828d4d1a90f11430e861817ca3af1d9c1d79126a3ab135c06c51d38cf623e28e8c15d23a1450629a9140a3a30c0c1b6886f10f3242443c51cf8a66100c2a051cd807a02f2436c90d10d92d2e3f98b4aa23714cc2e890a50ea2446a433c78d10ce21b28e5c7790efa18728e4c2f30271471e2dc9120a38b14d408891c38b46154a8e0c8fb0ba623f446085eaa37f17443a891169117223444551bda14a2314463890123771d443c651b9922622a647988a8a36f01d409d50ad8ed60cc485651b58b2e46ce334878ea363041c09b4b478ffa2d1a8b6c5db079e45b28d7c5e5031946b629c85cea30b14d48c251ab813200a28d4c565089d469e03a8136a34b164428685e8a2e72214444890d118e20dc462917302f944a6894811b119205f4420c88d108121c647e8870a3472304417c8fd105d46863ba87710c3944564869114a1c7438c0be519f856e0e128cec885111224344638837118a05f42d985eaa24b0ed4892913ea2d345a441b519b8b2a175c0ae917902f9466629c87bd0e95465e1748fc6a32714d42a951918822153a8c7c5350a9d463646388c4a30b04442a9517d81ee0b128bcd0c9027145de08d9118812310cc2c4408f811e003404851738aba17aa8b8c53322df041c2a2516d8de61f728b5c32f060545862ed9160a2d3243445e51158bb644528b0c5eb117a243488ac837121644525a3cb430ff22d1a416c58f0a6620b243ac88d10e9455e852915587da453e46288c71111453645e9143921a242a89fc5db0ede0ed43ed513b917a429289ac13b05ca04da890c5db0ede0f343ed4b47a2422d1a894c5950bd5449e3ed91259216243444283eca247043c0848028a2430a7c5a0511f885e11ea88dd0d70a8944662ee83ad02ba05f288bc5330b161514457d0d7214920b62a28139115e2424416511582fa15a43ed510d8ea61d6430e5101918e20fa87dc78d21d723144638900a1c70fb485cc837121a22120d1c03b0345426e2cf8550a12710442a84eb58692166c09d4eb181364472330c6610cbe1622757c6b70e15234e0cc866111a53ab630a861901fa0b2a752c9011067231c4194e818c6a1a6273cc63908ca1a72732c6b10136097c1154e5d814a173a1e8c5a90b1100ae0158e91000e39c41718e9d000e39c417483d09b1b1ac41134d8b8b0e05625d0c6530e8e0c6c3f387970f0517f60ce85fc92ef1aa41488095043523d605184d901a6) (ReplayFast.packedGroup 6 0x22f445f88c901b6228c33d882923da39e428d8bc90902032c26380f10ace02a40bd817902ba0e7c5dc4e799cf205e43a883430a824144785921f0fa6413a73cc0a9017a03c404e80971cf1175e56986df0a4247a42eb84fb1792434c24384bb0162034a2ebc5d10b1617a445f88c90cf620a407880a923b612fa2b5c3430f2110565e5881312e225d42eb8693082a04042b58bc7102616ac2e8858b15a6141c2f488bd117e228c33d91ed121b49742a1456b8dbe14844864415902616ac2e8858b12e225d4569856b178e14848f4847b08ee15f4217843108262f2490184fb0bd21054884c8a9118543162b384c6921b042423b890d0826431405891228baf2f2c2e8858b15a6175c5e385070bd222fc33d856b020215143a887f917a115ae283858b0ba217a445e88a323da22fc44e80db102616ac2b5851b1792120406584c70ace05ec0ad815d17720e7c0bc80a921aa100439c84788ad7141c2c585d10bd222f445191ed117e204c2d584750ad6100494a8bd09cf3032c88445d790262b4c5e589710dbe14842eb86910ad611dc486810902e2104c86245d790262b4c8f485210b56175c27d8bc9085e121c23d872d09bd175e5e885210dbe204c2d585d10b1617a445e88bf114619ec96888130b5625c44ba85850b0610ac2bb857d085e10c45e484c708fe12dc2098e79240610522b5c8130b5617442c585d70d2215ac23d85e9085e48528f6c42f23da497a92ec40108f115ae45f867b102616ac348925d08f60d542158baf024215aa8d2c40123494b5e1df815d24514b563b882c6a5a71eec8ef52d188ea476e2009292882b11dc23d8415085615dc21990d923b6131a967c6f1259b132c2648567259716dc0bd52c9885e14b292ed25d21b54b1e1df90aca58b1aac37652c380ba082a960c4010e9a463a935c07524d54afe1a2878ca57b17243ea52bb8ca21c3295cc0cb11f54ade5218544a56b040493652b3878e481a958c049084949c64179270a55f025c05e52658a364992956c42d019649c444b844ea4bb16a42c2858708f249743d5526d8b321d342aa840108a249b422652ab8ace04ea954c5c90979218e0e087810cc5031e021808a818703c406380c3019a0ad40058862a54f1a543468424a54b17cc0c6524b82ba492a951c05901154a2e3b3928aa543046c94fc0cb11694a76454883c81230184048529ba406173a94cc4b301794a5e2ca810724854a5633d92938ea21502948c6f30fb94a3e1a28139251b15a43c6528b8de21f62409c18d0ffe204a943c8a322864a1a944c489096d4a1e26291eb8b6a1f62409cbcf031a204c56951e38b72176a528c0990179204e3fd8bd10fe22f4c3b38a51023647ac8f18812a38f036c8a1909fa38e427a8f4c0bf019647a2409c81303014a161a28751020e0c82941c61d2503123437f84dea4ff237446b527d8ece1f6293dc37f0b9d49e606483cf030243042ed5277807e022a93ac40108e5498e0589262a4e7028488e52719076229c45a526fa4c23a9485451b1823646c2936c5670f0e04ea935c5950cd2114422785670aca04dc29f8788a4d31ecc933c7670bb548163a6920489b71acc26d8492a3e30ce48f85265885e138292fc42b085e497a92ec74d24b9498e24584b8a4c3047419c813aa4bf49245e451a98086108a5cfc66923511f6e3ed8b9ea4bb10042a0525b8912173a86ec12b21b9424e89384112125435e86b8540a4b345342f552578a86495633d88bf0bd5490e2e89242a4a7150c33d88bf0bd149462ca82bea49f190c21251d3a3a61502926c48709bd492e3d983bf156d492624084c6a48f16dc26352458c4e423a921c5e9117e19ec90952418bd2435c2a248b7801622da409d101122a204c3ef523f8c7210928bfc1bf22fd48de91b8788a47b0d1409d522d91a248b491a84010e9a155290ec11b243948ee91d813aa1c3013c870523b905e48ca91cd0eb057d48de2b2844aa46b19a43c8523391820afa918c0db245f22f415f522d912e2344334844b0aca1e3a909c7510a8947ce0268424a34b02a424c519d890e13828bdc6f307961f7a8b9c4a50b9d452e3ad918ea28f1ddc3d55117885e11ca884c4e1179143d601f80430aa143c602f8588a1bb04a401450c5809a452a45ac5d91169428e2eb90a2a17f175c8ce4d8d8bae45ca486c00d228d24260cd90be920f05748f949058ba2445a47ec5e121b923ee1e390c491e70bcc90948ef8bae46920d1c633034506de31081b691d3066c6c6428983220a22470c1db21e12236010917a8fb70a7487a45ef83c644220bfc5dd02fd0afe2eb85ee832b065415f41bb832206ea0dcc1910371086e0c9821a8433064c10c440b87f2102a206c3f90819151e2998546898f176426345458a6615122a0c5330a8117b62eb85ec8bb7176c3ed41838bba060a0bdc5dd02f506062ee81808fbb176c3ee47d98bb61f623f0c5db0fc113362ec84cc8997176426544c58bb21312264c5d9099121f6446887c901b241c4064891920e2242422c9071089237648388e0914323cc45048d191fa23ea45cc90911712276484889c90d7242443545bb921a16ea43bc90d10ed220e44188ee9177220c46e489591062252413c8bb104d207645d881c8c0324143004809920a2022465c90511d118064658600916f234430045bb916e16ea45cc8b90b75)))) (q (q (ReplayFast.packedGroup 6 0x1dac64d53218f1a4c7e87585e8a63b1d9c3b58ca0a637166c468882f0f1e15a409c53198e8e424298bc74521214c5612f813ca6271eec1c453118b6616c455b530f8442187243ac875122d4c3608e8320a15b0f04856530b885e146c23d53098a2217b2983c3b3024242fc1f652b382c64aca982c419022a426a8d8d1b108e54c0e26e86c8a6031b7c865490b921622f297fd16921f94bf636f84b68d2316a43488472a5f70f3c3798a53240d4be637987dea5ef028401452f580fe00a2979c4d70a5d4bc6300888e94b34a74265490d921a296406151e5868a46f25fcc7b3078a176a52cc7fd17f2200452c4bf9a3ca20043f98adf17f22fdc08d9284a5df0b4c1b652e7865e04e28f2c80117d50d2e1a591e4a5cb4294968d1c711794a4628b84e2a4d701748e0523da1220b240bc801f002202f28d8c0430a95260e1e78982a1fb17442f44bd1a2d24292486c0c303122432529d0c10fbd2436061890d14ae2fa456e811b0fe62fd48b792e4921b24345e880c30fe643f45298a5514ba174447788c111a21ff452d87510cd21d9c3c450fd921a2f448b79099118220bc87e8adb17da2f5c08d8075247943f684c88c1105e225c468851124d601d487e91b115c149ae94b8bdaa2df1ff406150fd8a2249aa5cdc3c5252129361e4898381920602486c0c3121a2f444c18a5715ba046c2d48bf317d21fcc9428bf4930716a44c18a55145e296c2e890a5117a22fc06d91430cf62e6c52687f314ba45bc4838545149e040487e4b9ba13e1fcc52e49838b522e6c9738adb02361fcc5f78767130543f61d1856f0ada058c3dd83d3070e173c87e86bb04512e6e1d1856f0ada426445e80db0fe64b445cd81630f760f4c976c5cf070e4bae35d80a704514b469688bb4a5d30f0c0bf52e78a224a5a486c0c30fe6243452b8be917ea2b7408d87fd25cb2fcc942c76725094b8e439887122024b7e488909e921b030c3f98bd10186243452a8a5d145e174496f8a4f25c305741e387b322c14b7e52a85d1214a22fc33d8a2f22de151408088bd2286036c84f8a4d0746058c3dd83d3070e0e140bc87fd0136296c3b391bd05ca0ba496f91111bb2376c48452df8faa3f3c32092dd808e45728b7c7fd0ea2296a486c0c3121a426446088d122de2fbc3fe8bed068a46763b3878ca2df426445f867b22dd2e6e5fd8ae117a62f02042c085005124360618b9b0ffa24345f78adb17da1d9c08d8983906e2e92486c0c30a221d3484c87fd118220bc45f867b117a228c06d85d10ea20e8c4c1898117f62b848ce811b17a62f040b187bb07a61f541c383850d620b0c0838139026e0d04486883f22e31a14347861c9737426445e88bf01b6450c33d92dd0ba22e6c8b852dd97de2ec484f8ada973742643fe92dd159e2ed45db811b0ece20dc5cd52dd917a1d44968d14301b62fec84f8ae0a497003c92552b38f7e0e12919c07324660d2c48088330275492e0589144a4670d2c3358790a3b7032c96584c8921b01b4099890ca33b10ac21792a117c9458e06580f0a18b032c0bd4bd382ba4aca5e8cbd114aa16545f44bd18b1e162c52b4bcd912a21225e4c7070e0a18725e3c63f08492f16090924a9027100425e40c38186061c4094bb9a18a05ea5d7c0db02fd2b4e24584bc92eb210448149719202154e8c685ea8187204c06185a30a6a2f3408890b90aa2464c5698bd10c861d342c98bd3107e154c5e2850d057e22f446080db11a2225c8ed8baf178a100440980c302222f1c2d1897112ea0564036808100f6113421290d9085610b45e485e10a2e4b448ce815d1771154e5e9883f0186204c08890b917a2021c8b1855297a72f340618813022242e45e885930b46464c3a6855108020d0c2a98bc50a1a19bc9194553979a030c85c8bd10b26204c2d18bc70aa61fbc5e952db91a21e3296cc7bf0fd54b465e68591178e204c06185a30a6a25c44ba855108021134215842d0b122f2428b848709be173c32c90e4975f16042c28baea3c34ac40bc4baf824e47845d792a986621e3294ac58308f52f1e40980c302222f1a8edc81306520d448ed878c979f10bc26f4bc79026030c5e785a3179a42e42a8919317a210043a68593178e2f1428586692467430c9194bc7979a2f3c06190b917a2164c40985a323261d348718bc70a0a174c2f488c111a215ac41f808722c61e343b58baf06a2049c86d516390260ca4198916321b515ae335856aa4bf464c2a8874d080248da92ac5b50939430e4688897246d2f2e03d8125229125ce024842292df172c25d48b58c86109a3edc0cb02fd10562e8858b09fe100c9294405a4aa1512061c7db0e2a10545e28bcd179617442c5897312de429445e88bf1182232406d88a30cf6234444b88290a1a1fe45e8925f080210142018bc70dbe432c5e490c3085a1d442a28ad30196041445a84c70ad211fc3c484bd088e02a40615293a5521f5292fcbcb179a162c2e887db214a22fc33d87f925262f42865c517219549761ea87eaa33b159c216817b179202fc8ce521fa2d217a290ac0e3099547b6161874aa3d315c42c281588d1b1a3430e51db8ed62eba8a4c5ad06b205622ebc6470a9510563ed8bcd1796175c20a4e798dbe148405891488baf25c44ba8813010601f486c8087107e01b42e8858b0292054456987f917a2175c5e385070bd2) (ReplayFast.packedGroup 6 0x18343764d7d9afa36440f38de49afb07a46be54418cae3a063998e80a87f11bc046541b8bc626ec4f683c7129937c6a0d8b1e9baf0f1c6304dcd9bae37340f28df09baf07640e98dd6a87b01740e6543b8d4e086aa1cd41328720f3c1e28b04a873178c58f83c3196d505e12e87d4a417046c9054d7d83e635f2a09d417282550de1e78cb69aff35fc0e981db1af935fe6bf81e71b9950d62f08af30196311aa19c0cb184150c61dd83cd17fd504e2f1941318360eec57354138bc60eb41d78af6a80f178c9a58af7280e302a70ece1d282638740e88dd703b207bc6e68df91af9504e0e881d303ca079c6f88df91b094fbe02e81ca9c2701740e34df980ba36b632b81ca852b0a546e681e91bf10a560ee81d31bc90a3e9f780a128260822141c2831c790a361468dad052a384a146c28f051a36e25e2c76f178950be38d82b49bef178c1bb83dc85030a04141c2831bed0a066dc82811c7950b61b183dca8570eec1da83af15f150a60e5801d0c39509e9fc8db8838b071419254258ba24b82a11c3cd07822c12a10c5e3181a2ba41e38c2aa83f0f74191541d80aa5012a0dc3bf196d37de142827f1b664fbc6fb541985fe06e2a0bc5e307720edc1d58b0e837b01540de52878ece4a1aa0ac5e101b1504e2f093f2a82317842f1870ea7fb178407793fca81f1aa410d540d8e36502e3258674a813015c1499404a80f0efc60d54058c9e06ea9a5c5e326954fe62f085e30d6e4fe2a01c0a10e21500627d851117154ffe45e90fca7fb03646da50fd8b1643f29fdd16903014fe632e8712a7ef19d49fac8bb10a54fce02c80d4a7e3197410e53ef8bc24fb605093e780c6037270ed3e71c3a07a46eb53eb878605749ef53e985ca0ba47e753e783ca07c46f2414182824d4a9f2c02f211d4f8e4008ef4a7c3118c8ad4f71a7c23dc41778faca7c30b6416b8f58a7bf032c27d923102fd4f7637b87dca7b710b427984c6a7b34f647c08fbd05ba4082695cd2b1a4613cc6a153d9a7b23ddc1748fb2a7b30b441698f5ea09f03ec18c82c89a3b141468e4fd789de13d46904d1d89f2142c68e4d2b89da13fc6954f919f223f5c174904ea29716848a553d78e0210d426f53d5890e145c36d841b096d4f4e23486390086109a9e8c591057d06ce31081b2a50f164421684f30dee0afc94388bc97371ecc5cd53cf8ab2159c2f4916902f94f3605d8178a213165c33490c2898b13e437893cd0fb2156c2b285e9221213129e6c913122a22a48c684c50ab217a29e5c227045a026c138504d808618e423484249f4b413c38f904c9deb1ac4320825d0dd9399e198834514e90956088855084a307a40ee81f31ccd08fe11f900b04623f2211fc233048a3e9211dc23f1f8e08ec78a423f847e08e476e4243a0123bd41288fa2847b4f2c1218eef047a3b62121c24304a94f2e78c8fcb047640327cdcf9b047e09447d34f9b9df208e476f43679f620d9c7cd53c981b201aa9e3c7271d014f1604f80d2a787061448653c1943e19a44f953bf896614b29dec641035d4eee50d89f309ea2822920c58b24814bfe2c592fea7733f1c1238f1484ab09547cf53b7808e44ca9dac24f20254ece1188237046a3eb4811932b1df93eae7d582371fb14ec6770824f1fb14c7e98f878ea75f1adc11353ad8c82205a9d5d3ab275a3edc1768f56a75b0bac1748f7aa75740947b882f51f594ea611a82311da94e9e77582471f354e9632080f2a747194c3c153a188e6081c23a539f89924e762d785e8a7371a4c98553998ba617a29cbc5950a1a01d415f91a324c14e56025804f0aa11c36302870ca72704843b58593079a4c44968d2d10bd54c3627482bea40b23444179204a473164c28592392365438e2cf912721c61d34080930ca65f4cbc45f53918b3e4c2a418c43308e911462cd866900ea04ec4188450a71f166c09c52058b364814854538d88021142902d20502714c363b5930ca71714bc9c3852ca713123c01453878b3e438a9c2c6af09254e0e2cf847aa70303fc014537f8c1a1a5a022c04500921542995c04726554bc604b80d689071274250848325e210329bec5950bd54dee45d8848a6f31ecc48553778b9212da914c5750b0a11e25e8cbd124513e861248fa0a6eb189c8478649037542b630a876090eb47dc43a90aca39317ac46088d1105e4722202c5d108094dce16d8302a6e32f34205536f84623fd29b6c4d70a594dae24084c8a6d31d34190535da58e4d7496b536780ea04d29b2c2d71ee94d8e6ad86f518a5290e5218540a58f048496353618c2a1bb29afc15f0926173a9aed10110e5296652c8182a2f304848bc9228a6b708949aa53598dc209c29aad3550462091c1228eeea6ab4d54769824b1f3d4d5e1188249048a40329aac23504663b629a9c0f502594d463078760a69f012c9a6c64522b94d2e9a5934d079e0f1457c534d95ca0f1c5fe534ba6920f041e68ae6a6930f241de83cb161d4d1e007801f022d4cee2c9933aa68b1b841345343823645e49035341809a152a99fc5b10bd54cf63758270a67716342cd8aa4a67317542a2533788d611642c453358caa194c2c453338ba215126b4caa90b2a35a2998c6450ec14cbe44e849ca65b1b7c37080bc9217242c2f4532b8c8209948ae5329823a04e2993c7bb07094c962c692b78ea2175495b53238ece)) (q (ReplayFast.packedGroup 6 0x28f42cd8b350ba62c8427f85e9117a450c24a88c111a220bc3368b0b26cf2fe4579466d8fe62cf43b3859b16420e8c3c283d302c61eec1c383450f1a1e3c3a6866d0faa0d349f188f326cd53bea778cd9193a2f143f98d74a9df174c84b88bd01b653bc3f98ce125ae3292a77c907272631a2890d1290bb52df65be87f3224149be848873f0c0e185437687d4a24353bca78859b023653cc69b931d1aea327497183cd22420c0c170807524dd53ce08d859b0ba64df4460882f027601d469e9393190153c65558ab3272629daa77c345066229daa76cd7524563362a74c3c726f147268d1937c997b1d343ea4b7d8fe62df48e4811b29d234f49158cbca9d347241a2811b0b36140c03a813b105620bc06d88c127a235d45e98cd8a3932aac5598a830ba6241a5bec4950a621fcc1d194ed29d234dc54b8d3d0b2a174c08d85070ece179c8e494ef16f953a6a76850329d153be1a69036a9d3165c3dd816307460f4c1c282b7092a14c43f994e9023601d409d8e87105e023c460834d27a2410462a83cf1ae953a62cb8aab29d22acaa76d4ed068a2a5aa76c7f30b2e0d145558ab30a1a53a62e993d10ece22f406d94e914d953ae3a891cea9d30f3c064890b0b7205faa73c38f23ad539608d8b40a8570ecc1d68c6ca85350aca148b0e905b4adc2b4882ca9c7169428c911ea9c317cc82054df855a0a9c41f54dd8902032c0bd929d098d536e15782a9107d2d161c78b44a9af046c3b383bb29ae535606d914329a945e61dd8b470b72231a890c11d027245e441585b92286448292ac5b124a9535e1a4888529ae0fb2416c5d51059536608681150051535e1a4859b11ee20ac3c682f329014bd68b885a50a3210bc239847b00864bd2a6ac3bb29a7499c2dc9206a9a317cc83450c9875a046ca2190c91d69533e06d914302fe16e493354cd8b360d243c7520b8b36482aa65c76b0ece31f2a64c22b0c0a45729afc01f0a764d7a4a2c58d1289531e12a85a3249e461221bc4370a4d4236101846100a13eae7d582490462406a80cd08d046e4062a62c24f046a40525bdc12301fd290e5bd8b950ece290aa61cecf04923b0aa60c19d03320c92a5fc5790a7252f61658324a76b08d49da50579f0e415c29f905ca97710cc0355429875a50a2a5cc47b08ea18e42a554b780b200f40465439855a2d7a8ddc58d237550c629985d511711e2e3c5855b0f21474e37887df23724daa4a2d1d30f21219e3b58867258d250e4a189450051290e2cb85d508061d4452150ad8c0a42b295bc59b020e4adaa14c3a9075e2c0a829c19928513e968298fa48697166c1a5526f8b3649ba8d9c591236548d62c89234a7fb038c9fe5423876a508aa10c3cf28614fa6a1c94209a5734746954fd789f23f5a8bdc76f22f549062e89240a6770bb49f44d69a67635a2526c121149947c62cd91f0a4c3166c93047738bc61dcaa3dc64328f54f1e32893c68283016c0a041a3814208920c7c18f0345494e2c585d124a552d62ce85508a9f167c2a754a38f660ebc933487b86da21ec43c9101121e528a9c4c4e509c610dc9c448d98a6a2362a59c5350b9e136e05184daa963017c22b843aa95f12049ed47738a6e0ff42d687730b1113163d984c4a95b08a41c354aba95652b417382f11f8152b681d907305d63f2aa55d0551fb20b8c839520987f60ffc90454a98b3a463a843c5e1292142168428719210d490e2c99242a94f4eac7c282d11ec5529638584e69ea71bc40658f52a7831bd4378899a91c34f0450d425184a223847cc81e71cf5090e1fd83fd0b5611e211dc23b0485528e0ae94a1878e527e2ed949d8ad205f22f3c0730bcd526e0cf823d04a63e6a1bcc3790b9d526611882492001525e1188faea92b16ac1fd83fd0d2642aaa49c5e30a6e0ff497fc77f25fd52461ff8537291f058c3dd85ce8fb70f1c3ed49fd8a2e4bf24f8c4e90d224bf44fe84ed09fe27c24fec9fd09e627ba97ec3fb07fe4bf2a46c5af099109562d18254a65f174c2768481265e43f2a45c8a1118552261fd83ff0dbe12f2a43cf0d046e3bb2348c3fb07fa1a42a42c5a10aa1520e2d6853707fa1ddc97fc1270b11371e97f817c9b8736f46e382e31b8552061a4938ea8ff1d9c8f2547d8a36445aa3dc54d084d1a36341868ca8f317845d18ad9019a2b325d1c0cb01922e8a5eac5e10bbe2f545f184f717b12f5627d850d17a948c69188180a25316c42dc9128a8ef16dc8b0545da88e518c6e853159ba2511c04d931528b53746a2e8e01048a3742a2ec23328b951d600680170179516ea2d8245049a37a2a39d44b1af92066024863f103151be67b850319d538966ee82451c49501e6f093bf9c1608e47154db98de2032c6dc534b8bc2177c9df53498bc64d2ca03946f26920f0c6365471852238f2a37c5e3280e4d249a58b02a8db0894113800f035d51ae06786f71b7151a6a318386a8cf08a41c45465833a066c1c4546381364c522f7c1910bdd518602e8088a89f17042df85e3289e0e12a2fc19b0456185c014545d8462376aa2dce310492376aa2cc5d325c14ef602393bc835f18140d7545781360892a2ac63b28a7011c0d7545187760eb4543544f861a0f7aa26c6a90431512e32b81c8a8930f7c1c25447a88a368c1228d98a88b091c1258ddaa88705749034de58c76081402081ae9b23) (q (ReplayFast.packedGroup 6 0x48f45238e192a2a4c1405e82212a2655145579541172955161e783cd180954f662c8a4d1941545638a9544a47b058c0bc809b033a1c543c2923d016a096c11095131cce1cfc00c95150116426c8b884631f49545610991712169544e0ce82c123014e3e1fd94910ade154291ed23d2a46011c01e9305271d12861cb816302f21c5424a952d2a8e5454376449b893616bc25054fba6ba3282141c3f70fe60f8ca82849507460a0c52394fb0f9a1d7ca898a470e2a1e141f987c52a7a0fbc84d95458a621a7c7d2553d948e14d4134827102d65542a89c3a3148e0f8ca8280f32a921b0caa754fba28254f2141c49507460f8ca82954b2a9a0a0c0bc827104da057c0b08197034a069c9b3913707e653ec733831f037e451430b822ca9f74d9c0bc815f226e056ca7d931d2a262a049ae8a74aa27166c08d878d11ee240406d883302f6038c09d54fb832e0c7caa281bf21360fec8a24283892a05ac141936707c654141f9923f8f8a544c29a84952a12386638a90451c32173c3908719208253ec8234283816a02bc0b583a3050615548a0923f25850a0e134853507e61f14a8493cb0e22554435d83450b9e0a0c5355551aa124f2c70c8382aa9f3e0c81d82ef1f815536aa5849507460f8ca8287150f0a552436183f32a9a05e42e6815f02c21f543af913726b645749ca85730aea0c8c7338f8320760b64811554daa9a011c8ae875f0c8e1552aa6c53528b65534024803d260a42d42aa554d817a548c04c87c51f55552e1f195050f9a4504a98953caa270d1455795131501545605a9514aa932ef452b951117e9551e35787b90a6a05ac2e7856f0f9a464aaa2c7150a6210947d2855103f215cc2ba8324a16b084c1048657216954563e6952d2a29550e230923eaa83166c08d9232aa7f058c3df8386aa7b1c5424a85310a1241429c7c209271e084aa9dc43300fe11e2190c11b064154e606584c6aa6f016404455358b1a166c5535533a07e0bbc7e14a47868a0d0c5234129863e0c9c09482caaa630d14a9750c58c8601242a5431b8236431218cc31b06321622a97c2a114d554b631e863f0aa934be2c685971a5d54ae37b80cd26d554a6219847aaa4f167c9cd539989da4e62a92c64122b9548e04d80bcaa3f043408a827104da069c110821f2a3e5362a90c21f070d547e8c0877b22fd54762749388aa37180c31455198c8a18a2a84d509078e0f3c60a5509aa1233729b3d14126cd545e1e48c58a5bf20ec96f5515a28210942aa55138ece23ec0648a6aaa231d9ca72550f8bc210bc46c550d81923162a85c82d1ad5251633785d508062512a84c3c318b14aa63b585932551541e1a1878ca5874b0c109528f8b26174c9475505900219b2a81d0dd242d54061e78a60a9ff0f1448552c3a586022a6b3ca871ace0f0c53854fda88653f2934c3c724d153f6a7e81809acf2a1c6b38a70a9fb032460d54f989da340a947c75121ad430e2c985eb11822344417928e8cdb19b46888b1b29f253f4a8090c30e9a53fc3368d1129f22c6ca7e95010ea2430e2c985d319da13fc2f488c1024e125486b8d0b21860952a80d4f90cda344458d94fd024e164c2e985ab2a0614d408891850e9a540428385eb117a230406d88a311a21e343b185690aca485c94f8d02aa0719b4685875129f219b46888b1b29fa049c2c985d30bd622fc460867b11a24ce42a08101080254043c586650b561254964808716ea0a6c61352c988f24b2423b55018b560ca41a18159010e2dd2a7fd1c51a1553f663c85930ba617ac45e80db149a309a861c5a30222531c20090f521860564337835116e953ee267852ca9f319b40c654f7879e309aa7ac63f268153c63b592a8a9df017404650d789fe100c86b85e8a9db138c273842f0a6151fe080834523cd51a62f187bf22060e1a416c34510594e3e0e090b4a6cf456c2aa466d830a19b2977d33923760b9497748678662219a930c74d2389359e0ae8b7c95571dac19891bc8cdb2aac59a85d3147a166c33684950bd622f4460914311a220bc6b38b0b0fe62cf43b39366a3e31fcc59e4d678b3625744ad83a302c61eec3f98b3d0ece359c57f83d3070e0e1416082c3068a51fc3c68b310e9a4c142a787d50d621bb410f83f72301359e3dd81630746047419c90a9271e1d3408087d502f20fcca344aab9556359c3f994f09acf2aac08d83a3092a53bc0b187bb0fe6359c6ba8ca5212e2304468882f215247c4930874d0cca01b43ea83f307ee0e1c1a593e304262e5a6b3d4ef0f76058c08d83a30ece359c64e833925c60f3418182b725970fcc1c24d678ece425c9c988bd228644841e78c069557359c555811b0fe653b43f985d3212e22f406d914325961d9c4839121079e305a965cce128860f0c62e4d678cda2aac3dd816307460f4c1c282c305820e1c3f992cb1aea0d144168d670a6a4c142a783f71436066c62a83cf1c32173c35d80a723014b2e08d859b02c61fcc1d19097117a22fc46080db113a20bca7a8345105a479c6b78101213605e420080a918ba0324965909ca9eb425c460882f11a2166c3dd816307460f4c1c384950ece0d148f3878d0e9a1f541fb93e311e52aae55585d30fe62acc3b385930bd622f406d914314da0f3c2ed94f38b722df6064817e8cdb2df451e8b35164219b49cb8afe8cdb2df43f98b3d0ece) (ReplayFast.packedGroup 6 0x4ae287cc7ff21f1564e19087ff15220a8453154438ece05741e387b32886499c487891110f223443c482e705aa0db2ac8c33f29cd563e1cf90cca9d71754a75558d8b6616c40bf90c124cd56263b394a3168224442ae92da88a3456c2288424ab03060494e92b6a46f1504458867b113223e491b55798cd61e2aa66d4cd0f1555ce3df9469070e55be35d8492aadb13c486a555ba1ca173aa66c4010cca51f2a5cc8d12519520646892f5867e1e3295bc4f1098d482e3b388fa86431fc419051b186121622733c59d232534c62d2842f0a3211d2190d2b71a620c8424a8e67056646c2733c7bb073e0d240b1811b0ece0eec73394d52ab61d3447b882b0faa533475a94810be61994036810108ee20640bc41ad87fa06b2698c32105664adc3dd839f06420d240b1811b092a46c41dd8e6729aa556c3a6882b11361f5475a94810ffe1afc03a80ef01d2126c29f8d30a3630c8414e87ff18b9114631f826886431fc41a292f52ade11442d29573256e058c08d84950f761424ac487672af2560421785192ada227c190874d0faa1afcab891b10cca482c03680e908ea100424d43218236166c190878d020224040bc8833027601b4a5c804908e955e62849578ab1320b468752f588a24c1429a9573256e058c2ef84950f0a1eeca48854f28ca173cac4955b074e0e1c1c280a70d76124c97a9420ab1702ac06152f585860b04a8992f506c15626abd956eaaff0f246155579819655faab7c3452ade55cc95b84952af1561e5268c2aaaf3058c3dd87ff1a3253dcaad523d8d7e126a228c7f1068a561c228882d19d255e46874451ab0e4adcab985090f76058c08d8495247a0454080845119e21d9cac45587a56e1eecab981632b0e55be3ff956eab0f1254ac38767247a040408a958986421d34a548bc70fa9561e3ff8d18aaf319a403a8767241548f60bc859d008a48f2ab9c39f256f4adcabc82b329ae55cc14e87ef182d55e6abc92b6ab0b17548e752b7868a4adaabfc6f126d622ac4548841122605ec2dc927ca363146421785a52362538aab8c63f0c6a11caab6c59b11a220bc3c7813b0cca01b4a7152b7aafe4adc3f88cb6a56f55fc3b392b7195e046c2ce8767092a55c4ac19585232605a4ab6955aab0b1d9c2cd874d0f1a23dcab694d2ab071f3c0b99192aae31eb4ab8557f8fe255faac0c82d19fd55fe08d922b0ffe55f668c957b854230aa960c8d1112e1e44960844aaaf30d245a24e678692166c3b383bb1ccd55de1dd83b7183555d605790dcaae70a7460d526599e249946835571a4f23032752c3c3185511462288ea508021d34a544ea58b3601d4334813b1d4a1e2aab7c82d1a1555b61e78c0ca207440c484556b8ed60cd43c655698dc21f52a18c4812861559e1dd83b3194155861dd9560aacb172c0bc519f87be467c8835563853a3162ab0c3b718b1557e3dd839f02c60e9c1c282c313c2277461283cf1a2a1dfc96c839f0f76058c1c386b70bc614d4a3485cf1212124c5e4955d8ebe1b9c3ea555b8ece046c2cd94d311ee20ac3c681390e9a0404aacd1e10fa9534e06d914329a5555e3af86d90fa955569ae8c76aaa70a0c0c65551aaa232c41dd8cdcaaa30eb41e38d148f7b1fac3de8128aa9f17340bc554daa9a0edc1d68c14aa9b32c41e18c24aa97011ca8c5549a1ba4d827b8cf711f72407416e8f7caa8f19840e646978c12184434b54a58c220ff430b83ff29490a0e0c28282aa8b182c309869890eb1d4443a81211929550604b950aaa7b16d424c5531aa8a545ea8b8ca0aa5f049c193550b80b2034a141c1890505175e02785d6a8871d9c3d983c723f54b8e302860d0d3149be025862885070f8ca8282832a5d441e97183cd0605399e3c688f701b6450c8f1920685070d1414183e32a0a1fcca85876705424adc62642cd82be0b3243ac7511ad6334443a8c9485070624141874d0746510c73390cca13f01240bc4e67a886058c1f1950507461c54141874d092a47840808115021a1fcc3dd83f707e60e1c1c2819b1dea547c8838e6724de087ca6c952f263a166c08d81391056203c06d9143120654f43c7909f0cca19ac91f8b5ea20f547c3dd8115220e0b0c35886e7043e544aa8fc3fb292215bc8c751078d621bb4114863f220e463aa84c0f70595510e1f1950507460a0c24a87f32a121d341fb936711e6510a8f0c555228254b48f055098202510ea84952f0b36046c1a281391056036ca218181019230529c7c7810ef642ba91fd2c300fe084a141c1890505072608d9278838f071c0e480670cc148f62ce9193249e52d2919c46321ea1092141c3f70505291e39f838485070f8ca828283247a1eec0b18397021a04549198a471cce0f4c1c2838702e206741618345125a0aac52b821f2a3e08843739180a4670f8ca828283247a1fcc0868115020248cc98e83212a5d48ce3f987bb02c60e5c1f1950507a60e141c3819d247e087ca97859b02360c843b18767144600a4919917f172948fe91f876706420aac52b523f85562fd291ec7f307ee0fcc9c7828307c654140b4923f24795456053822ca71f0f8ca8287cd07e648f29b0c43311b148f6a849531209138663039360955f065c0cd826689430b5c7e142838fe60a0c1cb816302f20f8ca828535092a1e1425087bb0faa1d7c3ab83f707e60e141c3809b271e))))) (q (q (q (ReplayFast.packedGroup 6 0x4502946c8c911162282439c33f0b260ecc9838b6905b621ca931c19d03360e02924c04b2a3148de194878ea4231e2c3c487670f21473e3378b6c915722ac420817aa33f53dc68c51218ece0f3c89051858cd219bc5ba487596e221d46854baf86862eba87cc6bf049e521a466c0651199427e02c80289d6b4cfc9334dd7896225ca0d7c0470136096c0d782289ad70edc5fe4d3990563ad2668c41b0aa932ee080931a992b05743ed4c8f876e314a63fc0990925319e03180d280a3106487a8045272a0142626c59307761d9c08d94d52252290e45e8a43156d2ebe337878a972b104412a4b8d8aee173a5afc411270e498c982954929b121ce3b58121060621cc8c6910116bd2da6ab588f71202036c8c68b5fa14e290e2d985ea93bf1b8c05d84ba93b7164c99048f98aba4a32458c6690b2e23449608565236922861d690b290f305741d693de89db13b49244195a1f2061c0ca4875868655e2435c3cd1bad20561988c7c901349a4654479186862de22fdc33118f1127e2c685d50a8106560ca849f053a0acc3f78c5485070a7460a4195832a17ec66e849f21f2554c3c885fb1a72065466e82832aa235ac2ea84030ea205742cb8541115a036ca86817e8bf7065487c85fb0e9a471440488748bf720243b38283032a55443c8849f21f212542fd886b06520cd440a8c6702322d02435c49521f2127c3c88195050655442fd94c704aa107c958915b22f2562415382b3071a2ef49ac8cd88bf752e46978cbb0bf6334240ac1112b3d202624f833f101117ee28187670baa100c2a088ad116217ec06d9143299e226406f85db089a16e42b3817c9013065424f90f910121d348e2887890131d9c0ca8791093e43e424a958919760ab42cb8b690f1a566c47c8cd10cf656120cac1952ac6127a0cac49f067e06522fdc8ad1162450c450953d0bb506560ca849f02c61e4487c82830bf61d348e2874d0f0a0e7c3dd87d5100e1b844ed45fb893e0eec3b390f9092a45e41c682f71a5e1e3447b88f911a2450c33d92df0bb6325463f85b1239d0bde12a94c70222427a0cac49f067e43e40ca849f053a1e4424a8751055a277cacd8c4c832b127c1dd82ad05660a9c14e82f90ece0d8c3c890f9092a277cacd8d2f0f1a23dc47c80db2286533c435889d0fbe176c06580c50182038407385b90b6216d43d887af24aa05f424c811f07f218ac36388df11c62054465912d032a1bec0c785fb05ee00e440449df892a290cad08b8c90f31d44a738cd08f2343e42d5849f0f221d348c2887893b71d441538be8914f1e0490848798ea2276a3c8c49f21f221e42ae8559114e559c4ef85ab053a1e440438c4527360a741598c5493bf032c2409580914f163414e87912b2a0444626487985061e1440390f90b56127c43c931d2ace229c043869326164bd447b80db13be32846af8121019606024efc8d111ee4b7ca6780cb191d229e4538347066a2d7a453d31d0f1a2344156943925be2e5243cc49f21f2229c088887913b70a746264879914e040424f833f10f24c92453c49f21f256543c848798ece558a433c25b2a451e4614e82ad16a9127e141849f0fde19b41508c24893f0a0c87c87910b5648dc43387bb13b6277c24a8d150ece21e45d78d090a6a4c1412a81110802564caca80a916e60d0caaf919f0f1a1e2c2ae88a7299e060444d8841122e176c3ef85b10b6a1ebcab6849f1a0206cc2f092b7845e29428cfc4950506219c43c8baf1a12557c68a88f7114e533a5d7c8790506345487c87910b5648dc2c68baf2b2a0404ad39338975f0a0c68a876716e60d0c8dd95a511ed229e0648c2490f30a0c68a876710ce1eec1cf816318ee0cc48cf4867850632c443c88671a12555487c81110f2216ac2f18283246e049c3bf9595256e2dcc453834311a21fbc3c5866b0cd9219e14190f90f2216ac91b8cb10b1a2ebc4338c76975f1634141887921f21e442d5923719620574963959502025534612933901922ebc45652c785062dcc3f782b10cd921e614190f90f2216ac91b8cb11a2a554443c52378e9a1d448c28d0890f31ecc933891111a2243c33d88790ece05743c890f9050648dc684858d25dd48de3d99267122221c49638c7711a21d9c088959516e60d0c3c6855d16811e461418ceb0a0643e424a94eb0f22568491b4791850653ac67585030f2248de68485d508061d4491b86690fde34423c8c283196233ac87c84950b4646143a6879116e6566caaa54eb850633ac2cb90f9092a3454a7595a11a12175420187510a82569e45695a5984a568e06483cf299d56862d18111298e0114ac954eb85063454675859721f2125465895510f66510c933866f121e24445b9867b10e24b1c63b959b29d6342295bc53511b2485c21592b71a01567e2d194c7271b43d40ac4945873605e23c8c5030b2e0d0c03b866f128a1e4468488ff04aa22649c6559d8efe0f5496c559b8b460444a6390f52b2d566631f8420a46f165c91b5597824e0d440ac4eb19d620e1a8cfc121233d45e61dd876722f20fb42ae92db110d5656093808706a2436aac9c163073e05e2aa9c5a3230a1d34a5c50f9850643e4aa9444b8b2e175420185410f0e112aa5cc33f02ba0eb41c794b90aba2d1a95bc48101964ada87cd593064243e2a5cc3ad02ba0cfc1c790b3168e52e444352b98ece) (ReplayFast.packedGroup 6 0x378248dd563238922de29a821704a920ee9748bfe906f29346114769922a14343b2d18d057d1b6e34984728d83121c94846678a6a1784243851727ae4f52242c5e123bd120e27d80cb1146036c2dc85b517710d3620e855080df200403741298bc2121c28b93d721961b6c36891ac80df06142c987f300de04a45598a6d01920f3cad188bd2b1a17aa094c11b0bca0f8c03795050b2604a43b38837069a30f41a28071197630ca1a6c7670236164c41b9555189d04a608d85e507c601bca8287f30b26354c1a295551ade01c469e9127270e040c3a681011ac6430c2d9883a8207121c28995ac80e3143403a923a80df164c28882bf117a01bc0c280712726568c52f85110b260afc45e80db114601c41a595a30ece01bc0c2810302c60e5c1e981290a6a1eeca328385070e0b0c160891b14ce17842e79103091e1234243834d07ee083a1a6c593057e230446885e514ca14c433492390f120bac173874d282e3f1a1a5c0cb259d04a608183d3072e058c038876700de14443dd8385070e0a843dd83970b260afc46088d1030a1e145348751248646f43c4810105ca0ba4ac994630faa444438f8fca8207144403887f300de06142c982bf117a450c9348d6714c216c48b640718fe601bc0c282a114e101be08d87f30b2604a41a68511213223044688897105e0d2c1a291e70202040c0378767272620dc3c6874d22823002037d099118220bc2c991e70202046c28888d1112e0d2c0378163072e05e415080710906320c85487bb0e9a5562241c59f240a302a038c8d10a6a4e1c641920521521eec2b7874d095a1f52037d099118220bc2c991e70202046c09d807100de14444688897069622fc44e88bd01b614f4992859f22824e1c902874d191631b44d989b50f1a1e2c2e9815d0ed21d94333817b0182037c45b86c109050d3609487f30b260fdc84c88bd1182036c468882f068a55548f395bd264604041cb878d0e9a23cc3dd959326561f52094c11b0fe6164c2f2912102520e5c2889099117a230406d88a311a2225c417834b068a479c08082a1069a12143b3878d0e9a0bd4179914126ce14c47e34485872e0f4c61b816302f214d4982859f2282426c3a683fb0f1a1d8c2b287bb254251941c38c4b0136540a1a6c39702c604040bc8345270e4f3405b8c370ece1e343a682f505e6155420d84b122ba3f1a1a5c075173e4ad409b420f8a9e4c148c041298236164c2f2851121322304468882f02521d9c9158837041e0d148f392bf0f19083e1a2850b1976303a094c11b21322304417834b11a222fc44e88bd29d2036c28885930bca48b41a2850b0276479c036806f00e2040408192bf0f1a1e2c3b187690eca19943338b5b069a083cae283a329fa45fc2a793052282426c3ab83fb080204a48a281c101521874150909d0d4626644cb8485116d4afe080874d05ea0bcc8a093670a620e8c7e3522da132230441788bd01b6164c1a2850b23ce0404a804cbba70e449c08093688a17164c334950d0a16230465d922ca2431fcc2c9912102c60e5c1e990991182234441787bb07ee0e1caaa95cb0ece4afc3a695c90faa3bd41a288f323cd572e1508c52ab9306143dd839707c61d343ea86eb05562432ae3c6b128c608a49a39592a2431fcc84c88bd2286036caaa9120ab8b31049748cc696b72dac9748b5aaa034e1ca7eccc125d230daa74c3a729f9359e2c982bf117a450c06d8d6729d24b84a8054fd81b6046ca7e55c3894e173aae0c6eb24024f32adfc5cb02d612f2aded5bd27264b5c66b55bd98ca2f4c64d54fda9a653f2890d5bd22424ba466b55bd98262f4c62955b58dd64f34409c10102e2204c92951dbab6a476aaddc89111ad4f6e06593daa3b713ec8ed52cd81964b32adcc6b109792e7e03a8b9eab6f032437a92ccab6b159c26546e981761ba4138864709794ba60ae92e8a8ff121c2898bce9077032c27d811b0b2617a40bd8d531076036c9ce882f117a10b487e8d3d1ade51fc9c3539d907a036c45488bd273a131aad7c5e127ae46b2aadca4d181917a627d85d30bd222f406d88a32b5d4f569ea955aab67145c24393d70bc210bc94091ad0db6104c86551ad8c3a43948d655b18b6617a2ad7c48101962ee2ad6c411270e05c425c539f907a036c45488bd273d4ba606492e8ab5731c49ae8caaab534d7465b55658a82151420081012aca12e2ad3d32b2b2546968d2909aa9d3164c3b387df29d21bcc53055a5858203faac4d2431a1556162bd81252355560637b8c26aacf10d42c44aab98e22aac67a55638e9a53c2aafd24318e953e628294f8866f19ac19b55558ba2041c3a890c2aaa318fc2a5554d8cda33e2aa4c16328c929161a28343148954f61d99320a4bb1dfc92e5523809a51eaa28c1bf00d52a1e33494510b2e25c4a86928d150d539e55994e71505543628582bea9f71e3475ac8f71d6a2402a7bc39317613376a7d8cdca3934d0c8f385b3239153ae4418852a9ab15449279192889713fc22554b1832a2e02a1cd4b10b1147ee2a9888892e31d9c8fd878f0b6225c290ccbc324322eea8fdc76723f550ae0259132a7371b1c9acc8dd11d54c96660935d19054c861db83bb18154c1e2c9930680a316ac0898050a60f22144448eb5a286463475a4d6b876635aa977c3bb28554b7e3ab91eca58f076ca0e52c1a9b2)) (q (ReplayFast.packedGroup 6 0x12f48658cff08fe4f6a350c7bb073e1b7c3ea874d02c65194241843d17aa232441488c111a2047c03785930f0a02a40b880b1017602dc6b380c318e6320c01486a121963e44908866f16de32f427d80cb088e03c27c8c1270dca01ec0df85712791320e304861b0ec131ce0b180b701760e7c3dd86df2aae319445b46e580f6565a241cbd51182234445f867b117a036c08f806f18e6320c7c891210fde2ecc24185bb8ea229c2241c0db0b2645e443a93330202164c06d917910ea266420085d10a66318c0ae85dd0dca1f4425e847f090e16ec241917f9a0615ac5b746e58b2605e42e5816110ea266420084bd0dca1b4c375822b018603cc9aa5179ab2a04049998a7194e232ba890cf91023e320c03788bd01b62f540b880bb0fde030c5d9959522370aac1528b749f23320c037811f117a036c8a18bd518e6230446888bf0cf6164c40490e30ba21d442a2899908023e44080959522361b7c8c84f918b2601bc45e9143023e036c5ea8c731906438c45f867b0ea2266420088090b562304468817102ea56547c885c921f6446e63192691a3215ac5bc4c6398c632ca87dc6df0a4212da871cd0f24d232ba65ec8c111a222fc33d8593133232f27c8c7850bca3e4440350c38a721d827c8d1431146164c2ee86df0a421f543a69211197a199429985d11332100486584b708e611fc2158c01898e05749348c010b75131e65680cb09f6131a404c80919e1320e08f8bd5024e058c1cf87bb28ca320c2f1877f0fde0f5492e949125660e1c16186b71806564c0a583271d63197491190b11ad7187424387d50c8612f2601c7bb24ba0f546014c8380de22f45ea88c111a2164c3c285e51ad6564c0a4810f0212053464188069cf3511c8814c8382c60e7c3dd94650dbe1f543a68c831cf214840d6847b0cca1a4c9084d6b82c60e7c037811f117a036c5ea8c731182234445f867b0f0a17940b880b1016e201c6b387bb28ca164c36f87d50e9a320c2d595950a4206b49088cbd0cca49d44cc4d6785822dea65ecd0f16e21d9ca834c8399e2568c60e4c7384aa10446398bb3976632a2639c255083a4714321811102c60e7cac987bb279a22dc25a80c318cb4574a2d4c638ad62d92601c16302ea02ec7584c018906341a5eac06f235d26ce0b989b297730e7c4d99592976f225c46885a324bd2ece9748c1c96b74ba46134a71a5d2308a534c07d21b5094e03e8028823f094c439811e92371bac3ea4337868a438a08fc11f0b260cdc2fdc511057d0cde2f2806f031a047c1298593117a230406d88d1066e04445328836866f1dac19b833124710cde2c988c111a2246c19b88bd01b64b5c2fd8a658ea253c22fdc76b195e2dc4674833129e20e7c3dd9593010e1e3c3a686650faa12d42598476823f094c9c9876b023e01bc68c85fb0bc64d748de8cb31a16058c3df85350b9e121c68185930bca06348e284fb0e9a43ec15f49b58ba2484a4d9c4bf0976153495e494582c62512129c25313661794037818d023e26d4080811102d229942888a67053e300a533c6eb074a56d492085c9197929962c9911b192d26d612980bb074a26cc08f95c12b261d3415994b918d1094e4d9811f04a526ce2f2806f031a047c2c98c790a220afc45f88c10cf6268c4d98c750ba21d442a08401136a0e9437595bf279926d6037811f18f20aac06149b384aa47149c384010e9a442463749a382020444aaf49998ba21502406c3ad1ad51b062438b8d09cd094e15982a71765047e1298873023e094c2f2806f031a1b0440687ef13312686a4088c093331ec43a88c9a901b47143a687ef0f6352e4636411f84a60eec2f2806f031a1b0436f85930f6220344cc89a1214a1d4408f49a1ab2231924ccd1c502221d340bc838d067e45e2406c3bb260e164c0ad85cb27be12ec28b90b318c51ec63b382530bca01bc0c686c10b2605c40ba87b1238a1d3440688f725e920368a195a329462ff23d8c7ef25de1b7c2c987b12b8202ec9e6874d0b96047c98684ba8f631fbc97786df0b261ec485288bd023e450c3a692670f5a1f523d8c2a717611b062f2806f031a094c36f85930f760e7c3f787d50e9a1b043d89593020204442028c9a8f6302ec1538bb68d831794037818d0dbe1eec1cf87d50fde058c360959302121cfca2446c184a60eec2f2806f031a1b7c3dd839f0faa1d342c9817101761b0408f90a5067e53dc8bc411f917a047c06294ce8d8302ec3b386df0f760e7c3ea874d02c6164c9c388b7067e1e34153890117aa1d9208fc7670e2a22f445f88c101b6450cad194cf0cf6234493387df017e032c06087890b7216c43d886ef0c961bec0be88eb023e1b0464689a1134615042a280391019094e0378253272626643f795a893334e4c3b586df0b26058c3dd839f28ca1fbc3ea89ed0e9a2054a7891bd1202343c8c68667057e13ec6834997a14a22f406d958684a701bc12987ef2995094e037825318c2265c3f78c7c932f23ec0648bfe84a71794037818d0dbe164c3dd839f0faa1d341299593020204442028c7484a701bc2f2818d02c61b7c1cf87bb0faa1d343f794cb132e31f40b88252932f26744cf85930f1a46f44808c75231a199c15f84fb18e5094e0b1832904a631d485288bd2b462ffa129c0bb018602dc12a9387083622dc2588c6f22ba14347c88e2b04a6) (q (ReplayFast.packedGroup 6 0x44262c985d30bd622fc44e88bd2286141c3b383bb299e242c4b887df0f5e06cc0709254a19714d42d1921705ed1e4609383290f225654678959f20a34a3c687501999fa568c60f483ba0324b5c41d5019aab6318241bc83718e93e4660f8a4d18e13ac660f92e9195519f633e861c9ad731d49c98d0e98df33f49c98c709803012401e847508ee47a433292368a8b31bc9c98cf0887f04940ac411f8b2635ac15f90a50a8a047c2f2806f031a10fcaa9829d180135ae21f928d023d15163f7854498e71f348e2411f8a8a047c2f2806f031a049c21f87ef18e605c40b9814b02d20534a498be719071dfca6087b507aa49741c2838705860c9c35b8eb098e7047c21f85450fde314c5f34b7d876e2df2629cc032b2530de375826e980314446274be785662ede14e8c16975f14dc8c14b798872218a2a2c06f0f0a17942a2880690eb3384288833f0ea2490c91a834702022eba2a2c11f087e2f545bc8875176e1b7c5f390a51192222c450843f17aa2de443a86df023e2edc5f390a5117e19ec2e885930ea20a9c2a289991786040420083a518012f9e2c98be6976f1e141cf86df0f761f54641874d02c6164c60985d1214a22fc33d85451332040420093cd21962eda609c29d18a52ede5db94de980356fc9e682a717852f9e66b815d075a4f7c6ad84870a2e12ec05d82a717dd21d603787850bca21d440347658a221d9448a4875887e0eec9838b7910ea23c43a890b3053a304a461c149042121d621f86df07761d9c2c987bb073e1f543a68875073e1b7c3dd87d50e9a230a5dbc163073e1eeca328d672b2602c405b8f9100510d1e1a39578975f3304aca8b6a96f301bc3c285e516f2201a45bc8b72b252de65ea843f0b262de415f850d13c647143a68b9509f652e45d78cc096f3047c21f8bd513c61b7c12a840107f64714321874d172a044429a88bd1182232406d88a311162d6c5bc8baf176e1784243851727ae12ec0b5929b114227325dbd4b9199d2ebe08881630f76564c05d8c73116e17845f34b79912e23442d181270b2613cc216844d00da056419488f9253d2d6e14e8c3693c747143a688f18b261d9c1dd887511871d9c2c989a090eb17ac2d885db29022442350d55519ad120e1dd833f07d910fe0378593087e429415f848317aa1fbc35044838b2610fc15f90a500de120c5ea88750dbe1a862ee8b950d4121d627484bf0976121c2868441082213ec67344838b2610fc15f90a500de17940b8816b031a120c2ee93870d43144468545dd8a1a144467644838a1a120c2ee90e3122a440453845dda70e33c4654876711f6032460e448389d24bf405d80c318e633a44eb95b3088313ec67f443f80de22f445f88c101b619ec5ea84830d4210fc22085dd0fde1c942dd850d087a164c2f287d10a6610044cc91091a151c962d195828bbb110421f86a109062f5445e80db1182047c03785930fde14342ee85bb0b2601bc08f88c117aa120c21f84410fde14342ee86a1087a225c46888bf0cf622f406d87850e4a461434f878b0f1221d463185690aca4ccc0ae817b089e0b9406f8f168e4b164c037811f11822f54241843f08821fbc28685dd0d4210f446188f1117e19ec45e80db0bca0d4453885d113324cccab28401020214bc0bc848702c256fc35f86eb11d2030c9aa9525001a020406991e909ce1bbc3928b5b19651c9633487248bbb168c12a8111083a2edca4981790cd246140b0815f13c61772220c43f0f6a178c3508483087a2f5445f867b117a036c08f806f02e205ac0ba80b1017602dc45b80c30a1a11043a687d5265612cc2568e651bbe1a2671482391c11110606187ef0b261e1488d87ef0f6a1dfc2f1812706a25304538933308821f5464186890b9e121c253934d216a4f640a9807b0e8a16243b0860308751a262b6853b0bbb1b940144441a65612cc3e6933b20a110fe3508483117e19ec45e914300de164c3c285e516f2438c3a889992666110434483a5087e201a299c4bd097e121c297443f8186450c87187510802174429988a30bba1b7c86584bd097e11fc89587cf0e72406421f8c008d130404200878502f256fc36f880688832f5408f806f117a450c3508483118223445bc90e30ea22ebc5b28593117e19ec9998999119220a445187850bca05ac0ba80b10176201c06180a908021b7c865850d08821f542e487b9096e08ac39c9019088e131c1c891631959131e83982372021110636f87c50802432c28680c3020210f42c987851ad632f489b8745057a006429d87610c061a2421d84c70ade054c2e7847f094e1102263c12728b61622220c8470882111c263839120cd35ae3c285790afe1d8c3bd85cf0f1a1e243b084a705d20b9422186451f8d2de603788bd22861a846b5848317aa2304468811f238a168c12a8111083a1d341fd8baf16ca1b945bc9583228935ae4f5926913712de612a841d083602ec8ae80bb0186095425a817502d64714a2d87c5116d2d965b2926916f132f60938351283d1a86241811f17aa049c46188f100de058c1cf87bb28ca1a842f1877f0fde0f5492e94910a1a4acc1c386ef0d6e0b0c6019593020204440a59589064e19a4392865d24461afc6b546a180de1e142f288070f760e7c241843d17aa22fc33d88bd114601bc2c986df0faa1d34350959302020444087947b2666) (ReplayFast.packedGroup 6 0x17aca45866e8ed331c47c8897529e119be8d295928a8b178c0b187b50a6a173c1cf946529220f543bf925d070e51a4ab992df17925574484444b868a0cc4539417d823e164c225817d0a8a2f544bd866f0ed2174c2f588c911161e4445085930ba617ac46088d1117e19ec45e88a301b616ac66b88730a0e46f43a889990f6215a42b2878b080221d494f866528fa333a3c8c5930ba617ac46088d1117a228c06d85ab0a6a47143a68b690f1a23e43d887630aca446409392170a0e4a7c6674769998e52e43a68751238a352a337c5930ed2174c2f588c9111619bc4508cc1251e335a337c5930ed2174c2f588c111a222f406d91c50e9a2da43c588f90f624464acd8b5b0cde2daa3b4c593198e349c28688a1229e0afa2a2c17d0896047c03785930f0a17943b383bb260e25e43c8833f0f1a0fb43a6838d238a15142e985eb25c222f48a192670f5a1f5440386e1072648622a2c11f089605f43c887670b260eec4bc8769067e1e343a691c5272601bc2a28b6706a2021caca817107ba3a340748f088f230eec4bc93070ece31342c9833f0f2225c43c683ed0ba61d341c685eb25c222f48a1839324ce1f7c52787ad0e361f5437094e68ed3112c1dd8979260e1d9c0be811f00de164c3c285e512f61e341f6874d071a23dc8e287690ba617ac45e914324ce1eb44b988068ed31d9c8de876891ef0eec98383ed071a1d9c2c989790f1a1d3462687910ba617ac97088bd14fa450c1c98a8724ce293ca7387ad2ad11e468598a7e82fb01bc3c285e5100e164c08f844b17aa1e4447b833f02fa20242e985eb1182234445f867b117a228c06d85ab182646f43a885690aca127c3c584010cca51f4283829d253e312a0bec33f02c60e7c2c991c504aa04443a684012b262da405489a30ba617ac45e88bf1182036c44e88d10f1a23e43b1817d024e432cab6829d189505f684e93210b6e05f24d1c593238a1d345b48111191656545c3479197aa23dc1cf87bb0896047c2c9876707764c1c4bc89e30f22174c2f588bd2286533c3ef80bf0dde2d2c4bd83ed0f1a1d343ea86e1237a0e4c0658be092f70cfc2254791867e1e424bcc5931d6923de225811f00de1e142f28bd5100e0e7c0b182f70f7623dc19f897318264a3c5ad49738b26174c2f588c911162304468876707761e341f6874d0faa1b848de839312f225ec88448f7873e058c17b8815867e1e44404c29d18811e463b391bd0d0f0a7461c4545a37a321224cc0a92479112e08f806f0b2617945ea844b093216ac2a291910ba617ac8c288bd117e230406d88a3228619ec46890e30ea24ce424f8101080256545b29211068619ac332878d11f255342b2876728fa1a1a2a2c4990b56164c29a91c502221d342a285d30bd6461445e88c1024e565406d88a3228623445b283430f1a23e43b185650ece485c343cd070a0e4a7a2a2c593195631bc67e95950ece49a45b6891106864b6a24cc499232241442e992e119524a3c65744998b2647143a684990ba617ac8c288bd1182566c8a188d116ca484433788088933164c6558c6f19fa3394acd91cf2885112e03787850bca201c5ea811f00de164c22585ab0a8a174c2f588bd117e230406d88a30cf6234424c86870f2215a42b287671a1e141c94f87511a0e533424f4791873e1eec3c6878f0e9a19943ea86e10db21cdc3c88149268211da3c8c5ab073e1eecac98c0110324cac05e84730aee23da343c06f17aa112c08f854509321a1c2c985d30bd622fc33d88150f22343c3a88d1e902b164c2e985eb117a2054ad18343169920562c985d30bd622fc33d88bd2b2a0404ad18593136a308a343d4cb1ad646f42c985d30bd622fc33d8329102a141c9c989a306861d445ae849f010e1a4c20091788933164c2a285d30bd6230446888bf113a16ac21e8163073e1eeca328535238a095408893050e9a0fec200959301521a1c0938d672b2a5464908866511ee06b4014807d21b64c2c23d832901b213a43c6849921aa1d9c23f926491ef026c05780991ba2030a343c5930ba617ac46088d1117a532c3c688152b464e4c5ff45458b2631bc9148cfd0ece4714088874d2b2a2db41a1878d203223da225c39f0f762f5408f806f0b26568491685d30bd622f445f88c101b6450c44e867b112e41443b3854524ce16e40be85670a0e568c22589db0e9a1f5435f86e12b164952225cc1d0896308a2a2c06f023e2f54ad0922d20a21d9c2c985d30bd6230446888bf113a0e7c3dd8785079e15143c6874d0faa5664343454580de047c5ea95a1245a41441e785450b26174c2f588bf113a0e7c3dd878512e6043c2118686a0a341446784973ab420e7c3dd85930f0a564c3c88973079e1a1e60e8687184515162a2928f1ad548b6ad0922999ea429480c88bc948744a408d85930ece534c5214d1f82024cca661c3b7075a30425b3cb67170f0ab45c34b679986174497082ad16cd330e1568b7e8ed3164c6618d1f0ed2528a909c6590f0547a62d594929077174c2f588bd01b620ea8efccf5214a22f406d8eb0a30b164c2f588bd01b646149c992e118c146466558cfd284a33d2343c5d30bca13fc86b84030e9a1f5440386bf0dc21cdc24d80c30496417a33ec6870cf9461665b92d718f9460e1508c1c90cf011c43351798b5648a40ac516385c20c0a890c3c318c1)))) (q (q (ReplayFast.packedGroup 6 0x228c37791da9803036c5268c48979322f406d8a4d1851268e6858a730a22268a5dcd1c713452ece216939c971b1b8c25e4b87876e317a5b5c55d0ab64c425b4c3bb22292d9e27d842a96cb05fc0c085b90ac52aae28693d0950f13ec2f6842b117929fe0b1839b279929f6a10957f18f929ce68791c718e929c685284410bd902de05b85e50fe6063205bc5e5016e299e1f1818c949f036c8a187dd0fbe16e4a4e49e38776221444490bf2286463499f8562816f179405b818c936b09b439e82669267450c06d83cf0ac6260a47bc24f1db102de05b88010ffa0e5c0b1811f15622ad428889b5020223dc554858b0ba21014968874d14f21eec53383d30faa571c1c348f7823e26d4499893515620e5c0b18115021a1eec4f183d3070a0e1c52786eb043e08843ea83f711ed293e3dd8171072e296c20d87bb072e058c1e983870a6a39e24f1c7bb072e058c4f186eb0faa1cfc96549e38556296a4dac39702c64f3452d829714dd268e45e85ec816f22c408f85e5031a02dc3fe897b9af20a8462f49758bca21ce3fe818c834318ec40b40b7916202dc0d085e5031a05cc0b881630f760fcc1c280f7022e012c99e890d02e61eec20d81630bca06340b883f3070e511c43941a18bca06340d0811502e605c408085950236058c4ba8139105e230415f84e90dd62ee24bac3290f761bac4b987d50a9a1d5c3af83f3097a0e1424584892a2642420d0c5e5031a1ff40d0428fa34604da0d0c97502e61eec20d85950236040409c882f11820afc27485e5031a05c408f83f7051e424c0e8897b011e1a7c0d08e6b03e63efa4bac32906820a3e0b987bb08361e442f2818d02e2058c08f83f3070e25d42c0857f0bc2511c5f28bb517ee20fc06586f1064e0a3ca13497582c61eec439838691ef1d5c3af91810e7d106e9a793ad0fa90dbe1b78326816f22c40b1811f0bca06341cb93cd0836243405b87fd0b2a046c2dd88c1105e23dc09c45bba14a0afc2888d6c816f058c1cb8179016e4f3408f87fd0b7623de08382ab1ad916ee19485bb1b8623dc7ad8dc50f7609242568f8a91ef0b9c1718f630f9a09344ba45bba69a4cac866441b8bca063420d90b902c60e5c9e68179016e268c9c3811b023e16ec47b897b049a0fdc1248fb892f716540388bda91ef23dc4bd8555096a0fdca55497b87ee1f3481d48f785e60bbc47b8555096a3f6247bc3f70f9a3f022ddc5350b2a058c8f3882f11820afc27d88f90bc24b4a20dc1630bca06341cb93cd02f202dc4d193870652106ca4285bb096a23dc172813305d239b4045808f0f3a48fa47bc97512f63d6c12488f692f7093447b49759ec20b8c7c5441b82c617940c68397279a05e405b89a30a6a02c420d82e505d225ea20dc163072e05e49e680b712ea0ca44d185350b2a046c08f841b1b8620bc46082bf09f64b4c47c49a3a69a33448ae497b872e058c6ed890907e61eec1c3441b868204dc036897b0e9a0b9c175855508363d6a4bdc329270e25ec7c6934d216a3d6c124883e92f70ca49c382e312f615547b1841b883645724bdd34d216a093441f497592ea0b9417682e912f63f2c9a6907292f74cac3e6933a92eb0ca44ba8f8b05ce0b8c7c9934d1ec125d629a932b1b861eec256497387fe0fec25e49718586544a47cc5111ac123de9a68329068220fc3ce92c291631794400818c914303a475e488b8a7614e4164482b8fba1f7c2dc85690aca29623d8c82b105e036c46087b090eb15dc2734873a20614ec29a85c3268e045c114804d2b7120ee8c691010f634df42d992068f23165408d83cd0ede4b4489485b3156d19be3b78ab68b7716848c9456b879e4f722a2c7c30dfe05f2282c01d00460ff406984e08857228c06d80cb04a706040bf8567248d05f62f084870a2e2e34926411f8b26047c0be842b17aa1fbc12985050ba617ac464888b11422f9a282ccc30ad5094e08f842b17aa05f428287ef0a8a16ec1cf83d525660b0414e85930ba617ac19f82a70a0e230446888bf0cf6058c1cf87b5070e51942f19491056617946278ba9251e1d44921849f043e30cc3c58101080216ac3329593259202d412945bb8b2616ec85282bf0a22351a2ddc8c111a20a7419f8c3d187214443a89243055e48d40808b4f2b2a30b22b5c33f0b2615ac4428887111242fc06d88d1231a23e42f590a50e9a16cc8e2817f019230e22b5c8a1053a3042282c7ef10e60a741598c06885705f408f806f0b2617945ea85050cde10ac3c885d30bd622f445f88c101b619ec4688a710b764a3c99c8bb3020256543f7954d18c615ac9748b4c8f23477c215c1270efe178c2c98535238a168c12a81110e9a162421587910ba617ac45e88c101b6228c46887b12b2a485c22b90db065223e43f794f9253e45fa3d8c1110b461794acf87ef17660ca4aa685dd11611e463bf8cab1d62307c06d93eb117a33cc15f92170a1a33923b4c08722f119be037811f02fa2f542828593107656aa282c5930bca19bc3b487ef2a9a1e442e985050bd6230446887b10f5a1d44921856b0202565441bc2a116991ec63d6928f23051eb61508c228f2317943f7954d0542307a3b4c5930bca2aac2e985eb117a230406d88d1106e29945ff82a10fde5532337c1630f6a178c2c985e50a6a56848e281110a8a1fbc2e7874d2a9a11fc3b485d30a0a) (q (ReplayFast.packedGroup 6 0x23e60c280b711f22a1a53ec18102fe1574ad8442b9156061445e80db085629f49748c95075a30aa53ec0b71156061445e8a7d08552a6645180db259929f6abb8cb70eab05f4606441d86aa1ddc1d38127064e0c8c2d6853504aa47145ca8111083a1d541658159003202340e088b1287123e6977886b196d22ae47781030bca1fdc0c64559907a4e7c4548559099516be2f682bf0b5e22aa477c11f14fa23bc27d87ef11f123be538811f153223bc87e8d59172a4f4469648ef91de047c45e80db25d2312254ccb4511de29c40c2811f075a0f0c61448ef94e2061405b811f196a333427d80cb153210ac45e90fd19aa2e5465f88ef0b7616cc0bf4a99876e306253eca71030a02dc08f8b8714fa13ec54c4a7d823e29c40c280b7170e29f40ae8d051aca1ecc8b08b690ba222f46ac8aab18dd2a6608f818514fa2a645514b8799c632d46668b6b87762d2627d8b4588562a8e45e8a8694fb0f1c53e4a9981b632542158a7d875a346a538c5e514e129ce2f2812f14e306343f98102948f0cf45a249a3a5de50a226dc5cb09b526662c59332932f05946b349758b162662499c77b23d922de2c98d2e9163504c9f4482b8d765452409c33924091f6e27e92148e0f0f1c0ae80cb09f61f6c9e7939c8b7716442dd46c18aca1f822ddc50d01962eca2a2c51109f6332a0bec3cf1265040e4ba81028253032c62541038bca063408f81030a8a22f48528d69100216ea081c0b7023e22c42a288bd155605f408186c10252210448b8707156a2a8c55883c7019613ec378882a8e0f165484c82bf09f63582360ca852132337a0becd3b21322a62094c12902f9151606d811f0a8a4ba462f85db82ba450c06d87b32941151608f80b701b62a14671811b130630620becd6517a62a8a094c0cb02ba1f6c0bd811b156902de09485e329220e7c3f780b702c61fb40be812718a6300c0a58c8282fb05f409485e32922058c3dd839f28ca02dc08f85db090a14ec29c85450e0e42c43ea87e9148d15160b187bb023e02dc094817d0bb612142bc85e30a8a1fbc1598ca31ada04842e88c128bb7178c2a287bb0bb61b042e890a5182222f46008c928d830a7462845db8bc6058c3dd839f0af21de43f38387070a440c8488a7e8a8b1eec0b18111116d05f609485e329220e7c3f781630f76519405b8185023e1fb468b817d0a221dfc1ea925d18c60e1437788bd0586228c6168d05090e1214383853518a642c44098d0c82fb1fbc63d8d170a222f24631412982fa1bbc2a280b70bb60e7c3dd81290ff231c43bb835502c6049c4cb83a7191e293c45e90a5191a0a746274129816e06142a2839f02c617945a485e1292204a440345db8a8a058c3dd839f016e061408f85db0ff231c45384129890e1eeca3281288a8b05f4377839f0f7602dc0c28163023e1b0409385450ff231c43bb8355132e0e9c3d689a32af91eb645e90a50f5a342a4d1d14312661f743ef8c2316d6309a4cbc387064e1974757454582c61eec1cf94650bca346c4f48c41090e201c094c6df0a2e151409487d50c8656ba360c17d0dde02dc0c2811f0d821fe46388a7d1346343c4cb8c7c934729cc45e90a5134631d42d985b10cdf04843374a73a286321453987dd0fbe2dae28885b90ad2371a360c7bb02c6346c63d8c41238e121445e8535214a34321a5c4fb16ce4ffa0bec39f0f7602dc0c28163069605f43fc8c71170e049c3bb8355188e1784242947f0d8215dc05f8cc3249a0e9c2748c9b214a2aac2f682bf16d634d264dc8bd01b6450c0c0817f0b72158c647c2b319170a7462e4c4798e21fe462390a519162a1c6ad8d57191b14449848b6b057d322e1dd8c8e988f1fe445e8c8b19a2323449982b3188d24ce06d94f3126532361dd83b71895322e45e87f916ce0eec1db82b318b92e1e638839f0f761fe40b18a7194e22e1c8528c8b150e356c6468d570ede0484988930899170ecc1dd8c9a970f22f45c38c8b238e33461598d6299170acc6484b87917a54f45b3417d86961eec05b818502c617940be8b49816e047c5a490a515562e1c1dd8c8a98df2e546964b879ae22e5469f4b49816e06141cf87bb023e17945c38c6f020204446ac89050e9a2d244034c6f94fe0a9c5f24b87917a2d9c1dd8b868bb70e7c3dd816318de176c538ca710909176e2ed88bd214a2aac645ca871a5a2e546ac4a87819613ec54382bf0b6616bc2ac817f253a54e22edcb670bb531be1d983bb194d176e6b291c719250d2e1cf87bb016e06140b1811f18de1fe4638834b0bc21214a3f86c10af615e42ee80bf14e20d5466183a70bb642949e88ce88bb702dc0c288bd01b6450c645817f030216e42b485db2af5330e1c38327198302846334c8b81b634648cf8c2702fe16e44994a71911651221a5cc710ff20d2c45e90a514e2342c6878cff088216cc2d786f1057e22ae2ae88aa8697036c8a1834b1a0e340c61083cf29e645b21a5c8a301b613ec5b3919f069656dc6154c859a32471c63c4c71822242e2637c7bb02c6179468d8c4102fb05f44034c419a0a13ec6208c63a14a4f44626cd0d172a33ba620cd05117a2d9c1e78c28987b16cc2f64c39876e03246d848ab819622ac2644c2d819652346084c138f7e178c96c83a7090a15dc360924d017e13a49fd85ec9823032c27d8a870bda0e9c45e87eb01b6) (ReplayFast.packedGroup 6 0x113e2278d269027047440947698776293a2b0d4c70845157e2b0855f156d13264208917107a22a406586f10991158e48788390f66158c88c4253914a20e4129440d8c6610345e6818e8d3704442d18158881310b427b84ca880f17446b4413786fa49ea098d26d020204d409b8787026110160648165879e05fa084c381070e059439f4105a66a1a6a062c75f2325002e0058afe8183041c9a1400b994632740058ca50fda4272005cca3193a301c3eb8807217e29dc6388c970ba24b84634800b018202dc64340c1980e31e46518c9d217e29dc6388c970ba24b84634839f0b160404202874d219a1afc084810f214a22f422080bf0776038485288bd149e1bbc45f889d0ba226b44d8932f21965474648400b980e31e464e87d7100e31c464b85d125c231a41cf90a5117e19ec44e83bb117a293c220858b135e26acac980b70152321c06280c10a0e432c35f86a5219a1d343d0879d218a25d44cc90d7080e10240828c8100161da44728b6105461b1a865c49d24aa51da85fcc0718f20eec6518c9d0b2a1ec46038c79067a479c08081072172325a651cc0718f2061c53b8aff0fe232943fd94d719451ad635a8492980f301c3f98ca4980f2bfc0c28a77031232745398c87212e22f40be8c06a16b16a490b50b1919e4b2284ec11f19451f861e286f70f661f82849c6eb252534d60ce8199063d2e1e3128b868bf3193c354828b1a690a261ca9151222617e4144467383764fd43395051823e065225bc411096d40fe3b989eca05b47fc2f55025a2561ac472e822aa03b0cd489250198a720b2a7dbc94d032a274a7cdc29d18b53e4667c8b1b032a345a411d4df2236030a406c80d10462be41d58ae490470ea41d88ae6815b208c0564f858bc64bfa7bdc12521e13d6604f80d497fb303457483bf17fd0c061b5828706022ff2784c12707ad3af60919584974f1d9c8dd4a4b974e3af40c38a4a9d7b2e9c75e87f117593af656687fb17560624a6b80c287a31a6c34c877707a12a1e9ab8fcb046e3e7a479ca8711e654ca75ac2f11f593ac616d84a09cf339e416a82eb1f5d39e67dc82df2039370e01488692a411bfe37f8bce94b310b427b80cb14b105560aa81450b1136c613f86fa90f71ecc0ae83c710f5154e2ad85529ae3496c30e4d6b80d2072a42fc35910bd2d0e1c78b429ad3164c92c94a293c722144f18d8d2286156c8f14139823a0ce409c4d67866644925d9cbb30bb622f26adc13f01ea045a05cd0f529a902ce05980b90051215e42b82889ab354b42aa9193096a167c9584d4b8cae0872469c22f0dd9073646981cd00ce1622696c4691a59351e6ac8d471a960bc416b8f7a9ab335646ad8fcf05c23eba6adc2d905e63eda6accf571eb60b6c7b14d4b9a8e3dcc16f8f8c9a8f0bd417782dd2059090600b800f011108f611e8f9b04ae0904769447182ae11c40474d3b90a6216c69ac1bb000a086a697c333265134b631c869c9a4f16648db4d1f8b5606b4014807d08e9343e3b7910699ff13bc8e945a78b4e33a6964853099a310c423c4ccf8c864ac22d3c5a90b4e14c2665c48d09cd332615682b1184d330e00c801f01ad32fe13487d5219a1ee41164cb98b264c7a64dd473038d323e1f786290c7611e2646c73d04da44ca642c745058d277e243851713bd320e31285ef081622444264c2d814208b247bcc2d11ed113e2ae8567089d04c62cc85670262113a63ac1d928311ae635c822a894312847db902d05c64092250c4a11f9e0b4481f44a1859e1282637cc63229a528a631c593057d314e4519143099131362cd83490f19312e02081b0988f015c13e81ba98833efc0ee8f94987b3d641708fc2985b092412282471e3123de616824d11ed30b676f824b1f95304e1f1833f2141304635c82269807144c88b4c018a0e487c5264a998efe1faa264c4cb099215948f545af89f62a6445e8c3d0b5d16de0c0817f0ace15a42db85b9099a46e43f04a7d917a29f25e4c011001e0dcc12c822b0c2a0b2a5c3c44708152da612e952496cb1774675850f1a212a1e7be8f8505e23d62538c39f14e1212e358884a94e31eec97648ef873e0e1a3d6c3ad02ba164c864920701b603bc917475582ba0eb40bf444187762a1a081c11f0882040c3aa8185016e2aac85288ef14e2176c63887f90f5929c66788b951a1d23be6548b95195d1d560c28aab214a3132220c4410fda1d52455c1270eee2d923aac8bd01b61d549748a71030a176c615475588821fb405b8a71030a32dc3aa88bc8a8b1bac1d287d4888329c40c288bd01b602dc08f8cb525d230a220ec441214a23bc455841d09f6144463887f91aad110620e88ef115613ec2868511088215141d688bd01b60574073817e8a8b02dc20e85450ff223ba220c185016e32b46738d03172a110489d87f516d12d961aa94c091f30eb45a2441d91de1fb4455818511de02dc20e88f916ca43f45c38bb318e2356a5d9c15d0f6647d415f4b8799922e545558cb896cb22ac0c2841d11de22f45b28b690bb61fe46684b698bb6341a5b2c0b71156061420e88ef195a1fe41598cca950f450c06d8b6491f323e41e383ad1a0d23e665683bb199d10ae65b86f119651076455818511de02dc21590fd11f22a1c1e383ad077e343c20e8c7c91f310ac87e88ab030a23bc05b88f9150e107466b83bb195d))) (q (ReplayFast.packedGroup 6 0x52bc3fb80cd13291fde2c89399117a450ca5188a3295e03343f7899a8fb7249c3a784f3030604643ed8a0518de1fbc41c47db8e9e060c2b182a7124e16444b693eb12791d3e0c1829d13211b6e2d185508bd3022423a45678f661d9c37b87d886af047c4a641838bd2060c3f885e913ca249c1ab86f513110d5e49389e10b5e25320c1c9e5124e04644f489ed0de21ecc93e89131152245488084fd06ae159c4a6815d078e032c0c1435786ae132a30dc4fd0b2e19a421687da8bd304644f489270fde27b495c894c83671d3c0d9456387f60ffc05d8b8c8abf0fec1fe85a50a4a1b6a2abc15d0236537208cc7ed02310d5e06689888397162c86b4119804e0d8c30d82cb02321fec0e58357002a155c4d2853d022e072c3fd892d020e163c08c89e1124e008c00e83a301aa25640ae83c70196030479a82cf1e6d155e08c8357124e072c1fd914b0aae24a42c585d10e0e24622abc59507f6452c49384fb0f6604642ab895702ba0f1c64a811b019617a42af85628aaf16542e887070ffa25321abc7fd13d90a467e193ab05aa0b7c61e423da93608f2129c4a104863ad473c424389420b9c73c41cb830a072a0b7c16f0b9d072e0e587fb0232249c4a689e109f60efc5a241cb8b5a1fec08c8363124e14dc1fe81cb13c2267c0938f85290640fca0d894d0f66094c08189d2839716b43fd8363124e185c29b83fd0046184400e81cb06ae155c7c29483100a03541168713048614bc14884fb2775090e043869504850a4671f8db51c164f0414894348aaf0e9c4938015004e008c00e89a909f62d144a14357924e1fec1b18357135213ec00a8027004600743fb435786ae186c01381270eee32720e5c8050395094e2e9848109f617640ae80cb04a617a42ab88b8839716b43fd89270a6e0ff40e58a1b135213f47c289f1144625641d3909c83970d8c4938015004e008c00e81cb13e2002c27e87f792862d141e387f7136d27c61ab86170c36184430481270eee414c19341cb86ae249c30d80270c2200741d381cb002a009c011801d0016250c27e8b448397049c3bb81cb297927561fd914b12ad1b067d682311fe5157e4208917107a22a437883c70d82132a08cc7fb13aa046449389f10abe1fb4511455f934a1ecc240815d0bb217542af49f1823228044f88a1b291202ec153897e93e30464506892d13aa05741d6836313e226a4090838f06562d1a4f8c7150b5a0f8c49386170c3614dc01383fd0c223e14a4183550eee288c38486f10596388c65e833b12d1275608c8959141a061c48c4119924e0fec08c914b12ae429445e91430ff225745058773875e282208cc3ad124e280c4f889d50ee6046488c80db154527c61d6892717664b8427c89f10ba227fa4eac15d075a17941f1836307f6186c01389d52296281c3bb82cb197a0e3c4b5833b22ad280e5068919075a280c5d987ed126d283e1fd82549407249c27c89f1126127fe1fd914b1429158e1fd914b083a280c4ff89f11b8d157e1d785630abe22e2506ca0d075e1ecc523892707f6452c4ab87fb12b2429445e914327ba2502506ca4714171fb44b14a098f661bc43ee4a07944628645e889b693ab0fec8a58a18934b0fec8a58a10931b0ae41d4901e92a7177c0b18bae924f249c2ef89a4924f281c507898d124e44a44ea8a090b2a0fec4a983bb29ae0cf48e48a0d020e44ba503c5e3134b26944a9898d124e44a452389d48a47148c97e49bf82c60f6a4d2d491137d26364c68187141126364c68a0d023e254a4c6c9530b5a0fec12a8a07227643f445e80db134a283c89489d521961fe450586f31319269689489d50a6e0ff42f18f850f6a2ebc4a989a502b6429a897d14b140d44a63fe8a0d225e453c8948a08a29f177ca48512f937e453c50387f3141e0fec89787fd141a1d9ca728952a29f453c4df4fc3a756529c16982dd1f85453e3f98a0f12a6200ca128a0898970814625513b93e21444505512f84aa249a894c06f12a544962e285bf0b111b1e352862d0d8e44bc9f2511b875a338288bc7770efe201a88ac623088e00ca889c2012a3144262588560a20f04749734a658b1a29923edc7db23dd438e76b82311dd923fe73681db1f2d22668fb891110e20f043b790e290670a74061444f80ea19a428791b511fe240444c8833089d10168608404a207440c2f2829d1495440e0c480c2a1c7047415c916aa1971da489d50bf89fa42fa5cec17d173942fe1dd909d8de2132406585b68303046c06583bb09920602693c33d243932962cc91a69947032c27b842d023649c4693438ba72a4d321c1c383071529f65e780a32a1516ee06585bb16ce29f2648ce7503a639aa437cc9110dd327616583229803174c60047798ef20b1a5c3c031170d325e0f48fe2992319ec4cc4c87807e045a640c2b923a131e62589542805b04cc016807898d3162418a954694a3193433a93f52225085e024821714a12bfe1178afe980f168c8c746c383c6193422380310c56320c2f786c327ed2f360238039845e44ca019c03900652d8611790e095ff18ec96e4ab7845e0104899414780b6051c044489588c61584045481f912a207c03c4a778bbe178c40349b1809210948a0854a8ce7193433949af80862f1a4d6c641102e4d9a4d5c43d0115239637687b9013122963a482ca90732cb43ff811f1a9d) (q (ReplayFast.packedGroup 6 0x60e0c181e5192d060e7ca81f11f3106067648ed105aa3b1a08cc62d27c9037615a9187037101be08c87bb12a601bc08c818101ba060c00a860929220e7c0ca8a010ac61b7c632897e80df01bc08c80dd0f0a29dca48406f8c2e184408c87f30e12060406e892700460074401949100de288c50d80d51b7104660c08119124e0d2428589cf100620044e289c909f21072285c7f3069304644dd818101ba249c1a489c509f62d141db8986869326ec0c3891f0692328c4de850b139242fc3f889ce8307037408f8181924e03740c08959030615642c6894d0fde258c3b383fb04aa13ec19f89570ba21d444ed458d9002060a2acc181124e037408c89490306256427d891912b220043f7894d12c61d9c63188c111a231343a6951f252e255a0c1c18101ba04644a4855903061e142afc185100d156608c8949124e06044ae80dd0f0a24642ac818312c6201c3789491068a0fdc71145598c2e04644a4861103061c220c0c119229e252206ec0dd0ff606020c5d491130d03760c58119138a03740c18a2281bb1f5c0c589590232271449386170046184400e80dd2921132627e84c881bb264406e871328d5107620e89868317062c0c087f90ab103c6464882901e1156649387fd0ab2032c29245598bca14b400e802301aa249c27d81190c2e18446da85590fda1c247a786f12922273a2acd491139110b62d48478883b033c37b83cf0ab216da0c5c181083a10b405b841d0306249c4b1818b030a14964ae82b31299062e0c5894f09f614944a086f70812228c45e90fd13a914960658524885b10b420e80b7123110b60c0842d002a0074045841d0306249c27d85e5016e06344a78075100a258c49386170c221c24297895d0de23aca216c41d0306165449384fb031602dc4b1895d0bf61bc445e852518a5107608c841d1291062e290869082cb033c0b241818302177c0c541818302257a0c5c1192922272a0c0c9270232272c50f85af0302060e0b185e30f7e2eba0c0ca2d0dee265208cc119085a257c08c842d0302060c0c48a1e83070464216818b144e249c27c8183145a0f1c84e418b885a046449381810b1a062c49a855f143e16ec3f78a2c8b7716541fd83ff078e2f4c06d88bd2732281497e90fb09d216ec4fc418b87f6062c50f87f3145a095450b85d10b161c1a2c6c42d0232257a291c7670b261ecca7f442d8abe148c2168181023e24b42b3c11b24561fcc511455f83120602216c181124e157c0c48959085a258c27d8566885b1fbc216456787f609544ab818912b217442c687b30ece242c1e289408abf10b43f78181124e258c48c859b0312256427d82bf117a450c2b389408aaf40241228fa2885b06040c4842c8a4b03344a0442d8a4610b448c4523830a0602216c92712b225740c189630f661bc493e88c51229060e3f981818aae148c0c0842d0306249c2af852501961d544208917294617a40c691e9144517a61fd83fd0b4a061c1598931219201b42f984748abf148c0c081830a4a0acc9ae800a8aaf148c0c08183124e164c2ab45258a4625740c1829f1281148e0c0842d0306249c29b83fd0a4614942af85ab1f0a525427d8c6f055a25aa2afc927030614942af84fb11f224622afc183030214943d685250306060449384fb18de1fbc4b14525885a1494285818c8a4b10b42af81828a47060421681830a4614942afc187292a0ab44b445258a160fec1ff90fb0ad1148e0c08183124e00540138023003a164c2918525123a13ec15f88bd01b645dc4a1452589f60ea419a876b0b260afc45e88c101b621b4468882f25ae55ac48c811d22c634ba291c181085a060c1fd8255292a148c15689648a4717446b482ad0fde25aa285c3fb002a0ff400e85a50abe14942f444f58b563e120c0c1190306060449384f5142e287c2c5887912bd060608c8181030e24d20c0c18302321ffc4938a2709fa1fc4516818112bd13d61fd825509e724d4265ca4712bd10b60c18119124e148c21684cb09e613d450f89f90b22283c49a950d117a036c8bb895e89eb132c50781830a4610b4265850b09e915a64ac81951401142e493811909e6164c27c82bf124e046427988bd1182036c468850b1246186c2b4833f2365186e88c89188a170d248bb850b129d13ce4fa8a271436165c2798a0f12620afc45e80db22ee2572265c1830a4610b4265892709ea22dc2abc8790566257227ac42d0232148c34b88e1100e178c3da8959175e4eec493801d1eb214bc0658f4c899704644938a1f144e285c27c90fd117a036c4af8755019e2652216c7f10a46060c08c8927085a25745138a2b294624548808c94885b1fc40c18119124e155c4fc8a2d12be10b427a87730de2244c45480cb0995155e3f88183124e155c4a7896329461bc44888913112e22a430d45578306185c29186110fe21c2408c8697124e1d3c2cb85570cd2249c011801d01aa061c7a989368e9f27eca51891522022f4c0c389228aaf046c0ae83ad09ee01d452c90c9255a1c6c513452383061d3c3ed87ef0a4604642ab81870bca249449a81951231155e08c89270fee0d2441c84eb0aad20e665189508aaf10b42ab959112c51fde2168a0512be13ac2ab47db8e9e04644fc85e5129e065429189ee8e9f04643a789f913e6047c4a7474f8e9e1f6c4938183023216449cc88bd1146) (ReplayFast.packedGroup 6 0x6e20d5c1f1285d067e13c940e81bb067c6e781ab1896067c6e781ab008203742e185390a6a14ec70681fd1c0e09846cd87cf1c2a098c4cd82011b7e1cf429f8e0f097a125c5bf81dd05c237bc6fd83070591098e131819f1b9e03743e78e151c1a37f43c381f10ada15e43d582611b3607f470385c30c82383c25e824f092e2e140d38bde84c7067c6e780dd03561f3c70a8dfd008218a40fb860b05aa37ea130c17501b907f60cf8dcf01ba191c0fe8535033e373c8ac81ab08c6175c06e85c30976098c87041ab833e373c06e896d1bfa360413082030356278a130cd811c1a278c6c081f3033e373c06e896d1bfa011c130898b03564cac0bb915d269a43840fa8e0f1b7e187c70a8e071bde1c7c88a864d2b7619d24b6c0dd033e373c0b98dbf12da366c0238261269a0bb470a460b8a7214ec2bc857b05960dbc16441fd808e09848ae40dd9bfe067c6e785c70b8a14e429d81fd070e0e2416482f9062e0c146f780dd1b36182c318896d81d23602318c5350a7601044c4460b9bfe14ec29c85c50b8e07f41c482c905f20e1c18283171bde05e406ecdfd07d607640cf8dcf032e4cac707824d0c16312c4b68e0d1b561c7c326827d01b9182e0cf8dcf008e37f429a853b0c16045c1728dbe8c1715ec2b6817102b107f629c853b059637ec6ff819f1b9e14d43188d9b008e0b3c16c82db03fa37f46df860b1c291e8e10181b08c6314e429d82cb1bf637fc0cf8dcf015203a46c08041191a08041678dfc8c17045c1ac933083fb067c6e782d905b636fc9248e14833f14d429d89871bfa07f40cf89931b7d067e4c38dfd03fa05443058dab05ea385401b87a31c1a26440cf89b703d200f43188843072a22d46f781fb28c122d63268c468c170bd470a80370f46383431381fd1322261c6fe819f0aee15b402c860b02a207a43188849117626dc01e896d23824a8c0cc843d274237bca0689d3132a384438a85f326d9182e0fe82f51c2a00dc29a8043116a10f43d18e0d0c4e07f44c38dfd03d218c4424860b117637bca0681fb137926de13387d304d5269602195508c171e8c706864d03ae07f402188491176210c1ca8991033e14d46238dab0c16109c21e8463132a1c8c704460b8c1618fc4b6826a932b189c0eb864d0ce91e8e4c38dfd132a36fc3d182f51c2926560fe8535130e26546fe499f887a023a0fecd81134a36040fe80e31b5507f66c089d5133e38340fe872f087a26dc97941fd9b0227544cf80e303fa36aa4eacd8113aa278e0748d9a93ab36040f380e31b5626dc4ea8e0d13a607f4397936c83fb38346c0802f03ce18c44218395130e37f470889a903f9274e4c8822f13a527560f3802f0c62038c6d588491176210c1ca8627281a384445c8def0c9a17bc1508674933f26440cf898b133e09aa4dbc9b71b01274e24a84b109f2381a4ded3f11c2126de2f989a4935309fc96349a581de38220fecdef03fa352a4cfc535087a111c70384af2b3118c64c8822f130e37f484786310c4e38543d18e0c8c7318e423a498b8a6a262a4cdc535132b14ec4c9c14f190d20e622388388f4714e429a86370f461d824c8c99113261f3c70a4993932214e429d82df1bf60e7c1654991930e37f46ff824507ee030c1f38e03130e37f429d82d705e237ec70a83050e7d262e21e84470892381c6eb8e08930f0b8c17489871bfd26260a48116930f05cc6df496d807a14dc29d8097213d25ae327940912d353ac37d496584663c6240bc22f046e205c762495da1f2521c11a900092a7254c123824f046a3e9a4a9c9511dbe08c477c4951846e0924769494f848e093c6f34941901233f247ac5c311e924de04b8c66926714342888d22926314d42e7492999d633bc08f8b10924f14242888d2089b317842bb84d90b9d249605080d292470a7461a48f382e21286479891d26763d6c1758f8c84a7094c73c84a084a73ac4129491f8be614c248ec8f326760b8c1738f6292331f1c2e742198d520a2c10c490785a240aa47cd0c707ad0dee86d853084371aa4145941d22ce086a1bcc37b06f12316403879d0fa9073e3bd81ce8e07438c12382351f39062e485899511f2264403788c50a0a145c4c585d30bc20ffc1fe8023003a250406984e70e06266c483818a92171fe446248f98ffe23123edc01d0046034c3ed48c58046007406988c50fe61f6a470c023003a034a464d08700dd231646289e505422622462c2b3053a264a45cc09709ae4f9a45bc6210c9606dc93f867490f30eec4f1486b901a2ff241cc031190520a608f8a4a900b0eb45d940718b3201c227cc03b09f104e62cd81388fef0284a85440d807610320e5c5d3039518b629d862c8c37008c30d46ff891a1bfa238c20708e100ce31780328a0b0ffc28245bb8f8216ea3edd4a500dd136e2e184da8f7f010488947ad84ca4ef23b9c0a72add1d56904806e8e9f27f40374709853a0a5c061420f9a6a083a383c597173d1a5e006923e8d23081c84646698242343a319c16728d118b62bd94be8c37008492545058a0a01ba2c8c5912a1917a61d295c08b771dec96f458d867e29122b1c3bb10d510268dc84088ab31f04499450b8406546227cc63326e2063a20ec049103212d49c18bc686930d2420e81f103de39ea20ec3491cea07cc7f1434983b2076c0ee8e928307060c0e981d91881)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3462522cb1b167a0ebc5854a0987760f1c659482190562082502ca9b1476065455646738e3e1884339490f948a08c450245d98f6617644878a088d7308bc86687d50d722a1a622c6f11889383e70e8d6a94a70f3c0b286f714a5383676f82df1e05241e4838fca9c170fdc7054b9196aa0a845c84e0b87e640ca337c3cd0cdd38260be8c268253032409444ef8de213ba703ce070de61bc46104e07ab02340a215c42b195912de24384b69b6343946d844c38a36130ca874e03848e3ee26ffc7ef177d26f63c089bc9bfb4374a874dfb834e09c2145c6a900aa193c1458def837653ac37c4ded978e09c221bc53526c210dc2c44ba985660a745d448c38296230a668c6d5215e45c46684b57853a2d5a6f5c5f320ed1d562ce83fb0eaa1f348c74db1a61e0e1a45bc717116d3206024910898f3193c6d84a4998ca4e2250ac3e314910dfe1bf8a1492a3093c4a8491d871a2472121c329048507b601781ec93df125c4f749e38ee2278a30dc0170c350d362d1834c8dff012463c45978a361bfa26dc5bd09b504c62cb8130877f0efc64048e5815e2392538c16314e11c1e28787068183163c0604de98b023af2190c12f0641378e1598da292d706b423d44c38b061dec941429389860a4c4b54dd78216265a68fc6df0a42347c25b4dbd8bc21e04ab34d1f89164e1c20885210216347a6a4c3fd07fe3522142c28508810ec66de83b507622bda1a6c113069937568aa90a29ae343946b84dcf88062f6a580c3b507762c020e2c221043e18740148781038931b61dc83af15cd302e6e78c6d0756302a6e7c3b11b9d1da62ed8884850b0a143b44cf5978a3362665c48d29d9196e32d90e68a57332c2954333866633d26b5c5890cc235aa6e7c3a91835371e98c85889b7f100c69e4a5f87720ed452f4dbd96060ee45724db985663e6a28ac515243536d613481b104d936ae134954b04d9368e14e8af29b3b17cc39d4405879e1012277c4ef26d5355e24686bc9887368c6ce8d570de6310a6d1d3631add367637b86f1189d2d06a76852c93f30fdc78347e18b92172c1c244098fc21bdc06684088abb039ca704405880a4be22adc5db117a17ec2ae855b16810e761ce89f89b3718ec32287aa9acf0b94179919c9a93139c0374d45896209c267ac3b50b2a0fb46ce8d66964f165489f8333023a244448a882f231a04ec07782be949f0f3c3798a4e8d0f1a1c67a8d9b1a8a2c9c08f87fd1a9136762d891fa9b371a1c0c48cf49b231b84ac74d8fa8ae23da504c3c7141106c602381b09b1b065c0ce8d469b030ed41958f7f1f760b7480f4a498b1a0cf419d8a489af71f3c1484d698b2a40b22a9c5d30aa534be6978245048e3c72697cfcf04963b8263ad45d107d02e62d1814f0171319e66782548aaf155c63a823918cd31d663a8fc69a471d043c14d219b76374c1708dea9a1f37546de82e11bd9327676a824f1f69325e9d493a6992b3ccc1708f02971b2d1c5c64c87990e0b749b74c8784623daa641c2350496402a63ac2330aad319e118900898cb0ff41ff84df00dd2a1e5439357046609347d34c5398a6092c1268f0c98a73c1c127903a989b026c1154c41801e546261ecc3d1f7208c47fe4c3d846609147ce4bfd92f246722ecc5d928612f865f08f1d046a40425f0c24b04663bea5e9cbd303ba076c7294bd39c8e07cc7734bd197a238041258d9c97a308d41198da292cb2f445e9823512c92f4e5e8900d04963be25e8c24d049e08dc777427d84fa3f6a5e4c5a3071743841c54bb397760f1c56d4baf808207dc8994b9f973e3da480182e11fe52e7e5cf8f6f05a63fea5cfc2ed05aa3d9a5c6cf6d049e3b125c1cefb049e406a5bfc2371e652d1e11a82371d9d089e11382250c0a457a5a2d52512b92a8e5088bc922b90e2e1c5918e94d340bc82282d521052206355872711012966a4c8f9d046e3f02522ca05046e3d8250cc24f1bd128563db92270d711a7699a869c942318143038a0fa44e08aa506ca0d1fa608c48094a0d846e3e82505c64525b9264e50589931ee9282e16882d31eb9281e0fc9152940b3db41248f54914303bc07188a094073c841248eda9403058c1c343c3a1d6318a0bfc3c302fd27fe33093ee93f745348bd49f98f76246a4fac5110a0e2e0a4f9d0331f8a27cc17582e920ba17f47c3417f819205740bf916918c527ce8198fc505a2409a4f8c12514d122ce0f781e71f7d21f643e88b2931b22f485140f181e243f2435c32b1319203611492eb044e059c2e743c9a0720f9c82143bd901a21ac4f883bd07922c124f8d12115f518ce1138633045116660ae83ad1b1a0fb2226c599112e20bc955844c81af016426b80d693df18ac01a840a81af028406b41ed8c4e07b484749ed8c0636424f1c7530e9516862d0858893ab0fd481949d38942542412946398c721a7a4c5c98b1ced26f60e08326936f065c3239159114e18724cdc43102a9264e1748fb093230044046498b9fd207b47cb49898a7640622a9c7b3075e0fb446385531111261e5f58be10de22fba4b6c151011d22d623191a8904b093c71741fd84fe07f23c3c62b0e321a9424b86c88c47188c0f481e71b1d188e6bd81f31bc5187e0ee88b48c1709ec63a42fd8416060c41f42638a6a15dc2b695512b32010c23d42618c96188c0f88787104907f60ec82fd0c9e) (ReplayFast.packedGroup 6 0x179e2f390769653174c2e88686956b19b459445e7956a179c6aa502fa1d617ea542d02f1aed28d6542811f146920462ca8073102242621dfc7b30ede0efa620cdab045a31049e5466b8b2619ac8fc85faa10701346344d4585360ac462a4b93895e3512562cb93158941de565811f1731384e70989449483290408f8ab4a04f02ec9e68e13936a012c13345e78236174c2f3498d82fa26322f3c5070bcd326e7098c9a9b87008c00b800f003e370a600cfc505ba409a57ecc0118bd21c698e8a3b15fa2bc459c8b35023a0f2c8bd891111a221c49b990a8937b498c1368271043e08840d2861d21ba26f26e1d2631b850a3e2ca811b051e4df2829c6810f5541162fe913713220562821cc1902fa338a81fcbb525a22fea519ca331481264600c8990973728d45188a41173628f2519ca3d146645ec518487d90fa266241bc2b1106d3da61558c269d8f13ec681445d8f2e11726f6c3f7042531a68ad8dec96a3076c5a8498b83a2262a609c1fb18d126560eb8994912b010c44a495184623b1a3a7c74f12a1205e1278816916b48cc45a4501974e5342225cc13089513ae28084ea9e8b14ec7a242d185c60b427b3c22f1ed139e63108e789c7f04aca284787849e1e1a20fc75f083d347e0fb8f66990f12d471f49e38f6e278a0e2c19b038926de1fd89b692a30d3468f47c3848a321a1c1c7c30705205e40b895091cb02c4472449d893a2d3a226c44d1181107e20f855490f30eec43c502f978a327a816cb1f023e346a814c4fb19e52bee1d78afa90f3221443c80db228616cc2d8949ea03305d44a94ffb87520cd41f64fd78a1a141c67247078a1e01d44688897105e04c43834df18c064d424d1c9a31be110263b3840898db0eec636405b80b6017c8794b45968a1c0a2ecc15d0bb13f0e1a28cfa974f0e8c5d38fd70ffe061c7fd8fc2a0230d146824fc395221fec7e148ad9f862a42225c44b2141151e4568546a0070d1458e4fc3868a345a5d3c7f11fae0e8c3ff8ffb16363f5c1d187ff1ff634643fd839f1a2e32cc93489111f8623445d38d0a9e5b3cb468d4ffb874a0aac8814ff38c0a4dfa7e0cd9b25b937c62b18df118f92bee1e38fc08ac7158ca118afa9fdf0d549064fe387562bda7e7cfcf15613f5e1d282a722053f3e51e819515393f0e2ce95828987105c2614ca3868a328a7e0c3c515d13d3e14e8af49c8b039c0768e449e5b2c7c0ca8cfc95372a6c51b4ec19e5a3b040758f4e9e5b039406f8f2c9a3b1aac26b92ba888b111468e4315815e43640b8938086270c4c18a4fbf896614c27d7c4f10a0e34027d6c2e9206d34ae12f8fa289d734ac69b8d4d09d635727a2c15f0b9d0b1607d82c49a3b419c74e844720bd1d2e901874b215d140668e85009d733d1475c4fa7808218a275ccfa71d712e2e3588b8a9f4f039c78a44d189a21dca7a2c0ed01c23d127d1c09b23993e866ec82471b413e76132809725313e667658f130a7e3c7279bcecb05a63bfa6d6d47f01a92db62838b6c80d307e431d806928951b6e0a8926a87a307e4237804129dd01a632b8dad00d20f42366d519009e492436d4229845e08a2365c72f1e6d17de36585f70d993e567a482371e793e3621e85309e6f19446af47a980b643c2238c471028e4cd20ddc0412a31000600081ba8f371e6c3d4814708ba3cda1e8c06707a13dce21992f0924f143c4934445888a41842248e9a888b110c2228e9e9eb70b447d782d31eb50b4616882e91ee5262e2c68a1506822a4a0eac98b03aa075c0f18e6c9ef7024497841d59f923a7c0ea8fe88b4314d42d04f7582d61acc63f4f5582a6050c2c44edf9dbe3d525abcb57053633225abcb5716e93dbe8148fc705ba3e227b4d4df0e120a945a64c7f98fe3b6a79dd13d006509f613e8f3d04e63cea13ec27704f93b7e07780e91e29396676f8e9d01ce39627b3c04128c137be3278dee9ec7011c02784bc8bff035471985fe93cb0a9c4f243bf82420efa7accfef1fca14fc7b246dba6621b6c1b04f559c9a03b40034f539ea639340708e589ea7038c0748eb89e9b03a478c4f37811a023c2d68f7a9c67018406a4b539c66389c29f8dc48bf345442fc4b51935209fc8c4434b95722d545a8834b16a531a602e803d18d13cd679a8e6d03e63f2279ac1e903ce3a7a47fc8ff03ce074c73b4f0d84fe5012781c88310c93bee325864f1fd13b9e9bd818e9dc310f42124edf81de038c7a249698c9e25a4a0e4edb82d6173a5c5c8e90f7620325c4cb8b0a222e2276ac09b1211391e2378e469da71a9c13993031a753b4602e81ff1d693b3e230915a9c8f1cbc7234ec98982349a763c1e904e62656313864d132a235446b8395108a06ec000908e862b0c542c44ebd91ba42ea634c147011a116c2368c689d6b00f4a1f49338a0e24ca759c2730c9a19d445d8d3a9d630c3c4d44e7b935253ac63c4e798e2e502a205c1d10c5102b61448843031d00d601a80ad0815394e11795249c8f1944102920e9c7f18fc9584d27887a14a22c7c58f1a4d388e61d819518ad357e26b90ec9a5308bc05e4c45807a54da280cfd71a5214046a046f58dea1bcc62246f59abe1bd462c4e1d9c3a0324a194e1d962a03345744b93a9622e4a70acd4f032a35da708c40315dd2a6e5458195152520ae358882b1cba08b2522cead0b9d28265228a092236)) (q (ReplayFast.packedGroup 6 0xd441aa81131792168c0e2831701720b046bf8295029e11a42a842c182262f241a881c518ea0c5a05ccbc9017220fca238c87058102e66bf829501721b7c34f4317a8b620fc0a88d7e838b0d440898bc90f02184c3088051024e168c29a93350b1210e463981c511ee20fc128814f228907168e287c500a214d42d18127114e1e042c48439238a184c308809918ce00a4085855109563d12089c7810c2618443078603024e168c29a8113038a43348e18c070faa042ca8485bf224a229c330843923e60c94059835124de09c20e2c1130192183c028875b079607141a886cd062e0c1c13883511b56026c2d18535024e36f43068c411bae0c8a18bc27106a236ac04d85c10b4614d40938dbd062e1174191c6130c2200a406c857d02a201aa18bc0c90c1a513c62041c58796178c08980c90f021844307860300a2049c18b8323064a07041ee8dab1bae071218bc3cb0b7e044c308860d0c0601441d081c1062e31046e1897087430f2c3ad80c9022629dc3c086130c22183c30681270b460c9c1d0867f0cfa36d41bb904487431e0409383270796032408980511bee36ac108808700f60e821e5c0510a6a168c09388a70f02162421c83a18c26184408894c721b24f321a0d0850e3a1c8484543378e361c8c84442f785ee03840738f0a85ef3d040768eb68227044c13287cd066d044e37586e101921e0402881270b4614d4089825f0f9a301c17b845082271bac1338113066f1bac37080c90f02049c2d185352386301c84182f7914e29dc1aa9052822701443e581130b8204440bc41138b4614d40938dbd0ee61e043098611114e16242e794d5087202948ee40518b46044c8e1834100a21f3419b40518682044c20f90b900a214d409385a305860d4417b869d069e4e5487a83a1018620fc79a8251061a0f2c20283e703d239ba202c3e71d4d0f2e0f981e707ce3f421d0c1130682168c0229593272a003c9ad434d9626047c67d434182261f3c8e142f78226470c3e785c100a20d3417b42d184663b1429f8ef28587168c16142cf9b1e2a1a161c11327190b063e68c06841f059c10f93128307326c0c141399ee20b4417282cf1ead03263fe8189019204e462b80c9027220041508d728273032409c8af510020a8459d413987e604e43f980c9041e16540c283a107ee0f8c4008d350fb60d044bd8103079a17ec2ad88bd20861eec0b18dc3070a0e1c16082c304421d940428531023616542fd8511117a2304527882f079630d403a8ca5226a465a042d17104261a5c04243cb8b2a01c409d8c3500da45c46f6434194e60f2c1a083cd98b626346a84341823616542fd88bd149e2d641a0881087972e641a085e6841f0f8c0818a6e8193083c0c287f3079620041e6876701922bc41508b34819329ac06488fb1502072466c43cd98b20a846ba43cb841e0f2c0c281390fe60e841fb83e30f760f4c0b18801070a0b0c1e68e15140a2bf420282a115e110163b39051039230ea1e6c8c901761bac1e6420f90020fcc0c2811f0fe60fdc1078707080a1d9c2c985fb117a23048a188d117360d143c782a115ce1ecc38d87d88e0f1fcc08f8916841f04e43f987db030a047c1e583a107ee0f8c3dd81631b860e141c382c1058608843838765041e2ad405d933c841f1d9c1508a312aaa0d14577844f041e2baa3b2c1a7034a25c2383c3f702721fcc0c2811f07421eec6e18163070a0b041618387044229048f8955521322ccc460820f0e0d0f2e1e588010cd735145c84405947a2bcc4888b0a8797047c40083cb080a2bcc14d8ac6880b1d9c33582a115710f2e08f87f323e20ac483b43398b460fbc9ca9519180d0cde9ca804504e104e609c840515ca2004150800a827306243f984050eca200409c8b3b166e2cfc57a8595108104e63f988010eca10140c283a1067204e41e588711c1504e620287650ed620041f1939702722ad4590833723ca2cc209cc4050fe61d944008917272e166c2fd884111822bac468882f215204e43a68101020e4504577491795ee0a848f8484193f617ea3b2c7f3080a061451f8a3b0b26200451e876514651e468518aec880b10144208791030a1fcc400800b03123014650897914ea4c740e4440590821e440c284050312327a202c1890fe629d498e811b080921064208791030a06243f98121155a315c6bb876f24f220042dc92fb1ae521063c887f314f220040c48c1519ea2934420891722f6337253cc76b02420624202c163032a200453c8d4f1a9a30ec202927894f31eec1d08a7f0a8a4c5c9654791830a047c3c88a7914e6322485188bd01b6302408d89830fe6329a3c8c7f3023e0f8c0818a6f0b2a1e445424c1598b22f1460a466b868619aa337c5b10cdd12de28984b694d729aca728c1499eb33d46ba49279266249a0e4c1c9080b16e42024cdb87a62802493c9271a6e140c6a64bf9816a55d254fd3051bf929be0c28a4114de263454f4b3d9d921bea383cb3d0e0e2c9257ec66d1a9913be06584ee92f325e466d49d5817627549e64a8595fa35524eac6e312dd25e65428b3692230d143b38595078a2fe44bc89d5122224546b3882f231a04d40778c62904320841164b3984a645f425049bd80fe54a222ec10b01fd0f366fd89bc879711741e583cd15e11176a8b8b38820b11740824e159c2a2ce24edc5d313b5) (q (ReplayFast.packedGroup 6 0x32400a86170046182405e826d07961bb20c5c90b144e272450d8c6f1455056e3f787b500de178429b83ff0b9e056c46487f10fe60e840c583d507f9062e292818b0a0a13a422888bd01b64ba45be89ba88a3242c63190fd142d113e14e818a87431fbc3f983a1018505fe0bf818a87fb242c2b48a1e879701bc1ff83fd079510165dc800a87c302fc6a443d58dd602ec4b943cb8a0a2384273872b0192030c00a860922ba254a1dcc3a5018509b64b2826d01850e8615589e4870b2ca42f6426f80de27f43ed423d84de08f4061430da0923e3c172905c85830b045738c1b07763032160c2c1076e50da160cb0f07722c12098c3ad1fc5030e06183cb02621fe45d4413187aa1014061838d070a04c41f082c122ae0fb41868885238a036c3a683a125ae52e45da43a182620f54061838d070a0e8457042c187520eb4567413187aa47f40988ae1053a0b02098c3d5080a030c1c68131070a164c19f90b322ae221c444830d11a246348e2874d29721e3457187630bc611421f0c33f06562ed21eac0c302620e7c24c8bc2866f0ea415c833707d90e86567859307523fec15c8337910a222443b918d066e17aa061c45d0fe6030c22e87ef07420acc56f43a1889e0f8422e83a107aa54fcace92730906178c57087f301862eac61c8a7087431504241838507422ed41f080b717be428c45e80db08d1150622783a1874228bc2a08ace88d32934160445188d20e121f0c45d07c21fcc2284469a14a428c5558c63061a13a42344541870a120c570859308ba0cc43b591bd061a47143f7874d15be40bc95443e1880a11741f084998fe6030c1598dfe87c311741f087f30566030a1f0c48308ba1fcc06187ef17ee52e43a6875107c1101624183a1070a101451744838fda1172234c93b127a2b5c5af8ad488bb0e840988a5d030a030c098829d1759113e08f8384889b038c077923087430e142f283a1078704bc0c643a18fe60e840988ae287431fcc0988385023e1ff45fd421790f2120a098c3a1061a0e142278217145e165422e8ae1068a04c456a83c30e9a4674480918d214642646318ad715be13ec208930115b10f0e1d0830d089e0e1410b8a2f08ba2b841a2813115aa167c1c587670bca06348a0912702022b5c2e98507197235a4332806d00e637b441f41318b2a01d42868aab1182234444b882f0262467210bc44f07420c3408891c50e9a0614061844d15a2095429a838508ba085c57085e10b260cfc56c919d09f60f0a226c3a1061a5644226444f87420c3429a83850bca047c22e8981089e030c0c68b6b04aa04445f285e1042e2f04970855b100a174c5fb850d17be1d3c5ed421782c61eec10b9592889f0e1408f845d0fae0f8c081844e88bb0e8418683850bca31c4439444f97be2634160444da1722b82202c11f14b50f2e1d180c287430f2c06183850b1617442f588bd117e227433d84050742113c22e811f0776432c97084410dde02fc2348bc1089a02dc1cf854317be0404283841e88d31ddc1aa88ab0b5a1eac3fc846905662efa234c0bf1a920e142f280b70ab2563c4f686350c3a332c5d1444f889e11761e584518e122b32227c3850b1617442f588bf0cf61d344cc81010a8210141d08127117a0f2c06183bb21964b8422086ef017e11341aa88ab0b5a05645ce80bf1a920e1405b89972b2651d401e8029013a2e8ca3c8875291d11361c2811f0b1617442f588bd17820acc5b380b717ee2f945ef8b4b1b9d107eac9849921990e861c2858b0ba217ac46088d10fae107c1d0811f207d0e861d08ace883f0f2c06187f905660e142c585d100164b4456f4405870a17941e5818c87cf162c2e885eb118220bc2c743cb8a7a0f8c9e143a194ca2b821c2d10307960e845de818514ae2b743f98bf52a220e145f943a18742295c0c283ca87c3471418643cb9066292a1d0c12f07960e843f98bf487430e1409783a10797299c06143a197e60d143b3812f02c625f44bf83e3121a2b740ca811b17ba32ec5ec8ca3089e2f8c3338bf0870b0e148b743879f760bc482443858ff22fc414f8a4a869f0d8c1f043378b6616c41b643238ad60c5e86085b6862301d4555850d089906b698281ad11b10c36186910317d10c3656d830d17de0c445d88bc5238e2eec45e80b721461a1a188c30d17de0c5c1888a55121a02dc3439097117a0a145d243118622047c5f687f917d6536c5f5811f17da16b418b8777061a2fbc2f28ba5149e22f42c88bd710be021caca8695016e42c218bc11f17da1ddc1868bef17762ecc18b8185018621e41c7887b07da0adc19d8cbd107d0c5e1868bef17761ecc5d9811f17da2954970883b0bb62ca448a88bd0fba1bbc3fc8beb130e1644a3f8bd686230614061430d823e1fb45f642fd866e0d02160c82917550a5605d8c36838b0c4418583808227066c987410b870e0c1498940b98e4a1e04307860d00a2049c2d1853502262f2405c81c5064e0c9414a88a7266a162417e843902160ddc507410b8c2618442d1853526aa2a1c6438c070aa21f2c08591aa852b1e0409385350b46071419283270bbe178c6e68295107e0bf4341867f0abd0a56a23945b1ba20ddc73241c58f0219840e08e0f262a20fa05cc1131792049c2d18535069e0d4405c86610cae0c3418385bf0b820e144588ddd1c4a38e40f4883e8173) (ReplayFast.packedGroup 6 0x448a1fdc01522190fc600a91ca87c300548a243d5802a43621e5c015215d0f0600a861c8053005401443bf846639a20aec15d27610d0e06482cf01850cb6196834318f50e1e1c3903282830504ac78b388283094c2508b39077e03dc08b90910f8216040b1857b0aea463c25483c102821fc40c643c18c2a181c06488010dd90efe09f84a0828312840a080131672094c07b90910f8215d48c7804d0782433430a85810af60efc0888163291e4d4c2548017178e124c1e588070e664e421e5d4e3110243421e0c0150b0215ec030886921fe00a21dfc4a104a642442ba85870f562ce48c7804d219a1f0430a85810af604440b1948f26a612a400b9543178e124c44090ce875b2bec7528b1e870f0e1c17382e31fa9060e0e881828743163450a8b76873b16b43d5439b973e0e741cd42b985720a8a149c71d05250a361468e0528e236ca1cec2ed05c24eca1cdc23503010db64c48a4486d7093c775435786ae0dac81182e120a90dae1ab82ed05a640c21b3cb471ed90d5e7c98f7905aa3e0a19bcfd3048e280a197c2ed1f550ae670d82e91b910abe12394c282bb091c0ae416f82de0aa650c8d988547377c6f085ce850f253c6cb417f82ba0924706415d84923cca0adc15d02b613c427d8d4c82bb13f428485111a81056e6ae85071a8503061278ee280375314779401382b6004c00d894a80431b84061401b8026056c0c589b9050e267400d89e702fe00844eb8c7112420cbc0604021937200840ae899d0572065c0ce82a305521fb44f583db0f660efc7d8836d05d621f2154c2a3133a04844dc80210572066c0cb819d0fda27ac1ed876f06ce0b8c178886f06050a8e4ce89b90572066c0cb819d02020a8c17783d706cd0a8e4dc8021133a065c0ce87ed13d60f6c4c983be850f056c0098287031626e2143c01302b6252c0bf801302b6006c4f388ab1242030419487ed285a34d2060c02102ba466c0608101050d00861e387ed13d5006e0ad80130042252a009c0130336065c13782a7003509be1d28243854e030a012c59307762ff2010c11f02fd006e9a280c28027006c009838f0486009401083ed14521da44ad4243875a0ebc4b04025865200940b98197033a35ea012c3290336065c0ce8243054605c43e6823c80430aa406183a5073609ba00dc2b30739004e1ab836b0742004c4ad8a4729724984497401382fe056c8d7835706d60e840cc819d238a1d34a5c80130efe049c1928351055e24e2009c17f06ae0e843a694b9071e0cfc2c980250026008400d833712850e860bf83a106ad0dae1ab836b02fe0e860c5811f128d0e760c589c686d705fc1ab836b14260cfc1c785d10b32256a1b5c17f06d6174408f895486d705fc1c7833f0b320a7c49f43578fda0acc512418b873e062a0bfc17f06ae0a744c7417f8fe205fa151c197033a0a8a1abc15b02fe1fc44ee435382b6252a151c3571ee10a1e85c89d684df066c0cb828682ff0dac510815b13ba05fc0cd8197033a0e6c137817504d21f346a3426f8336065c0ce959304de270c1d295910186287464b82b9134e0d4c1518966873705cc0b8826e86d72e9c1378171032e066c5d3828784d21f346c6417f82fe2e9c137828702e20d5e0cb819d057f04e47ad4287974e065c137819d06ad05fe0bf815b032e06744ee89a7050e0afc1d2826f06af05c47b842bf8336065c009819d018630f45a28a5902ee1f4c1484287867e0cf450e88ab125505fe0ad817f174e27741958ba70336065c0ce83a5073e030c4e182b90d8105fe0bf82f902b626fc0cd819d26260f6a137c19b032e2abc9aa80c284d309a454380c282ff056c0cd8197033a09bc5d3817f12fa2774510832b1b0205dc381426f8336065c0ce826f06563dc40b88c3d155e030a137c19b033a0e040cb89b913d60ae41e089f3203e0b8c7d8417f833a2e9c4ee886b0736270a0adc3a302b60324061819b032e2a1c0cb819d07e205fa0c5c7bb2a91056e40087f3033606741c080c90186056c0c58233138e273430c819b032e184c0ce870b130a1bcc7d482d71ff1062e0cd819d0702271c3f989cd0c32184c385898503161bcc807418b833606741c089c7139a18640cc86130e162614379905b050e3fb20bfc7cd04a5056e06480c30722066c0cb819d26aa056c7cf81710f85056e0cb815b06d608c47e2415b832e0674a4b40bd873a030a037c6030e19009e00a819b25ed008e2fe918b2a1100761cd80c2802b00540138023003a232403780c90746517c05e87f300df01bc227835702b501be227806f07f60954464815b02fe24b44e289590ace27820bfc44f02b601bc3aa81891f6d056e037890b07f6056c50f818913d2232412a84f31395056e037890b07f6232412a89cb126a056c26589e882b7242c0ad87f31459056e485806f07f6095449a85951192272c3d9895f078e176c41d88bd122a0afc3ee84e90dde3192037c06f02fe056c28e850482b7056c3ed417f84de23240ad890b02fe257c4a689571292258c203895882ff23240ad890b031628b451189cf079605fa0c5c26f1192062c4ec89bb284a27820c5c8c902b601bc1fd83cb07424c041ea818b0552030a1d0c3a107f90f2e274850487432ca413788c925c226ec4e08385219622f437783e1088109be464815b002a009c011801d01920e8ca2f80bd84de)))) (q (q (ReplayFast.packedGroup 6 0x11d4472805908b9043e29a87d700ee058c3dd8a6d079e26345a48a9d090a2a82083c077020e2acc55390a5117a05f45364107820e0a741f38c4e820f041c0878d191ade55543fe8d78820f041c685811f0ffa35b2087c243023617449428905051e1d3403a8073021e1ff405b83cc821f345c676887f16e901de0c280771a32061c2f68b1b0206043c3368cf9196608ec2e98896821f4b842e885d30bb6342c67c88bd172a2aac6764077830e004c03b40c38ee21dd41ff83cb0fa901de1428077071e2eda03bc8070bda08ec0058285071a31c46d18077021e0e4c19580b7165204e486680c32aa219f430e83590a0a217c29889331772412c6b78dbf1aa504e605b81010e9a24142f58d6e8187368c40385ed050a0e3403b8393029608ec005832b021e0ecc866873d070e094c1bb8171110901de40385ed0476002c3dd8163050a0e342d68c711b4605e405b8b29072602d426580c302721e843d38151219a554496485a71266211c5dc8b9700ee34f209cc38d02c605e411d85ad1b46056409c90cd04ca247209cc00b07660e343a9879303760cac09c82b711160b243348991242e2d246b140c3816a16b463883591796452418a80870656030c15b86690e9a35bc6a981cb1a790a164038c711b4617b4142823b00160ecc19583ec850b322c6d185ed100e0ae41538c710752334c85288bd050a305a1d4c5ad18e24b844028bc510f62ca4274800b056e184405d84bb097e049c4f1826d04e2170c2de86bb136d0ae64038c711b4617b41dc839f0f9e1f443e48a0905720ea419483ed87da455c43c8d6e875316b41d487db01e62adc6c58d9a875328241ee8175066d0ae60b98359141216b40ba816d05724524acb857b0b020b1400583db0b9e29a419586c321f10ae61ac808707520a444c4840527a6254c29986c3126614c415c85ce880b16b41ce914725a90ea62d68b61189614cc8a383a9165224cc20248978a0e1012336ccf90cda345a1d4c00b0656354c670838f075237521d2c7670b2653ea061c3a5018508be1178c4c911b08bc76a4889845e2a8a107c20f01850b3e11782ce8a87150c06141138226030a443c9d50185221670980c2816702cc0614881a04e030a43ecb93018521de6e180c281930324061487598d2030a439c22f255d21c61178fc0862b0c5406145418a82030a437c22f171521ae1178fa290d308bca29484b845e2f2229bc5370185149629280c290833644061413d845e04f241fcdb5018520ee1178a1086ff08bc1bf41a1845e0682419c22f1415089e1178226901b08bc4064829845e281a411c22f175d0e2e117838a8c6708bc3194811845e40923f9c22f28ad1f7611788228fb708bca1547d9845e454a3e9c22f10951f2e11789ac8f8708bc96247c1a126030a3c7c22f25b91e361178c108ed3277c0614765997e030a3aac9b501851d3e11792ea883708bc20d474b845e4d322a2c54501851cae53f80c28e4b251406145e98bd2030a374c6e901851c3611793ac8e1308bc4744707845e3862234c46901851c0e11794c88de708bc6f246ed845e5152375c22f275d1b9e9e680c28dc708bc93946e1845e447236ec22f2749068e11781a28daf08bc9a746d5845e44c2366c88d01851b0e117912a857b08bc15e46c1845e45d2207c22f081d1a3611790e887970f2c06146838dae030a33ec6d50185099613280c2834b06940614667845e457212dc25b0185097e12f80c2817702ec06140b5816a030a12ec25d0185096612c80c28443088406142238446030a057c0af018503ce11780f2844b08bc11246578dc6030a115c22f045509c613880c284d709ac061461d8dce030a0d3c1a70185186636e80c284cf099c0614617845e242210fc21f0185184e48d80c28c231bac0614609831217b22fdc63d078117b62f68c5501920a5c06145f98cd20adc1ef93268bdb344414e8c5484771fb463887fb0ffa16dc2f385ed0476090e05b85ea847716b409388ab06aa08ec0b8899702b200f45ab807b005202bc121423b873e564c05b8101120a1d348a38559219a2d5c43f8683089e249c29883cb0d62425411d80c28bdb322c68c45eb989e26343434295852a030a2f3c7fb0ffa16dc6888c710fda342c68c90a51c1222f219bca03049e0cda2dbcda3030a2c6a1d2c3a5094206940d383e104ca1f543dc87b7089e16c628287aa8b23037411982311bb1163e35c809b04d109ee13d86c287a70b6476241a98192030c12580c901860e8c05481a91f424d5447b9445171506a606481a907a5163612582331dd515d651a8a808ad315a42b5c24b046639222b4c24b04663bb40998ec48acf08cc126901687a70e8c06493a5276e0f4ca36826c87a703248998011001e03cc303860507464e9490087bb0ace0b241e994ac8acf1eec064946685a32f841688f99046a3dac29f900685a3092c168455f872a17e2123c53f20e505fe123817e864f1ddc2288326802b005454f4543802a2fe2042c0150109044e00a81128167005405944c3802a130a18ac0150629150600a874a8a6f00546d84525802a334228ec0151ae1141600a91a0839f00540e744f3802a4b02265c0151bd112a600a867c893300548d64483802a199a234c015271d117600a94d888a3005486e444f802a1a32220c01510d1101e00a917087ff005490143fd802a) (ReplayFast.packedGroup 6 0x1884326879a81670c94059806b0a6a191c29c879d0ec102ce192806b0a6a175c0cb85c30a7615b408b83970c2212ec05989bd2a950e5e035804f0a6a175c0cb86d7072d045e192853500d6175c28f85210a26118c258874d009e191c29c853b0ec21fb42038101022e01dc38780d90a4a130c6d345258dea241462144c39b26037c6db440780d62d8429a85d70b8e1b9a1cbc6d50b8e14ec2b681790c3612c44de8028864b01ac5b085350bae171430942eb85d636841268da485d7092c41242bd8e6a3bd213dc0af0051021604282ad0562342a042cb7105662e3a035c06b010a0c9402082bd0e96394c2a3827b05d6093c6ca82ed1b510c962b6857708f218ec23a808500d6171c2bc857b02f20af433387d910521a4434a90db07461f4413d844b064a18b2175c27b1b960bb472142bd80d6171c04283b902f102160cb85c50a7214d42bb856d009618c423c8c8f0c761a54333876102e614943ea406b810a01ac15e80c880d74cac02381970b8a170c29c85770ada0bac23c8475191e18ec20381f90f1e096c35e91d5015e01aa175c0850aee15b46258473057a065c023853b015e00a403e92a4857b219c0ba84c2810b065c29d856d010a0af40238bcd0f1e18eca9d874e857b02140cb85c30a7215dc2b684bd1ca61b7402084790da6101a0d4c0dd046a08cc6d04085832e171c2e180bb097a0ee412e86830dce012c2e386e70a7214d429d85770ada220408b84072155007e15e80c9003e0e5c384401f857a4f8c1fb80c9057a1ac440088d3103e18d431e8d2f0e0e511c1e98169030a066c3e383f3003e08ac99380f70352084c34b808524ed06a6064884703520b9c1758ed8814f21e47d0401f801e007c0538931022d0f4eaa7959302f2171c40842bd903e0e8c3ef85f501921b5caa782bd0d82163432b83d30192092c360c6570746207c3ef85f501921b5caa782bd1dde3fd444b83f705a63ff232bc3a3103e1f7c2fa80c90dae553c15e8657111208cc76582d313f10af606482bd19b61b0232bc235019117d6064881f0746195c40f83a301922f843ef87cb0bae0b4434380ab0be922165528a39023e2aa22fac0c907ee17d417382ed1d950e6e5cf8235073622147874897846a3daa445c2350496401a444c58d1dfd22161cd818105a63c1243fc2331de51dee77b82331e2d04e63bd813890f309146cb4847908e092c70148479e0e091476b43bf848a0efa40fc3f726561f341d188f28ef7092c1198ef087eb0fd43e6877a8f1b465446987c709591dee1d187df07ee23ca1fac3f504d11d3e05880288063111c5c38031103d0e0e3a7813d07051dce302878e8ebb27d42f68509170107863d48088825340ec0f08fea80d715ec2bb853b00d503360948b2f019a2bda1bcc74f06f203ca2faceed04663c1a079c74f0f1a39741124039807203cc00885f4827b04f40078b6886871c241a1473d8eba47122cbc773270a09a2261c59126561cf2254c5970a6a167ca878dbd0ef6130c254947c8ce7077433943279a6a0c9a2d8c0130b61042e3dd810a901332343ef4295a79609a2146c3b905290a06140828c84b3004c1ff420f9112096200ec01d041d20160238f9c8db707ec36d426b92a609aa3efd35504cd06760ce874507811f6e1ea85ce8f3708dc769476583ba3aca35cc6b90ec90c5605a83148a8318742a04471840e11c2380c2070f3514de93185368647033c37b8322886b1c0421a477582360eeca698d3884e323dc138477182fa30d239ec0dd046608dc71746b5808e010476f4317879e1bdc18b87de8caf09b4386935480d701ac01444bf8176195c25f467f8cfe379c1268dd88cff09141248e2e8cd3433c4c88a488c13182462f41a5816a0694138460995ee065440445f981ce395a21ac4350cfe218a2f5c24d1e55030630884be800f030445080068b4317bc42988bb0c9a189422382ab0ce909ee6cf824f1c3d03064508e44803708dc060801b1de23bdc13d8e488a8f080455b44cf996a32c408f8b0487431ddc1ce4375899e1ad2148c98b07410a3e1ba828e84a70a44129453d9c6e38e42c4453386b20e7225cc2c104de0eb225bc151031912160f988b287cf10141f38b64880b141c28485ec87cf0f9c1f6947f0a2233e21f6c3e31d8d0f9e2f68cf728fe0f8e28884fd1a010a460b9829086df03a4766432586de0c921e6c0410e950f1e08f83a9853a30621c3c7f900ed0e0e5b084bc86831eec1cf8a0085fb188432681e30ce90ae615c824d0466404a15cd059046e4012147c38310190a1617e871f068108ee28285a082733c4411a9004821f1004083c8af12e9032e51e80cb15661fc43f685ed17aa2ac2065c7d704762a4451e8139050a032c0878106850b1f5c1cf816300160cac2fc4139950628f42ed88bd0272032c85287fb0bd908ee3fe80cb1479041e3fd81070bd9032e3eb823b07c6201c2f28fcf01960a9c05d40cb84760a9c3eb823b07c62ac440385e51f9e032c5419593020217cc09c853d2a6a184405e84bf14da1d34200817d0a8d032e90580cb054e2a84121c0bb0c22145211dcab11522047c30441398fae01dc553810f821e1f5c304807721ee2a42087c7d700ee28f429a87d700ee004c0878a8325c2176c1e385d3117a2d2454e8aab15422a5c2f08513090e10bc2cf854f270e12dc20890d30972)) (q (ReplayFast.packedGroup 6 0x63c42488bb281a10f418344eb803600ec0e884d904d2026c7a48fcb1fd6015c786884d108a18bc00d84e9031e418c2588463060f1404298403b803613647a48fcb00763fac02b81d31e1a21344228307031e418c2318c81011d0c1e00d83068077006c26c803d1f963b44a77906d087a118c31381e9281a418c46b803b108a0c1c84744e382e23e2a26fc363226d136600d8270898f10f4a9144b98dda096a250c33d019510ee00d81f303ce41b43768fca83f707ec7f541db8036076c0f98feb1a9641b2170c51512de439a151c01b05c241ca122c01b277209141258edc847308e4369867d0d621b3c0b5934b232a0a8c203c01b0b210a8e2bb86ab100a01ac295423982e24cac00d82a304721ab435586af0876177c0b584070c590a8e00d82390bbe19f43588615221616448ca42398da61abc33e86ab0d9e181411c8bcf0f1e0a8a242c01b0dae3dba151c16b02b6006c35786b10d5a0a8c24293bf2329121600d8688881f006c0ad855684734cac24286d30d9e1ab435786050cfa1ac4207892702d61e34151823901b9121600d86d30d9e1ab435786050cfa1ac420789271c523b6a21dc4e309be05ac26c440f8036177c2f0852709d61e3ca0343ed80363e521f1c01b15fe4cac836823720160f1604d80470e060ee6419958e8747006c4528d46859f006c1674225ab1e08921d0c01b0fa909be00d826e873f006c134809b0c5d0e362d1804509950dfe3828d56815712140554375887a47ca192c03d012e0c921b9c2011f4d08b6052822c86df129c1ba436b8d862d847b184bd01361c0a1b3c60f0c0e0ffc30943578ae64a5219bc01b09410c16142807680cb01942c442f586de398a170c24f1e390b7e3ab875f07810b76302886885a708cc74142b7812e17fa157c2331ed90aa6836871b20e10a66263824d0466406a13acc830ef50036006932b03c5003606481e30e1a006c006827502f100360f187fd1006032438687cd00360fdc0c2817916c2394c2aa82d1001a01044428569278a3d4a147cb89280213f42f641e387ea03241bf80c903c61ac400d9463288e029c40642758b9a17042e3837d102109be2c78270841f0bcc17a8fca83c7006c1348271013618bc06441bd837a1c7c38c907e837b078c83e41758082394a0b9c1bd14be302a0b6c6a70ec905767d78cf681e70fb41f185ec8037006c1dc40ab9d2607a4735403986aa0e8200dc7d10f9e03cc0ae839f02e605d480c8b8d02da103c00d895d05da0d9a00dcb610a8e0c1401c80ab049e006a055cb6101562f4c15b8ef91e623c9c72a8ee904ea16820b6cb8d02da02ac64a416d971a08dc5c182e106d505760b9826f0fa21f243e7815d06e6083c1248d211a1e0a3a0aec6c302ea05b4154815d0b9e0abc4c48d2084df0e7c113420f841e09bc81882dd1f2509be17a82df1ef1083e7ec8f6105c23ed20f1c71b210106865dc85b30cdd06062c989a1155505fe3b583c482df14d486140f3877205d4079816f03c61f3c0d08181049e1f441ab416f8fa205ba0bbc1630a3905be3e7826b02de03cc0bf82d302b905be07987cf02fe1f241cf86c302dd03ce1d1839f04de0ee42f1898901e60ee410781e3066e05da107c7d1053105de1dc826f0f9e05d41cf81770fa2083c1b3cb8301562dfa19bc17302ea0ee413787cf073e05dc3e8863b041e2574176881706cd05de2f189890fa203cc0bb406580ca4cdc26a843a84df0e7c19b87d107ba12e413783b903c62832137c7cf09720f7419b87d10e0e09bc3d28797077205dc43882b7a76a3c8411b8ef084df0cdc3e882b700262e9c1c683b902ee18ec20788290f1e073ca97895d04de133c2bc887b200628da383c3370fa2181430a82cb00220ee43338176866f0ee43e8820f07ba12e43f983368553057415482af85ea0aba14cc17504d505de1358177053108b6756822c85330a6452c432f8fd62a643bc4299865e243a0c0c29903011b5e36b8f7705de3eca36bc2d905ae3d7a36ac745221605e43e686e71066186c134862fa8b619fc30b43c5865646f2183c67f04d2516c446827085a7327417094c3049e3d8214cc2991e0a0b4c787429985da0b8477e41e384061f6201cc30703ea00e2055c235049e02aa0deca6314f60f1454a40aba03602ac0b98f6c81572d8480a862f05da0b848008ff70a8e3a0c05587d90072405c17c8307222a3f74447864d03c60e540de40ab83a2080c0fa90171fba111c32685a101560a6433a44918142025c13543718f9e20cc136428782c21244498416f82ee0a1c0b740b98ebe1d5c05c83c0851f0dc41b9828e8d830e9c54c83bc8c13099c415827087570b041d683ab15f6182234bceab116e3aa2011d0cd0045066e0cb819b04d11a467918f1f0e2e3c821e7c1f728790c8e1e783228d07222c43f4657808e21ca31ec3910726133a318c0b90ec118b68ca84ad18fd0d361a68cf68beb26fc0bc4331ab1e1b5cac9432d865a0cec19f832b16c50cb61968b7706622d722c6cfd728dd15ee5b68b728af340b468a40ab91ae22440558b868a4b41b441c9062857f0afc7b84407880e14946e082ef1ba5149616c82d71b75029e053824b1f41133645484cc89871adc3558268895302ec25e44079c2e376416e8dc4872f538c53e90ce864b016401440b3824e12a4a63406b80d602cc5b083b8822f) (q (ReplayFast.packedGroup 6 0x41c40a38731052e0a9c7b4408b803600c47a480e11e32051c01390711c5e38c4134809b06de022ca4786ea8117006c013907100623d240708f19028e09a404d836f1f96038c750814f0e6238bc718808b0a6210f4237846302e23b6c83690631f1607a420687c5048d022e00d80311e92038405d8f188063006c0139071028e053c39884d726da14bc24a843d02ae3f2c134827100621b2c06b86e30962075404541578036051c013907102ae035c3718ea104b63d320abc01b004e41c40a781470e624db426b813304da02ec15582a70bda340c2d78b1a829f083c0a3c01b20d203b478c80e7029e3d22099c01b004e41c406482ab028e1b8c136813320d2053e07795411d4104ce00d802720e2135c04b818527e61cc41fb8ea1019604cc81d4147803603241558297004e41c47a480e720d21cc40c485ed15e6047c3fe8c5a811713e4831403b830e032a018c01b0cba22e46af823c804f006c013803120d200ec37780ed01ce03bc15386b51e323d2475080970cae0164379814f0e760f9c0c38dad2545009e00d803120d2009c0768f18804f006c0189069004e039c7a44027803600ec12d900d04f21aa401890690e3a011c01386ef01163a840a3906d0e76192c0ab820103ee40ec7f5855f1a76217446a8883035642dc19f84f70cf1055ea9b80bb030e1d720a3cc4b0075022e00d819b0063006c0458ea101c63d2401881471fd500c600d808b1d4203a478c80e31e9200ec13f80310cae081c24a8aff0a4900c600d808b1d4226a4426916502ae00ec0748f19006213a4377825b201a08641b1818f035e2d4438a82a9040614040c68f0902e202ec1bd41af8036022c75080e31e92063c4d4884d22ca00ec0748f1904b6403410c83630d5209fc0ab803109d2009c159828b12d21f5c26083db0a02025c719818d06a205c405d90db0a51063e00d808b1d4226a44269165007603a478c825b201a08640139059031e0acc1d7828a831f006c274808b1d4226a482c8501036a1bbc01d80e91e32096c4269165201a08641b1815704fe038c7a48097008e00c45a887150552080c81d82ff17fe0c9c88b87bd100d055e00d808b1d42055c7f5827f01c63d240748f190062009c01d8b4d035e0acc80686a912d2130406c4157803600ec0458ea101d23c6402380e31e92546c10e4147803624dc660826c8063006c0c280c901163a84013803b07ee40ec0a3815701d23c6404b82070cae04cc831849501961ce428b906d01aa014c0184157855603220a3c01b0116063c750408b803600ec020808b01921bcc83681571e92061468f8feb07ee051c81d415780361bbc01d808b00b2053c492826c829f03240208197064a195c0a7947f1985053e0c292a28117006c01d8197011609b40a791390649053e00d808b201a00ec02080271e9202540a78feb03ee53bc1e8843d08c641b48318625281a23548a88823033d053e00d8f49201a1aa4013803b0c9e311c42b88531ece1bcc45d820120da40ec130837120e5022e00d803b0116096c78c87f701c23d22045c01b00760104379906d0c96022c10081f720763fac0a38f49029e41cc13088d5072a182c0fe905920560ddc0d1414f879a00ea0a3c01b0076187c42988bb04c21d2c839408b956e00ea013c01b03a200ec04580271d4207cc21d906d04b620fa013c01b0076009c7a481d1028e347c0478feb03ba41b423781fe828f00ec04581d1035e006c0d8903b02ae074401d808b008e051c7178e31201a053c83681dd13fe3faa0a7c01b036240ec0a78f8b02ae074401d808b008e051ca8c9073004e3d247178e310c761bb4238870112ee34b434e885920c610f479d41b1803607440f881ef03b241b47508df91fd5022e00d80271e92038478c40278036074401381db1d41009e00d81d100760164020808d036241b4237801b0076074401381b120da12e480682790dda0324377808a8363006c0e880412a6e07c4183408b83a233240d8873a804f00ec00d81d1008254dc02c808d0b5638bc718826d004e048c4ff8feb03ba312c836403b80363f2c01d81fb0116079c750805904e2006c0e88e2f1c623ad483681d703d613ac7f5430782a240ea045c01b060e3fac1388269007638bc71895411d4222340454307803600ec49b82708117006c13881fb1f9626a4324808a841f13a428042078962012443941fb803600ec1078ea1060e09c427181fb003600ec834820f1d420c1c138871d04d2081c7e5906d007a12447178e3104fe0544951843d0c2e2652103c20709c705446224307803600ec1078ea12076006c02c8fcb120e0ba40098f8b007e03dc01383250479083e00d819b81de41a20c7c0e31e9100ee00d8f490076038c7504133803604cc271408b803607b40c7906d0dfe418a01dc01b09b23f2c183803b00a601747f581d31e1a2134422839f031e418c2588463199e05c4839820f1f1500ee00d83070076136401e82691e923f2c39c906d0c9614540cd808a8a2b006c0f48627087a1484231940d10d63b9c831419b8036066c01e83d51f9607a4134809b00520ff47c58b7b006e1454922826f0daa34a228ac01b1c5e38c44218395188e3fac17484eb982640ea183c01b03fe3d2201dc01b1e9200ec0ffc0e720d100ee00d84d91f9613a401d81d109d607fc02e906d0c4e0e7c05d889520c6) (ReplayFast.packedGroup 6 0xea1c3c737088902de0068c288077113401d8387016d00ee3f7803a870f0a74619403b816e00ec5ad418d801a0f6201dc00d007604bc0c6403b816e0acc01d83870ff2032a1c3c7d7070e00ea10bc6110176486a0c6c03b0ff6063201dc0b70906085c3ff844d1642535c01d4483924602da01dc7ff0075113615980b7801a113405b87ed125102de00684831622113436780b7001a33c42268b110d9e33944c68c1c89070034588844d0d9e32a42418cf125c2174c0818ce48907003460e800d19522c4422686cf25d2036c45e87ef0bba1fb46318cee889b0034588818715121ffc67687fb19de1fc467887670392307210bc785042e56443654217801a1f5c40387850fde085c14e8aea842f120c22686cf11e21d3410b884089071134367811f16490c5e0678316889b1b3c69f8b2316d61b242268771117911360b189f7214a428c69984831a4904ee226813a8d9f30c4006829d19d517262e483a084f702d413d43c3801a0f0a365c29d181d1b260068ce7053a30ba24bc40d092e095a224c09503d213e21dfc7490e86164211fc557047e11241df8444859b058c166422f89b208bc0ab45eb8bd60bc4179824b1d851b0e006818c861b0c3417382f31efd0576006815d0a0e40a2087c74d021d0cb6006832c86b700341ad43f7824e048c16443b78ff242b21ccc1250731085e1c9821687070edc1dd8c5f023e5582008c01107061f3413643f3827e05e21ebc013002e003c9a383e083c7172c0bc40c987ae003600681e307ee03220c4d463029d032615f825302e200463e684d8801b0fcc0c48011001a03241a0822981361dcc114400d831200321b3c14d118604fc33041b18a5a06c200dc01b06cd111600d84448c5f006c317429980360a620d4c01b035117d600d85f484eb006c13a460980361822053c01b014d19fe00d867e8d07006c34140238036008a1e9c01b07a51ae600d8bd08987006c26141a5803606922cbc01b0b2d106e00d841a8d6b006c37342d180360b4209cc01b0271030e00d80c28573006c15c46ad80361f020a0c01b0281107e00d841e861b006c186410b8036042a0e2c01b03891aae00d89d28d3b006c4434689803621f2084c01b021119e600d88768cef006c43a466f80363ae2333c01b1e69197600d8f528c67006c77d463180363962313c01b1eb1187e00d8b528c37006c9004537803614da30ac01b0fc1184e00d90568c17006c98945eb803634ba1e4c01b079116ce00d86328b5f006c404426d803609b22d0c01b1189155e00d855684fb006c13e45918036351a2c7c01b0d7115d600d87548ad3006caa7455580361ba215fc01b057d151e00d91e08a57006ca23452780363742292c01b28b508fe00d823e852b006c14a451d80361f7a28ac01b0c350f8600d83e08a03006c77244f980363e5a27bc01b1bb513ae00d8df489c7006c6d044d3803637ca25cc01b1e2d12de00d8e2c895b006c7f4449180363f22238c01b20d511be00d8f128877006c7a14439803640d2206c01b1d350fd600d900687cf006c83043d180363f921e7c01b20bd0e6e00d8e268713006c832438180363a8a1bdc01b20dd0d1600d8f1a8687006c81e432780363fb2183c01b1bb10bfe00d8fcc85db006c7cf42eb803639b2172c01b1f710b7600d8e0085ab006c71542d3803638a2157c01b1ef90aa600d8e608547006c7c4428d8036361a145c01b1b1105e600d817884cf006c13342898036419a13bc01b1d3d09c600d903884d3006c7f3426180363c5212bc01b1c99091e00d8fc6847b006c74e4219803639da107c01b1ec9081e00d90368403006c6d741ff80363d1a0fec01b1e7107ee00d838883e7006c80741eb803640220eec01b1e79076e00d8fda83b3006c8054185803639fa025c01b1d15007e00d90328023003406481630662006c064801f0e1a4764729400d80360324006834307e900361fb80c90096006c0c288010ffa0fdc0648011003e003438686d30f9a186c115839a8023006c6298011072215d41a282ab19bd012e00d932b02e21e3c4198605045e0a640e982ed05e6076481d40118036009c1368011009620ec33341d38036074c01382371ed5076600d82371ff9075612682d283a7093415741b598d6047c57c41b182b606c400d81b5049e3c520dac2570bd506c6013824b1e5506be16e822e8357006c175419b8036093c78b404b8036004433386050e96012c1178299046e3ff416a8ff48097006c62982a305aa093c77f40118036003c0088047009609b4629822b0c2a0b2c1278f36831f1bd42f6414f80360a340ab87c71ba21f7c2c8814e82af006c134414f82d612b20a3c01b028e30047c34147828e3d7416c8fb0828f0bbc9b241338c06183c31840678872162403386628253006c0948fbd05ca3f1a094c01b05de3eb206bc01b074e0e041de40d1803656fc37340018c9a44b442780012489025600d81dd03a63f22045c01b11fd015e352864f0d924d6437c403184fe37ba013c01b00623d240708f1901ae02ec00d80311e92038478c808b01ae096c806809504ee051c0718ea1004e41c4723906d029e1cc40998e2f1c6214b429893e10982134c21e90630c4a055c7f580570c3e214441380d1096e04a4326828914a2235415986770f0a41441a641578cba347c1e791171ea9035e00d8133004e))))) (q (q (q (ReplayFast.packedGroup 6 0x17439b81e7110e18c41ab84b5083a098c2b8842f1ef501760b887ad00ba05443e6833680bf15dc29a881908e5017601e8241265901660ce80590be2054c3614059833a00f43d6805d012a0854056896d190e023ca5b801304aa061c02c8fbf0462017a02cc27d00761cdc394827100b20d2c1f4874880bf067401e80ad011a017c04781870f5a017404a816b1f7e1f7433580bb13ea0b4c17240ad833a01b43d6805d012a08540b8816b0152078427484b30e6e17cc231845b2696426c17284d30736101c183866b010a02b407842e5807a46540f7828f8f9a1f1c00992b70c3a030c1f8875483c305c40f0842f2ae211cc139c4b504031f344d841e18f5a017404a82010462067401e821504e612d405d8473080e155c2c1828f030e0782139c7ad00ba02541008231033a08540b58273030e470412084330b1a098c44042738f5a017404a8231042a05ac207815b015e0b4c44042318bbe178414782d4840310f402e87ad0e2a080427b84b712a213aa100c19d007a05c40b587ad040211cca3e85830aee10c431681e1232a0efc0a880130bf60cda100c19d02e205ac25a82e5134907be7aa81e0833b079c0ce81990c6211ec88f8f72833b079c3d6805d012a05c42cf8819088a13a439b81ef010a09cc3e68626833305c40b584b30e6e17cc19292c8816316ac361405d833208540ce803d00ba53bc8e08153028602c439b845b0fba4d2c13d83150a762154aa340b1842a067436d81710f5a02c4103824705d20a8a058c215033a01748e0814302a600f4a77817102d61eb40738201070a12d405d80b1180608c406a81fc870b01748e0803d29de0e1423985830aee35aa1c2c05d0332098c4d29547232a02e42a34201a82a08020cec19902e205ac0f3838509d203bc3188445051a0a2c04b8063096a01240ce438583ce022c0b8816b0f5a0e1439b81ef0542214a1c2c1990c62155c22282d505a6025c03180b50176067620e88190c7e46540148585086206742a341ef82e205ac25987370be619ac0f7832590320b963e6854683df12cc39b85f3269605c435f80a9213633a41c28b290f8e15b445f8edb113a11fc24e41e78076321c1c384450966247a082c733007a0414a9b408b8f5a022c33394410f4e079c0f781e505d5079e02581e705c908e611c88d2812b025422484ac820b52dc2d59415007a18d40828e812a8a1f1c1f99334820b52dc2d59415020a004c0918324910f0e1c22642718872081c2218270870f1ccc1c3488587020e24223837a87a308641e884470959111623b844500751a5e34b8ea69103055c2cb891890ff0f7c1a0480d8f762032436c4470075029e053851c905f1eec20d95a6814f14ac053886e882b429445f889d082a040420f44ff90821d5220fc4ff0396100c3a6841e87e704941ea84cb07e51de605d861109b11a4605d826c8b4b10bc01d4405a16a00ea1f2c5a500750c0e08e88bd118221b4417830305b2441a1b2c4051012144440840df8d22037c7a542fb9d2e3a24755838105f60d941f28778831f063c9298c428b1b169423942d79ce208f416b8e86801b00342c640d7801a035a0b9c00d02e520de0068836810b003404246c1801a1b022fac00d0be90eae00683aa8af700342bd434d801a0d3231ec00d0c7915e6006857890fb00347c844cf801a133a148c00d052119b6006866c81e7003407947dd801a1f721d6c00d07590b0600682c090f700348164563801a158a43cc00d134521de0068fc290eb00348014871801a22b2225c00d089521ae006901090d30034796485d801a2a6a42bc00d1c39214e0068b56885700342154851801a381a1dec00d0779213e006941e908f003447c4845801a25022d0c00d0b41210e0069116907f003453b483d801a32f2190c00d064120ee006942090730034887482b801a437a1aec00d06b920a60068b72904f003463e4825801a33f2411c00d19e5207e0068b12902f003467d4811801a33e2404c00d19ed201e00689d0900b00346824803801a340a400c00d1a0d1ff60068c208fef003454647f3801a2dba3f5c00d19591f860068b148fbf003468047d9801a32ba3eac00d1a111f460068d0c8f9f003455e47cb801a2dda3e4c00d15151f060068a928f7b00345474785801a2a523bdc00d19691de60068c608ee700346554771801a29ea3afc00d19610d8600683608eab003440343dd801a0f723a7c00d18191d2e0068c1e8e9300345a64743801a308a38bc00d18491c260068c268e0f00345ff4705801a298a381c00d16391c060068b188deb003458d46ed801a2c5a375c00d16091ba60068ae88dcf003458f46e3801a28da1efc00d07bd1b5e0068d1a8dab003463d46d1801a345a367c00d1a251b2e0068d0a8d9300346154683801a3462334c00d1a2917760068cb68b9b003465945b5801a31da2aec55d1e7d15ae2b584470d050d7e006835e833b067407f4059811a016433444ab8956171c2e085cd0b6a12d43688b61101a14722dac5b50b9f2d8426c45b582d612ae36f8b6109b22d8425585c50b7e22340a744ab896a12ac33f806b8a6a01ac8ac44ab896a12ac2e78b610a4913363fc816e8907057c0b19136847f08fc226c47700750f6e00689a307b60ae2191c7cd0e750596043803a819f0c8c2dc80cf0646059452985b5107a159426643d9979e) (ReplayFast.packedGroup 6 0x7860cd800d0789066e00681d8810b518c11f400d8ffe00041c981e10dbe1ccc39b8085001a518c2ab400d801a057423b93911031021636f81e100021cdc39987cd0db217ac0cd8245009a021421241e18dbe1ccc995873716c21ffc0cdc00108ee0a9c125800d03350776000803b22b63bd42b541db8b421d5434083fe83b313641368331044d075e2cf838a8373149c20387c70131068e3208ef511a63fcc13a419d8962152a042c7ff09d2000423b804d010a4e441c9815c83373c947288f2908ee21b20ccc5190075064636080f0830b2b14560811f170905b6334875f0f7a22642da413d827a097209cc86f01e20f7409c41538b5600ea098cf5101c23cba055c0ab03e222cc0f28e728233195432884e4822f111c119824d202904160b181fa81e303c41d682c081e331b409882c081bb10b401d409d8ba2495a00fd049003e0b6c80f408d813a0dba02cc09b0d1900264b789b302f10006004808d000212d431f8239190e20642cf853500261ccc02c87370f8e1f3420e89bd0afa0264279408f88f200ea000c001088a023431a808f011a0024078808d00120a3414580dc81e303bc16a82d301bb05ac3c6408f8e660232000c08d0012000425986350e6a08e2046c08d00122bfc5b08000811b0e7c00440558ad20e82016c3bd019204e2004c08d005a023c39b84af0012015432e85f300221f4c28e86b90f8e45cc361816910960b4415382ab0d950256a47882f0a55023e016865d04da02840088224805b1974016826d00f3068c19884d880ab03a4271402d811a00b415580550ff61fb403b86c280ab0a9c15585f30cd900be15382ab0da100b639b808c80131974046828d0516095c0a98235004e061435880a104560024268948e80131294a47400185560a5c1538709088a0004146828b0e6e009c11b888d03090006152844501c6000439b8027049208dc01680090cae33040ab40098a2e14849f68009007500b621d81ff07da07f42238867000b148401d4003856620da000c057011e1cdc001817102d6000435a84a70a4a0b3c33f87bb1db50006047800300ae1cdc0ab809b0c5e023c39887370006015c10685f3004e1c54002821904ee0bac1c0864d0d4a09fc000899511da2cf2002c027000a12b41bd84911352192408c4005804e001419386c709f100160ab809b004e001401681ed1092137445d82fd0b1e10f422381b7199e0e22016c27f05fd001602a8117005e0bfa001c08f0be6023c3988057000612c4290803b110a0f4424a87370e2a0014016828d05160614446825a805b009c35289a9109a2374004825b07c61884362400983b2111c1fa400580ae023c258852100760f44398888504fe18cc24a8737004e1c5410a82370f36025408b862b07cd000e02b8047011e1cdc01387310e2a219c06e843d01e2000c19384ad03b61a943198e790c42064c11b827902e2235446d88bb041e4544465881d10ca50eca2686f9056a002400287b3075e1804016876d118d000e03c86a7000501e607181d903e6077413f8873022d000e02a8237012e0dec10d855f0006206c1e18078812f08dc04b40f1843209dc0c28621046e05b206ec03b22b614a41e8888509821a943198e7b030a09fc63c8883046e34ea02bc08f0e6e009c398871509b2041406e80f100ad045e3528621061e17ba078c0e909720d1431086a51d61015e32e871504ee015c02780f10cee146c06c40f18a2e036202bc3810d4a1934310827f0322103424b80f107f2015c46f88e309ba18041ca889310ca1ebc0dc8835203a0ad2082c08f0e6e009c39881050076045c0a9c24f04ad045e39b80270336111c07485cf08dd0416013819b0c421c5421e85cf01ba193433a88d511ae0e5446e80f1052e17ba078c40d04ae1e1c1c040dd843203a428040ad87de136204bc6210ec9023e2228631011a012404b808f032e02b48ad85d72722167c661896a815b1114046932b004e1c5424a84ab04b6025407782690512045c0f54095843209dc08b8184811f18c40468097041a016439d8157011e1b8405d408f841a023402c81570c62500c26d808f051a0a2ca47408f81de4ff4169948e811b023407780e904c1023611e80ed04ad022ea9380d8810b175caa8854b0c8609ba01bc3790b6500be0eb8085005e00dc000886102e20aa438f8673056a265419f843d12da0aba042c64d03ae4dd202fc75500bb1ed41d0405982d605c402c87330c6a017402f80850f1a18d439987ad017602bc12f87cd0ff622044d893c70d3e34c408290d0810b1ccc29a8819011a021202fc0590e6601740b8816b00be3efc37f909b0fba021405a808b011b1f3430f408b8e663efc2599195051e1f1c99b801309961b0a02fc0590e6618d40b887ad0fba19ac05d805f13ea0a8c3e68d59136211c4042853f079d017e15882ad06ca19b412387a703ca081a02ec5df0bc64d2c3618077056208c202cc7ad00b201742ef85e109ee12dc16e81e904be1f74153873710521fcc27d82d480bb01640b5805d00be022c046808f0fba02ea047c7ad1a5607ac0ec82ed03d21d72046c4b31f7e11b422d8d2b01ba0b92045c05f00ba016404581e7011a02c40cc408d8c62111404b84b5009234a43ae825f03d5017e0b885f10be602340f3863106ae538c02f82b6811b061c8e0808f08661634ab8827280bb)) (q (ReplayFast.packedGroup 6 0x15c35b921300f1015e0088197009e191c03585d722b60ce401c936700b2142c0fa805b0016167cacb90b900fe114c0aa8d230c1a09b43ab90b903a210f400087c5220a17cc3aa952700ae124c49887250bea0b3443c869705ea0b640748f0080ff1cec182400b828a0ca4005407993360b7a005c7f10f6a1fbc2f1859f2b2e42e400083e10e4a26f4a5d843726da1f9c36081bd0cda16dc2f6800b02422d0c08f8cde80b7051419c81f526ce142c02c859f2b2e42e40cb800104b6016c0c3816b00fe178c3f787b52966021416f807906fe4e2c4de408588621df4331407f830e022c3aa405b8002096c0a2833903ea4d9c28580590eae167cacb81972976016c12c8079832e0b7c000825b0eae42e40c38315058e0d041d383df0fde0dfc3f4938b050a16dc2f68b49023e358202dc59f000210c4021831510fe0b1a02cc7cd26cd010e2f1877d0b1100f6323806b032e000401083a10b7e0d9c1ff40398222175a017c83f12610046008802f0bae456c0438338805f00440a4801102a20044021856100fa004c1f0802f218a0cda017c0010022010c2b0807d00260f8413d853b07aa050c18a845708ce118c043818718e247142a78757007218340178755107e3e140f782c7105614da017c187250200540ae82ad005d005609480151ebe0b8c151403980224714021856118e2004c000807d07c209ec29d846708c6021c0c3904d01720cb400a8183005f06142838ac4802b04a47c04011802a010c017854b0c86186c00883a12b1e17142df8039268e05c401e4039802a010c017854b0c86108c22b846700220e842df85c52b1e181c2c882c7006e1aaa017c011209a010c02c8039119e190c9278549116a115c01792210d8600643ad87570a6a00042ef805b02d601e489b873f0f020c6429b407986c20afa017c75b000202bc009807f00520f5401786c300f203fc228835f057d01e63e287f10eb61d5c29a80fb0b1201e4ad28d23242618341cb935e80f31d5c29a82c7006e0c741054039802a00441d0958f00f2450401c80c680f305c402cc0150022136201ec82104d500e600c83a2806f0c2c8d8402d800241e46f588b720f500564d784570086269400887cd002a004c000802d08d214d401788d90612114400e80af0f8e1822016c59f2326004c29a80010c3a19f41af835b00fe1f1c017823b01ea00a413d802c802b167c8c98535002a00bc12981411b8d00b68828266802b004c00084690a6a00bc46c8451015e1f1c882851c802341340218001032e191c03585d722b64f842cf80110cfa0084132825d0aea0dcc03f802d005e00dc36185e50f9a0054337803907d603b4073887d0e463afa01cc66f05ce04c201bc75b0b6100b60008021005a177c2f0815b1c3500b6000826505ee065c00ac3e108ba028c3e387da802300448ad84570086191c9f085d700d6413401683ef00fe1f14017875b0eae1efc000825b032e01b404c83d504f61b0c2f287f10ffe542c01b86b31eea0f0432c90f3002a03ec22580d707be157201bc285019621f414e8db91bc61dd462e402f8bbe1b0a016c0110bae05c49b3401184da456c2eb859f0086191c9f08197209a000468f83ef06e601fc1f088cf08ba008c1d0958f0142088c3da82f70b62112c006c3dd063d000600681d9001a0e7c008800d0fda0004379802f0742563c02c802d00720f6a017c3cd000100b600887fb0d850046008809b001a18bc1148011802200340ab83b90fde03c41ee82b8802300340ab80110f6a0dc41d04011801a055c1dc82a7055600bc2e6868300ee032c3b394e50de900360008175014e518c000800d02ea053a006c001007a34a40dc8175000300340008011005a00dc03c82390c6a18fc2f9808480f300dc0088001031100de008800102ae026c33f802d0bbe185a016c0110002003401b818928c608e431f8635005900de01b80010cfe055c29290bd0002055c292867f101a00de00080370f721f1c11740378022000400682cf1cca00dc0a78635047100de0088001001a3994293814f080e4adc024802d847e3efc0588ce88023000405384d88003066c0168079002217840cd87c70002106c1e94001805a004424385e10002066c0d4809502710046000802d0336065c00680370be600443aa852f00f2190436985050d86217c36e407984da0cc41b54037800200b40cd80370b8e170403c896e806f066c0168037083605e201bc7c7101500063da819b005a00441d080010e1a05e2000c7f100021fb40b1863c805b066c00680370c823bd446987c30d7206a43579195014a1fb43f88117005a001c5e7809f0d8603542d58b61106100b601b819b001a3bd435c81a90c82234c8ca80a50fe21f0c3578b410a5a13543f6811702c61b0c27a802c814b00dc0cd800d1dea1ae40d4864111a6465403cc163027100de0cd826d00f2066c00680070be600dc31d86470c8a169c02f40378336003400385f304da00dc2e580a50dc22d0201bc19b000e00342f98531036210bc2f081ab04da23f401b819b000e00342f98531032e1d540ed8b610b4d066e114932b10660a6400082f302e2074a08bc1dd034500360cd800d073e00340cd81e1077200040ea87ff0ff2079431d86470ace045c32282990c8e18ec000803b08ee075c274839107260bcc3af877b24861f620f2c78f0335) (q (ReplayFast.packedGroup 6 0xb43f791bd19ad05fe0d88b0d02fe2c22038c1ab00e206c417c91c5022209543a68c8503aa2c342c9876b2ad6060448080d5231a428c58341d5836200040d582f907662d2408f82b3199a00b43b487ef000e06340a341ab856604763fc802c80e306b40d882f90fde1fe422581d7023a01c40d58ce303aa1a820ebc29d14c10276482809d0e9a10040a141d5812206c400087f90fde338c40988c12146494466384e901aa12fa0e9c0bb1dc1073e3fa802c838b1fbc01641b981ce169407b41b185061d7a0d7c5a509c906b6159802c83570ed43b7832b0b2a0ccc5938303267d06a62d284e08347000427f40978e3e025a0cec0010a8100260908008813b162c04e419b8f720a1a0c4c0490339060e000877882eb0df41164167835e096a00dc00100350576000824281830004060415b800221020a1c0010d59050609084ba827700042f4413980020f2a05ec001017904c60008544803b000400e4129800219f2090c0010c2100860008020822f000430e4109887a14ba082c43d084103fe21e842681f310f4211403b88f600ea07bc473007503d623a803a81e7106401d40ef8a2600ea073c51b0075038e230803a81af118c01d40d5882200ea067c4550075032e229803a818f1a4c01d40c38d0a00ea05cc417007502c6209803a814f1a3c01d40a58d0200ea04fc68b0075026e235803a8133116401d409588be00ea03ec07d0075020e041803a8123167c01d408b886600ea043c431007501de2d4803a80730004061402d805a00e404380770196022c45e80910bca1a0c3fd86d10ece1c2443e800104860c5c401408b8d06032c08d80db011500b60c3802c812300042f6909724a22044274821701e5022e4c1870880ef01dc0458c8a80ef021c04580770196046c1dd833d29ae3e6c3fd85ed0b2a1ec409d408b8fe200b436140879b461bd2042c14907c101fe1c183b080f31a5401d406189e254aa02ec6f7019d0166000861100b900c628f803a805b00c42f3802d0da100c603b87ed1f3600b62f6811f0b6d00661c78598801b003407180e91d75003672780e11cb5002e00083ff0031001e00387fb00fd001e027800d0bae191c3d183ef0016456c2cf806b032e00441af80070b7600b40e2810b0b82059c220845126c100b60cb80010226087c218842910c611443989411114d001e003807e80330f2c1d040078032177c00685d7009e191c1f787a322b6167c0358197002217cc21489bd000e0ffc1f0807908b9006600885d722b6013c005800d0f460fbc0e88019000209943f894e30ffe177c2f2835f0b3e10f403581970a8602bc0d6858902be114c32d83dd075600b40778696803317cc1ab400d8016175c8ad859f0c8e01ac0cb800100b23b3c22a808507de1d5c3ad86930d0a07e41e583c104b220fc018825b00c2162404380190b963ab435e87e500190066008819722b6016404283ef0d2607e434280010bae1d5c1e5864707821d6c12c803104b6002c767845500c2167c035883f0b12021c3b186b31aae025404c82cb058e0cbc4218019011617941d582b310ae024200cc5e500324bc41d58f3f01c63a3204cc00104b60c7c691844b0fe2056c18f8fe11ffe40841809040812b175c8ad859f08aa01ac41f88470b11024642e886910d633fc43b408782c6182c5d088ee80c301ac41f864704b2026412d819707820744027845100c20424827810480c301ac41f8099009e065c228844b0b0e1a8c2eb915b0b3e05ac3598d570bfe03241de904720823cfc1498fde8063175c042875b22b601641f786930c8e065c0008685107e09643ab83cb1d9e013c035801104da001c8828113104200c403080f9005100c62eb80850eb6456c02c83ef0d26191c0cb80010d0a20fc02782590eae0f2c136811307821aec1b6806b220a208435b8ecf0d4607e40e884550016167c2c4800d0fae1f9c3bf844b07aa014c1de904720823f7c38e8030801b00349d1408580b23b3c005804f0c8e456c2eb8197002200049b383ef254e1a4c34283ff107e0e8433e826504ba0f2c0038085039e0fc43a38755010e05a449840878bca112c2e5860b0756063400f4085809e0fbc953915b0d26191c2eb81970d0a20fc1ff93670b3e01ac232809101ea00a403cc0a30fb501660cb86470bae013c8ad859f00b2002c0358011000201e446783ef0f9a1f141088087085211ec88f89bd05be16142be808504b602644b580951f4a026c39d86bd0b9611f4ad286c325e21794318887d071e2f9a04dc57d013502562cf847b0afa26f404a809b87aa1aca04ac73b050a022e2508870810b065c1f04079832e191c2eb804f22b6167c02c801100f20d5c04283a107fe197c1088628810b065c000867d00420fc42f9875480f3175c027864726ce065c8ad859f00b2002c008800100f200843e3883f010a021e2f9807e810b0004132859f032e10a423d8541086603dc01481611262028c003407f80161b0a03cc19707420ffc2cf842900b717cc361405980021d6c06187aa80731fc4361400b8022013c03585d722b600e402c93670b3e065c000800b02b227c42c081230052016c13d826c80b71f14882400b8022013c03585d722b6191c01c805b0016015e2e08178801700440cb804f0c8e01ac2eb915b067200e49b380590a1607d402d800b04da1d5c2cf95972172) (ReplayFast.packedGroup 6 0x1c84396802c80373a6402582f11cd5003e10e86030036018c069800f014216ba00dc0470c51005e09f86c2801b278c8cc875480131e943cb933500c9001600280f7001a1fe400b8121028217240048df0802f00140908013002e006c05e813100161ee49bb86470529005e00680050002005c07b80c1098e1a7200bc00d0002007c06380bb002d007e00687ef000a048400080bf003e1da4389401f801a001409083b701aa4a2200bc005024202b4060400d800a000405d812112de1ad425d85c90182131c006815307ca1b0a006c121000a000405d84bb0b92003400480c10c861d843a0896f0d6a01346ad8df1098e170c41f8589019e005c3f882e1017d005e0008121000a02ec4b786b5002612ec24585c90182131c2e1800d0012190c3b08741107e01346ad858901160102006c0050242000400980bb097603044b780090b8616f424485c90d6a0fec3cf8793009a131c0438d5b0b11001602d801703061914011804f003e0014006401f82a6168c07f40058026000405d818300460fbc03d84a30802005c322802f02c2145405081030296131c00280cb01c6007c461400d8026000405d818300460fbc03d8187009e01ac00b8645005e0484018872b00ae15a41f0959707e62f2c0ac8203007203540068517005a00f606483bd0e2206f2006c1090fde21e40c680d9001900e607f87610e820492018c013000202ec0c1802307de01ec2518401002e1914017854d098e03bc00280cb01c6052c461816927da007a011c0010176060c03580170c8a048400984a901a22b4c2de8487249217cc02d8255029a05241fe814b00461d043c9876080470e6409282110e72042200fc02f01de488c0188101005a000405d8017004613a409080130f8a007c3f689e30f26063c01e83fd043e064441e83dd007100f60e18e3f0226063443c803981be0bea00fc16f107e4414a478820802f00bc00b8183017a059c1f78142802f17cc09081310f7216fc2e280bd0c36172402c8013003600bc0118001017604ec2548401009a00e402187550a2e1ce426c8555007a002c0288821185a005c4d5865d071e007c0e082110652017c3ef86690e2e1024367405f86221f043c287f7250e1c1200fc35f089606340b6801f062205ca021c043238a1b0a021c013003604c43dc844f0ff200e409d81210b920004254804d017616fc2e2861b00b202f401780ff0c063abc0848821185a139c1eb85830a6500e609d81210b920004254804d0262016400980050302035406580b100be356c01c912480830ff4361402f82420004348402382ee001407780230e8a17cc0908001005e15b42b78573030201dc04880950ec244440a786cd008212f42e5882100de0ddc96c4041804605dc0178077012244440a7856f0ada1f140ba95c2805f000405d802f02421362017c1770046048400980f700d601047b184bd005e546406a80cb01ae170407e9111226e1cfc0408440808303dc03580230c8a05dc00280ef0e8a17cc00985bd0946122424583c1010e010c3f687930f3a1c3c2c4808f0cc6019c1fb804103ee0222021c7552222010c9ca855108a24c5a017c0230f8a05dc00285f302423d8c25e802f2a32038c06b91110f421d140908001002609b410886cd0d861ad41fe81bf262d01ae09085c300d612f20bbc1770906008a0bbc023000205dc26386b4805f1d6c01741778be6048400081770952121c0844177804600040bb85c30aaa13320bbc7310e721fe401187450242000400980bb01a212a40c18ad30bfa4c5c2de91110c8a492422e8b7902ed06c639884d70211008e0908022830301dc00287548047008c09d4083810601f40144125824a06020d6c4fd09d2143c0d782b305421ff2091c125024609ea01dc087007505ee257800682bb031c016411b969e141c5aa410f8e42140c286802d021e0a9c05d87ff1701043e3ff8828812f1a9c04b40bf850a1cec01640818eee233471f4071933e1694a9b808909c2170c3d4405180a21fec0388081017d03de00080ba80a30f0c02840bf8fe206c2038c071036202fc2ee877b00a21bac0788a4280e302fc3bd86eb0ffe00b42f285dd00a206543b9815d0fd610ac2648ca309fa4b3403888a90b72244c94540bf810206c43ff81ac810b03dc008803a810301442f283c280e3014408d831b02f61fac05f85a521dd01460eb8051030e06c2028c1d700a20764038407b810201ec0424103822205e2038c01300e2076c04ec001238a044412a85a321ea1d5c008815101761ad41f0910b00f60ce415f407182060ea4081809d023e4a3c0b282ad157501460eb81d900a217940818071036901460818051021e04048df83a8821f014408787510752040a087c051013a125409381030396054cacb81590652077204ec001013a0784090813b021e03420f0ccc5023e2c1a04ec101013a46fc662409d800202ec04e4051824e040c0ed91c50222168c06280510d361d34acb86290652060c0eec3c7161a2aec58390a30a0e276c460876711a22c3c1a381c483b7335408f8b0883b31fe401682b30207179437584cf03b21dcc3f6810283b3179426786eb0fda17744c6874e83af075c3b841d58ffe00b20d5c5ad1fdd0606045858882ff171c0bc4071835601c40bf81ab0362060466a92e505660714671418183620cd43b593930566)))) (q (q (ReplayFast.packedGroup 6 0x1b3a068c005038a047471180cf800a047c61f945918bd032e38186cf000a0d34a2c8578807b1c5401e400d8e2a0032064c7151f19031e38a852c805b06e40164051883e0142060c36301e102fe20a8050817b068c02840bb864600b2059c363032102c6059802c815b10d40164021804200b2055c71525c502860c58050803b0074028409b8216014204cc3630d55025e0898050812b19e4028409386c6158a047c3630589023629b805081131c5442840818c2a014203fc715057501ee1b1884e80df0d8c4c4406b8e2a18e2034c55900a1019eac7805080cb1c940284063932e014202fc49900a1016e3dd805080b31cc401640578e2a1c2a029c16300a1013e1b182c680971c543aa404986c60f72023c20509b101061f280f4807b14143298698806700cc01c403b936205e201bc037244a16243ca835e806b17cc007c03d0082003c06a80f30a6a00d401d80cb01ae025427480070802004c36191c5003e05143d08ac5030a0d748518049117e039c44e804701521362023c5d321aa011c561401f82221a6c091801e809314b42f088430b1100f6007804101aa001c01a809501ae032c071803b01721b0c8e281112b2e00f4081872502be03241de873f028d00f601e801302461a6a01ec01302460444acb8359015e471429a8157041a0124016852d007a178411081550cc21d041f887828093055c1ac816b0026048c19480af0222471429a80e701b2165c02483150fc61d5c3e281c307be24c40899349028d01268e2874d0a6a32141bb81370fde4fe41408049009654c403f883b10f5012e2bf8e3d1c7622dc29e40498dd22bd45788af700fe0e92023c11f16b20a743e540418082011c0578035000e163a023c007006a1362020c6430081010e00288ce808300d4003818909b100d601a863f095e05c410040358d8618fc02084af0f8e1f3401a85e1000e4714a7a95930c11010625780210a5900ee00780e301ae001c1288007001e025406b80cb01c607440558d7d0c460c4c0e340358a6a4d040bf400f801e00d401d80410066190c0ad4041800e1364392863f06e900ee0078007007600cc3028619052900ee00780070e6e136201cc1030d8500d60038688801f17cc00740338092074a018c049017603e2017c0051dc1008e061803a803f10fc1f0401b81ce00b2003c005000d005e46680d2801f00147c64003801e006c74b801f1d22000c74a871900131ce40164003803e3a442f98023001e007c74887350c6a36146c1801300061d54094812107e23e3404d8099002e1622001c00f003e3a4439a802d001212cc7c6807900050026011800f003e3a446c28d831c96038472b80170011008e09080231cbe003c00d8e97003e3a4439a802d05560a847c6852d01c61304747802f1cd60af41328e7d1c961aa40498031033e39d442c885b0c9e44f444180330dfa3a643eb879d0ea900c6007801f1d221cd46c28d8300d100be177804a8047007c2f98e90803f003c00d8e970e3a00b439985f9001e007c01181d11a963242011c0ed1c9617e449b8023003e012c74a824d001e006c74b871d005a03b4725820901761ffc2bd4023803e012c74a824d001e006c74b871d005a03b472585f9053a24dc10480bb0ffe046a00fc00f00363a5c74a86a50096093438e80ed1c9617e4023825b1cfa09e449b8e750c9e007c2af8d3b11be220c37d84f10bed007e007863b0815003e0078e9101da17e4725801f03a20a94055834904ca4fc405f401f801e008c74880ed1c9617e47498d850096360c00f8e95017e0934017803102ae02ec0b8940309b604dc15f40318096093412d8e7d012e24dc73a402f849a01240878213034e074a011ce911d263a3c221844c803f003c74880ed1c96012c00f80231cd5007e0078e9101da4cac725400f9d26007c0078737005a04f4155871b1cfa099474b8e4b02f6038404985f31d1e395c31284d7036214b424a8034801f007c749800f0be6074474a871f005a1884025824d0e623a5c325802f036e238c449913d0ce20fbc74783f913de392c12d954b1cfa3a640c981b2805f3a5438f802d0e623a5c352864b05361884025824d000a349c260939b0df5003e7498e950e3e00b4025824d001e0a7439885f31d2e192c35288b7036e237c46586fb09820014693400f9d26007c00782110be63a5438f802d0e623a5c025824d116e3a540188e4b04da330401740318e3e00b43988e970096093412d80bb1cfa349c13c84c1056a3c0c85b400f9d263a5438f802d003e003c3988030801f3a5438f802d0e623a5c01c800f1cfa09e43a4400f8e3e00b43988e970096093412d8e4b01c2395c3a4827f001e39d201cce95053a00e4725826d01c2395c050800f16aa2ae40698e75023e014c3394039853a1c7c01687311d2e1884025824d04b602ec73e8ebd11ae23aca068ec9216d007e0258e6b0426007c01184d880633a4c74a871f1b3a00b200fc0030e6e00b200dc01f003639ac025802382e20bbc72f401b8036007c025932b1d2a093412d8e7d0c76065c04686511b0a360c1ff948f1e8a0e84028913706d23a1200dce910e5a00b4390801b1d29007e72580231d2a09b4018801f1d2100c6328872f1abe00be0708e56804700bc0118e56805f038472540238e4e347472580ed1d21006e3e680ed1c96006c9958e95003f) (q (ReplayFast.packedGroup 6 0x41ea014c01100da167403a80730f9e008c3fd87030fae21d400985df020205c40b48025080202e402183ff074224c435f81290052199403087e1157e00ec01e80a31d8100a600b80212636227c013c0e909350096086811501ea0194045819b0051004600b87fb0b3a008401382d7002200948c740278ff6000401a806b004b52d43a68101004a21d438181350b36203c48180d8804b005c00fd051003602da00ec0170fa20c843764017801e00943fd8027003e007401687f100721d9c0298016804b1b0c00fc00f030e007c0198c7100ad007e0078187005a007c01c800f0fda015a00fc00f004a007c87e88bd02fa005a02ec15100c50136026805c80d7463ca5480050121018e002806280c30f940cc806080cb024416f918e80c7017c01a85a501b901862d28058801b31c400c4009801a0022002c0050192002202fc009000a031a02ec00501f1016e002810480b300140424011800a004202bc0050699014e0e4800880a313bc004404b800a2172023c5d90011011604480088083156c004403f898a002201ec6f1001100ee0028492807300144124033800a1a1a016c005103d009e0028816804b001440440218a12002200fc5110011007600287c880370a8400440198096002200bc0050e95003e15980088007000400480050a22142400787f1000a00242878509002e169400182b3100d000e00e801f2a82001400484e90a1e00641f280850036007402387cd0005007e00280090a1e13a400c83e5010a006c06180170352123400f81ae803b002400284e90a1e00641f280850036030c00b801d035206bc2468056803b0024002850f09d20064020800707ca021400d80c3002e00741ec84c3003f015c004401d8012001428784e900320f94042801b014e030c00b85df0b86123424783c101a623343a080028037001400484e90a1e0f9404281870ff6005c2ef80ab003601ac473807f007a046447a83d88037002428784e9003602d401f81e307b2194402b401b8012143c27480712a6e00f40d486370c6a172200bc005001213f428482b31045000e002800900321fec2848845030e000c15980050f92207ca8888168007001400484e90a1e0f9404287fb030e177c03381170006002c061865105220d8400b871d1c41005e00486510ca6016c99a801701f6413c16480950256034c0d640178012007400b81ac8007019c094811700a61fec0c385df0c1e14e4034805f08960d7c001874707be0202001c009000a019c08b80530a1e0f940c385df09d206742c480fb025a1ea44668041000600ec07580e502e23ada00cc009000a1424288800f90120a7c61d400981be00e40308019023a3d3c00281d5023a006401c8009071e003c0e280bd0e9a0ca42c9801b053a4674480918d0f21006e002859303aa047400c803900120e3c00781c5017a1d3459690a3118223441568024801f00e4004838f023a00640ea81c5003e02f4016874d0a0e428c45e88bf1182228c33d88d11e9e164c19f89db0f1646742b286651666035c59780cd09d9002608e80190072006c00f8f4f038a00b415685070042009c00081d5067e375410383a700120164007829d07920d0c21c8e11116d00b600288151655007e000801304aa168c02e809d0a1a03cc00f401b800a00b40a88329023a006401c81c5003600cc5958553167d00ce002802d02a2006c0e28329003200e48eb8b2d01823752016c01900720714016829d15dd00b6194811d003200e42c590a522ae230415688d1005a1d44012402d967e2b241a88b00804b0ca4a78919d16060d4456540198072004c0e2811d0032027400d829d019d006e00081d504aa003c8e287570222168c08e80c5038a004c02980650066011400f801b0266025c04d401b87be0d74011808c803300140ea811d007207141c18b49165200643a68025005a006c04c402d800a0cfc195832d1912324c0168c98804b001459480190e9a047405492e100360cfc19d80250d0e26346284025800a04748528905053a22fc0808c3f16b22274031805102a5006e002874d03aa04740e283831692009414e8c3f1892314415690cb03962d64377815d003602ea054c11d038a026614e811f18bd00b60e5810702a60574200802c8033075408e81c507062d240108001002602f41d092e100321edc194833f06560cec04c8d65194e2e640d380ad07fd018606f8039023a0754030829d000a07547114063800200840d2801303aa1b941f0827b00c60a740684061853a2bc201cc1d50072047406a403981c200e408e80b680bb075412a8111001e001c00a403981c2018401c805d2146263445e80db149a1b540e7882680bb001408e88168073001407080610026049c0718039102e073c1aa88250586017405888228073001403080e101c6095420085a3002607542e990a3131a22f445f80db113a4ba4029803901520114ab680b1100a073c40040e3838a038c4c6811d0dad038e0028687102e42940e788bd02fa2092070c11f00c300140ea8353103e1ba407085d30a0e22f445f88c1114619ec46881c5023a1b9c38180610a461d9c2c987e100a602f402d874d233a1e24194866501ae1bb412a81110b4600e41c6801102b1035e24f81cb01ad038600290a3103d037e0ea86c281b31c0c43a919c81af10040a9802c81ab1c040028809032a) (ReplayFast.packedGroup 4 0x1c0c38003001a1f5c0028011819603543b385930ba603049bc4005800e00940938355000a0954161873d005d001600b80070fae061c0018005000200340118011080600a4060907480531f5c024800c804f001c0c3800d10524b843e74025802e1f5c003818700060014000800d069e024c6388023080641d4008c0310021008e0c3800d0faa01043764021802e174c240803e803b045c3ac83a0802b0014202805e801b005c00380a1003a00043eb802100361c5c37490a30342414445e8707016e228c093800d0eee0d5402887430ffa02fc20280150a7604040d5817f015e020a003c017003a001c38287bd214622f40be86e2803b061c2f280070ff6012a00ac0a10e0e1d0c05b924100ee1d340338069228e029409c401180b6013431f864300a9001e1e180170ff6001c00e8011002e1fec00f4011905a1c0a003c5f3002e004403a807300da004c2ce87fb0042177c00a90510f96008c0038025080202e402183ff0742002c35f80291136009a014c5db238e01a436a4007802e0044036859d00ea01cc3fd801520a21f2c01180130a6a000401085df025e001a00ac017002201d4039806d0ff6004c2ce8535000200842ef812f0f9e008c01480078aa20314733800707fe1d5c16f8015090a442c41c80370d6602342d280b3008a))) (q (ReplayFast.packedGroup 3 0x17540098005003a16942f0800d0022024c1a78153000638d402c879d0f4e1e5c0528079013e002c00490411eaa0734013802b03be3fc200ec017000e1f5c0c3801918e2008c2ea80210049004600b8007000a004463880230baa008401285a50039008600b8007030e003402380210e0100960038187001a1f7c97087e0803b1f5c0068007000a004401283550eee049c0098153030e000c892801d0052162400a82d51c3601643ce82e71c8100a63bb812706aa14ec29c800b09be01ea012c777024e004c0a98187010e0294000805900c600540a4807d00de0c540bf4011802e001c0c38003001a1f5c0084005802e) (q (ReplayFast.packedGroup 2 0xd3c0c3801918e2008c0018035000a1e643cb879300c605241868612800b000c3eb8007030e00640088005001a002c04f80088017000c00387d7030e00640008011000a003402e839d00c61d4c0a481650376013c15f40098026061c3ce80a50016002429c808f0029000e00b80070fae061c00c8c710046) (ReplayFast.packedGroup 1 0x3c00087ed00050006000801b0d91000e00b801f00361ba2000c001000e003400880930fae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35126 : (runProg 6 (evenMask 217) (s35126,get4 s35126 0) p35126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u126 Z3305 126) 128),Z7593,(R u1 Z3 1)⟩,⟨Z1029,Z4632,Z1029,Z1029⟩,⟨Z1731,(R Z5523 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3606,Z7812,Z181⟩,⟨(R u24 Z1156 24),Z5007,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u45 Z1892 45),Z5676,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,Z6812,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨Z1371,(R Z5255 u79 79),Z1371,Z1371⟩,⟨Z2061,Z5769,Z2061,Z2061⟩,⟨Z2819,Z6984,Z2819,Z2819⟩⟩,⟨⟨(R Z749 u16 16),Z4358,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5392,Z1513,Z1513⟩,⟨(R u107 Z2237 107),Z5978,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),Z7251,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,Z7691,(R u65 Z29 65)⟩,⟨Z1077,Z4706,Z1077,Z1077⟩,⟨Z1778,(R Z5544 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5038,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨Z2680,Z6852,Z2680,Z2680⟩⟩,⟨⟨(R u43 Z531 43),Z4082,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,(R Z5281 u79 79),Z1408,Z1408⟩,⟨Z2087,Z5791,Z2087,Z2087⟩,⟨(R u24 Z2856 24),Z7012,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u26 Z894 26),Z4485,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u126 Z1560 126),(R Z5423 u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2271 107),Z6066,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3091 128),Z7415,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7742,(R u65 Z64 65)⟩,⟨Z1104,(R Z4936 u79 79),Z1104,Z1104⟩,⟨Z1841,(R Z5565 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6668,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3760,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1292,(R Z5200 u79 79),Z1292,Z1292⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨Z2737,Z6898,Z2737,Z2737⟩⟩,⟨⟨Z593,(R (R Z4200 u79 79) u87 87),Z593,Z593⟩,⟨(R u26 Z1427 26),(R Z5313 u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7131,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z971,Z4532,Z971,Z971⟩,⟨Z1585,Z5461,Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6190,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3150 109),Z7449,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7777,(R u65 Z125 65)⟩,⟨Z1138,(R Z4968 u87 87),Z1138,Z1138⟩,⟨Z1875,Z5653,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6755,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3811,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u26 Z1317 26),(R Z5219 u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2044,Z5749,Z2044,Z2044⟩,⟨(R u126 Z2775 126),Z6944,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4250 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1465 u90 90),Z5359,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2218 43),Z5847,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2996 u90 90),Z7198,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z998,Z4572,Z998,Z998⟩,⟨(R (R Z1624 u79 79) u87 87),Z5488,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6328,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,Z7525,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,Z7599,(R u1 Z14 1)⟩,⟨(R Z1036 u88 88),Z4656,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1749,(R Z5529 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3618,Z7837,(R Z188 u72 72)⟩,⟨Z1160,Z5012,Z1160,Z1160⟩,⟨(R u109 Z1924 109),Z5684,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,Z6836,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z486 78),Z3875,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1389,(R Z5262 u79 79),Z1389,Z1389⟩,⟨(R u8 Z2065 8),Z5774,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2834,Z6993,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4384 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1517,Z5398,Z1517,Z1517⟩,⟨(R u107 Z2241 107),Z5996,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3073 u64 64),Z7259,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,Z7699,(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),Z4718,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1782,(R Z5548 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6578,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R u24 Z1216 24),Z5044,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6859,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4100,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1413,(R Z5288 u79 79),Z1413,Z1413⟩,⟨(R Z2097 u72 72),Z5797,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2868 128),Z7022,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z925,Z4496,Z925,Z925⟩,⟨Z1573,(R Z5427 u87 87),Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z6094,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3098,Z7420,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z7746,(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),Z4949,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1856,(R Z5569 u87 87),Z1856,Z1856⟩,⟨Z2575,Z6718,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z3764,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1304 u90 90),(R Z5205 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2020,Z5732,Z2020,Z2020⟩,⟨Z2757,Z6907,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z602 80),(R Z4212 u79 79),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1432,Z5324,Z1432,Z1432⟩,⟨Z2195,Z5825,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7141,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z984 u87 87),Z4540,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1589,Z5466,Z1589,Z1589⟩,⟨(R u109 Z2325 109),Z6212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u126 Z3188 126) 128),Z7456,(R u128 (R u126 Z3188 126) 128),(R u128 (R u126 Z3188 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z7783,(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R Z4973 u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1879,Z5659,Z1879,Z1879⟩,⟨Z2645,Z6780,Z2645,Z2645⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3818,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u26 Z1321 26),(R (R Z5225 u79 79) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2049,Z5755,Z2049,Z2049⟩,⟨Z2779,Z6955,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4296,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1471,Z5368,Z1471,Z1471⟩,⟨(R u43 Z2224 43),Z5854,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3007 43),Z7217,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u24 Z1002 24),Z4580,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u24 Z1630 24),Z5494,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R Z2457 u16 16),Z6336,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3246 128),Z7534,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7603,(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),Z4676,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1768,(R Z5534 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6438,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3633,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,Z5017,Z1164,Z1164⟩,⟨(R u109 Z1936 109),Z5689,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2671,Z6842,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z498 78),Z3883,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1393,(R Z5268 u79 79),Z1393,Z1393⟩,⟨(R u8 Z2069 8),Z5779,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2838 u87 87),Z7001,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4404 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1524 26),Z5408,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2247 43),Z6012,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3078 u64 64),Z7279,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,Z7728,(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),(R (R Z4923 u79 79) u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u107 Z1818 107),(R Z5554 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3712,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5051,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1982,Z5712,Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z573,Z4108,Z573,Z573⟩,⟨(R u26 Z1417 26),(R Z5299 u79 79),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R Z2101 u72 72),Z5803,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2874 128),Z7027,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4500,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1577,Z5448,Z1577,Z1577⟩,⟨(R u45 Z2300 45),Z6138,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3119 45),Z7436,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z7757,Z87⟩,⟨Z1112,Z4956,Z1112,Z1112⟩,⟨Z1863,(R Z5574 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6725,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z326,Z3773,Z326,Z326⟩,⟨(R u26 Z1309 26),(R Z5211 u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2026,Z5738,Z2026,Z2026⟩,⟨Z2763,Z6915,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z608 80),(R Z4224 u79 79),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1447,(R Z5333 u87 87),Z1447,Z1447⟩,⟨(R Z2203 u110 110),Z5832,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u26 Z2962 26),Z7161,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z989,Z4558,Z989,Z989⟩,⟨Z1594,Z5470,Z1594,Z1594⟩,⟨(R u45 Z2330 45),Z6300,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z7463,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3575,Z7791,(R u8 Z152 8)⟩,⟨(R Z1147 u88 88),(R Z4978 u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1883,Z5664,Z1883,Z1883⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3829,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1325 26),(R (R Z5230 u79 79) u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u8 Z2053 8),Z5760,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2795,Z6963,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4330,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1494,Z5376,Z1494,Z1494⟩,⟨(R u107 Z2228 107),Z5861,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),Z7238,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u24 Z1007 24),Z4596,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u128 Z1658 128),Z5499,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6364,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7540,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7625,(R u65 Z25 65)⟩,⟨Z1064,Z4692,Z1064,Z1064⟩,⟨Z1772,(R Z5539 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1205 24),Z5026,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1965,Z5695,Z1965,Z1965⟩,⟨Z2676,Z6846,Z2676,Z2676⟩⟩,⟨⟨Z512,(R Z4056 u79 79),Z512,Z512⟩,⟨Z1398,(R Z5272 u79 79),Z1398,Z1398⟩,⟨Z2080,Z5785,Z2080,Z2080⟩,⟨(R u24 Z2844 24),Z7005,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4419 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 Z1549 126),Z5416,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2251 43),Z6044,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3085 128),Z7406,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7736,(R u1 Z44 1)⟩,⟨Z1100,(R Z4931 u79 79),Z1100,Z1100⟩,⟨(R u107 Z1830 107),(R Z5560 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6612,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨(R u26 Z1255 26),(R (R Z5194 u79 79) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1991 u110 110),Z5718,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2725 113),Z6892,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4190 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,(R Z5306 u79 79),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5810,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2883 128),Z7073,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z958,Z4514,Z958,Z958⟩,⟨Z1581,Z5454,Z1581,Z1581⟩,⟨(R u45 Z2311 45),Z6160,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7444,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7772,(R u65 Z115 65)⟩,⟨Z1126,Z4962,Z1126,Z1126⟩,⟨Z1869,(R Z5580 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z6739,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3795,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1313 26),(R Z5215 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2035,Z5743,Z2035,Z2035⟩,⟨(R u126 Z2771 126),Z6937,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z615,(R Z4236 u79 79),Z615,Z615⟩,⟨Z1459,(R Z5337 u87 87),Z1459,Z1459⟩,⟨(R u43 Z2212 43),Z5840,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2983 126),Z7192,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u24 Z994 24),Z4568,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1620 u87 87),Z5476,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6314,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3232 u64 64),Z7484,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3591,Z7804,Z165⟩,⟨(R u24 Z1152 24),Z4999,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1887,Z5668,Z1887,Z1887⟩,⟨Z2653,Z6800,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1360,(R Z5247 u79 79),Z1360,Z1360⟩,⟨Z2057,Z5764,Z2057,Z2057⟩,⟨Z2809,Z6967,Z2809,Z2809⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4345,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1506,Z5381,Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z5870,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z7244,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1019,Z4612,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5505,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6384,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7585,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u126 Z3306 126) 128),Z7595,(R u1 Z4 1)⟩,⟨Z1030,Z4636,Z1030,Z1030⟩,⟨Z1742,(R Z5526 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3613,Z7813,Z182⟩,⟨(R u24 Z1157 24),Z5008,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u45 Z1898 45),Z5679,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2663,Z6814,Z2663,Z2663⟩⟩,⟨⟨(R u26 Z462 26),Z3864,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1383,(R Z5257 u79 79),Z1383,Z1383⟩,⟨(R u8 Z2062 8),Z5770,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2821,Z6988,Z2821,Z2821⟩⟩,⟨⟨Z750,Z4360,Z750,Z750⟩,⟨Z1514,Z5393,Z1514,Z1514⟩,⟨(R u107 Z2238 107),Z5990,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3047,Z7253,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7693,(R u65 Z30 65)⟩,⟨Z1078,Z4708,Z1078,Z1078⟩,⟨Z1779,(R Z5545 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),Z5039,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1970,Z5702,Z1970,Z1970⟩,⟨Z2681,Z6853,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z4088,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,(R Z5282 u79 79),Z1409,Z1409⟩,⟨Z2089,Z5792,Z2089,Z2089⟩,⟨(R u24 Z2859 24),Z7013,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z906,Z4487,Z906,Z906⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5424 u87 87),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2272 107),Z6068,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3093,Z7417,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7743,(R u65 Z65 65)⟩,⟨Z1105,Z4937,Z1105,Z1105⟩,⟨Z1849,(R Z5566 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6694,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3761,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1293,(R Z5201 u79 79),Z1293,Z1293⟩,⟨Z2006,Z5726,Z2006,Z2006⟩,⟨Z2750,Z6902,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z596 80),(R Z4206 u79 79),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u26 Z1428 26),Z5317,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2177,Z5819,Z2177,Z2177⟩,⟨(R u113 Z2924 113),Z7138,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z972,Z4534,Z972,Z972⟩,⟨Z1586,Z5463,Z1586,Z1586⟩,⟨(R u109 Z2322 109),Z6196,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3151 109),Z7451,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7778,(R u65 Z126 65)⟩,⟨Z1139,(R Z4969 u87 87),Z1139,Z1139⟩,⟨Z1876,Z5656,Z1876,Z1876⟩,⟨Z2626,Z6756,Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3813,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u26 Z1318 26),(R Z5221 u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2046,Z5751,Z2046,Z2046⟩,⟨Z2776,Z6946,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4252 u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5360,Z1466,Z1466⟩,⟨(R u43 Z2221 43),Z5849,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2999,Z7200,Z2999,Z2999⟩⟩,⟨⟨Z999,Z4574,Z999,Z999⟩,⟨Z1625,Z5489,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6330,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 Z3238 128),Z7526,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z7600,(R u1 Z18 1)⟩,⟨(R Z1037 u88 88),Z4660,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1754,(R Z5531 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3619,Z7843,(R Z189 u72 72)⟩,⟨Z1161,Z5013,Z1161,Z1161⟩,⟨(R u109 Z1925 109),Z5686,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,Z6839,Z2668,Z2668⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨Z1390,(R Z5264 u79 79),Z1390,Z1390⟩,⟨Z2066,Z5775,Z2066,Z2066⟩,⟨(R Z2835 u87 87),Z6995,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4392 u87 87),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1518,Z5399,Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z6006,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u64 64),Z7261,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3432,Z7701,Z35⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1784,(R Z5550 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6580,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3688,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5047,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1976,Z5709,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6860,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4102,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1414 26),(R Z5289 u79 79),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2098 u72 72),Z5798,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,Z7023,Z2869,Z2869⟩⟩,⟨⟨(R Z930 u90 90),Z4497,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1574,(R Z5428 u87 87),Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z6118,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3102,Z7421,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7748,(R u65 Z69 65)⟩,⟨(R u24 Z1109 24),(R Z4952 u87 87),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1858,(R Z5571 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6721,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3765,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1305 u90 90),(R Z5207 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2021,Z5734,Z2021,Z2021⟩,⟨(R Z2758 u62 62),Z6908,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4214 u79 79),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1433,Z5326,Z1433,Z1433⟩,⟨Z2197,Z5827,Z2197,Z2197⟩,⟨Z2942,Z7149,Z2942,Z2942⟩⟩,⟨⟨(R Z985 u87 87),Z4544,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1590,Z5467,Z1590,Z1590⟩,⟨(R u109 Z2326 109),Z6218,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3189 126),Z7457,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z7785,Z139⟩,⟨(R Z1144 u88 88),(R Z4974 u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1880,Z5660,Z1880,Z1880⟩,⟨Z2646,Z6783,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z366 8),Z3820,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1322 26),(R (R Z5226 u79 79) u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2050,Z5756,Z2050,Z2050⟩,⟨(R u126 Z2780 126),Z6960,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4312,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1477,Z5372,Z1477,Z1477⟩,⟨(R u43 Z2225 43),Z5856,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),Z7218,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1004,Z4586,Z1004,Z1004⟩,⟨(R u24 Z1636 24),Z5495,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6342,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,Z7535,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7608,(R u65 Z22 65)⟩,⟨(R Z1041 u88 88),Z4678,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1769,(R Z5536 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5018,Z1167,Z1167⟩,⟨Z1939,Z5690,Z1939,Z1939⟩,⟨Z2673,Z6843,Z2673,Z2673⟩⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,⟨Z1394,(R Z5269 u79 79),Z1394,Z1394⟩,⟨Z2076,Z5780,Z2076,Z2076⟩,⟨(R Z2839 u87 87),Z7002,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4408 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1530 26),Z5409,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2248 43),Z6018,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 Z3079 128),Z7288,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7733,(R u1 Z41 1)⟩,⟨(R u24 Z1097 24),(R Z4925 u79 79),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u107 Z1819 107),(R Z5555 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6594,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3715,Z283,Z283⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5053,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1985,Z5713,Z1985,Z1985⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z579,Z4110,Z579,Z579⟩,⟨Z1419,(R Z5302 u79 79),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5804,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),Z7032,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4509,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1578,Z5450,Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z6140,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z7438,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7759,Z88⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨Z1864,(R Z5576 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3774,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1310 26),(R Z5212 u79 79),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2028,Z5739,Z2028,Z2028⟩,⟨(R u126 Z2768 126),Z6933,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4228 u79 79),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1448,(R Z5334 u87 87),Z1448,Z1448⟩,⟨(R Z2204 u110 110),Z5834,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z2973 126),Z7164,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u24 Z990 24),Z4560,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1599,Z5472,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z6306,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3202 126),Z7464,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3578,Z7792,(R u8 Z158 8)⟩,⟨(R u24 Z1149 24),Z4992,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1884,Z5665,Z1884,Z1884⟩,⟨Z2650,Z6788,Z2650,Z2650⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R u26 Z1326 26),(R (R Z5231 u79 79) u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2054,Z5761,Z2054,Z2054⟩,⟨Z2796,Z6964,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4331,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1497,Z5377,Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z5863,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),Z7239,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u24 Z1008 24),Z4604,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5500,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6366,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7578,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7628,(R u65 Z26 65)⟩,⟨Z1065,Z4696,Z1065,Z1065⟩,⟨Z1774,(R Z5541 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6548,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5031,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨Z2677,Z6849,Z2677,Z2677⟩⟩,⟨⟨(R u43 Z519 43),(R Z4068 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1399,(R Z5273 u79 79),Z1399,Z1399⟩,⟨Z2081,Z5787,Z2081,Z2081⟩,⟨(R u24 Z2847 24),Z7006,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4420 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5419 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2252 43),Z6050,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3087,Z7412,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7737,(R u1 Z45 1)⟩,⟨Z1101,(R Z4932 u79 79),Z1101,Z1101⟩,⟨Z1833,(R Z5561 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6616,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3756,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1258 26),(R Z5197 u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1993 u110 110),Z5720,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u113 Z2726 113),Z6893,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4194 u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1424 26),(R Z5307 u79 79),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5811,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2889 u88 88),Z7086,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z959,Z4516,Z959,Z959⟩,⟨Z1582,Z5458,Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6174,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7445,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,Z7773,(R u65 Z116 65)⟩,⟨Z1127,Z4963,Z1127,Z1127⟩,⟨Z1870,(R Z5581 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6740,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3799,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1314 26),(R Z5216 u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2038,Z5744,Z2038,Z2038⟩,⟨Z2772,Z6938,Z2772,Z2772⟩⟩,⟨⟨Z618,(R Z4238 u79 79),Z618,Z618⟩,⟨(R Z1460 u90 90),(R Z5339 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2213 43),Z5842,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2984 126),Z7193,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u24 Z995 24),Z4569,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1621 u79 79),Z5478,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6316,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),Z7492,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z7805,Z175⟩,⟨(R u24 Z1153 24),Z5002,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1888,Z5669,Z1888,Z1888⟩,⟨Z2654,Z6801,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R Z5248 u79 79),Z1361,Z1361⟩,⟨(R u8 Z2058 8),Z5765,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2810,Z6969,Z2810,Z2810⟩⟩,⟨⟨(R Z746 u16 16),Z4347,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1507,Z5385,Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z5970,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z7246,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1023,Z4620,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5507,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2498 49),Z6406,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7586,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3308 128),Z7597,(R u1 Z8 1)⟩,⟨Z1031,Z4640,Z1031,Z1031⟩,⟨Z1746,(R Z5527 u87 87),Z1746,Z1746⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z183,Z3614,Z7833,Z183⟩,⟨(R u24 Z1158 24),Z5009,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1899 45),Z5681,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,Z6829,Z2664,Z2664⟩⟩,⟨⟨(R u26 Z469 26),Z3866,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1387,(R Z5258 u79 79),Z1387,Z1387⟩,⟨Z2063,Z5771,Z2063,Z2063⟩,⟨Z2827,Z6990,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4378 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1515,Z5394,Z1515,Z1515⟩,⟨(R u107 Z2239 107),Z5992,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,Z7255,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7695,(R u65 Z31 65)⟩,⟨(R Z1089 u87 87),Z4710,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1780,(R Z5546 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z6572,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5042,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1972,Z5704,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6857,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4092,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1410,(R Z5284 u79 79),Z1410,Z1410⟩,⟨Z2092,Z5793,Z2092,Z2092⟩,⟨(R Z2861 u64 64),Z7016,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z921,Z4488,Z921,Z921⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5425 u87 87),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2273 107),Z6086,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3095 128),Z7418,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7744,(R u65 Z66 65)⟩,⟨(R u24 Z1106 24),Z4942,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1850,(R Z5567 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6713,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3762,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1301 u90 90),(R Z5203 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2017,Z5729,Z2017,Z2017⟩,⟨(R Z2755 u62 62),Z6904,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4208 u79 79),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u26 Z1429 26),Z5322,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2178,Z5823,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7139,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z982,Z4536,Z982,Z982⟩,⟨Z1587,Z5464,Z1587,Z1587⟩,⟨(R u109 Z2323 109),Z6198,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7453,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7779,(R u65 Z127 65)⟩,⟨Z1140,(R Z4970 u87 87),Z1140,Z1140⟩,⟨Z1877,Z5657,Z1877,Z1877⟩,⟨Z2628,Z6758,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z360 8),Z3816,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1319 26),(R (R Z5223 u79 79) u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2047,Z5753,Z2047,Z2047⟩,⟨(R u126 Z2777 126),Z6950,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4292,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,Z5363,Z1467,Z1467⟩,⟨(R u43 Z2222 43),Z5851,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3002 43),Z7206,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u24 Z1000 24),Z4576,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1626,Z5491,Z1626,Z1626⟩,⟨Z2435,Z6332,Z2435,Z2435⟩,⟨(R u128 Z3242 128),Z7532,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7601,(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),Z4664,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1755,(R Z5532 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3620,Z7844,(R Z190 u72 72)⟩,⟨Z1162,Z5014,Z1162,Z1162⟩,⟨(R u109 Z1930 109),Z5687,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,Z6840,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z492 78),Z3881,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1391,(R Z5265 u79 79),Z1391,Z1391⟩,⟨(R u8 Z2067 8),Z5776,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2836 u87 87),Z6997,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R Z4396 u87 87),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1519,Z5403,Z1519,Z1519⟩,⟨(R u43 Z2245 43),Z6008,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3075 u64 64),Z7263,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,Z7703,(R u1 Z37 1)⟩,⟨(R Z1094 u87 87),Z4728,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5551 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3707,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5048,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1979,Z5710,Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z6863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4104,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u26 Z1415 26),(R Z5291 u79 79),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R Z2099 u72 72),Z5799,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2871 128),Z7024,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z931 u90 90),Z4498,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,(R Z5430 u87 87),Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z6120,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,Z7434,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7754,(R u65 Z70 65)⟩,⟨(R u24 Z1110 24),Z4954,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1859,(R Z5572 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6722,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3767,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1306,(R (R Z5208 u79 79) u87 87),Z1306,Z1306⟩,⟨Z2022,Z5735,Z2022,Z2022⟩,⟨(R Z2760 u62 62),Z6909,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4216 u79 79),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1444,(R Z5330 u87 87),Z1444,Z1444⟩,⟨Z2201,Z5828,Z2201,Z2201⟩,⟨Z2946,Z7158,Z2946,Z2946⟩⟩,⟨⟨Z986,Z4550,Z986,Z986⟩,⟨Z1591,Z5468,Z1591,Z1591⟩,⟨(R u109 Z2327 109),Z6296,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7458,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7787,Z141⟩,⟨(R Z1145 u88 88),(R Z4975 u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1881,Z5662,Z1881,Z1881⟩,⟨Z2647,Z6784,Z2647,Z2647⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3821,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u26 Z1323 26),(R (R Z5227 u79 79) u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2051,Z5757,Z2051,Z2051⟩,⟨Z2783,Z6961,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4316 u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1489,Z5374,Z1489,Z1489⟩,⟨(R u107 Z2226 107),Z5857,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3011 43),Z7223,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1005,Z4588,Z1005,Z1005⟩,⟨(R (R Z1648 u16 16) u64 64),Z5496,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6344,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7536,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7614,(R u65 Z23 65)⟩,⟨Z1042,Z4680,Z1042,Z1042⟩,⟨Z1770,(R Z5537 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6442,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,Z5020,Z1168,Z1168⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨Z2674,Z6844,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z503 78),Z3885,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1395,(R Z5270 u79 79),Z1395,Z1395⟩,⟨Z2077,Z5782,Z2077,Z2077⟩,⟨Z2840,Z7003,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4412 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5411,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2249 43),Z6034,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3082,Z7401,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7734,(R u1 Z42 1)⟩,⟨(R u24 Z1098 24),(R Z4926 u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u107 Z1827 107),(R Z5556 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6606,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3716,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 Z1223 24),Z5055,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1988,Z5714,Z1988,Z1988⟩,⟨(R u113 Z2719 113),Z6872,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4112,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1420,(R Z5303 u79 79),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5806,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z7042,Z2878,Z2878⟩⟩,⟨⟨Z936,Z4511,Z936,Z936⟩,⟨Z1579,Z5451,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6148,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7440,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,Z7764,(R u1 Z91 1)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨Z1866,(R Z5577 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6727,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3793,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1311 26),(R Z5213 u79 79),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2029,Z5740,Z2029,Z2029⟩,⟨(R u126 Z2769 126),Z6935,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4230 u79 79),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1449,(R Z5335 u87 87),Z1449,Z1449⟩,⟨(R Z2206 u110 110),Z5836,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2975,Z7189,Z2975,Z2975⟩⟩,⟨⟨Z992,Z4564,Z992,Z992⟩,⟨Z1611,Z5474,Z1611,Z1611⟩,⟨(R u45 Z2334 45),Z6308,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7466,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3579,Z7797,(R u8 Z159 8)⟩,⟨(R u24 Z1150 24),Z4997,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1885,Z5666,Z1885,Z1885⟩,⟨Z2651,Z6796,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),(R (R Z5232 u79 79) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2055,Z5762,Z2055,Z2055⟩,⟨Z2797,Z6965,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4332,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,⟨(R u107 Z2230 107),Z5865,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z7240,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1017,Z4608,Z1017,Z1017⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5502,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2490 49),Z6368,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3295 128),Z7579,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z7688,(R u65 Z27 65)⟩,⟨Z1067,Z4698,Z1067,Z1067⟩,⟨Z1775,(R Z5542 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5032,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1967,Z5698,Z1967,Z1967⟩,⟨Z2678,Z6850,Z2678,Z2678⟩⟩,⟨⟨(R u43 Z522 43),Z4076,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1401,(R Z5274 u79 79),Z1401,Z1401⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨(R u24 Z2850 24),Z7007,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 Z1554 126),(R Z5420 u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2269 107),Z6052,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3089 128),Z7413,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7738,(R u65 Z62 65)⟩,⟨Z1102,(R Z4933 u79 79),Z1102,Z1102⟩,⟨Z1837,(R Z5562 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6620,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3758,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1261 26),(R Z5198 u79 79),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z1994 u110 110),Z5721,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2731,Z6895,Z2731,Z2731⟩⟩,⟨⟨(R Z591 u16 16),(R Z4196 u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1425 26),(R Z5309 u79 79),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2155,Z5813,Z2155,Z2155⟩,⟨Z2893,Z7098,Z2893,Z2893⟩⟩,⟨⟨Z960,Z4520,Z960,Z960⟩,⟨Z1583,Z5459,Z1583,Z1583⟩,⟨(R u109 Z2319 109),Z6176,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),Z7447,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7774,(R u65 Z117 65)⟩,⟨Z1128,Z4965,Z1128,Z1128⟩,⟨Z1873,(R Z5583 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6742,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3800,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1315 26),(R Z5217 u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2041,Z5746,Z2041,Z2041⟩,⟨Z2773,Z6940,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z634 45),(R Z4240 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1461 u90 90),Z5353,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2214 43),Z5843,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2986,Z7194,Z2986,Z2986⟩⟩,⟨⟨(R u24 Z996 24),Z4570,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1622 u79 79) u87 87),Z5483,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6320,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),Z7497,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3596,Z7808,Z176⟩,⟨(R u24 Z1154 24),Z5003,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1889,Z5671,Z1889,Z1889⟩,⟨Z2660,Z6808,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,(R Z5253 u79 79),Z1362,Z1362⟩,⟨(R u8 Z2059 8),Z5767,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2813,Z6982,Z2813,Z2813⟩⟩,⟨⟨(R Z747 u16 16),Z4350,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,Z5386,Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),Z7248,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1024,Z4624,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6410,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7588,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3315 128),Z7598,(R u1 Z11 1)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨Z1748,(R Z5528 u87 87),Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z187,Z3616,Z7834,Z187⟩,⟨Z1159,Z5011,Z1159,Z1159⟩,⟨(R u109 Z1918 109),Z5683,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨(R u26 Z475 26),Z3868,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,(R Z5260 u79 79),Z1388,Z1388⟩,⟨(R u8 Z2064 8),Z5773,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2830,Z6992,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4380 u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1516,Z5396,Z1516,Z1516⟩,⟨(R u107 Z2240 107),Z5994,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,Z7257,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7697,(R u65 Z32 65)⟩,⟨(R Z1090 u87 87),Z4712,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1781,(R Z5547 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5043,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1973,Z5706,Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z6858,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4096,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1411,(R Z5286 u79 79),Z1411,Z1411⟩,⟨Z2096,Z5795,Z2096,Z2096⟩,⟨Z2867,Z7018,Z2867,Z2867⟩⟩,⟨⟨Z922,Z4494,Z922,Z922⟩,⟨Z1572,(R Z5426 u87 87),Z1572,Z1572⟩,⟨(R u107 Z2274 107),Z6090,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u128 Z3096 128),Z7419,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7745,(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),Z4947,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R Z5568 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6717,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3763,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1302 u90 90),(R Z5204 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2018,Z5731,Z2018,Z2018⟩,⟨(R Z2756 u62 62),Z6906,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z599,(R Z4210 u79 79),Z599,Z599⟩,⟨Z1431,Z5323,Z1431,Z1431⟩,⟨Z2179,Z5824,Z2179,Z2179⟩,⟨(R u113 Z2934 113),Z7140,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z983 u87 87),Z4538,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1588,Z5465,Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z6200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7455,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7782,(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z4972 u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1878,Z5658,Z1878,Z1878⟩,⟨Z2639,Z6779,Z2639,Z2639⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3817,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 Z1320 26),(R (R Z5224 u79 79) u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u126 Z2778 126),Z6954,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4294,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,Z5365,Z1468,Z1468⟩,⟨(R u43 Z2223 43),Z5853,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),Z7216,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u24 Z1001 24),Z4578,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u24 Z1627 24),Z5493,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2456 u64 64),Z6334,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3244 128),Z7533,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7602,(R u65 Z20 65)⟩,⟨Z1039,Z4672,Z1039,Z1039⟩,⟨Z1756,(R Z5533 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3632,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1163,Z5016,Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z5688,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,Z6841,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z496 78),Z3882,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1392,(R Z5267 u79 79),Z1392,Z1392⟩,⟨(R u8 Z2068 8),Z5778,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2837 u87 87),Z6999,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4402 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1520 26),Z5404,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2246 43),Z6010,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),Z7270,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z7708,(R u1 Z38 1)⟩,⟨Z1095,(R Z4922 u79 79),Z1095,Z1095⟩,⟨(R u107 Z1815 107),(R Z5552 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3708,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u24 Z1219 24),Z5050,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1981,Z5711,Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,⟨(R u26 Z1416 26),(R Z5297 u79 79),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R Z2100 u72 72),Z5802,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,Z7025,Z2872,Z2872⟩⟩,⟨⟨Z932,Z4499,Z932,Z932⟩,⟨Z1576,Z5444,Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6136,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3117 45),Z7435,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,Z7755,(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z4955,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,(R Z5573 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6723,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨(R u26 Z1308 26),(R Z5210 u79 79),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2025,Z5737,Z2025,Z2025⟩,⟨(R u126 Z2762 126),Z6913,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z605,(R Z4220 u79 79),Z605,Z605⟩,⟨Z1445,(R Z5332 u87 87),Z1445,Z1445⟩,⟨(R Z2202 u110 110),Z5831,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2950 26),Z7160,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z988 u87 87),Z4552,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1592,Z5469,Z1592,Z1592⟩,⟨(R (R u109 Z2328 109) u110 110),Z6298,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7459,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3574,Z7788,(R u8 Z146 8)⟩,⟨Z1146,(R Z4976 u87 87),Z1146,Z1146⟩,⟨Z1882,Z5663,Z1882,Z1882⟩,⟨Z2648,Z6785,Z2648,Z2648⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3825,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u26 Z1324 26),(R (R Z5229 u79 79) u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2052,Z5758,Z2052,Z2052⟩,⟨Z2787,Z6962,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z703 78),Z4329,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1493,Z5375,Z1493,Z1493⟩,⟨(R u107 Z2227 107),Z5859,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z7225,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u24 Z1006 24),Z4592,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u80 Z1657 80),Z5498,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6350,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7537,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,Z7623,(R u65 Z24 65)⟩,⟨Z1063,Z4684,Z1063,Z1063⟩,⟨Z1771,(R Z5538 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6498,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5025,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1962,Z5694,Z1962,Z1962⟩,⟨Z2675,Z6845,Z2675,Z2675⟩⟩,⟨⟨(R Z509 u90 90),Z3886,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1397,(R Z5271 u79 79),Z1397,Z1397⟩,⟨Z2078,Z5783,Z2078,Z2078⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4417 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1548 78),Z5414,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2250 43),Z6042,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 Z3083 128),Z7402,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7735,(R u1 Z43 1)⟩,⟨(R u24 Z1099 24),(R Z4927 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u107 Z1828 107),(R Z5558 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6610,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3733,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1254,(R Z5193 u79 79),Z1254,Z1254⟩,⟨(R Z1990 u110 110),Z5716,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2720 113),Z6891,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4120,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1422,(R Z5304 u79 79),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5807,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2880 128),Z7044,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z957,Z4512,Z957,Z957⟩,⟨Z1580,Z5453,Z1580,Z1580⟩,⟨(R u45 Z2310 45),Z6158,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7442,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z7769,(R u1 Z100 1)⟩,⟨Z1115,Z4961,Z1115,Z1115⟩,⟨Z1867,(R Z5578 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6738,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3794,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),(R Z5214 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2032,Z5742,Z2032,Z2032⟩,⟨Z2770,Z6936,Z2770,Z2770⟩⟩,⟨⟨Z611,(R Z4232 u79 79),Z611,Z611⟩,⟨Z1458,(R Z5336 u87 87),Z1458,Z1458⟩,⟨(R u43 Z2210 43),Z5839,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z2978 126),Z7191,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z993,Z4566,Z993,Z993⟩,⟨(R (R Z1619 u79 79) u87 87),Z5475,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6312,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3589,Z7803,(R u8 Z160 8)⟩,⟨(R u24 Z1151 24),Z4998,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1886,Z5667,Z1886,Z1886⟩,⟨Z2652,Z6797,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1331 26),(R (R Z5234 u79 79) u87 87),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u8 Z2056 8),Z5763,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2807,Z6966,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z714 78),Z4338,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1503,Z5379,Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z5867,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z7242,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1018,Z4610,Z1018,Z1018⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5503,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2491 49),Z6372,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3297 128),Z7584,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,Z7689,(R u65 Z28 65)⟩,⟨Z1076,Z4700,Z1076,Z1076⟩,⟨Z1777,(R Z5543 u87 87),Z1777,Z1777⟩,⟨Z2522,Z6554,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 Z1210 24),Z5033,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1968,Z5699,Z1968,Z1968⟩,⟨Z2679,Z6851,Z2679,Z2679⟩⟩,⟨⟨(R u43 Z525 43),Z4080,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1407,(R Z5276 u79 79),Z1407,Z1407⟩,⟨Z2086,Z5790,Z2086,Z2086⟩,⟨(R u24 Z2853 24),Z7011,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5421 u87 87),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2270 107),Z6062,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3090 128),Z7414,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7739,(R u65 Z63 65)⟩,⟨Z1103,(R Z4934 u79 79),Z1103,Z1103⟩,⟨Z1840,(R Z5563 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1280,(R Z5199 u79 79),Z1280,Z1280⟩,⟨(R Z1995 u110 110),Z5722,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2734,Z6896,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4198 u79 79) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u26 Z1426 26),(R Z5311 u79 79),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2175,Z5815,Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z7129,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z970,Z4528,Z970,Z970⟩,⟨Z1584,Z5460,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3147 109),Z7448,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7776,(R u65 Z118 65)⟩,⟨Z1131,(R Z4967 u87 87),Z1131,Z1131⟩,⟨Z1874,(R Z5585 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2616 113),Z6754,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3810,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1316 26),(R Z5218 u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2043,Z5747,Z2043,Z2043⟩,⟨(R u126 Z2774 126),Z6942,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4244 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1462 u90 90),Z5358,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2217 43),Z5846,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 Z2989 126),Z7196,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z997,Z4571,Z997,Z997⟩,⟨(R (R Z1623 u79 79) u87 87),Z5485,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6326,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3236 u64 64),Z7523,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3599,Z7809,Z177⟩,⟨(R u24 Z1155 24),Z5004,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1890,Z5675,Z1890,Z1890⟩,⟨Z2661,Z6809,Z2661,Z2661⟩⟩,⟨⟨Z455,Z3862,Z455,Z455⟩,⟨Z1365,(R Z5254 u79 79),Z1365,Z1365⟩,⟨Z2060,Z5768,Z2060,Z2060⟩,⟨Z2816,Z6983,Z2816,Z2816⟩⟩,⟨⟨(R Z748 u16 16),Z4352,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,Z5391,Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z5976,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),Z7249,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1025,Z4628,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z6414,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7591,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35126 ok35126)
