import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s37913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 6789167508031340363788) (lf 57349)) (node (lf 15100813471) (lf 1008913531397734458) (lf 1062950674377441336) (lf 15100813471)) (node (lf 68723839311931) (lf 1008893186406088734) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 950356287794053132) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 3440973) (lf 792711603769704462) (lf 10268778631)) (node (lf 828759099600830600) (lf 7822104113566684741648) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630403) (lf 1116994970222805038) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 129757338665068) (lf 16712016103) (lf 16712016103))) (node (node (lf 927828394254614662) (lf 3506559) (lf 882802294725836848) (lf 927828394254614662)) (node (lf 34637904994319) (lf 9298113855443775946768) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197556295) (lf 9298059835337991585850) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906709681) (lf 1071972721602969648) (lf 15906709681) (lf 15906709681))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 882796790993616934) (lf 10671546503)) (node (lf 34638441930791) (lf 9298086838244058185752) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 9298086866831360507980) (lf 2023623) (lf 2023623)) (node (lf 16980598971) (lf 828750301493657608) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3211559) (lf 9002803818478277361676) (lf 1204363)) (node (lf 319523) (lf 1116999922857476160) (lf 1071986461069115452) (lf 319523)) (node (lf 35738356146207) (lf 7600878308063751618604) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 1071979316256817164) (lf 1925315) (lf 1925315))) (node (node (lf 5033517067) (lf 3490135) (lf 7231979438893234110478) (lf 5033517067)) (node (lf 837764100167843978) (lf 7600833256674315042832) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302198343) (lf 954875276826345518) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 1099000915631702052) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 134151156957244) (lf 97316511015049)) (node (lf 26941189365777) (lf 774702701878804504) (lf 26941189365777) (lf 26941189365777)) (node (lf 1695889) (lf 1135009369135480890) (lf 1695889) (lf 1695889)) (node (lf 13724936101522781798484) (lf 1044951124375568440) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715631349897) (lf 878304193461829676) (lf 828755793951522858) (lf 101715631349897)) (node (lf 1515577) (lf 7600833264370896437278) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9298167932724164952142) (lf 14564368585) (lf 14564368585)) (node (lf 16980541676) (lf 792708305234821128) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9003074034455920082956) (lf 9463472261)) (node (lf 1876133) (lf 1135017070347386952) (lf 1876133) (lf 1876133)) (node (lf 105015911309471) (lf 9298023798844391161900) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580645) (lf 1004407180038225934) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483274) (lf 3211625) (lf 792714902304587796) (lf 9887797121270329483274)) (node (lf 33538393350181) (lf 819734305474789392) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 7084387493895012302902) (lf 14564270277) (lf 14564270277)) (node (lf 110016824868412175078228012) (lf 950356289807319082) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 1008885487811190800) (lf 6789194542823244169252) (lf 12013707411)) (node (lf 1450129) (lf 6863008534118911098904) (lf 1450129) (lf 1450129)) (node (lf 1990867) (lf 9150512907644345892928) (lf 1990867) (lf 1990867)) (node (lf 16980549845) (lf 1062972120357503038) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550660251) (lf 1116999921515298860) (lf 9003074050948594499626) (lf 12550660251)) (node (lf 12416639129) (lf 7600878300367170224158) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 1004380791356112904) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 8781532959386884407304) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3326269) (lf 738668408241160206) (lf 9597689991)) (node (lf 12416589991) (lf 113258154016835) (lf 12416589991) (lf 12416589991)) (node (lf 4362575921) (lf 9150539918246993887276) (lf 4362575921) (lf 4362575921)) (node (lf 6912794663) (lf 1062965520469164052) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 3178869) (lf 91270203015206) (lf 25840603766799)) (node (lf 97318390243469) (lf 8265042144118633463824) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1071979318270083114) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295441557) (lf 918841536568459288) (lf 1071946878650122276) (lf 14295441557)) (node (lf 12416606357) (lf 8265006119719660945432) (lf 12416606357) (lf 12416606357)) (node (lf 679959) (lf 9298077857433082495048) (lf 679959) (lf 679959)) (node (lf 8121131065) (lf 1099009165123027054) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960982613777399822) (lf 13087260718) (lf 7231979457584931782704) (lf 10551960982613777399822)) (node (lf 33539064487979) (lf 9150485867354883948574) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 1044951121154342920) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 87970325954572) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 8560054939110678544396) (lf 155655)) (node (lf 106113677910161) (lf 107214866989114) (lf 8707908139066776682552) (lf 106113677910161)) (node (lf 11658900736126696767532) (lf 819749693805674540) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 942187) (lf 76971384471564) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 3440975) (lf 8781442890692871716878) (lf 110511187370117)) (node (lf 1044936280432230536) (lf 684626316653428752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 55531042086981) (lf 918839882200645678) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016103) (lf 1004396186398179364) (lf 16712016103) (lf 16712016103))) (node (node (lf 26939175854089) (lf 3277185) (lf 97867272781874) (lf 26939175854089)) (node (lf 25841409253391) (lf 1008885489824694288) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339913230) (lf 9298077849736501100602) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 116010422599730) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 927828389891956766) (lf 8781713119864653971494) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9298113859841822457880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 9298113888429124780108) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1098966279136378888) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 8560117989505461846028) (lf 7158066364012550996100)) (node (lf 1368227) (lf 105564056043584) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 819749698637578284) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 122606285078542) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3318163) (lf 8781713106670514438158) (lf 13624254603)) (node (lf 1053944578863022218) (lf 774698309201002512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893181639) (lf 1008919572671741998) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 1004399485067329574) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 878304191582781456) (lf 1099008062188847212) (lf 88520417976457)) (node (lf 1369129474381430828) (lf 7600833261072361553944) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1843405) (lf 8265042170506912530496) (lf 1843405) (lf 1843405)) (node (lf 16712114419) (lf 122608297689148) (lf 16712114419) (lf 16712114419))) (node (node (lf 7969822186296669536392) (lf 878307491996762156) (lf 855777391849996330) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 9297933719155262193694) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 1135020364251758670) (lf 16711950553) (lf 16711950553)) (node (lf 8523849849) (lf 8781442887394336833544) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 747685508603494414) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 954875282128011340) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 105565935583390) (lf 9150485875051465343020) (lf 105565935583390) (lf 105565935583390)) (node (lf 15906676933) (lf 1062972117136277518) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988683) (lf 3342697) (lf 8781442893991406600212) (lf 11610988683)) (node (lf 59927477755949) (lf 9150422809263519252496) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012041) (lf 8265006136212335362102) (lf 15638012041) (lf 15638012041)) (node (lf 15906726061) (lf 1004403883382341674) (lf 15906726061) (lf 15906726061))) (node (node (lf 46730922074117) (lf 1116999919636250640) (lf 8560081973902582349860) (lf 46730922074117)) (node (lf 11289668611578869858322) (lf 7084387477402337886232) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 1062965523690389572) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797005) (lf 105564055535662) (lf 828759092486406192) (lf 10805797005)) (node (lf 12953526425) (lf 7084387480700872769566) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 950350789967396872) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 6493893502061884063756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 747675607495917582) (lf 10134610055)) (node (lf 15637880999) (lf 1135023667417153620) (lf 15637880999) (lf 15637880999)) (node (lf 106115691323553) (lf 9298167914032467279916) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577847527) (lf 116009886548010) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789794823) (lf 3342709) (lf 828755800662409258) (lf 43432789794823)) (node (lf 1062946280693907620) (lf 7822338300747308433424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124496039062568972) (lf 1116992771602710582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503516619794991923246) (lf 1004400585250062384) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408773) (lf 1008913529116033048) (lf 8707908128071660404772) (lf 14295408773)) (node (lf 16443138197) (lf 7822320290746845429784) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 9298086864632337252424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1121531563521933528) (lf 630578718649188360) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357582479) (lf 918841538581725238) (lf 9002866888664269963312) (lf 88521357582479)) (node (lf 105015911276715) (lf 9150503881753393463326) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 1098994316682887176) (lf 794719) (lf 794719)) (node (lf 3293455) (lf 6789140486433576091660) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 6567833600744187363340) (lf 1138821)) (node (lf 15100813465) (lf 918841539252813888) (lf 1062953972912341052) (lf 15100813465)) (node (lf 1564735) (lf 918828887084220460) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 950363984375562252) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 3391829) (lf 7010591488410552565774) (lf 13490135177)) (node (lf 58827831877675) (lf 7822131135164449013776) (lf 58827831877675) (lf 58827831877675)) (node (lf 97926681115943859833552900) (lf 1116998268757737518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016101) (lf 1004403882979688484) (lf 16712016101) (lf 16712016101))) (node (node (lf 1225005488064806924) (lf 684626312694005776) (lf 882806692772347960) (lf 1225005488064806924)) (node (lf 61026049810447) (lf 711652307095502872) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893165199) (lf 9150539925943575281722) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 1044951123972915250) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 1008895937332641822) (lf 7010555475006696325162) (lf 10330428896601853558792)) (node (lf 105015642841255) (lf 1008889887871205400) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 1008918475173527628) (lf 5973385241) (lf 5973385241)) (node (lf 8389500989) (lf 8707601867903835865096) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 882782497342455820) (lf 2483101701)) (node (lf 1315075282931302404) (lf 927851485340483656) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 69823216705567) (lf 9150422824656682041388) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3473761) (lf 738671706776043540) (lf 11476885643)) (node (lf 26941055131661) (lf 1008885487811018768) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 1117009263874179118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 122606687060006) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 6567806592340562624548) (lf 10805715085)) (node (lf 12953460909) (lf 9297933715856727310360) (lf 12953460909) (lf 12953460909)) (node (lf 15101141137) (lf 7600977398250670227520) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028069) (lf 127558314950716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644179) (lf 918841537910636588) (lf 1071950177185005610) (lf 3959644179)) (node (lf 1405189058732695576) (lf 864777994169073694) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16711884953) (lf 9298276022413756923988) (lf 16711884953) (lf 16711884953)) (node (lf 8523817025) (lf 855758700152324104) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 87970460172302) (lf 13221666949)) (node (lf 12282290311) (lf 1135019269370642508) (lf 12282290311) (lf 12282290311)) (node (lf 35738356260921) (lf 9150503889449974857772) (lf 35738356260921) (lf 35738356260921)) (node (lf 15369543845) (lf 1004396185324437524) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758505101) (lf 3260781) (lf 1062930883168141332) (lf 13758505101)) (node (lf 59926403915789) (lf 7527136352371890192400) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 7527172402059630149686) (lf 7181279307) (lf 7181279307)) (node (lf 16980484301) (lf 1004407181917274154) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268876947) (lf 107212048416784) (lf 7010591500505180471332) (lf 10268876947)) (node (lf 12550856883) (lf 8264979098121896673304) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 9298167925027583557696) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130791) (lf 1062977069569114216) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679956) (lf 113262784528430) (lf 8707691961886615994416) (lf 10738679956)) (node (lf 16711622809) (lf 7379562407478526738462) (lf 16711622809) (lf 16711622809)) (node (lf 1728667) (lf 950356287525617672) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3342661) (lf 6789167509130851991566) (lf 1122313)) (node (lf 15637815461) (lf 1135030262339436640) (lf 15637815461) (lf 15637815461)) (node (lf 106115624272032) (lf 1135001672554086444) (lf 106115624272032) (lf 106115624272032)) (node (lf 15503777959) (lf 122607895838776) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3187075) (lf 1044928582776586282) (lf 87420906365063)) (node (lf 1062946280693858444) (lf 918813497277120528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980237) (lf 7600923351756606799930) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 122607358148656) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080563219) (lf 774708756708950046) (lf 6494019617145101828134) (lf 2080563219)) (node (lf 16443023509) (lf 900803496814116888) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 954873080621727816) (lf 2023641) (lf 2023641)) (node (lf 1121531562716496056) (lf 639585917903945736) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8191075032088930599054) (lf 107214598553654) (lf 9003056039848619868208) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 9150512888952648220702) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843423) (lf 1004384090159480844) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 7231916387398939181068) (lf 1138823)) (node (lf 106113677861009) (lf 954870336271843392) (lf 1071964470836232252) (lf 106113677861009)) (node (lf 69823350956091) (lf 1116987273641312300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 1044951121422778380) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3359063) (lf 1044913185855340558) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 711647914417700880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412634141899923931268) (lf 1008916274136809518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908937) (lf 1044957720103157796) (lf 1908937) (lf 1908937))) (node (node (lf 88520417992845) (lf 878288798419763216) (lf 107762877497404) (lf 88520417992845)) (node (lf 61027123585039) (lf 7822131139562495524888) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695949) (lf 9298167921729048674362) (lf 1695949) (lf 1695949)) (node (lf 68727329415253) (lf 116010825252920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573028832560971784) (lf 1135014319085289502) (lf 8781442906086034505770) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 774706000413687838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 9150539936938691559502) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128748) (lf 7010528434717234380808) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1098955282677465100) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1117002666804314147) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216607263) (lf 7600923344060025405484) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564549) (lf 1004400582968360974) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3195235) (lf 765693304540315668) (lf 42334217707533)) (node (lf 59926403964965) (lf 7822239221555506102288) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460469257547055112) (lf 123153758814254) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 1044951123167608870) (lf 1941613) (lf 1941613))) (node (node (lf 6493974569610265067656) (lf 927848735286345744) (lf 8560054952304818077732) (lf 6493974569610265067656)) (node (lf 12953460909) (lf 927825091356901400) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 9298077853035035983936) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 130856849883196) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 8707718980185845383210) (lf 1269899)) (node (lf 16711622839) (lf 1134993975837835294) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 1117015861346893920) (lf 680011) (lf 680011)) (node (lf 8389402689) (lf 1071931485487333384) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 1071944681774759950) (lf 2617319431)) (node (lf 11879637157) (lf 1008919579315667022) (lf 11879637157) (lf 11879637157)) (node (lf 4362592313) (lf 9150512896649229615148) (lf 4362592313) (lf 4362592313)) (node (lf 7047274567) (lf 122605479100436) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 90170691387428) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 9150449830861283524624) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 918834387998048310) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1044957720505810986) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268876933) (lf 878301993096364056) (lf 855774093315112996) (lf 10268876933)) (node (lf 16308986035) (lf 7379562404179991855128) (lf 16308986035) (lf 16308986035)) (node (lf 729171) (lf 1135012667670364224) (lf 729171) (lf 729171)) (node (lf 1117028513516142774) (lf 1099005867393450088) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302559) (lf 136352529055790) (lf 1044931877553012784) (lf 1302559)) (node (lf 16711622809) (lf 8265006123018195828766) (lf 16711622809) (lf 16711622809)) (node (lf 1126021966727823514) (lf 1004403881100640264) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293449) (lf 8559955859918876213260) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 8560054940210190172174) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 1135043458626453624) (lf 12416589961) (lf 12416589961)) (node (lf 1597507) (lf 100064014286894) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 122608298491966) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 801737501433020464) (lf 7600770206283894702214)) (node (lf 61026184060971) (lf 9298086833846011674640) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480269) (lf 9298023806540972556346) (lf 15906480269) (lf 15906480269)) (node (lf 1958121) (lf 1044951123838697520) (lf 1958121) (lf 1958121))) (node (node (lf 10268893319) (lf 878301993499017246) (lf 8707655927592038826022) (lf 10268893319)) (node (lf 134152365310100) (lf 9298077831044803428376) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 9298276015816687157320) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 6272559592575707807752) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 918841538850160698) (lf 8707718984583891894322) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 9298113863140357341214) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348696) (lf 950350790235832332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 747674507984289804) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 765688906493804556) (lf 90117)) (node (lf 88521357598865) (lf 1116999922454822970) (lf 1071957873766400056) (lf 88521357598865)) (node (lf 68723570860077) (lf 9298275992726942973982) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 1004399483322499084) (lf 942181) (lf 942181))) (node (node (lf 13490004103) (lf 3457357) (lf 7010555459613533536270) (lf 13490004103)) (node (lf 1044936280432230564) (lf 8264825971336519286800) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 1135009369000722478) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 130856850292846) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3539327) (lf 1062946279820984368) (lf 1187857)) (node (lf 61027123601455) (lf 954842294296150032) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322920488879339946054) (lf 900822188511789114) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941681) (lf 1071979318672736304) (lf 1941681) (lf 1941681))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 1044926379994873894) (lf 12282224791)) (node (lf 34638441930775) (lf 927825094578389016) (lf 34638441930775) (lf 34638441930775)) (node (lf 1630359) (lf 927853681880711244) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 87970057519112) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3227943) (lf 801717703512834060) (lf 1335435)) (node (lf 352291) (lf 1135012670153392192) (lf 1099008059235991612) (lf 352291)) (node (lf 69823350956079) (lf 8264961094718503436332) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 1098994316951322636) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3539287) (lf 8560145012202737745934) (lf 9597722763)) (node (lf 1053944578930204834) (lf 8264916043329066860560) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6912811079) (lf 1008918473160097838) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 950352991003951142) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956873) (lf 878301992559493136) (lf 1062953976402378814) (lf 9731956873)) (node (lf 35737416622097) (lf 7084324427007554584600) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101173961) (lf 7527172407557188288576) (lf 15101173961) (lf 15101173961)) (node (lf 13724936103172250566740) (lf 1062965522885083192) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 119307817394313) (lf 864785690750451747) (lf 8560118005998136262698) (lf 119307817394313)) (node (lf 35737953558553) (lf 7822194193255813709854) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 1008919574685155406) (lf 16711885013) (lf 16711885013)) (node (lf 8523800687) (lf 7010555456314998652936) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 6272559595874242691086) (lf 10000343173)) (node (lf 15369347237) (lf 109962102554696) (lf 15369347237) (lf 15369347237)) (node (lf 864796144299327646) (lf 864785694911365164) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638241477) (lf 1004410478573158414) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 7231916391796985692180) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 7084387473004291375120) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9297996782744185028662) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944442740780) (lf 1004399485335765034) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 792723698397610020) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 7379517368183718068248) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 9298086860234290741312) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 1071979319612260414) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 94568939765804) (lf 6789203556619568693296) (lf 12550627475)) (node (lf 16711622839) (lf 9150404802561591132190) (lf 16711622839) (lf 16711622839)) (node (lf 1007643) (lf 1004384089891045384) (lf 1007643) (lf 1007643)) (node (lf 3227907) (lf 5460875833932270125068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 7010501416418004992014) (lf 10134560903)) (node (lf 11879637129) (lf 113262784921678) (lf 11879637129) (lf 11879637129)) (node (lf 4362543153) (lf 9298113870836938735660) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 1062972117538930708) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3195253) (lf 1071947981517602854) (lf 43432789811215)) (node (lf 130304007577741) (lf 9150485859658302554128) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 1098994318964588586) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220741) (lf 927831143637172248) (lf 1098968476816998436) (lf 1220741)) (node (lf 16443187379) (lf 9150449835259330035736) (lf 16443187379) (lf 16443187379)) (node (lf 974919) (lf 918844283602698312) (lf 974919) (lf 974919)) (node (lf 66528306077753) (lf 5460866824533992112136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777367054) (lf 878304194132918326) (lf 8560145030894435418160) (lf 10551960982613777367054)) (node (lf 34638576115755) (lf 9298059819944828796958) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 1062965519663857672) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 1062937482385784844) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 8707628891700623392780) (lf 155659)) (node (lf 123708011454623) (lf 900825483422728227) (lf 9003074058645175894072) (lf 123708011454623)) (node (lf 1423205656265465914) (lf 837764092583591980) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106994141370981130044981282) (lf 116007872462860) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3457359) (lf 9002803819577788989454) (lf 13490004101)) (node (lf 1044936280432214152) (lf 6346391609265000529936) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412128261) (lf 927847081589604398) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257865) (lf 950356289404665892) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 89619861889040) (lf 855781796473192498) (lf 26939175837705)) (node (lf 61026049810471) (lf 9298275985030361579536) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 918836587021303866) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 122607492366386) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 927848736225869854) (lf 6567833617236861780010) (lf 13745439023113)) (node (lf 105015777091751) (lf 954846692342661144) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 954875279644983372) (lf 6510288981) (lf 6510288981)) (node (lf 8389615677) (lf 6272631650169745866760) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1089541) (lf 3162411) (lf 8707691942095406694412) (lf 1089541)) (node (lf 1400995) (lf 105561572532288) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 7084387488397454164012) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 950349690858405902) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3375457) (lf 765699907515662356) (lf 10403045515)) (node (lf 1417261) (lf 837748699420803088) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1117005965339246638) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 1004400584578973734) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 864770297587589136) (lf 6272640672762163413028) (lf 97316510998665)) (node (lf 1369121227842879504) (lf 7822194189957278826520) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101173905) (lf 9150485886046581620800) (lf 15101173905) (lf 15101173905)) (node (lf 139104664576213) (lf 116011630624828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161560200) (lf 900814494413422636) (lf 882798990016872490) (lf 7969822190145161560200)) (node (lf 1405158271937331224) (lf 774706005782396958) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272217) (lf 9150593983432754987092) (lf 15101272217) (lf 15101272217)) (node (lf 8523849825) (lf 828737102253850632) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 765699907113009166) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 954875284275494988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105565935550622) (lf 9298059827641410191404) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676901) (lf 1071972719321268238) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472331) (lf 3178861) (lf 828743699323617300) (lf 13758472331)) (node (lf 59926672416781) (lf 9297996761853464100880) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 9150449851752004452406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 116009885728810) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243006692703223812) (lf 1134986279256612880) (lf 8707655926492527198244) (lf 1243006692703223812)) (node (lf 11289920815357227327522) (lf 7379535382582227583000) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 1062972120760156228) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094669) (lf 107215269134382) (lf 7010591507102250238000) (lf 10403094669)) (node (lf 16711688377) (lf 7527109338470707314718) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 1004393985495842824) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 639588116927201292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 7010510423617259749390) (lf 11208351879)) (node (lf 15637733513) (lf 116559172321364) (lf 15637733513) (lf 15637733513)) (node (lf 106115288670369) (lf 1008900882987483180) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911047) (lf 122606956314666) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 3252619) (lf 93469226270762) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 8265060158517142978576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153036) (lf 1135007170112225334) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503584176538449985582) (lf 950360688256548912) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 9003056033251550101540) (lf 1237015)) (node (lf 12416491669) (lf 8265042148516679974936) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 927851482857455688) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933496) (lf 7231754255613330292744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282391) (lf 927848737836482614) (lf 8560172052492199690288) (lf 105014166282391)) (node (lf 105015911276699) (lf 9298077834343338311710) (lf 105015911276699) (lf 105015911276699)) (node (lf 778319) (lf 1099000913752653832) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 738667308729532428) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6789194529629104635916) (lf 1204357)) (node (lf 12953329809) (lf 927847081589604387) (lf 1071961172301299772) (lf 12953329809)) (node (lf 35738356244535) (lf 927836086473179180) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 1004407179904008204) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7231952417295469838350) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 8264852992934283558928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 1135012667535654958) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241481) (lf 116009483075620) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225005488064806920) (lf 878285499884830736) (lf 1044936279357980728) (lf 1225005488064806920)) (node (lf 34637770711055) (lf 6862900447727854010392) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 9298113878533520130106) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 1062965522482430002) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 1008913529518686238) (lf 7231916403891613597738) (lf 10330573011789929414664)) (node (lf 105015642841239) (lf 9298275989428408090648) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 9298276018015710412876) (lf 6510288969) (lf 6510288969)) (node (lf 8389369917) (lf 747672308961034248) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 1044912086343712780) (lf 4630585349)) (node (lf 1315106069726666786) (lf 927851487487967304) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 34638307647519) (lf 837764097147093036) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852630117) (lf 1004396184921784334) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3514795) (lf 6494001592850987663380) (lf 13624500363)) (node (lf 59926672416811) (lf 1116971880478523408) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1135023662652096558) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 1004407181648838694) (lf 16846250155) (lf 16846250155))) (node (node (lf 11879456909) (lf 918823943845543952) (lf 6789167521225479897124) (lf 11879456909)) (node (lf 11879686289) (lf 774702707247513624) (lf 11879686289) (lf 11879686289)) (node (lf 1646737) (lf 7822338327135587500096) (lf 1646737) (lf 1646737)) (node (lf 139104933028053) (lf 129756532932668) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959644171) (lf 927836092177694764) (lf 1098971775351881770) (lf 3959644171)) (node (lf 12953526455) (lf 900806791724908574) (lf 12953526455) (lf 12953526455)) (node (lf 9150593986187708924056) (lf 1117009264277127252) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523620417) (lf 882780298319200264) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13221798021) (lf 3309881) (lf 855771899660582926) (lf 13221798021)) (node (lf 15503646887) (lf 112163273293900) (lf 15503646887) (lf 15503646887)) (node (lf 35738356260913) (lf 9298077842039919706156) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 950356288330924052) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3309933) (lf 1071938082557100052) (lf 11610988677)) (node (lf 59927477723149) (lf 7600923328666862616592) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167996939) (lf 9298059833138968330294) (lf 5167996939) (lf 5167996939)) (node (lf 16980484269) (lf 950367284923760682) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268876947) (lf 734173610880778264) (lf 8560118002699601379364) (lf 10268876947)) (node (lf 12282388627) (lf 9150422813661565763608) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 1008911878103760960) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 1062977070374420584) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738679948) (lf 116561319460910) (lf 9002839867066505691184) (lf 10738679948)) (node (lf 12953526425) (lf 7527136360068471586846) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1004399483054063624) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3375433) (lf 765690006005432334) (lf 40133852209159)) (node (lf 12416491657) (lf 1135030264486920288) (lf 12416491657) (lf 12416491657)) (node (lf 106115624206496) (lf 837769590141796398) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266164902) (lf 14161281084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3219847) (lf 1062942981286101034) (lf 113810124955787)) (node (lf 26941189349415) (lf 7822347307946563190800) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 7822284280641524072506) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960233) (lf 1004407182319927344) (lf 16040960233) (lf 16040960233))) (node (node (lf 3691241495) (lf 878296495940796446) (lf 765703200144965670) (lf 3691241495)) (node (lf 101167016476820) (lf 7822338305145354944536) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777815) (lf 9150593976835685220424) (lf 1777815) (lf 1777815)) (node (lf 1121530463204868280) (lf 7010402333927667777544) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8191210140627843104918) (lf 864793393975787578) (lf 8781713125362212110384) (lf 8191210140627843104918)) (node (lf 138001260109995) (lf 9298086841542593069086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 122606285062156) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 9002749775282748817420) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 8560081960708442816524) (lf 1204359)) (node (lf 123708011454617) (lf 1008911880586788928) (lf 1062977062656868412) (lf 123708011454617)) (node (lf 35738356211759) (lf 1135001672419229740) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 1044957718492545036) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3408215) (lf 1062927584633257998) (lf 5033271307)) (node (lf 90068884532267569981440010) (lf 774698303832293392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670170696942895236) (lf 1117002666804314158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 1062965521542905892) (lf 16712016073) (lf 16712016073))) (node (node (lf 97316511015053) (lf 774708755769425936) (lf 127554087092284) (lf 97316511015053)) (node (lf 91276186993368266130636814) (lf 9150296712871999160344) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893214353) (lf 1008908579568877626) (lf 13893214353) (lf 13893214353)) (node (lf 68727597867093) (lf 122607895019576) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84122774184073) (lf 107212987940894) (lf 9002803834970951778346) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 9298113889528636407886) (lf 5973286937) (lf 5973286937)) (node (lf 16980590836) (lf 7231889363602151653384) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 2483200005) (lf 3326257) (lf 8707718963693170966540) (lf 2483200005)) (node (lf 1417381) (lf 1117002669690388552) (lf 1417381) (lf 1417381)) (node (lf 106115691405495) (lf 7822284272944942678060) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564517) (lf 1004403881503293454) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 8707628896098669903892) (lf 9887652990688889487364)) (node (lf 33538124898317) (lf 8264961079325340647440) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101532535098123534344) (lf 1135043453861691438) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68726792233005) (lf 1062965521677123622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 954852740864573456) (lf 8707628904894762926116) (lf 1204243)) (node (lf 11879686289) (lf 1008889885857529880) (lf 11879686289) (lf 11879686289)) (node (lf 680003) (lf 918839885556187200) (lf 680003) (lf 680003)) (node (lf 16712114389) (lf 134154579509308) (lf 16712114389) (lf 16712114389))) (node (node (lf 1532059) (lf 1116987273641295907) (lf 8707908131370195288106) (lf 1532059)) (node (lf 12953526455) (lf 86869874688030) (lf 12953526455) (lf 12953526455)) (node (lf 1007699) (lf 1135030259856408672) (lf 1007699) (lf 1007699)) (node (lf 8120967233) (lf 7231979435594699227144) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2617368583) (lf 3195197) (lf 1098966279539032078) (lf 2617368583)) (node (lf 12416508069) (lf 1117005970372755534) (lf 12416508069) (lf 12416508069)) (node (lf 4362592305) (lf 9298086849239174463532) (lf 4362592305) (lf 4362592305)) (node (lf 7047274535) (lf 1004407180440879124) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3285391) (lf 1062939682751217700) (lf 1171471)) (node (lf 95119232770189) (lf 9298023783451228373008) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 927841587252805686) (lf 15772278987) (lf 15772278987)) (node (lf 9298226494919463764140) (lf 1062965521945559082) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253525) (lf 878304192119652376) (lf 882795691481989156) (lf 1253525)) (node (lf 133603213631667) (lf 7527136356769936703512) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 7822338331533634011208) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 1071986467847127148) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 138549404860462) (lf 1062946276330930224) (lf 34636696870935)) (node (lf 1531963) (lf 9150449838557864919070) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 116007604027400) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 738678309214519308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3539273) (lf 8707628892800135020558) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 136352529105016) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 864793387331960878) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 122608701145156) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 927820697673220230) (lf 3408255) (lf 828759099197292592) (lf 927820697673220230)) (node (lf 34637904994343) (lf 927820696531877904) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 864793391492759610) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927409) (lf 1044957720908464176) (lf 16040927409) (lf 16040927409))) (node (node (lf 12282175639) (lf 878304192522305566) (lf 8781442903887011250214) (lf 12282175639)) (node (lf 134152767963284) (lf 918817895323631640) (lf 134152767963284) (lf 134152767963284)) (node (lf 1827015) (lf 1117002667207360584) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 6493920521460625080328) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805829785) (lf 927843788759089210) (lf 855785088431390776) (lf 10805829785)) (node (lf 1126004372998013082) (lf 954849990877544478) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272225) (lf 1004393985764278284) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 8781397853597086302220) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 7010528436916257636364) (lf 155653)) (node (lf 106113677910169) (lf 1135009371618508858) (lf 1098979471933276216) (lf 106113677910169)) (node (lf 68723839311917) (lf 1116979577463177246) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 950357387305697292) (lf 876647) (lf 876647))) (node (node (lf 9731907717) (lf 3359055) (lf 7231916388498450808846) (lf 9731907717)) (node (lf 1044931881714614408) (lf 9150269686876188377104) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 102263037575214) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 1004393987374891044) (lf 1908967) (lf 1908967))) (node (node (lf 9346855575561) (lf 3178881) (lf 1071953479075741744) (lf 9346855575561)) (node (lf 61026184060943) (lf 9150593946049359642640) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322848423038629232654) (lf 7822338323837052616762) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1908913) (lf 1098994319367241776) (lf 1908913) (lf 1908913))) (node (node (lf 12282159239) (lf 918823944785068062) (lf 1062940778772791334) (lf 12282159239)) (node (lf 65424767508519) (lf 8265096191712208519192) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 8265096220299510841420) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 882793497022201864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3260711) (lf 828739301277106188) (lf 1597579)) (node (lf 417827) (lf 1135014321366990912) (lf 9003074085033454960744) (lf 417827)) (node (lf 69823350956063) (lf 9150404810258172526636) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3359067) (lf 8781505941087655018510) (lf 10403029131)) (node (lf 1053936882281627786) (lf 9150359758868735950864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4899528711) (lf 1117004865827602478) (lf 4899528711) (lf 4899528711)) (node (lf 16040960235) (lf 1004396186532397094) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773263) (lf 837759150552727568) (lf 1071961175657136190) (lf 97317584773263)) (node (lf 35737416605713) (lf 7379472332187444281368) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679561) (lf 7600959383852160712768) (lf 1679561) (lf 1679561)) (node (lf 139104933028083) (lf 1071972722139840568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6789122479188201341064) (lf 864785697394393132) (lf 8707691958588081111082) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 8264916051025648255006) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 9298276019115222040654) (lf 14564368537) (lf 14564368537)) (node (lf 8523735103) (lf 7231916385199915925512) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 6493920524759159963662) (lf 11074084997)) (node (lf 1368103) (lf 109964250038344) (lf 1368103) (lf 1368103)) (node (lf 105565935583414) (lf 7600959372857044434988) (lf 105565935583414) (lf 105565935583414)) (node (lf 15638241445) (lf 1044957718626762766) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483268) (lf 3260777) (lf 8560081965106489327636) (lf 9887797121270329483268)) (node (lf 59926672416805) (lf 7822257235954015617040) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 837769594705231926) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 950357389318963242) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 1116971880478433296) (lf 7010555471708161441828) (lf 1220629)) (node (lf 1466419) (lf 9297978751853001097240) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 927847084810944576) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 1099000917376532542) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627467) (lf 107213927465004) (lf 801737494722134064) (lf 12550627467)) (node (lf 136901614297241) (lf 9297978755151535980574) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608356753915930) (lf 122606285029384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3252619) (lf 6051171644292049518604) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8707601871202370748430) (lf 11208302727)) (node (lf 15637815463) (lf 1008922877850550356) (lf 15637815463) (lf 15637815463)) (node (lf 106115691389105) (lf 954857687458938924) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577798375) (lf 122606553661476) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 3277173) (lf 792727003643379754) (lf 43433863553039)) (node (lf 130303739076749) (lf 9298059812248247402512) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 1008906380545622070) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438094895) (lf 1099000916034355242) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 7231979450987862016036) (lf 14295408773)) (node (lf 12013838485) (lf 9298023787849274884120) (lf 12013838485) (lf 12013838485)) (node (lf 581655) (lf 8265069196502723313736) (lf 581655) (lf 581655)) (node (lf 8121032761) (lf 6272523563778688778248) (lf 8121032761) (lf 8121032761))) (node (node (lf 86441664369572064459407374) (lf 878307492667850806) (lf 8707718983484380266544) (lf 86441664369572064459407374)) (node (lf 94905178124558541550600218) (lf 900806795349000222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 1062972116733624328) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 6272631652368769122316) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 8781415867995595816972) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 900825483422752832) (lf 882809985133166652) (lf 10805780625)) (node (lf 1423205656064114732) (lf 864785690750468140) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1892581) (lf 76972189777932) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3539279) (lf 801718803024461838) (lf 10268844169)) (node (lf 1400875) (lf 6862900443329807499280) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 954868679756480558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 1004399484933111844) (lf 16712016101) (lf 16712016101))) (node (node (lf 1224988445433233416) (lf 136352529055779) (lf 101165807665208) (lf 1224988445433233416)) (node (lf 34637770743823) (lf 1116971880881782800) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040714443) (lf 9150512904345811009594) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 950367285460631602) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 954852741804097566) (lf 6789194546121779052586) (lf 31337759301653)) (node (lf 105015777091735) (lf 9150593950447406153752) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 9150593979034708475980) (lf 5973385289) (lf 5973385289)) (node (lf 8389566573) (lf 6493992579054663139336) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 872488965) (lf 3195179) (lf 9002839847275296391180) (lf 872488965)) (node (lf 1466531) (lf 107215269642304) (lf 1466531) (lf 1466531)) (node (lf 34638576082975) (lf 7822257251347178405932) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852597349) (lf 1004392886386851854) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3408225) (lf 87970862825492) (lf 11476787339)) (node (lf 26941055131685) (lf 864770297587679248) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 1135020364117164078) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 1004403883113906214) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731940489) (lf 864780748316999696) (lf 747687702123823140) (lf 9731940489)) (node (lf 1369129474381430800) (lf 8264916047727113371672) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1679505) (lf 9298059838636526469184) (lf 1679505) (lf 1679505)) (node (lf 16980549875) (lf 122608700391484) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269787) (lf 900827139401121836) (lf 1044928579018129450) (lf 1269787)) (node (lf 1405189058732695606) (lf 819741997224280094) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711885001) (lf 9298167936022699835476) (lf 16711885001) (lf 16711885001)) (node (lf 8523849793) (lf 7010591485112017682440) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 792721504877281294) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1008918479804039244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105015844192414) (lf 900814491930394668) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443547845) (lf 1071979316391034894) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940485) (lf 3195245) (lf 882786895388966932) (lf 9731940485)) (node (lf 33538124849165) (lf 837748703984304144) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 122606955495466) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243039678052057092) (lf 1135014318145765392) (lf 9002803831672416895012) (lf 1243039678052057092)) (node (lf 11289920813158002606098) (lf 7600896311467144855576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 954868682575216704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 1098994320709419076) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 109964249595950) (lf 7231952435987167510576) (lf 10805747853)) (node (lf 1515673) (lf 8264979101420431556638) (lf 1515673) (lf 1515673)) (node (lf 1728715) (lf 950352988990685192) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 8707502790911056789516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 8707610878401625505806) (lf 13355835527)) (node (lf 12416589989) (lf 116561319805012) (lf 12416589989) (lf 12416589989)) (node (lf 869299194036617376) (lf 9298276000423524368428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911015) (lf 116010289201200) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 855777398426681386) (lf 81604190059559036492267526)) (node (lf 1062946280693907596) (lf 9150503874056812068880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249124504285601103884) (lf 7379562422871689527354) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943823) (lf 1004403883784994864) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 8781713118765142343716) (lf 2080579607)) (node (lf 16443187365) (lf 9150485864056349065240) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 9150539933640156676168) (lf 1827033) (lf 1827033)) (node (lf 1121531563521802424) (lf 720654014831771656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 105014166282383) (lf 1008913531129298998) (lf 8781532981377116962864) (lf 105014166282383)) (node (lf 138001528610995) (lf 918821193858514974) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 950337596096102412) (lf 1040479) (lf 1040479)) (node (lf 3408145) (lf 7010501415318493364236) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 792710504258076684) (lf 1335429)) (node (lf 15100813457) (lf 927847081589628992) (lf 1044942872669356092) (lf 15100813457)) (node (lf 35738356244527) (lf 954857684640055340) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 950367282910494732) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3473749) (lf 855761998687207438) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 9150296708473952649232) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670172896167502018) (lf 105561572507694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016073) (lf 122606552842276) (lf 16712016073) (lf 16712016073))) (node (node (lf 1225005488064790536) (lf 734173610343907344) (lf 1062950677867495480) (lf 1225005488064790536)) (node (lf 61027123585063) (lf 7084261376612771282968) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 954865384040333370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1071979318806954034) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 1116999920575774750) (lf 8560081977201117233194) (lf 10330573028832560988180)) (node (lf 135802505322675) (lf 1116976278928293912) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 1117004866230616140) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 6494019600652427411464) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1062926485121630220) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 954873085252239432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216672815) (lf 7379562415175108132908) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 950356287928270862) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3539297) (lf 747678906030800916) (lf 1155085)) (node (lf 33538124898341) (lf 1134986279256440848) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 1117015860944044078) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 950367284655325222) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715081) (lf 918841536031588368) (lf 765702100633337892) (lf 10805715081)) (node (lf 1450157) (lf 864774695634190360) (lf 1450157) (lf 1450157)) (node (lf 1843345) (lf 8265060184905422045248) (lf 1843345) (lf 1843345)) (node (lf 16980582645) (lf 129757338239036) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302683) (lf 927848737165393964) (lf 7231979454286396899370) (lf 1302683)) (node (lf 1515703) (lf 1008893184392413214) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 1135023662786642004) (lf 761931) (lf 761931)) (node (lf 8389599329) (lf 1044909887320457224) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1105927) (lf 3326265) (lf 882793497424855054) (lf 1105927)) (node (lf 15503515783) (lf 954876381639639118) (lf 15503515783) (lf 15503515783)) (node (lf 4362592317) (lf 918828890439909420) (lf 4362592317) (lf 4362592317)) (node (lf 7449944167) (lf 1004399483859370004) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472325) (lf 3342701) (lf 765702107344224292) (lf 13758472325)) (node (lf 97318390292645) (lf 7822284257551779889168) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 7822338321638029361206) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 1004410480452206634) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220755) (lf 878288798956634136) (lf 8707691955289546227748) (lf 1220755)) (node (lf 16308953267) (lf 9297996766251510611992) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109332) (lf 9298276011418640646208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880247) (lf 1071984269629177960) (lf 16577880247) (lf 16577880247))) (node (node (lf 10335977612) (lf 123156241842222) (lf 855780690384879664) (lf 10335977612)) (node (lf 16711688377) (lf 7600923336363444011038) (lf 16711688377) (lf 16711688377)) (node (lf 1663131) (lf 950357387037261832) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 666609714691473420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 7010528438015769264142) (lf 40133852209157)) (node (lf 15637880997) (lf 123156242088032) (lf 15637880997) (lf 15637880997)) (node (lf 869299194036617376) (lf 864791188308672558) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1908841) (lf 14966587452) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955783) (lf 3416479) (lf 1071950180540858410) (lf 113810124955783)) (node (lf 34637904994347) (lf 8265069165716397735952) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906480325) (lf 8265006138411358617658) (lf 15906480325) (lf 15906480325)) (node (lf 1958125) (lf 950367285326413872) (lf 1958125) (lf 1958125))) (node (node (lf 10268893331) (lf 107212987285534) (lf 8707628905994274553894) (lf 10268893331)) (node (lf 134152768077988) (lf 8265060162915189489688) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728711) (lf 9298167929425630068808) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 7231763262812585050120) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 878307492936286266) (lf 9003074054247129382960) (lf 8191210140627843104910)) (node (lf 855786745484361882) (lf 927828393113272350) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 950349690724188172) (lf 1826975) (lf 1826975)) (node (lf 3178773) (lf 6272640659568023879692) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 8707655913298387664908) (lf 1335431)) (node (lf 8265006124671624741008) (lf 1008913531800387648) (lf 1071984262045827132) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 94566456082476) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 1062965519932293132) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3424599) (lf 1071934784022216718) (lf 2885804043)) (node (lf 129205167038635) (lf 7084324422609508073488) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 1135017065582231598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 1062972118612672548) (lf 1925227) (lf 1925227))) (node (node (lf 9731956877) (lf 878296495001272336) (lf 129753110380604) (lf 9731956877)) (node (lf 1450033) (lf 9297870665461944008728) (lf 1450033) (lf 1450033)) (node (lf 1695945) (lf 9298276008120105762874) (lf 1695945) (lf 1695945)) (node (lf 68727329300565) (lf 1004407182856798264) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88520954929289) (lf 94568939110444) (lf 801734196187250730) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 7379472335485979164702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 954876379156611150) (lf 8120901657) (lf 8120901657)) (node (lf 16980590828) (lf 8707628889501600137224) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 8707908114877520871436) (lf 4630683653)) (node (lf 15369347237) (lf 1117002666804314179) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405471) (lf 8265006130714777223212) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778560549) (lf 116008006680590) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 6567833605142233874452) (lf 9887797105876965343236)) (node (lf 59927477723179) (lf 9150404794865009737744) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123517960) (lf 136347898544174) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788191944845590572) (lf 1062972118746890278) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3422724115) (lf 954870333050617872) (lf 8781415881189735350308) (lf 3422724115)) (node (lf 12953460881) (lf 1134990677302951960) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 7822347334334842257472) (lf 1745107) (lf 1745107)) (node (lf 139104664461525) (lf 134155384815676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579283) (lf 1116987276527599660) (lf 9003056036550084984874) (lf 10671579283)) (node (lf 106115288719513) (lf 6863008537417445982238) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 1135043453995942008) (lf 679963) (lf 679963)) (node (lf 1729450434685042752) (lf 8781505937789120135176) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 2617434119) (lf 3244349) (lf 6125057700878335901710) (lf 2617434119)) (node (lf 11208532105) (lf 1135020368882270286) (lf 11208532105) (lf 11208532105)) (node (lf 35738222010417) (lf 927836089694666796) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927751) (lf 1004410478975811604) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3342703) (lf 765703206855852070) (lf 17043571204107)) (node (lf 130303739125925) (lf 864770301748576272) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 9298113876334496874550) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1062972119015325738) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 878307490654584856) (lf 1044925280483246116) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 7600923333064909127704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 8265060189303468556360) (lf 729111) (lf 729111)) (node (lf 8121147497) (lf 1099008065611399276) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551960965571011592206) (lf 138551552344110) (lf 1071953475719888944) (lf 10551960965571011592206)) (node (lf 34638710399027) (lf 9298023791147809767454) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321741) (lf 122604673794056) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 765699906978791436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205143286557491204) (lf 3375437) (lf 9002776797980024717326) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 138551552360572) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 927843783054671918) (lf 614467) (lf 614467)) (node (lf 1621361843598311496) (lf 127558315409512) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 927828394321764490) (lf 3441023) (lf 96767761154096) (lf 927828394321764490)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 8265042167208377647162) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958065) (lf 1062965522348212272) (lf 1958065) (lf 1958065))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 828753594928267302) (lf 10671546515)) (node (lf 1499191) (lf 8265069170114444247064) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1135017065716875336) (lf 2023647) (lf 2023647)) (node (lf 16980599027) (lf 666607515668217864) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805829777) (lf 927848738104918074) (lf 882806686598266936) (lf 10805829777)) (node (lf 1126002723126591642) (lf 9150593953745941037086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958062240) (lf 950352989259120652) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375385) (lf 6494019602851450667020) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 7231889365801174908940) (lf 90119)) (node (lf 123705863954585) (lf 1135014320964337722) (lf 8707718987882426777656) (lf 123705863954585)) (node (lf 1423172670715281452) (lf 1134993975972691998) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942183) (lf 950360685840629772) (lf 942183) (lf 942183))) (node (node (lf 10268778629) (lf 3408207) (lf 8707655914397899292686) (lf 10268778629)) (node (lf 1044936279761125512) (lf 9297843639466133225488) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 900825483422728238) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 950352990869733412) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854093) (lf 3211649) (lf 1098975076840013872) (lf 26939175854093)) (node (lf 34637770743847) (lf 9298167898639304491024) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920488879339945998) (lf 9150503897146556252218) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130857723297968) (lf 1099000916437008432) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 6715326495144419672198) (lf 918841536971112478) (lf 1071947978161750054) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 9150539907251877609496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 9150539935839179931724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135045111048913082) (lf 1062937482117349384) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 1597587) (lf 3309863) (lf 7231952416195958210572) (lf 1597587)) (node (lf 1351843) (lf 105561572507683) (lf 1351843) (lf 1351843)) (node (lf 34638576148527) (lf 9297978762848117375020) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 950340894765252622) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3391835) (lf 8707908115977032499214) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 9297933711458680799248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302181895) (lf 112158642372654) (lf 5302181895) (lf 5302181895)) (node (lf 16846266603) (lf 950356289538883622) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805715087) (lf 837748700024881168) (lf 1062957274937262148) (lf 10805715087)) (node (lf 11215908654132681342992) (lf 7527046284777389129752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13758963857) (lf 7822320312737077985344) (lf 13758963857) (lf 13758963857)) (node (lf 136905641320661) (lf 1071979319209607224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7969822190145161576596) (lf 864785690951942188) (lf 9002839863767970807850) (lf 7969822190145161576596)) (node (lf 66524279136281) (lf 9150359766565317345310) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 1117005965742243918) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 8707655911099364409352) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 666610814203101198) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 927853686511222860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864796144299327646) (lf 8265042159511796252716) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443613413) (lf 1062965520066510862) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3309929) (lf 8707655917696434176020) (lf 9731940491)) (node (lf 33538393350157) (lf 8264979093723850162192) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 950360687853895722) (lf 15906726093) (lf 15906726093))) (node (node (lf 46730922074131) (lf 1116971880478695440) (lf 7231916400593078714404) (lf 46730922074131)) (node (lf 63225878437907) (lf 819738703521300504) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1044951125180874820) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 107214866432046) (lf 8707664940288851722288) (lf 10805797013)) (node (lf 1581241) (lf 819742002056183838) (lf 1581241) (lf 1581241)) (node (lf 1827019) (lf 1004392885984198664) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 6124958620587021942796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 6494001589552452780046) (lf 13355786375)) (node (lf 12416508041) (lf 1117009268907638868) (lf 12416508041) (lf 12416508041)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257831) (lf 122606687879206) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 3309941) (lf 801734202898137130) (lf 43432789794827)) (node (lf 792728653582860428) (lf 900799098767605776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249052438445024641036) (lf 9298276005921082507318) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13503584176538450182190) (lf 950357389721616432) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1745045) (lf 954870333587488792) (lf 8707718976887310499876) (lf 1745045)) (node (lf 16443138213) (lf 864774699795087384) (lf 16443138213) (lf 16443138213)) (node (lf 974871) (lf 9150512912042392404040) (lf 974871) (lf 974871)) (node (lf 113643491687329514818043960) (lf 6493884492663606050824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 105014166282395) (lf 900827140072210486) (lf 8781505959779352690736) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 7822338308443889827870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 1071979315988381704) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 9002776796880513089548) (lf 1106053)) (node (lf 12953329817) (lf 900827140743299136) (lf 1044939574134423612) (lf 12953329817)) (node (lf 1423205656265465900) (lf 900814488306303020) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1925349) (lf 122604942229516) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 3375445) (lf 828740400788733966) (lf 13490069641)) (node (lf 32438747504683) (lf 7084261372214724771856) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 1008911876090232878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 1004400584444756004) (lf 1908965) (lf 1908965))) (node (node (lf 10035244958226898321416) (lf 734170311808974864) (lf 855785095008075832) (lf 10035244958226898321416)) (node (lf 61027123585067) (lf 1134986279391297552) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197967) (lf 927843786276061242) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1004410480989077554) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 792726996932493354) (lf 31337759285257)) (node (lf 135802505339063) (lf 9298167903037351002136) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 9298167931624653324364) (lf 8120901717) (lf 8120901717)) (node (lf 8389566525) (lf 738665109706276872) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1409359877) (lf 3244331) (lf 855760899175579660) (lf 1409359877)) (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 8264979109117012951084) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 1004393985898496014) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3440993) (lf 1062937482922655764) (lf 13624270987)) (node (lf 33538393350187) (lf 954842291477266448) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 113258154016814) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 116009617293350) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773261) (lf 864770297789153296) (lf 6494019616045590200356) (lf 97317584773261)) (node (lf 1369129474381414416) (lf 9150359763266782461976) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1843401) (lf 900825487046672448) (lf 1843401) (lf 1843401)) (node (lf 16443662549) (lf 127557509644348) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959676955) (lf 918828892922937388) (lf 1062942977796046890) (lf 3959676955)) (node (lf 1405189058262908952) (lf 837756396002197534) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14564270233) (lf 1008922873220038740) (lf 14564270233) (lf 14564270233)) (node (lf 8523817057) (lf 7231952413996934955016) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 828750301896310798) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1117004870861127756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 950352989795991572) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021453) (lf 3244397) (lf 1044916484390223892) (lf 11611021453)) (node (lf 59927477723173) (lf 7379562399781945344016) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 864791192469504054) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 950363986388828202) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678253408260) (lf 79173293465616) (lf 828752495416639524) (lf 1243039678253408260)) (node (lf 11289920815357025861650) (lf 7822257240352062128152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 9150593972437638709312) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 87971266199692) (lf 112163272884270) (lf 8560118009296671146032) (lf 87971266199692)) (node (lf 2039993) (lf 837756400565698590) (lf 2039993) (lf 2039993)) (node (lf 2056403) (lf 1004396184519131144) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 8781289767206029213708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 6494019603950962294798) (lf 7305658333200028598407)) (node (lf 11879620745) (lf 1117015865977405536) (lf 11879620745) (lf 11879620745)) (node (lf 106115624272048) (lf 1116987274044571692) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781927) (lf 122607358967856) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 882798996190953514) (lf 81605370723237347941498886)) (node (lf 1062944631225090188) (lf 9298077826646756917264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480331) (lf 7527136375461634375738) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 116010288382000) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 107212585287704) (lf 9003074047650059616292) (lf 3691192343)) (node (lf 16443187349) (lf 9298059816646293913624) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 9298113886230101524552) (lf 1777863) (lf 1777863)) (node (lf 9187586568371679461560) (lf 6789041405042750504968) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014031999119) (lf 1116999922186387510) (lf 8707908134668730171440) (lf 105014031999119)) (node (lf 105015911211163) (lf 8265069173412979130398) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 1004380791624548364) (lf 778271) (lf 778271)) (node (lf 3440913) (lf 8560027917512914272268) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7010555458514021908492) (lf 1597573)) (node (lf 15101075617) (lf 927848738507571264) (lf 1062957271447273532) (lf 15101075617)) (node (lf 35738356244511) (lf 1008900880973807660) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3539285) (lf 882783596854083598) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 9297870661063897497616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 954873077803057198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040041) (lf 1004407181514620964) (lf 2040041) (lf 2040041))) (node (node (lf 79724190736521) (lf 711647910458277904) (lf 104464342564924) (lf 79724190736521)) (node (lf 61026049777679) (lf 7600770210677578252312) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214409) (lf 9150593969139103825978) (lf 13893214409) (lf 13893214409)) (node (lf 2007157) (lf 1098994319501459506) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 1134996726899245086) (lf 8707655929791062081578) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 1134990677437808664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 1135019264740130892) (lf 6510288921) (lf 6510288921)) (node (lf 139105067245805) (lf 765686707470549000) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 1071933684510588940) (lf 2483134469)) (node (lf 1315106069256880132) (lf 1008916280780783688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 69823216672799) (lf 7527136367765052981292) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 1004399483456716814) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582149) (lf 3162467) (lf 6494019607249497178132) (lf 24740152582149)) (node (lf 24741897609229) (lf 79173293293584) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098123534404) (lf 1135030259721961518) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879587985) (lf 927831143100301328) (lf 7010528450110397169700) (lf 11879587985)) (node (lf 106114751766673) (lf 900803493190025240) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008919579920498832) (lf 9150503900445091135552) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136905641205973) (lf 130856044576828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 8560145027595900534826) (lf 1269907)) (node (lf 12416639129) (lf 1116979577059917854) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 9298276029010826690656) (lf 761883) (lf 761883)) (node (lf 8389599297) (lf 1062924286098374664) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1062937482520002574) (lf 1006706695)) (node (lf 1035927981061849222) (lf 954876383787122766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356228145) (lf 8265069181109560524844) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986815079) (lf 116008409333780) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 3162479) (lf 792723705108496420) (lf 13758734477)) (node (lf 97318390292621) (lf 8265006115321614434320) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 9298077847537477845046) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1044951123436044330) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408787) (lf 107212584632344) (lf 9002839860469435924516) (lf 14295408787)) (node (lf 12550824083) (lf 837753102030815256) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 1116998269160849472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1099005866588143720) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738630796) (lf 123158389325870) (lf 882802288551755824) (lf 10738630796)) (node (lf 136902151184537) (lf 7822284265248361283614) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056347) (lf 950360685572194312) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 7231889366900686536718) (lf 40133852274697)) (node (lf 15637717129) (lf 123158389571680) (lf 15637717129) (lf 15637717129)) (node (lf 106115221553312) (lf 1008906378532012078) (lf 106115221553312) (lf 106115221553312)) (node (lf 1621361843598311524) (lf 116011228725310) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 711647915559436422) (lf 3359103) (lf 1098971778305130538) (lf 711647915559436422)) (node (lf 26941189349391) (lf 9150512881256066826256) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758931085) (lf 9150449853951027707962) (lf 13758931085) (lf 13758931085)) (node (lf 16040960177) (lf 1004410480854859824) (lf 16040960177) (lf 16040960177))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 792724797909237798) (lf 10671562903)) (node (lf 134152768077972) (lf 9150503878454858579992) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023635) (lf 1008916276150272072) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 8781289765007005958152) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843072142) (lf 900827140340645946) (lf 1062947375842558002) (lf 8191210140627843072142)) (node (lf 1126004372998078634) (lf 9150539910550412492830) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 1004392886252634124) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 6494001588452941152268) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 8781442889593360089100) (lf 1597575)) (node (lf 303139) (lf 1116998271643877440) (lf 1099005860212703292) (lf 303139)) (node (lf 69823350956087) (lf 7084369473998944649260) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891))) (node (node (lf 2885902347) (lf 3473751) (lf 1098956382189092878) (lf 2885902347)) (node (lf 129205167022219) (lf 7527046280379342618640) (lf 129205167022219) (lf 129205167022219)) (node (lf 1630279) (lf 109959619084334) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1071979317867429924) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 107212047761424) (lf 130852622024764) (lf 88520417992841)) (node (lf 35737416622125) (lf 711652312464211992) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843407) (lf 1116994970625966138) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681444) (lf 950367285863284792) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715631349909) (lf 107213926809644) (lf 8707664936990316838954) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 9150593980134220103758) (lf 15101272277) (lf 15101272277)) (node (lf 139105000128748) (lf 8781415865796572561416) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 9003056020057410568204) (lf 4630814725)) (node (lf 1351813) (lf 1117002671837872200) (lf 1351813) (lf 1351813)) (node (lf 106115691372703) (lf 9150449846254446313516) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709733) (lf 122605076447246) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 6789194534027151147028) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 9297978747454954586128) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512009) (lf 138546921832494) (lf 13490512009) (lf 13490512009)) (node (lf 13429720636300764741676) (lf 1071979318001647654) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 9002776810074652622884) (lf 10134659219)) (node (lf 1581233) (lf 83571339804696) (lf 1581233) (lf 1581233)) (node (lf 1728707) (lf 8265069192104676802624) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1044957721847988286) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579275) (lf 1116987273641484332) (lf 8781713122063677227050) (lf 10671579275)) (node (lf 136902151184567) (lf 7084369466302363254814) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007691) (lf 1004379691844468744) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 8707745983091911983112) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 6272631653468280750094) (lf 4765048839)) (node (lf 15637733541) (lf 113258154016803) (lf 15637733541) (lf 15637733541)) (node (lf 4362575929) (lf 8265096202707324796972) (lf 4362575929) (lf 4362575929)) (node (lf 7449927719) (lf 1044957719029415956) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 3482023) (lf 792724804620124198) (lf 25839664226311)) (node (lf 130303739125901) (lf 7822320286348798918672) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 954863185017077814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 1071972721200316458) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876933) (lf 918823944382414872) (lf 1062939679261163556) (lf 10268876933)) (node (lf 12416606373) (lf 7822284261949826400280) (lf 12416606373) (lf 12416606373)) (node (lf 680007) (lf 9150503904843137646664) (lf 680007) (lf 680007)) (node (lf 8121131113) (lf 1099008066416705644) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777399830) (lf 10939777070) (lf 1098975073886765104) (lf 10551960982613777399830)) (node (lf 34638710399019) (lf 864777998329970718) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389402717) (lf 1004407179635572744) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 792721504743063564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9731907719) (lf 3391821) (lf 6789194530728616263694) (lf 9731907719)) (node (lf 15637880969) (lf 7084234350616960499728) (lf 15637880969) (lf 15637880969)) (node (lf 1614019) (lf 1008908577555300398) (lf 1614019) (lf 1614019)) (node (lf 1621361843598295112) (lf 129756533358700) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 927828394321764486) (lf 3473791) (lf 855780696961564720) (lf 927828394321764486)) (node (lf 61026184060967) (lf 9150539902853831098384) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 1941737) (lf 1062972119417978928) (lf 1941737) (lf 1941737))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 855775192826740774) (lf 12282159251)) (node (lf 31339772796967) (lf 9150512885654113337368) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 7822347340931912024140) (lf 1826967) (lf 1826967)) (node (lf 16980599019) (lf 765699906710355976) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329823) (lf 954870335869190202) (lf 1044936275599523896) (lf 12953329823)) (node (lf 35738222026797) (lf 9298167906335885885470) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1004396184787566604) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 6567806579146423091212) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p37913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a020c8c1990aba06422fec5f1040e17f29bbc53d26ed4bc629e92f0a6ff1ec4635537d8f6631ba3ccc6d10f314dee3a886810ed145ee71a8f0106223b02833d17120ce0c448bd53798f5e310a9bbc7330aa94d3636686c5267920ce46f8832a67714f49a6416982d24cea1ccc5f5030607040fc4397872e16141cc537582da4bf29b9c15d02f616940d353718a721c6c2a6536f8e821552983c5f5260d4db60bd83b702b6069a9b5c5f10bf94da628980fca6cf0d0c23b52738a7a49ca42bc8f510ad4d9629c84870a914d8e02080d8908f23e442345fd8b5617f29b0c1bb26424d7e1b781d0a69f056c1e4812ba69e069409581d6a6bb056c9adc1bb03a14d66250889991f222642b4535791fe222e46f888aa6ab01dc0cb53538e821e6a9a8c3c903494d3e1e48476a69b05842aa531d836a4c729a5c5410bb14d269158028a68b1a04346877d0f351a3634693450c4d4d1e03b8192a68b1b143bf8798a46f17d491b53438b2617e291bc43d246d20464328810a683175c3cd484991de212299fc8af100323bc400533d8ea21d3c313533b82ae00a2990c7810f354c7e2f481af0bf222ac47c816d085a4c7a403d321100d4ce618891dca66f14f42aa53358a7a1542999c2150bf94cc691c8194a65f05b4981532d895a161a995c0db02254ca603b84b8a64f1ca439c8626a64b0d441fc53238b62069a990c8f911554c7e40381dea63b17d421f818303e503c60c080f0a637084492d52fd8b2214e497e53198ea64c5e2d693158d2a1dc2989c17502f200a20acc5f10b52056247bc8f911ed4c461a8839aa61f1e04986c6d10f394c2e3a9818306a20ee41cd530982b60742983c441030648da0acc2170bf905460ac815100514c162f885fca60717bc20b81af03bd4c0625e889191224bfe47a8874912723bc44952fd8a9a065497dc89111ea1ffa97cc89111ea2022392c7250e62189a407c8b3101d4bde0388112a5eb1cec2d1876ca5e7165c2fc4235807e08d2978c4930aa54bbe1d4859d032d49a60539268a5db19c43378586a5d718b43af8676a5d31e9437352e7809200a2972c6ab014e0b7c15352e3906e0ca2949d29310294b461c0865f25a14ab633392aca5c31d9433b52df8162176293bc66d0d6249dc12b52dd86fa4b6a96cc6ab054520b63518311013a0a5a40fc05b0612087c40f824b0bfe181411992cd25b1207e10f881f104223c44798813105a08cc30092d890bf236c42f52db843e18c43b28233075a2054479884ca5b302741848296a5af1e4420452d58ff2236c40c52d3845a0e441ae92570c32006412b52d1843e0c5412452cf815a0a92966c82b102521be454886ea597208c40944f389e61762964c65b0cf54b1e16b80a705411b0635086c0a58b0b5c15352c388f6151c24752b585ee027495a52c1845a185c30f825700360d72914c6a324514afe11680190042095c30c835ca57b087c31d8232a5771e5436b52b98d3e1af295bc097020e02ea95ac21f055a0a4a926c5a10b0d23a601b8231843e08c211cc21f0c6208e23e7c05124991dce3e788e88ed71dac2b88772a5670ca433b92b19072230e47588c2a55f07140e18028a55b01ac12b47df91e61f7a3dfc7bf00194aae03582a50c2e095a951c23b25454aa60838326a54f0c0c19452a584420dfc1a547c18f8200320f7c1ef01ed4a8e11382a4a5431acc2ec529fa51a0cb224ec47f09f6127294ec5450299239e23d86390a8e124241ec8f1107920160cb87d18fa22012390c721029a1f2c47348cb8d3e195435e860b119623c445b529b80da161a94cc47f09394a5e3b0871ea52b21b4472c8db11c94a4e479883691ab1f3c46a482391e2207a3e2c7c5104522f630587cf11794a4635386a90bb14a3e194928d903e23c441a528b830a0e7a944c83506554a1e2308328a50b12cc33e528391e620b2940c6ab0549210e09e83488f8f1f1c421527f86ce06ec1fc527d9056216293dc33f181949e623f80530ca212623fdc47f00a6194424d47cb8f961fea415c8f1105520fe479883ea4ef00641525275a48a07523f1c8a90fc549ce2d08554a4e31f84435c8eb10d549be04c82bf018549b6467881791d6205a935c6b501660a9a934c6b10549499e111805b0612092a932c7eb1f7b23e440340ff8ad2202c477889c81fb03f400c80fe9f53016432d824a9f3f3e7c7de8fa3061e3ea27dec2f905ea3ef27cfcf951f3e0c0c7cc526381661762930c7110c821d12057c56d0ad602ac05785d8a4bf02b435582a8a4bb19b435286f090f3237c43c40f181e2496292dc5f10b5217f292cc1b503e13bde77b8ef50b0d38467088e130b0d495e1f4835d0c3e0aa292ac6b30549494e2258e96a4a30ff4927c7850f06189a926c47f0a9e193424e524b88fe13dc328816709392c5e0708b16a4931abc35685d8a48f16bc0d44b179622039458b5245836e06e40145243915a19fe47a88908cfb19fc2ff867ca483133c27344dd89ba145291fc6b1055148f62f7859d02da0ea40f1923b832e48e640388f90ff90fde40788b3120106ae15082a503761acc35a85d8834b06ac2b981a487eb0fdc2eb83f48daf1a8435e46cb8d961b5c3135237838207ca91ac091099548ce20e922ca4630f340d4522f836a07ca916c17303bd48ae05280a90bb148a6111830f07be0a52913c21f0469) (ReplayFast.packedGroup 6 0x12dc97f84e482fb16a447140e982fa00a2042cc3d26f230f461f8c2b1646303445788010b2e03a40428071024644440c94085810a269c9ef4c0da7ae177460649a79646165c2ed83cf0bf222b433f854d0a961c5c24289a7186a121c606c52d186d021607489a51352303403f8085025a49140e74c0da5560f3c0748b230b2e176c2fc88ad0cfe15342a58717090a269c61a8487186e30349bb49a78b5a1a6c4d384ca985730f461f92ab164630fc615818f0b2e176c2fc88af10ee14cc9e38c3498574aac0748b230bb60f3c6158f810f32048c888c16b02da49645cd4c2b9646176c1e78545028a4444606c1bb036a30ac6068b9aa22301c407493770d2e14cc1a09113186a4ba425a9110a7cb0d4c0a153e3915219da9f0c64d09314f7e0b38c3aa7bb489c949832ea69f133c28253438b82141299fc17d02854cce44884b8a4ef49dc2ab531f89ca1ae43d048a58f922292962c64309314ae697d8192a517094494550938f6a30fa606c8f31819409e267850281d303a461f821526f230f27bac351072d269e2c0876e934716043b8452780a2126228dc75304ad13be27785d881d32c8c4d389a303fa08545cd8c3d02da165c0938135026e04c42aa8c3b204e176c9eb88ab115e3ef444288771002064c0a3814901d230dc9748533186a121c7d28f6b1eea4b1425c40e98206269c4d184e10a4e146c61a8c39094223d407480eb01ce1efc3ee8835017a0c9c7b350279646165c4d389a31876176c9eb88ad0cfe14b461b92e90a6630d40398075090e152c0c78147079e473484992b9204d4ba61e792d305161a6c96cc64309294b4e120823f25314b1625292b9a56e025c3e187e0a557155461d5277a4f20dea92bc043008e154a929c18500ce161a925c17f00512426272850311f3221443e468d8d021a3247ac5eb267d06ae11581aa843308649a748f38b2e4c7a478c65525d123be025924a91db08b492b48eb8bea494a2f4c5e9268508d631e823491c717c499948df87d24b4a46ec22b2555236e31592b891af08ac96c48cd84564b12459c22b24ed210e112884283c317bc0f042478442091a1a6c22506990d2e112834a869f08941a74349844a0d22125c2210495093e110824e84930884124429784460a5a149c22305250a661118298852b088c14a429b84460a6a246c47b0919123e23d848e892311ec2484233843e08ca282c5eb0a09153629c854c8a9314e42a441e58bde07920eec5ef03b9078e2f781e28f4f17b43d3450b8bd6142a284c5eb0a11140e2f585028a0f17ac2834237843e08da44dc8b311351f0e47587c28faf23ac3eb484f91d6213a451c8f311451f0647987c0919323cc471486991e621a242dc8f310b51fde47987f6902b23cc40a48bb91e62332441c8df11051fc646f87f0913b23bc44e48b991de23b244fc8f5113d21fe47a887e8b8b23e42e2486390c62372454c863119121c643188708fd322a43f447d991521f6245bc8db1211214646d88508ff3236c3fc460b91e2182a3dfc8f10f7d229e47888d68fcf23c43f3460b916e182a452c8bb0c15228e45c860a8b8b22942e2489f914e17122b4c89f0ad122864518568913b22742b4489b914215a23e6c89b0ad100363e6800c8f871f0c00653db8cb60936110824ca7b305cc0efc5ef03bd4f5e2cb85f98bd217e2919c5ef24654e662d8939891cf00f447352ad84524ab2416c22310594b3e11592cea4d308ac93440f18bea03c292cc5f524b1497e115925ea4ab08ac92a44dd8be6137291fc22b247d125623f8494893711fc24d47158a821c520a1c5430285095e1148256854308ac15045578a7a155a2a9c53d0aa5137e24184de892f11fc24b449988fe1262258c48109610aa611582a8854708ac15142a784560a9a152c22b054914562f9851486bb08b41ae41f78bea07da917c5f5245d07c62fa81f083e717d40f941f58bea07d21ccc44107314f560ff931ca5cb08ac972526b845649aa9e9c76d0ed64dec3a7868ca7a305140e753cf81a2074a2a8c5a30aa14f3605a811483f317d40fc53458e6a4d143b545558b4615529e5c1af08224e9a2aac53d02ce15529e4cc4318814f1e290852d187230dc250848709714dde06881cea67f07742e085048aab1cec2aa4c1f983e05bc3cc52f3a72612e23ccc5970bd2065c99f92f28aa314f439993770aa21da49bd81650c864e843cc8498a78b26944d493c0a78716b434a8768a7831cd49bd879b27724e829dfcc3d277b4de461f53bb82de0e229dac1d103a605940ab93b4a6df14f40b3936ea7731b3439f87a0a76f07440e9815502c64ed6063802898871eac62153b390ae20229d8c44103060e6a9d7c5471e094eb6250924109724bfe97f887ea757224425b53a98f6a30f29d3c5ef02da077a9d2c14503214e8e4008196a7431dfc3be8626a73f175c3cf487791de21da9bfc6cd0d8a189a9bed37f26fa319a9bfc7bb26fd21064758840a73b1b443d0539b8ea61cd41dc876ca7331d4c1e28770a72f0f443b553958d721e729c4c5a527114e4e44288728a9714e42a55391894212ea9c7c8850fd54e362d19376a717089c1ba47c9801a22a43e453898e824cea916c539028a1532432c5ef086648b23f9c8650fe54e1e0c8938590021fba442c8f911094e0e3c087350f354e063c09324a5031ec455441998456)) (q (ReplayFast.packedGroup 6 0x65c0a48085077e0df43ad8c1701c2043404d83ad0d2e21343b587df0e2e4d9406147858ea60efc3c29311028a1db438b8c1e98170efc10985db28d2519ca35945700ee17a445588b51f7a1fcca30941108de0c746058112a8d7176c61988f3183951a61df843b28bf0cfc23754578f56312a604c08503fe49ec631816d0bde0214109853928d230246348c23188e31ac2f1874d0796515c61794111012202c33f889d0942315c34b85190ed6313c38b9364a8af05b403b8c1701c25174405880d10021fc40c981450376043405a81d4981302142ed945f00ee17a41ea88ab116a3ef43f9816d010a51ac604846f0822515a604c31d1812044aa35c16d28ba306c3d58c1c984f02146139319877e4c62a2dc43928b5309e04281ff184e49ee5d28ba90f56512a613cc2718c7318c62f87ab18c9309e0428213165651a46138c2318d610dc0b6851d0a4a315c62780e3099e078c406888b0a0e1b9460b4c27810a0f54a3288ab1f7a147493d8c270f5630a293dc16d010a517493d846f0822078c0718c12a8d32a8ca33caa70f565112a32c5db0bf1518e7de88ab0bd11a46348876aa8c305b420893a703c606bc605c0e11815517e62587ab18991e161df81bb08760d441fc839706ee1e141299326a8bb10cca2dc0e103c54c462b9857108764c42a2cc42d03c130c6a268c25186206bc21493a68d2710ec349538198de5134a088c308d2706ec9c0468b8d161a4c313545783c630260708c08a8ab191ca29c6a50c4d514600880cb24e930d60718c350a0d513e08681dd016a06b40ea544d83fe2e9aa25c1ff17555126071810ca88f038c0ee5411835e5042a22c213155130f61098aa4965730f4595859718bd30f62c8858b16592a8e1098aa28b5721c440e4085987a02142d59305010a084461e54438c9212620dfc1bf01e607c2a20c0e3278d50fe2a4911309d950f62f0924122261522a1dc5c510f950e63bc85c4987730ec0ee54378c9a1252a1ac8ab0bf14f26a0181d4a77b133c2e24c3d987a4ef49e45433809a125a9e2c5b107b250ac2c281a6a77b4ef404285b1278950c62d883d927a550be326849aa85b038c0f050278942409aa15c5b10d2e0f643b853978d2e4e5aa0dc4a1283550863df88bf0ced4fce40385f889ab135428a53958b620f640d4533386e649841bd531f911622c261fcc3f0a9931062a58c3f8cfe22b42fc4c3b8aca141261cd39509d530de21481af27b130d62e081dc964701941414a9d8f021e722a8c6970ed502162a88085153a2c8c61f8c4127e614bc61a930500ee167c294851f187630dc61c85e1090e1284267933309721c5c43a887f263d31062a88c4116454c0624385e12602152aa08c431274d500e0268498a7a302d49e85093a80623fa61fc551164630fc620c5890b2e4c1461e4c3f9882154461f8c3b212630f49fcc59f26094fd60b680e303264efe40093f4a57303d492c4c438146036261fcc412572178c61f8c43186a4f24999c5290a3e30dc61c848709424ccc2a453a98cfe1532621c551188530fe38b871b187e4d3634b9410a57315440428a9d164601dc61a8c43934a310a5cdc4a101c62e6c9fa4c1fa57215325cdc877097526a643b84b8934b169c9824551a752269461d8551284230f24d2cb23277e30d42cd8085153a01dc2a88c3d0a52147c1008c3718722e6c24384a101c605b425c887727e915469de93a9277e26944d48c1f18764fdc9a68550983f4ea45918085153a4efc61a8077183e4fe461e53a998822c8c9df8c350b36021454e8077275230eca158c3d0bf6147c1008c3917361284071816d27ea21dc40084b9032612140a28552a8574ea461d90938aaa424aa14c565032d4ea62f19429187e1c6c9d48b23277e30d42cd8085153a14a428f8201186e30e45cd84870942038c0b6854911264fd2a14cc4327f31a5c29c8b23277e30d42cd8085153a17ec28f8201281630e45cd87470bd61284071816d27f1509e2e984fca84b094c3ab8672a77f14bc9df5423808e024a9f1d3e310a950862fd936ea83f1cd43b5541d80c2024aa0dc0e311e9506639d83cf0ed9505e445880ca65b01a49965415a7421762a09c69b0e6a50461e7876aa81f13e406c522d8e2e48b2a06c9a30995502e1e78770a81319343d052fba5f60642a03c75506aa1c52a02d22b01b1500e4458506a80307040fc53ff8086024a9fec6190e894fee25e93e5912215220bfc17f27c94fe644e93f59016222447a53f3810a2a745918c3d0b2e4f249df8c3500ee4fd461b85dd0bd222bc43b880127f230ec9f993bca7f3021454e85dd0bd222bc4008877115a19fc59180770b2e121c60f84bd0972152461f85650ec6065a9facc3d277e30d49e486d127ea30ec9de93f78e661e829fac085153a2c8c03b93bd183f176c4d289a9183e4d129f9c5a3271a1ccc0a29335032612149f8c56509714fbe02080d90032024a9f6c5a126dd4efe9df93c9134a26a42d693c0a7d74e8498653e9a6f64f9e9d0879aa7bf05bc1d38196983f2c8c1d083c3183d4f269e48c3ca78f128428253ab8cee228c4605379808e125a9bbc4d70bb1492e0c2924aa5ff240440781e2a5d34a64324864d0f3d310e6218c3c8a074d5c28152ab890e152c272911391062252042c535010944462f084872756152a615c1670e89303606681d6934f) (q (ReplayFast.packedGroup 6 0x38b4aa08e9925123a7ca95c6b12a554a262f985f50d3e0c1432a8bbb195e1b9c07188a725115506a908e2d05ae3a3413595431b8e3a7c08483052a7e2ada46cce8d1d0a5504aa18e9f0d3e0bfc46c55438be61ac433186f0aa833a147468283078e0ed4475845305f6325246cc5f30bea197c37388d9114e1f1441a824b0656015402d810301f238b2a9fc1311cc954f6056923eaa770dc40ea553981fa37baa9bc5cb03a954d608c80fcaa6722aca32552d8b961724a96553188220feaa97c7710eda1a0499354658b165192a96c35107f954ae33686f0aa5319e4a93c8a91051549603080f8aa47172c0e855218be617d4056951f80d60402a8ec4390dca3d0aa42c5b10ee1066e0cd9484aa3700e42469271017954660189226aa2f1aac16c92ceaa2b49b435f55138caa544aa85c0992a15544e31894b52a2300dc913550fa4f21264023828aaa1b131493c550b8d460be41958c5f052d542602d865b05fa4a36195928d0495541e2ff86050d7d541610781d6aa07168c3999334aa03131c3218047093550fe2c6943e919718ac46554ff8ab615942fc880703bd53f606b81d4a9f740548a182d123b553e615182a9014e0bc2952c70d254953de0238643098e1262a7ac20f079211c2a79c15d0aa550263249408a9e345341669020a29345248ae9033058647628a4d14920360b047f75149859a0b1c8a4414186f605041ae54dfa9e2537c80182b91fd5537e15f94dea9e340d48af82b7235d53bea7782bb059a44eaa77d00b056a3fc2a76c73f06e945168c89145056a4752a75c3c729d30cc42374c3f8b1630faa73c33f29cb0f1c23754e38eca4092a70c7f3116930c62c58c30a9bf0b4489a54dd8d620a8aa6dc08729b3020401454d783fe52e2a6ac50729a716d42fc54d183fe11caa67d0390ebe40caa66c5372997144c38354c9809e014c2a954c783760752a39d473115916e6406888b101617bc07184a1113a16e428254c58376074aa61c6cb0f394bc62d092f0a9831aa426f54bf828600a2a5ec2fd21c552ee21a8502981b0124026855282cb059460645038dca128426785030f4d52e60da81d2a76b49149da54b7814603eaa5ac679296722a440e54b1841210f423954af838207d2a52c33d294952b606781d6a957201c9eb54a98f562e5299fc1ff294d06f60de933ea94f06d40e854a5842611caa51c63127b9528633c807b293f1f64463549d9b5e1ea46d6549b899e141aa4cc3212029525e369879c978705bc5e140e9830203a25b4c58f0b322da2a4ac6e520b1524e178925f05cd4d662f5935887130e240f2543f8bc2121ca1f505b8212416aa3dc4a128f55246a488d210f5e3462a48c7a90f6a346aa47c6d305e1523663f87af1909521ea43948f291a463c1668ffca91f0ab416182c12005523615a82b72029521ea4391431fce0aec8975487a90e3f941639134a9170ab416282c1235d522615a82b923b5521e15882af1fd5521609f8186a907477c81082bb23355206a409483087210bc5de5483975a10c46395481a90210ac21b8baea90310cc2138435179d4dd62ed9374a8f31654a3c533182da4cc49d3547f80a24a62a3ec0770f3151ee03b93f4a8f3163c2ce8b84a8ef17842a65475970e165c6d5547390fe13aa889c5e109d6444c2a64aa38c822a8aa38c6d10da60362a37c5f5089951a60b781948a97121c2a54cdf8e921d2c66f54678e921d2c672544d8f5236baa25cb0f0f5e2c1a5e1c16d17854ea6243943ca7030b7c0cc52ab82de4cc4a2e4c6786620bc262fd283106d315e3d38c4f8dba1c1a623c43b181130f63338256985f20243c793a8984700440494ba58b1a4aaa596c0ad0051237605688dc965710ec2374aa38c7e1e82407c6b10549026e042821701350e26a0b8508813702141c4809a8d27519c3d04389965607fc1c4946118462cb462f8aa3174a31ac633816d0e921a4c617941108621dec404880b101e200448087a7182e1b9462b8c3d0bc214646274c3d8cfe147428c8c47189e01dc24381970ec21522611cc23289a2cca611cc23187a3192611c6932896308c61887af2701308e6118c319f7a22aca324c23986606bc9d3842d18390e260ff8b2b18622cb45518ba5184631ac0b6874d086e51bc63383a728d230bca08880b100221249ef838900e201dc122833f078e311c34c8288a8d30e9c0ff8ba5086e1d340b6878126421e7438b86c528d2119c2348c1728ba202c45c880110921d9c9ef83890cea01c41228288a8df26dc4dc946d87964d12618cc3116665184a26c7af165d30c66188c6528c230f63d78c609863518461e944b289a51944558fbd18620f1c19f846f08224e9c0d787af18655136a36944ba89a1ebca25546d8f024c843ce86c528ca22ac7de9469082205b40f180e128d730643d78c1ca8d306ec1fc83fb06d20754a22c0a7054930f661e87af2889519e380876aa8c31cd41e58550a8bf120c2ec4c6398c6517a93dc64f0e89026e04d927b28bf31a4a2bcc6b0f52319a93dc09b18c7302c63887af18d9309e1e3828898171ed43d58c6e98130eeca2f400d915200323c2c41108dd026e04d8b2d16621eac599409b810a07fc93d8c6302da17bc0428b2b184e302429c8c0b137226dc5518c69188e31ac2f1877700ee1e146179411035e2024405880d113e19fc40087f10326) (ReplayFast.packedGroup 6 0x3b64194845d04fe3b22263c6010d463b52015c005009a13ec324849d093212cc0158df1098d001611880050465131e5558649009a13ec24c86290d461274409881910561fe414b8003098e059c6e1402b896637c431486a3006200ac96682309be318c432a94b5046500ae2598aab006208c440c881d0ff222a401586311bd7195433c4aab8be617d417c82ff060a3a94719884180d6028c080402b805618a62618ed88057151401581670986397a300c5f30bea3b5417c882d052e390c04a8007251a547c75b44c7809a13ec24e84990a8a131c17c802a898f373c2638ed880570a5c005814c800b18ec318863d0c061804314802b00060014018803b15560be414b882f108237ac7968e5d1e9e0da478783e1069d37ae27d84991b861f3c7ac94f71bd5370e6e184c71cbd379610f82ab107220d440b882b046a08c41198003006200ec31486010c6218ec31b88eb05be2aac17c829695573b547288ee509f6153ca3f48eb9bca3d4a1a9c2e305260aac70788eb155608c440a883708c20d4a555c63b1c4a18c470d863d1c2e00c401d8dbf155637c21a9c5f30bea0d4a475ce0f0be617d41198815106e11841a9c329065e0c14081953885c70a4c155857b0afa15fc2b683531caa23ac409881d1046235417182d905ae383c70f8e110c6e398c6fd954524523882731c2d70bea398c6f7805b29023884aa18e1b06724f6c1be844aa903016c18b928c9cc717cc2fa8e6285c70a4c72a88eb103a23541a982ab2902384c7688f2905c63d0431b87910dad520619c8ef6a51318dc914c69f1e0d3bde2fa928908953956149823b055617cc2fa8e031caa0ba47618ef71026208c41586f51e0620b471b80a3020201ac02a8ea906164a327a5c11701f939561a98e03052608ec15582df1dfe18dc1198813107a3bcc77885f51e96113c225844906fa39527a5ceff0c6e08cc40c885f1de22f0477f86370466207446a8ef129f21a74783c7910d7939561ed83e91dd2210c1a58e550e1a3c1c1b7845f1dd92f061ed92d686a70a4c11d82ab0b9617242fa841106a60f6c1fd83f906a23d2c7018ef105be3bfc31b82331032217c5e0922918f22eb42128406a45348a421b841d192a0f1c7378eed07023aa4a908e3702624a1a914cef10bea2eec20f92d6978317d45e084350866106c5ef83c71dda0e0475495212a8a38dc18c8f02978317cc2fa922917822f1c37284231e062efcaa1954524fb0f1c14152298be617d421c8cdb01d638dca9a8e6e9e970b6416b8f4b245249f421c842118ce333a93ed2290bea2f1c6338423177d48a62fa84350866106ca404f4b8bea3d2c9148bbb083e54fa914c437083a48a27a5c5f518f22eb4633842518e90d4e11d8f4b06a60b6416b927d2a465504642842118ce33eaaa0d52324fa109421c8c6718f5548e93e85f5179e2ebc2118c67179149f62fa927d2a4610bc20c953f98ce2ec2a91d27d0bea2eec20a948198ce2f7a93ec431082e10b4914cc6719290d4e7a582930556380c77882df1dfe18dc11988131032208c42880a704560aa491f86170c3e188478192291d52548471b831906a6006c128835d18fa3ba41ee8c8486a710442be857f04ae0df41da839b1dda0d4c22883ab005201040248dd3031e3952914c5f30bea197c18a824b00aa016c0808e369e970a4c11d82ab0be617c419a8e031de20ba476183df1dee204c40e882b115248a478186f30d4a3bec318925d0de23aa43298677060e523277bc21f0af615f42bf856d046a08c495e8ef700763c1c27d87cf1ca9398e19980fc91d7087c1558235046208cc018803b0c6218ec31b88eb1bca0b8c70b8dbf1be22aac7124de59bca398c7af8f4b1557153ca8048eb9ea60b8c70d48d9823603f2149c23b1bee236414994812a46033c47586fb1d3d23ae74a8e890be617d407e88eb1c5a49f4188952d08922aac1ef8e96aa470cc4a40c6ff05d14a3632f824a852708ec46c8e891bee17cc2fa8293019e03f44758e2d06624a1c17b8e8c91d73a242f985f501fa38b4943830d1d2e23ac944d52d08914a1e2f985f5177632bc0718ab6852708ec46c8df705263a242f985f5019e4a3474a80fd24fa38b4a9684491d2e0f7c1868aaa852717c42fa8293250e399293ec5cb0b9217d4475844b07f631f62fa9480852739940e68e95089e3a2415585f30bea033c07e8e2d013a0f1c1b983311d1a31f417b83db080e49f41494c7d8bea17cc07e8e2d1d1a0bdc55583df1d2e51bc1c89288955717cc2fa8baf18fa038c555528d82b6083ca914dc7814603e246cc23b1bee371c46c5287819e08726e3c2d71d1a3a5405382ab0be617d4aa095431d3e371c74282ff0cbe4a1c71680fd0202040c02a928ca50f016c1258823106a4a1a6e3d5431d3e0b5c74695211c5a0c142f8826b1b8e0424a9f8ab10d2e1ebc559554185ae3a3416f8e9d1d2a0aac74c95412a4238b4aa28e9f060a551c081832b106e22ec3c888daaa8f3a6474f86551d1a0c1474e869f0c5617cc2f895492a8e0caaaa4c62b0be617c40848dc704ce3a4422e83292a8f20e441b88c3117619e435f84b309c214daaa2c5f32a55550616b82ab0be617d49448e2d01fa046473252899d0a3a6474685f10bea54240818e6505060f1c1e6821c91b308ec6fb82d71d1a0b7c74e8e95014e0aac2f988d92a42)))) (q (q (ReplayFast.packedGroup 6 0x8ec2ef8e390f6a355a71cc3cf06e60dd40a287170e7630fc6a64e338f56001405a8de71b960ccc206823b0f5e38cca478d549c6715f42b683cf1c5f1a5c3b84e25800a02d411d8de71b960ccc20685f10bea2f7c5ec87ab291e2f72710cbdf0f562f62206c005016a172c2e48de71b9610346f783f9066621642294e1b8e1a1c7a42cc5f510b22ef6212841f08322ef242cc5f510b2331420b8bc690b317d4209841d179d114e2298ef2881b0ed46f388590afa15fc206839a90b30aac002823b1d1e23a440d87e3006e02d442c8dcb8b9637ec0ea485982063c2c05d80971c7204942308ee8881b17d422483db06fa379c11d8005016a0aac2e585f11b960edc10e81d502060dbc70d8e211d421c341a5883d10b21e3c2064e21806e23a4409881b107a1f8c1a4800b0175386e74a8f3d11d21c34409883d0695372e77b8de704760014155857d0afe0dcc1ce95211bf6040c70d8e951c7e00dc47480971b96206a70dcdfb0666385e22f84611dd937ee2f885f502b608726f7c5f50895379e00285cb016a074a6f2ce750bea0ed422a844b1cf1377e73a845f1ce137662e585c90afa15fc2fa83f9073a112a6e5c7e30175370e78d84631de136fe21b842b17912f062fa8c7b176210c464a48eb8bea1122420c0592519131e2148cfa85c70c6418a8e372a423aa2149c30505fe3904a908eb2814310b42178bde813f0e04124402b8bea108c2108415179d001611d82e3063a001401582f10dea3882015c23b05260b8c002802b055600c41188813104620ac40a8837098e206442f85f30bea0b7c053809f0142040c191810901fa39247268e3f178248fa050c2ab05c600140158293006208c44098823102a20dc11d882b098e01c418e80a12a8a550c142481f80b2093232ec5f10f6218263dd87b71b75114e2308f2881430aac171800500560a4c0188231102a20dc79c832f0bea113c229845d1e86112c06780a0898f01c418e821f05560ba417384c70cba207c30486f3050918262fa8f391d7e0164123824b06fa181414a83db07be18247a1481f8be617d442085f50dea3ce47268109256a0c9c1ed83e107be113c78a8f430722111a32ec5f31dc21bcc76c8fa924ba3a92263c5f30bea207c051810101fa01ac08c8e6705e639aa015c00505c60c74149823b0be617d401582e905ce197440f80a3098e04046e7806b05e6372a40fc5f30dd6497440f8e3305e638ba40fc2f705fa3a92375cee105ee393232ec6f51dc23ce46f382ab098e393440f8ebf0bea09ac7aa86310466204c40a882b106e4ad41ed83e107be3c547a183910c13111c2278328898f17cc2fa8f4a86a7040c07e402b800a0b8c14982ab00560b7c7108dbf0de6386c31882331026208c1a984c72a8a37ea263c5f30bea196c125805500b637bc056810086a717cc2fa925d1bf60bf46f780ad06a500ae00282e3063a0a4c11d82ab05e2029c47588131032207440a8823107a217c46a88370056131c3048de70bce393417e8ebf063a09ac3834609814e17cc2fa95450c12372c17e8dc101fa04646e24609a47e0f6c35885f30de2194caa285e70cba38bc75e83010c6e3acc1f48eab0dd60d2c3048f068dd717d41be844b089e4b5a32ec3db05fa0bec72083e91c7219741268009069119762fa837d06fe112c1e38e3a8bcf17cc2fa8352898f17cc2fa8f391bba551475882fd1c7e0d4e030810080570aac2f382ab06520aac2f985f5089e00ac1a98f351e723ca431b86b12a8a1bc422582331d62194c1be8813104609221a9c5f5089e15f42bf845d0cba112422583e9014255141da839c814317c42fa8f271b863a0a015c44f0be217d422985c50dd63772002c2e305260aac2f985f506a6379400282df0142131c2f380fd00551bae3758e749b870edc10e465d8be217d473c8ddf0dd63c72015c2ab05260b8c1a98de5000a0b7c05084c70be217d432e85e700560ca42278dd908ba23ac40988232902370a475c21f046a08c411992bd007618c431b88ea9bb33cd471f863729024b2c1194dc39c5238ec375c1a1043900ae15582e305260d4c6f2800505be0284263865d0bea00ac1948eb1089e114c22e8eb30c523ab232ec5f51bba0ca4227845308ba377c6ec8629876a112a015c2ab05260b8c1a98de5000a0b7c05084c706520aac11d829305c60d4c00282df0142131c2fa844f04d6099c2e2802b08ba3c74738844907d207341b9402b9bca0aac7988df1096600aa2e2c45308ae3c6a263c2ff060a131c7248e3f0c6e1a7c119881d11aa3c1a263c5f30bea03f4a9081171b95028616f8de5055617cc2fa80a105fe0c1418184c70b8a03f4081832e8b8b00c4118881d11aa39249448e3e898f17d422784c71c7e38bc720845d08960e2c71d44c78be617d407e81192a42399a050c2ab1bca027e2f385f30bea0ca4195810908c203f471f402b81ae17cc2f880a0800b0a4c17183531bca0c7411d82ab05d20014409881b104620ac453886f0056027c26385c48c031a8c14b45e782060caa263c0710af615b437f84ca813f0aac263803f0c7a1ae46f285e7096637c404f45e785561716555832b020617cc2f884f90a6d028619581030a6d027e26384b3091e123429c85e115561804351882d052a0a5c050809f0bce13ac43e88850b8a1dec37586e70cba1412300cecd1b9e) (q (ReplayFast.packedGroup 6 0x39266ef8469066617d422482591e3a0dcc1a08dfa9c3f17cc2fa80e11bef03945f94de79d32383c6fb82cf1c3d23662f985f511b1377e6ef826d067e3b626efc5f51e86377c22583b51c91377e7a1822b000a17cc2bd857d0afe17d42b68465067a03f46f392c71e7e0fa43b8837304fa01bc6ef4f438afa15b413082650ee2379c79fc22b000a172405392c727020a941f4879d0c1e187c1b98c2b06e9399600283031cca02126efc22b014e012415286210cbb055401443038cba0c0c6ef4dc3814e4e02181c65d0606370a2e2c57b0afe17d403782510895114e116822b07f90c0e181865d089e17140978dfb0ada15fc2f885f5043a06a4137837306a208b479680050b96172422583fb014e0a9431084529e7b3cf476682b91e693cf615a82cf1db93cc61108fa89e5b172c2bf83570285197618183b5079e171422785cb0b9217d422583f907f60d8c05393810f3e1972793c35108953c762e585c90bea0e2c1fc4f1ba96619da78ac22b054e3c3e31080289cb70ab474a43038bea113c224830288a7171422785f10afe17d42b68dfb043a06a402094d886ab3cd477882c51d290c0e227830301423ca2181c35508a60c0c73c445386aa113c72d8e7886ab171422785f10bea0d5472d83cd043a04bc2294ee585920abc7724e5b876a00aa1aac5c5089e15f42f8857f0bea15b41aa812f043a37ec0c481a91cb600ac785c263073d396e1aa857d0afe098c13e839f1e7e09bc72d8e9706f60dcc01d871106ba18c409d823725aa052a783cea1046d3bee05382a09ddb1eec68d4ee59e824b947684ed98bea0964724844a9ccb37cc73282cd1ce93ade09280fc87170e2c22546298bea18a2708ce111c06383c1608df69c233b9474682c71d29171675b85cb0b9238442e28ed89dcb0b0c1668ef09db3113c2fa865d0772112a708c5cb03aa113c00285cb0b9215ec2be85f10afe15b41b7836106d61e6c1fc865d077200ac7088f291e8a3a5c3c782cd1dab31a43d98c708b8b17143cd4eb79b86379c22783411b953ace0d793a69d333a6416882cd1e693ab633b94b3046d0d561aa8ef308c63c72755c81b0fb201e2754c7f70fa93a9603d8ea18fb2206a74cce9505a63a72748c2b12a153a3e1fe84469d0b29f43d78a729cfb1eac6a74e178be215b473e4dc39c2e370a73eca2d143a1ebc3d58a2127362892738c5f11ccf28b451287ab143919762f8865d1b821ee43d68db89cc717d44fa8a2d086225fa6dfcbd7090e2f4242cca99082e2b32263c0e31c5100ae2fa8859005636fc2638bde9cbf10c46604c7d8d420a5a46fc8df192500ae63e802b199d397643b93909cab17c4a258b0a9c9315f42bf839f073a0ccc77b4e45991e32543d78c909c870fe41b1879a9b8317c46e0865d1b7a1ecc6db4dc18be235646a887af1aa902862fa802b1b8202843754e3b8be232fc65b8e398f5e32ea719c0cf03a538b62348e6a9b8338b4015c02b1b8138b62fa86eb179237be21c8cfa97832b743d58ad68dd717d464a8bc10dd637ba712cc8b01c62ab26f7cde51762107c5d64de5884a10dc63a4dc18bea37046428425175d37062fa841708322eea555c7b90f5a32e24c4c5f1131232e43da8cbc93131eac3d48cb491bf17c42f346eb8b96172499246e1992a1ea464845e7991e1eac64a45c586de0752171ce950f223a72149caab0dd5037e06f8f3d0f1a3cd206fc7910f1e3d7a002cde50526001405a82ab0476319c19883c705ce0b8c2f38def11d2207445480df1c9a38ec2e286ff1c891716318865525c1037e6f788e9102a20dc22780df020e0cba1a3c05700f5037e46f80971bde23a440d87e31032217c4098823006e3c0c77894811d5217147818097006e087c22785f30bea09ac77d86310caa101c05d83db01c2039406f946f17ea26241c886e10f7e3ba41a3860a91bf37bc4748815106e206c3f1881910be204c4118037089e370495494811dda3bc475488df04d63bec20383db25ba51ba6f7ce8d1d3e38b41828dee8bcf548405685e7050137be74f8e8d089e4aa408388390f8a52047428e651bde1bfc1454def9d2215f42b6826b1d321dc43b2813515653796a7582929b8337047814dd3820a015c03c4dc19d3e393447492932551237e46f8e371b82042c19348df812e4adc2e2c0bb020a374a206d2cb11d10b6696594808527103400280b504760b6417383330526114c6f783558b8a3bc42288eec866717d41f4844885b30a4c00280b505b23bdc1998dcb1cea39e46f2830388a239c216cc005016a0b641998dca85b30b64149823b000a0aac2f985c91cca3a044748637103a22a41818e830d62550c3788e7d0ca619dc3ce865c860723a440e88d51d0218dc9148e7485270cd400280b504760bc417386ab081a08b42e581d303aa05546e58def05c604d4140828b11be548431f86670526272c313835506b24afc154429385263892171c6f32a8a0a0a149c29306060b8a149c2931de538967268f4306023c0a6f7c5cb06c207526f3c5cb03a51036206823b000a02d42f88de71b960ccc17882e70d5608ac7128e331aa638e46a88def0f52353a6f7c5f30be234fc6a98a1d079e0dd499386890506094c3368c8f1bde547271cc005016a379c6e5823b0666523a719c005016a08ec6f38dcb066610347198e39291e356271cc40d1c66) (ReplayFast.packedGroup 6 0x178444f52d5a7ca12da4bcc1af28711c461bd83730e220d724bbc97712f200a2966c997133200a2963c3cd03494af60e8815525ce074a95bc5d909be1aa43ce52b583764abe0b381d0a553167c944c167266d152e2f0854a827f060409f80288827104c20c8bc6a50f163498051118b1a44423b3c59d0ecd3a5e1ea8e9691d70f1c4754de58872379261fc5db187d49763188232a49b0ab4a445235a8f251d27d4c17328b93d7e2ce93de8a9f19342a7419b80c6066a5b4c59d16d13d6605682a0846b0ecc988421f843e08d2620c58b0bb631027a2c1771e893d562cf8552842308449b540f183fa03c27a7c78126a53d2e0da81fb03a11bee1a88241047e1bea7a2c205246d3d0e29e924c9213133c4844f4186f60dcc38887448ecf1d2c1d38766916313b445894649e7f07042fa8e549e7b07040f84f2d88fe3c760b385529e1f133c9e34f039e061ee43da8a209e0728943dd8a789dff480481284e323f93bde39a87a09de7084c9b34ee58b2e1644532412b8426056c0954ee1841e4daa76ed34103a53b662d193349da3167c99a4ebf8f0e176275ec5f31cb53a7e38184769d3b033c36981d31d33175c3ce4e97867e1a5c1444e95878e3a3619f84769d1303847e44e83845e537c16794ee9d030fbc2ec4e71a9f20ba22d7c5af08fe120434c92349ccb2cac12b4e5b890614fc5504e558f021762724c431285939068eb909705ee46aa71dc5a529e538b60da85d89c3f1774267947328c922c644188b09c27384c3dd8e178f6629ea709ca210f5e28b26fdc47f09061b4427e4df38b624e6a6ecc4771b8309c41ba4c698b46154a618c5b10a7e12043a9817b0b0d302e0bb83d72645077e61881de95431e040dd85d89313370c1fe48eb84760cc414548df9422121c50c48d994a629142438a6c919b0b1415c82d12392468481280a711991bee1cb825104a64abc92783f88dd708ec1ba454f8a9e126a24ec6630d5a189a232c46518260384550446581d6038c54d4355893a00ac050847706aa028424e802b041e11da149c2931d863c0c1888e3686ab001437583030b9215f42b6809b28324d4c23283548dd7028470880df1b861ade35b86eb1d9a0b0474446eb855e396a35bcef11d1a0ad4761449d878e00aa232c5f11816515a1aac5f118e231b43d78c688667003c00c80d881bf0d5406f82c1059e3bfa06fce8d05923a72063c04d0c921272015c0a1000a0c0c042802b1c22031c7788e8d056a0b3c7618dc31dfd031e0508005060602140158e11018e3a5415782c91d12370c74e40c78142001418180850056384416082ad06aa370c766402b8606172c2bd85f10afe17d4113823f08ca00ac1e683cf06be0dac12d8273043a050c0ea8119018e01bc35b402b8b9617242fa8333005654b422583fa80570ccc23280df2a6e00141818085014223ac375802b1e523b441578ef28dd708fc11383030b9615f42f8857f0bea15b41cf928b02fe385c12e80290352031c10e43338666001406f8efb2a6d0cce23280df2a6e029c2e585c90be215fc2fa856d1e5a0ccc1fc83670dd606a4098821c8dd708fc11383030afa17c42fa856d04ee04a43b7821d01021ade01485c5945a28743d78a208667119406f9537047e089c1f483771e5a0c0c2f880a7066600a45168a1d1ce21ebc39a8a20866717c42bf85f50ada0ccc10e808103510cce09481190b89037e1b280df000a0c0c04285cb0b9215f42bf83fd0d6e23ac1cd802b1e520ccc76840df86e2001437588d701bd1bae2be85c906ca0dc438a8241044e172c2fa83f901be1aac37580250c4e3764129844a81bf17243cf857d0ada037a375c005033111960028303010a02847378e7508ca0abc1648e6b1b863a0235bc0050606021405085cb0b920ff477b857d0afe0e6c0158ef31dca3ca2314cd4d1a8e1ebc6a444659cde39d41638df281bf1db406f8dc0867b1eac6a143338576384a171ccfb19ea1ebc67b40a18b96172419982e308220fec19f80a085c70b8c19984651dee11a42f985f51c520cf407e44658be617d472080fd024a39e2171c3330dd60b8c2328ed11e520ad41368e9688cb0ccc2328ef685c71bac19982e30d6e18a41888ed11c5a3bda35bc2e30dd60ccc2e4857d0ada1bdc37d8f3d0f3a1dc435b8ecd1da23b743c88ef71c3e0d0c72a46b786121adc15e8eb104b23a5235bc6f71d7a096474e46299dc23ce418482b50c510b8e375833311b20c0c2e485c70afa17c42b689890eda1dc434086410e6a1ca43808f3d0d6e237c1a1928713b60b8c3d5822713ae189a4edc9db13ba189a4c4c5f113120d0c72249898be617c42fa928713121ebc5da8ab11bbf038c65449898be617d46558bb701c62aca46cc5c90afa15b437b86fb0f3a1dc44c48e3a8dd70014181833f01090cce19f83328c533a7c12c8ebe86b31ac4967433386660014314835924d223641818e791d0638a418c86ea9b97355c3728d4086b318a419985c90b96372c1fc8ddf0dee001435582a5004a0d64115857b0afa399432582710c4e09643394ddf800a0c0c04285c90afa15b46f3835f06ce037c3cf876d1b81372e0028303010a02841518e131e521aac1698f408c530d0411580050be215fc2fa856d1b9608746fd80a7079a06a415082a5008202047968f0e866717d46ef846908920ccc72486291bb1))) (q (ReplayFast.packedGroup 6 0x57c69398d8a987717742fc88ab1f7a221461d55ef8bba17e2acfc4950f5e1eec3da85952b3e2c3c6ac820f172e57bc6d485191b2e17742fc88af100257c403b851d1af957c67af8c4719d54d2e313924f269557be0b687b50f5e1eec6ac859501c657bc6cb87858bba17e43c288aaabdf05b43da87af0b2a57c42db85f911563ef4442941b2bdd57ce2db85f89877133c0718c3aab3f57cc2ee959f041e1ebc3da85f7172e52444798cbeabe7567c10784950f5e1ed42fb8b0f172e52446cb81af2be214646d455f182da1ebc3da80e303ba20347de888b11564f5c2da93c72bdf14946be55ed88223022af5c1dd186a16dc44288ab27ad57a64068fbd111622aca6a47859f7a0cfc1e3878503c5579e5aa8b892bcb06bc0ef545981c25162acfc7b50f5e1eec6ac44958f5e1eec3da8213092a35629bac167298d125624a82132b3d12562709273041a1eec10987af16ce1254667816d1a9a4dd43c095e4a6eb1ebc10987bb041a2d9c24a8ccf074e35343cd879d0e2e1ae49ba81452bce531c05a8e1f0a423512af3c7af0f762d9c0b68d4d2bcb33ec0d7842903bd125610984952b3f1ebc3dd852d1a751256109820d0f5e1eec3da84e11ab22d9c93987b50f5e1eec6ac95e50f021e7436286d32642191c0dd8a290eb6384c2708d4d2b3e0e843b2835100561cb429983fd092a189c69792630d0a121c7a3559f8f6a1ebc3dd8d5926421c5c3c0879d26ea0514acf94c6a4e71d040b393530f42175c93955e58f761ebc64a87bb0f5e33ec2ee88f282bf0f340af53498af205e49a443f787ee0792aebc0b52bad578e3249298abc306ec22955df857243aaaeec4fd0a9f01442a754ed90c620a224ad27929da12520a9c55327c24cda0a1c1530285576e0b9841d03c5576640a8236abaf04e406d8504977b10945de54b582b6075a9efc417084a340a6f8c2c11be10336a5a80cd27bd57563a0879eaba7128425c55d1885a3252ae7c439190d57360ad9504ab9717540e9523b82da48ec0ee55c980c200a2accc16d02e62d12684c31105353406018823683873404acc8d088287070c0a1415f810e057c0d255c789ee50caae2d2650225570e65680e31569565eacb81e0ab8306bc72455bfa456137aadec06b01ed56ee0719056a6e3178c9b84493892638eaadcc3a9266126a64d488aeab6f1284a2b4e5f886e397aadac4872b67163c2f08548a79338ec810815d2791515e07184cf28ad56c616d9542ab5f0aaca0255ad8c921252ad5c17b01220f049234b3981c22ce239fc73f0e5a189a59cc0e316711f863e287e0a8af515c0f155a98d6a137aad3c3230221158607184cf0bca17bc0d784170ef20784aca88090ac2227aad2c14503a951062679440a9130854a4455a38b3e4cdaad0c51f18b9567e3c081bb06a22622acec4851ea9566e2cf8c0d2ad51b2e9d086caa7973ef49e55599890e344aacbd265022156562f784cf01c651740ee855f2b27227c404559183924922931d2630355563e26792d6ab13059cac4558d81c60774ac5d41729353c9e1fe8f2707f556263a193368e571f2441346cb8f3a1e6c39586caab0f222c44a55858bae0752ac1d3e12a5a154aac0c66d05113afe311862109063afaabfc281255a0a2aabec00f01b155ee051957980c203daabbc3c72abd55d635582a8aae7502424a5571842e11da721c1bb0f024d842338e42a70b4e1408953b7803206e49db414182820dd2aa3c0a301ed4f2602681d4a4e7155c9399547279155be5918083051555b60b385a0aad7167c99b93e11ea955a6262925709313d0e05982a8895b12b47a155678d560a9aab2c22704560b9a276c3bb051513a627485b509d9558e2b885730739558611d8c66a58b130c96253718b1e4dc2aafc33908ed54b62b98571073a4b9ca96555d8e1e1e1aaadc4ad0106132aaacc0e30a09555e5c5848716e142be8579114aaab183c30f8744a15f42bc0c78f86aaa70b5caa155518c9a013494c554f82da511aaa6c3950726161aaa5c36d29ed55262b685d8aa8f191c3248556aa8b100c5a849798bde25e2aa1c0a701b15506aa08431087231faaa0cd1b085a32e2a7bd27329ed54fe7de8fa8aa73191c3a2434f827a0d3aa9bc2e90efe53e2254c5f309523d0aa9ac6b9287d54b6128802896472c8c1455523885a3acaa90ccd300ee2afaa8fc6c90c4d5476475823b16472c8c04954eb96ae53ac2168b3e82ff06dc0bf54eb95122d5ca758b3eaa1703841908110a6a31aec05c84ea827f06d491781f5014604fa93bc20f02b64d42785cf0b08d9168699b85a124ed53de93c8556a9e7089c1b9533b8b4a4ceaa75c1af29b303840f054b5a48a4edaa47c16d028a063ca2743e5851e0f92a44c1bb1c6551d6a1993df092d2ef620e84171989104e5de8413179d51be007801101ed517626780e303ba515ea0b8504a897105c0b68eb324724bba78ec59f1e3950e65d58c5d01c62aa29b7c59f26dd50b68a5924d232d50668e09223056a45ba9f2c0d327bf058c0eb5381a136419415a907aa64b06e406481d2a6230ed48fcc23b0501467e8cf91b923f20f84908519fa62246bc1ee919ea6230f8c1ef91f6a603120429f8586a04338ec2d293e12675050e1ab814282eb40842a38fd2828705d40a152e7845a08a41ce52dda3ae477c2a390c08827105c20952d78a72) (q (ReplayFast.packedGroup 6 0x1554afa8865161e36d42ed94d490cb07642fb821d261e08d4afa859702da219455a8519087257c407586e52bd2078a432c5550b2e05b498788651966516c7de88ab0a323376a328d9a99671464656486581c630d445585f928ca16dc66e8cb310ca1b94af44c359f7a2214af687a5186957d62cb816d0bbe1eaca6a8ac1156e14642198afb01d657eaa6ac59702da57d4a6a84112bf74fcc0f155f581c2038cafd54d5867e569a11ac59703b217dc10e84532bea535411a95fea9ab165c0b68cbb1b7a0384a2d880d1f7a222c45594d52bf31464afc54d58dca5352affc5df0f5633a465e95fda7e63ea2afccda70f563692afacb0d0f562c2a3c2c5a3266d01d603a81490325127e24f8514872f05b445a87f3115e20044558fbd0f0a065a11ac43b076608d41cb55f195f21eac57d55ed910a3ef4071934383c607842b29342ab5705b40f155a7879611baacfc0e12b4d4ba602692e8aadb012cad855578842078aa98c23b06e553ce2168cc0a9a7108419180e121051b6636c82eea8bf14fca2f548d864a044293dd27b06e551ce91191b30566477aa27c22d29e52d061d48b408f07176c2a446eb81c6513a1cbc35107ea08ac0dd83f90f060e5c30980251e5a49543a286ea872f0d441cb81bb07f21bec129837506e6493c32381cd2bb951660758af8a7931ebc5cb53c78baa072427e533b90d2230271bc0e31c6d05fe0aa817e9c870eccab64e37986a15942844785a91e064a2e3c1af28b1125603b811288a7567c24a87af0f7616542fb81d908a6087456e85c70f024c343ce8d3b0d721b4c2ee80850bf202e4456887f09d613a426784851a8a38ec71b8d4c8b8f1eec3d784530b8e351428c87bb0f5e114c2e38d4519f6125456e81d90bee0874acf85951a7617742fc88ab115a3ef433f8c37199e1e142eb8e430a3a34bc69d87a10e2e4f24ada8d4c9c87177435c87970da64cec0428d4d017222c471bc4870a3a34ba3c2c5950bba17e4456887f0f3a1e6c35c86d30e2e021405c84e9090a38ec6a68c3f287e0514ad58d2e8b8f1eec22987af19f606bc24a8add2b3e16540718c3b1a761b4498687a12bba07342e395d103c1171e7de85b511561284a328d2f25e235322dac80d1f7a222c45594d30a09114eacf84950f5e083c2da85c70f024c343ce86b9151238dc57d8af10bba05b499087170b2a17e445588ad1f7a21fc33f8453099a1e1271bcaf10bba4c8438b8595099e17e4456887f0cfe1e1627580b5298e0514a3b92731605171eacf85b50f021e7436986b903764c3410787af0b2a171c2f9878516f62ccc2ee80b90bf222b443f84eb09d213342ec853d0a3a555a3c2c16d0be61e043ce86d30d7216543c285dd0bf222ac4568fbd10fe114c2e684cd278e13ac05c8c1c88a717cc72d87810f3a1b1436681bb08a617649a585750dde390c28a870308de036c20881e28f0b05b42f987810f3a1b4c9868e370b9a1e1465393c783760384931953103c51e163c0930d0b2a3ef445585f90b6e57d43c24e378be61e043ce81bb261a176429e8e431b161c0c595946519b2329c619d53f1155171eacf85b50f021e7436986b9261a083c3d785950b8e2dec5998b830bba133ca3945c7ab3e16d43c0879d0da61ae4986932103761ebc2ca85c71b0631742ee80b90bf222ac4568fbd10fe0cfc27585c1274e10441fc836308dd171eacf85b526421e04986879d0d8a171c24a87af1c6e30ca2e3c1bb0f0217342e384df245602cca63836907f938de071816d2b3e16d43c0879d0d724c840dd85950bba133c2fc88ab115a3ef443f81e309d6104405a83f906d2531a619c7810f3a1b4c0dd930d18aa329c071816d03b20c8407e8c331f52078caf68cd898673ef445594651b160cfc29e8e370bb116d624a87af0b6a4f1c57d8519092a1ebc9e38af10bba083c5448c3315994f1e2da820f0f5e4f1c5ab8d0f0a3205b43d785950bee342c2ee85f911563ef4af88cc5181210440f180e1291957c67d48c84a78f16d4acf820f092a1ebcaf893c70da21e84aee80b5039a57e428c8b82abf306bcafc80e12bf7146465755f982da07744068fbd0fe222ac086946500ee14646b592f11b394f1eafc80e1167e06bc9e38c37274e10446048c78abf306bc2ca878516f617742fc88ab1f7a53aa3c2c59502da1e140ee55f581c2329aaf8c1af2bea0384af88c3718f253acaf693a6abeb06bcafd95f1a61a4f1e2ca87859f7a22ac2fc94650bba57c22dad59f041e12543d78785159a2a24afc95f515e21b443d095dd039a05b456681af0b2a16d40758ab68b6b07744068fbd111622ac2fc94650b6a2c0c9e392f115cd57e69868af12beb1774619c8f3156d1e16acf820f0f5e165407195f516ae05b461987850da21e84aee80b52bf207742db85c10bf222ac44293c72bef149468147858b2a05b407187851a1530ce986879d1a161ae436985dd099e30cca39c5f9017251caafac0e32b3e083c24a87af035e57dcafa86d10f42577405a95f92bf707740b694eaabf31b442ca880d2bd257e43f886dd02220c743428706abf320347de95e911161fc445586dd022217e418e85b5278e57e2aeec5252bb957e636887070a4a2a8c5228a43274157762eb85d32bba0752afac595035e30ec07195f4abef16540d78c3b01c64c34afacb7b02da07747de88ab28ca) (ReplayFast.packedGroup 6 0xb3c16882c5202949ee93d92bf1fce0b4ca7d52bf8592555a93dd14b1fe20b1c8af522f8d660a8a719c1b503fa38ca2e1d5850f3916ee2f585dd277914062af8501113d03fe2e185bb01fe07922b3c2011349142e0f181e10aca159c2e085c30a164d5c3d3439b91560e6a60ac2172609304e100922e982300b431584e3181f12d42464b9987d248fa54dc3d51d1921d61eb9484831b1d242f6859d182214d454d93050a5e167c607851f182a121c03b8c130a721784ae984a110e621d444288990cfe51042a58b99031a128403b93ad097202d443d87d1036a4e940e74e5f82b21eb40424d158d6a0a92663c78129a92d3693d83768dd74d049844493835e105c0f041dd8a3202260ee820f257e02243759465198e1ecc6ce938d092636a45a68d6a998f34f49c684931a862d3469246eb83ba083c04492bf11563ef43758c37198e1eccaff8cda998f3ef461b95ff198d1bae11a81dd041e022467887b31a1d15762ae8431082e35122aeccf1084a343a044c1dd041e4afc11a80e30aba4e3404494651a2a1bac1cd95f70a4a35c43d98d269a2b34543d98cf28abb038c0ee820f257e0224a32855d0dd60e6cafb8bbd0926344e68987b30f7236d2689cd4b0f5635325ded47d0f561ee469746eb8862105c2aa8d4c8abb0224a3280e303ba083c95f82350dd62ef41cd95f727321a542ae4bbd8aaa34542128cf28dd75194071820f046a2ef41cd95f70aba124c68a8cf30f5a344a2aecd030f5651f21cdc1e303c21574af9408983ba083c4558fbd2bda02242e395c1082e3252044c8ab2bda104445a87f3115e21dc7de80e3257e07742d8820f046a2ef40bd8753078a4b9c1cd839f27321db433a836903520d9c038806506aa1bac0868c310aba02d49c892750112397a71bc8851f7a38da72fd3df19d92ef65de8e5f19f5156e40695e91116156c28452bf83ba083c11a8453276a4afc22981dd041e35043d98da6a57f114c10792c1257e22aca3295f72c061eccafd53b59a3e1ecc67b4c3398661ee49fa52bf81c606bcae092bf03c14b067de95c12bda4afe20b8d569e8706240ee4413977a104a3c1c58b0f05152e2c6854a9c931ad47a14dbd87220fa495f92c105511bee11386fa99bb1d34a5d416582ca4ed261ac58d27f5307e2c88c1e969b177c2f44397820653aa0eecc35020608d466e81dd1716162c28c852517062dc45a694ea83bb337461a839703b217dc081821d089e36f498686d10f42577406b809b0a4a1b4498687a12bba02d42cb851903ba20347de87f11156542ca328c97169a36726decc35072e149428c859703ba3ef46de88ab0bbe4f5a66ecc3508a633742aa8b9499bb30d41cb84530b2e149466e93f71af61464b068b4d1b4d3376229855519b936f66be8b4d1b5133766de85df11e632f22dac431035e038c2da4c3599ba586461a45b59c9253fc2da4cdd986a1eac1cb843103b217dc081821d046a3374afc960526325664af3560596de4bc428c8b80abf3155461a52f18b2606bc5a68e4899bb149466e4d6f87aa4c5a66ec397186a1554a0885970f5614647de88ab1ade2d3466e4d6fa8ca35ba91dc4f50e0d30d61cb8453186a48ec28c930d0da258345bf87a11f7a57744559465039a2e1c9788b6d2bef164c5a6523b872e50442cb816d186a10c40d784530da21e843a085250a323ef4455923b169a077c6cc523ba8ca35b261ac7ab072e114c4329411186a14946bc4c358b2e114cafc8b4d81c6581a1cbc235169a57dc11a8b4d072e2d5a5a7d5850f350e5e0b6823508a6347c1cb93f70a323454b048d0e872f01dc2cb82351a42177c2f4839701c232125a6c23508a61eac91d8b5316aa14649fb8b4d169e038ca3288ab110a30d4af685652c0948ee29282352476584c3d596172c331b4477b561782da344ca3288ab1f7a516c64156138aaa48ee11a845319fe48ecb0941dd8b8e06bc0b681dd2c2b038c65749a38ade268a9fbc6d127ed584e28c8d0cac1b58346d3941116fd5846aae87872c1f1c4c1bb560d81c606bc72481dd02da2e52b05c0e301c232aab04c5db2be108d69878234ac0736cc2498d7aa71b05749c655fb9a92124c6954235846a083c10684532bf6580c5878dbd0a3236a4b0495ff19d558260718d5902e610740f195ed115651946da849328fa164cb03c4a10b69580eafd8235041e580c3d985191a85580eafd8235041e083422993f50f662b6cb0195ff199958163d28508ac07038c3d981730e9a10dc0f18c35115651946a5849328fa164c2dc56018daa13f2afdc235041e083422985df0f721eac6ab8add0a323514afd8173199e57fe3a9942aabf757c42928d2eabeb06eca7e4c79883a108463c548f9bca333c2198c94a8fb34b43d98d7ca7eb35543d98dbca47712842cb816d00ee038c61a923b27ea16d43f5948ea477165c0b6807728fa038c2db923aabe3038c2c985e9094222ac2da888511e9555e1658fea8d0f1a1c3b854d5a4c60feaa1ac697051532ce0759556846b14b411a4c478f562d92619cd570f56355259fcc3328c908d60ec85f7043a114c987823510ca15546238a89172e2cfc5c585df0b1614645c185f911563ef4af68fa9082230245a34c478f562a1c59e8b890872162c2ed8519170257b4a1a4865972a1eac5c9423583b217dc10e8c4703b217dc10e930f046a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6ca628cd9028a05bc3a5841b28d21ff44238387068a262454e56458f763644100964315e259045bd83a9089e26946b18077260a147c2b98c1324b2111495f83b51f01590e3dd85351b2159062fe963f8f763642b1ed021092d4d0e4438809268550362d6940cac7716b43a983c3262916ae31e848f0b56087a0e7d3ff012601040e75617ac2e152ab1cc077021958de0748586abaf128426795d7248107960b9874d086e0792b19c4a10a114d462679350ac63028ca38562d9dd63b9c1bf8ea6ab0f133cac354078efa501a939c74102ce155c9a992730f4213ecac24ad582b652d40d2804101022b52b0bc88f110a409a3c2c73b0f09572e10593049e7b1b943d3420382ee080c79e559f8b321c6c9d454d981c2078621c81e0a4cb5364932959ea7e74fcc2e3551b85963edaa6cc42129b14ece03b935508c6044a357c1fb2c61137e35784dea24f121c35d912687cb4ecc1f2536d8ae64c8a9b0c42f0dca1dec3d3535dab9613f2607c62f181d4d26303824c800f197c351830b000d4c7e0fd9258a63b092ca938676a61710940b69456a58f439487e82b521ad4ae63698a9ca4e32c343d58b049eeb035caee417982f24ae2236c35108763dd41ba825908d9493693586ab25be0a9a90fc73526992bce1078af29e1705dcb0b41e58b72079275bc15b258d340630f835c818749c40614c75896a546a4bec1b512fe25f49224c35890e34aa60dd5bf0bb102ae05581b501f1306615f912e896312fc03384b0982f18ec6804b0398f62ec42148c74933f492428684de831b063460b499d83760fc4931418d9606063460d8c35010906360c68c190b52267c4ce93c099bf05142cd9468986b1eb460e4b2188824c2a581c18d02b230620c6c18d042e02143d88c1c831b14a4581936b1642063460e4b03a4b63062580c45b222d2bfe81385930bba4c7a57ecafd291649348c74afda286457c159913495e705ec1e4936d24ee15c47854ae9828a4cfa56fc57f26912b56922930895731d943b0921e955f545c3d04a91890e30d21c4c4a101c60e22540c1ed1d6d24f6017862d096a151c247933b0cf5081e17f86e881e305dc1038f3c819b07f407880cc927758e457f893b297a2b545798a810b3a24f4208843b087a2abc55c8b0319be2a440b787af15fa14bc2948adf15d203fcb1f493d960658e457f94bd15aa24ec49e84710f524d845804af392764d74a5e8ad5160658e457f821b0f5e2bf2562c43d03fe11c249ed4bd15aa58cc10b8afc927758cc57e94bd15aa3054a5e8ad52c662bf456285a715be24ec548820b263a2c0c55c877b0a3e14a45798ae919ba2aba49dc93d12762ba249ed63b2c5a2c0249dd63315fa169c49d893d297a2b54b1d8b012c6e2bfc7708ac52c7a58fe28f8af2ac7b2a040b68adf0b3a2c0c3a4843101fe2abab1dd63915fe1ea45815639ac662bf4a5e815915a958de2d483cb0ccb3bdc39a92950cc958ceb198b02827f058c09f5633a97a2b5449e893b0f561ebc580946d15fd4cce11d8f4126661834af443e58ef2100c1f254bda97a2bf43d98b02a63f4c7c2fc562b8da63bdaa5ed6332c5652f457f5633ac662c0207fc5ef094203ac07f8502ac6b4ddc31356338f5a2c0a9f2c5a9264708049825313841e573499193e501924c4ab18c1772647056c1e89322ac5f0ee49a246658f361dac3b68665274106560b783a7032958b636887a10a522bf458187af0e6a2bfab15c7b1160552f649e893b0b524f02918c5790ad648c24d4c593094226a42fc5257a4ae55aa94ac7390c7e1daa914c32910721f14a404e798c7239e2321c643093543b601d90ec9cf3151c96192950e451c86386813d0e4139de73c8e770b0d0f8e350911707ba0f8c87550ed8c6e48a2350c3dd07c243b214cc6a1053148a6167922924da489a781cf03143a29cc3db8a6ea1bf437ca5e8cb50f6e323aa5ec7b90f6a324286fccbb196e1eec64942d985b208da826d04d220a52f482c504da09a0c1418b90dea09b413417f9048ac532ff4b13cbff0f5230029e4cb91171e1ea45c6486590ca1ed49e454efa9de1ebc3da8b0ea9df2c243d48b06a9bf537ca7782d3057a3f92b12d625007600fc8665625a16200f48ad4ea180663a8403d55e78c6208da418c37f2bcd0a5e4148831000f092c0038296ac47084c9b08ef2a8d30e8ca3441e382e6078a9aac59b26a958862ee93d6ac3f0c8408755878a96561c282561d80c252dab0dc87f0cfe4f42b0bc1fd24b1584e2708545090e51d47c2560d82c6034c0ea52fba5f6152a0aec15d041e4d6ab04c13d0295581e25584caac0b009400b80d8ac07008c00a80d8abf71934a0144db89b61452afccc050f56300a750cea1043d57ce05682a8a9c3538408855e985160a0c0328256abcf208c41e881f0c0e0d329e8c4870a964f4427355d9a6ae142209fc1cd027d555e02b802d020a01eaa7fc62f1e6212344348820a9f718f4aec54eba1b20ab487554d582163e0a95fc0610126004407d527ba57e49eaa5dc1ff036a4abaa3ec43b0df54fee35982a68d271cd434953f7841e1cd437553f58bea06d4a2f5373841e0ef49b953498bae06dc9a453b5836a535c62181f0a74b1aac35383faa71b16c43b640bf812e02fa973c05b05fa092a960c1b503e94afe95f92c105820b0c81a52c1a57e407416694faa57f) (ReplayFast.packedGroup 6 0x8a4113828296d314e44504ad5936e021437585a90422238c9918b33175605b4294852f0a3e2da422c8c28938707b407e49bd8b1a121c25092d4936f0564375c9c5136e083c37549b7936e270c63146eb98c627144db83cd0dd61cd44de8c2115a91bae63186eb138926de4dc89b7138a0f3456a95df079a02149be89b9136e4d1463155df841e27121cdc0e32bee57b41cd4c6b8ea21a043b84c63938a318c6358085041e2a6aadbc695281954a619f942b0aa21a5c3a883712bd1549e1098476938b27146358c63010a155404d8a9a938b2714a938085137226dca9449c5aa4e270e04287b313862714a94d37d079a4d12a93c44f2a4e0f3474644758686082423a5527a4e6026a349c69308ed51fe2d1873327a551ae936821ea8731774afe4c0f8066303a9f4c01f004e061c98053b58b461dc29c2c07709420394089938f0a114cae0ad944ea59345dc8408309231d4b1624393ac9dab014424b49b582de4d524d9c9b513664f0272ed5030e6650249f44aaf86c62aba610c9c50f5e27024decc21137931c60da94d7276a31b602481d098bb085c04243cd876a0f32614cb3302da021462681d90a52238c28f8aa916d250e422d932a879b397410883cf07992da65548c4d18aa56dc62e43cd879a2da41e380850f6e1ec46384c258972121478e4b69879a0f1c0428c6d0f5a31ba1e6ce5d07420f1c042936f0a5e0f343d88b6918522ccc6328c4d02de14d4554852926aa01dc62a87ff1006121c33f88792b661d7c25e43cd9cba0f1c04283cd18de3094597841f1daa1e742eb852f18924dbc6308b2f0a6a2a943d0852900ee0dbca1b8c5103aa121c9f78fba9dab39742978c4926de31841e38085079a1b44ad68c51090e14d4552920d00ee11847dd827923c139761e38ed4879b0f1c1e64c21936e1ebc4e143cd879e4b1476a83cd076a0214964844b0f620e841009323036a15cc2c4935f03e214d455483230206036c4d287b10a3e4afc6268b3300ee4cac0898f8902de1fbc3af8e5d18414cae03b938526a94b2604283a1184a2cbc0b78535154a0c8c2978c4900ee4d543fe88031f7a1fc47d48ba704024c8c0da8573265607c276ac3cf26fa0212635ced50f721eb463552c5879e51ac0c650ef80ae12d403d949f0cf91fa63f488269cdf13dc96248efa8fe23bc35c88e49c37196c02d8309263923be8778e1b05660af435c82ab1cde446447790fca587063c017807c91df012c09984f701b223bc05281d082a7125c9f095a302a614dc2b786fd0a2943de32d86792a4e499a464c8c9252d43c6111809d00ae1efa877c6351c360acc15e947f0d720aac4728e6f21fa012c136826f04e209648868f832236438401984b500b2196c874830920a2028c08d80d909c2303c433886f10e2208c46387db103e19ec1d3807ca1d3196c25a86352a523cc27bfc03d2585386ea3f90d51c363dfc137963c9c3743c4874947f21aa386c25990ef21ee0dc41b390ab21d6439c017818f059204f4872825921ba0164b1f50f1a8fe4354136963ca1df51fc86a90ef21ba0964b1e50ef8c6651fc86a8e1b0966016487790ab005e063c03e87db115243ac16490e504e243c43b192c8a1f304f441850ef8c6651fc86a8e1b09660d9487590e705920dfc872827121e21d8c32d90f927b5386ea3f90d50d72386caef90ee91c3208c47055dfa4f213dc7374e1bac7a51fc86a827121e2096486e865b2bbe3dfc02c826d21d200cc25a90eb1c3643dc1b883672156439c0c7813d2c7f01f441887d29c3712d431587630f2a24f433d90ab11820d944648e1b21cd577eaef963da1ca0b2487555dfa8fe09bc86a54f7898a58f404954eb896613dca014fdd90e21f6c03e4e6f9cde3f847ee82bd1fc5239686a90db057a436238fc63b096a305c40c881d11ca22a438f86070cf543ce879947f859e577a879d0f3056a4472a0dc65b26394bbe0239442a58f1cec3b55299902a579a881c67b293e01f287cd5270cf53f7e136876a9ceb059ca7b4e6f9cde43cc15d911c9cdf0b4c15f90ea85230a447378e75058e0ac48754e759fc20abc7ee4e6f852243947ef82bb21f939b699d867c8c17187c36d42918522182c96382af29d539ae25980928c170a4487290d5058243aa148c2ab19b2012c32580d903720a4430590ef255e4a62305c2ab009603640dc860b06e20742305c29121ee0aac02580d90146412c8728cd92c0a580c30590e706ca0d7c85594f721d2151c49d832102123dfc13b90f10ed61d94658460ba1ee18e47348e6b015206e432582ab0e1a182c36d86a70bb1182e7348e6b0372192c3c481d124560dac9d090e90ca61a1494b90f111ca231497542918556012c06c8cd90c965814b01910302ce0d941b8836b28fe4bbc14882af1cde39b488390f921f648ac1f086a70db61e049a284770ec2117c67b429188f6088c32582ab21fa39cc73a910d22124484915870d0c721a9c36d87890f024d149d084770ca6118c3b0929719ee2384148860aa2070aac025910301b14bbe88082af2231440e0dc81d099b3336488190f3055e4472881c2c9056643aa66cd0e522060af487e4ca78a8e00f43904989ac7e590c578898917da14bc1088d6316f601dc0b692ef0ffa3ef4442941b0a3e360a4c4d64116f616741d487b71b2e06d465387bb1b220804b228781260e)) (q (ReplayFast.packedGroup 6 0x133ca8192d7297928ce0b680e32765285e2f5847f148228bca8184cf25ae28d24c7c189089e11fc00b801f1332264ca8185a902fa14a4297898f1232024c4c3898300ee121c7dd939b088d27f623f8a6d2a0629f24f5c47f14e6540c53249d180ee2b524c5c5f10376517a4b2c753189524e64c58a171272274452c493993d625944c58a1708fe005c00f85f114c61ec43d68a5b14ba14d4297925b0a52396ca8189391466024c1008a4713fa295c03b8419090e3eec332844698a301dc7b549eb98a2262c50b89d18f66298a4c5c98b18aa29746298a59135f17c472d498b98b2298c4e889eb13fa10ac4d78a5b18a6296477089650b3a0e9c00b8025003e085c60a857318b6262c0d79331028a07440eb853528e23a6262dc21729ae496408e94b693a3274452c8c53935e314c52d49d19dc20ecc4e84c5994ba31564d78a5b0f52298a4e8d3d51316085c4b28017004a007c77989a5127203e4519809313a201dc0708f6c98a71ebc5314c5184222962625c5f10b524c02622c0fb263d26be6258a570c46009c1e5815914b2311452e87352706298c4fe8c5113d60d741bb815b12ca05bc629898b03fe26ba629c42b2bc931466228a5d0e6a1e6c2e4938313fa298c0ac8a591896295c9ea8c3113162594626c1af086205b40ef48e5a1e62392622c159188911c61048470989711fca818a5d0e763b44622cc4514b131263a985f503064c02622c7ab14c530f62e785c90b0d30ce34f86370d7a49b4a8c4c298d564b3a609d4e10bf12eae65c84151a352ea62298bba8c1318246198db8974f41e43b290708c1318246ac87b51aa52e8e0b68c629743473c3b091f0973f1ed453b4b9da05a1d9481f4b9b8eca474a599c6cf2a3d2cc62378477023e2cbe0f69578965315cc60a4b2786da1da2592c0a32afa52da56ac4a1090e133cae993930a092abe0ff8e94954f26cc65c8cb50f5232da552c3c708ed26de4db847f2a051a4e1e58692953f1a5c3834a8b878e3bca4b8c4a10a72178424387cd113215a443f8873111625c24dbc5a31cb926ce4d987ab1c7126ce65e87b5197d26c6110865f117926be39a8dd90ed526b61408c3d051511c60e08781087a07d423883f907f62abca5849abab9615cc91b491d8b7230da3c2c5d909e25012396c72d280d1bae92486f08ccb1d4c1e183008a071d4c34b83c30ee111b60fe93ce82c305843c24465879e0a221e6c48726510c062d48e2e84371cecad1418d82ee4c7a07fc3b308d903761e686eb0bee037407f821b0f6202144d684ff0a5214d418093050ae655c463886fd1852063407e846529290c0637580dd04361ec462e421b8dd603fc2978c4c81ff1bac07f95a10dd603741e689ae81ff037437585f7079a084407f821b16661ea43d8874916620214ab8821708e21c0c208818d0f3a1dd428140ff8dd603742cc85f7079a0c0448e93050ae626c404289ab0e924efc294866518e211c45458411031a05b407f49ab8dd60c044d549b181ba1bac3d889ab8a6a2aa248ec0dd0dd6085c10a928101090c0606e86eb12e60c041008217123925ce03b859902da2e6c3b29344860301dc25080dd0b3225cc444888b10ee23fc25d84b90eba26ac37593f901ba0f34180848718ca26be3d88085067e55c2180c6eb0a524c142b98c13082249640da856b09fe03742f8830118aa1e9c3d4877518a602bc95b49ab8dd64fe45d184870a522e7a4b9c4a10dd617dc4b98bab0a522e7c0c686e5204d25ce37593050ae6496406d85050a12133c180c6eb0bee14a41808c5492e3574c03895d6923b02143d88baa92371d7ca1e421b8dd6086c2948b2684371bac06e891b043602143d885291311246e9b586ea8ccb1bac29a8529153d037637580dd04021bac9b580dd0cca1bac9fc8c61165e164429a851f134a14a45528c591892314403b85e1090e4eb405a94b88ccb4f9437540dd81ba199456a86eb1236397c5d4491b8cca0f3437585a90a5214bc5ce8b9f12e625c49e9947f0a6a147c38b8ba315162e842f084870b1a133c2508549287a223c44a888510f2141408295d28ccb2b5437585a9079a246c29489b1135e26dc04287ad0cca314a0f2c0e303c9246e4d58ad50dd616a41e68c6f0f5a4efc48e891b0cca2a9a4d5cb2515aa1bac2d48c15010a1eb44d589b30a3e316a4d9c6eb0b52147c4d949ad96521baa4d5cad50dd616a460a80850f5a577c5d38c45135a26ac9e04c458a5e1baa5d3c6eb0a5e312a594c52f0a3e3112592c6eb0a5e1bac594821116492ca65d386eb0422147c5944ba7a88222344088ba718df26dc0424ba781c62b5437585f7084a142c180c6e5031903763758c6f174e037463093f90a5e14d428f852918922a9462c8c510602577c62e49bf8b364d1a4ddc59b28f503763758211165e03742948c5081bb1bac979852f18924efc552807702da163463789bb137e17dc2f084872bee2024405880d0cfe21dc40087f10a96152425e80752766051c31680dd097212942519420abef516c0c655df89424c2a979d3bf154a1bac0428211182a2cbc297851f0b1214a46248c5918a201dc2509441090e4bca9dfc5350dd54df644c888f2b694d1607184a102da4efc9aa52d5a4724d52851c0fd20a90c061088b2e85eb0bd417b8301236d0bd685182f520f1318e2cd8077173530a62978b9c9843) (q (ReplayFast.packedGroup 6 0x1eac51246a18abe1a84b0c8a108d4324e428483890abe23640fb87cd08fe1a843d58a252a06286439a962b0f42021435c80b91c3d1a861e589390a120e242af88d903ee1f34a30889f0ed619d434a89770bba165c9eb88af10ee1eac52086a12721227e2af81f70a1224e41c494610bba23643e6873b113e1eac52086a114d2121c4d449778f5625b244fc93911b207dc284855f0f9a0e24a30889f0c42186c34a833f0de21c1a44fc3cb09c21dec31086130db60ce423b846f082215640ff8c4a8d4325b403b8a408713157c46c8a1d07960e2453987350aa10e2646c889f0abe28740fb8969127214243e685551dca2abc1c44501a22e1a84885438983ee23644b4855f143a142449c8993035e10c40b695c10a0227b498c8a3707121e8c2dc489f8bc628ca3e6ca2d12de29dc1ed86210c461554536946511563ef43e6878727ea266c0d7954e8f9b29dc2aa8a6d02063bdc39a879b0d721dd43688a5314ae387c4cd80b529ad14262848951122614242af8a2c8a1307dc46c855f1272227c50e895d1262165c4bb897f0a1227940b7874d12fe287449c8017003e07f44be846d142217ac23f84cf0bba1eac5129503143214e42998a0f0942586c3e64509943a165c0c18c490b5a283c25081fd24b2036c4e586e50a1214b44428a1114b322acaf7497783ee157c44f895d11b225dc50e489f913e244c48f45018e9a05b421881af0ef617aca0888091022240c3d385010aaa3b945b48a6492ef05b421881af0b2e1eac9d38fbd115657bc52d894d0a5a294244fc89f12270f2c779489f913e25dc48c489f91b2250c0fb8913085e06bc0b6889e92ef07fc54d489f94b216ee3d5894c8b5f0374102ce8329bd05de0bb85ae83ef08140fb815b041e0f5c1ed80270c460df41ae81a506e609bc23b45af804a007c622420583ee16ec46c855f004a007c102897f02ee3112102ca1d08fe06bc0b9842903be38ec50c41f78b7616c446c855f07b624e4012801f03ee287449889e5186231245168e6312fe03e43bd84c70ab2077450841f78b7623640fb95ff13da248c49c841107ae005c0138025003e16bc4f3839b12ee0814a948c0a83ef16ec46c8939002e009c012801f15e627b449185af03ee27c44f392f112ed07de012801f040a05dc07d81f68ab3177426785eb035e038c9a18c3b0ab2227a2ddc8d90abe24e461b85ba9897005c0138025003e1eac9664c3787ae04aa2ddc5bb186d27f650e9533143116ee50e847f13fa2894a818a190bb608342968a1111be133c2dd887d111e13943c193d10d721c5c9cf45bb88fe540c50c8539110a3c3c06d8f0b145a25fc3bd81af0b7530de2998a0e93fb28744f5c7ab14592366108855f11b205649f2897e91b3157c49c88d913fa05644ae89eb08fe540c50c85e1035e25943bd8a2c94af133c0d785eb0bc24b5c4b28809282225424b3c4cf035e17ac4b3891312de4b5c40495c093fb056451281af12ba1de42f2896513d705f4498496582da565246cc55f0a520564508455f927211fc2af8a5713fa23646258c3713d625b44ac950312ca259c0b5930310123164294896098b306bc2f584cf25ae1dec4b74c379272157c52b89fd11b2312c10881af0bd611fc4b6950312ce25bc61b877b101214a4ac789609897157c4f587ad12dd27ae10888d994ae27f446c855f127225a462589eb14ed25e62f28539090e16344bc8c5590fa223c2728c538f1a15224f5cc530f5a27aa629c77b099e06bc2f585e125ae202491995c113da250c1e28753273214cc9c68675146e1c5c4de4c4b91b2295c4fe81af082e24e4526852d1286038c53b87ad14e637ec05a80d72b2e0c944dc4a5791b2157c3578a5694c758ac06e4a5d8f5a29ca52bd3e512d127f646c89930abe08444aa48d991b227f43d9899a93fb295c3dc8417035e1ecc4fe81df02e627c46f98a7c94af157c4e2c7b312dd23663d9855f0d5e25ba2afc47f0abe27142cb87b30f7229f44fe950328ca22bc4008a57187e3104a34871713e21d4c9e1939d11b1295e0da8017004a051439a81d103aa1e840fe94709467155453249c58abe4f945198a73282628dc0c48017003e27144a1809300ee250c53b89390c42009430d801f13ae1bc407d86e501ca3dda523c183004a007c07d9258938b29dc1ed89390c42009430d81fd1c66271415389d70de20a3c37290f49467157c9f28a178f5a29da4c7c8792ba5157e49c898f1336285c3dc8939148e4cbc40687f11116202c4008809035e1de42af8a4d0a5a250c5198525146d157e2f584cf0bca227c2af850501d6275a523d32f101a1fc44058801101206bc3bc85eb0b52238c52b84cf25ae291a52bca57146614a42978a2e94af14a449a4a478ac2155449d4a17942e4cbc7de88ab035e105c0b68939131e11fc5238a572a063b9453b95ef14b711fca818a5b03be292a52dc47f2a0628d42968a5988fe540c0ef893a946b24e41cd94650a4a28d252bc93914e6165caf78a510a5a25345398c3b073629442928a40948f24e44c78a7d142e007c01285a911c603e420b8939131e113c1ed895101c64e6c22389f1079e0e8c8484a179272266c4c7c7b30f5a10643bd83db0bd6263c99781af1012202c40688010fe2285c53989eb0e6a1e84368958f1499285e2d488e30f5a17ac23f852f0a52285c5198935129a) (ReplayFast.packedGroup 6 0x142a044c0730a5a02240bb81e1261e25320f0c52d0f5625420bbc073011205dc0fb8235011207844cd930f189507de49c81e103ee007c296802501f2186c7148c3104ae412404486210de2416410183430f5627821a1c6e5062a266c1cd85251489080e0fb8e290406083672d8a7c84071b9498789dc83ef038c46f41e18112120c29f8f3f1e8a039a0bbc07302ee02242968939090614fc012801f03c23cfc72d80f912aa08d426341e192ee25ba0bbc0730112120c29f81771e7e039c1e58ac482ef007c296802501f224e404480170a4a024c0bb81e101c6131c7b68e5b00ee29043d58a4483c3266c4c180771b8a396c6254177811208d44cd930f0f5628ca044c52d025624a400b86210a7e009400f852513ee157c4d082a703be27d40bb895b012601dc04485f5036a07fc4778ebf0da23e1a044c12b125224e4012801f01f225ec07180891ed905de49c812b125211fc012801f07ae05dc71d820f01f225ec4ff84c701c60e6c2ed8c31209e57c41c189e283bf1ecc50440f181d60782073c0e70f661ee453e40e793d62892039c0730a5a03c2039c07314de14d40784073927204ac50180f100e627640fb8a4f08fe009400f81df020238ec1068a6720aa121c07341df9e8a077a0fbc0db01d6080c4ca41df9c2e2882039c9390256280c078807301cf28fc29980f080e701cc53392b50942293c0ef8a6f12d6165c0fe95ef132a22ac0b68fbd110a23d407589d880e7128452781df14de17744b58597099e24342f584790a72121c0fb81fd188257bc4d489950292051c45588ad115e01cc0c58fbd110a21fc33f8877113a23d481384e50f0612dc385865701ce1a7c31988a483ef293c243847f03ee29e473d8e5a83ef28d40efca4f08fe188430985f11cb6522410a853114f2227c4e086db147e449c53340f181e2077c10b8a7b129224e431080250c36007c4ec80fb0de20394a4a41df81e217c40958a031cb629ec53c87ad144103c607889950bea29bc0958a031cb62742078c0f1127204ac5018025003e076407c894912d629bc0fb86dd03bd07de0b680e30ab657aa0efc94914f6038c0ef8e4d1cb61eac53c40f1929224e423f80f1132a08445378e3b14ce51944558e3703bf29ec37289d881e304ac5018025003e077c53780fb01e1077e53d812b14063d143d98a2082570d0c0fb89390d4226d4095896b12ce29bc53d8597086250447de88ab2bde293c296852512920e6c51f412b88fe3b8453781df13de0ef453d8e3b0256299c4a485db0b1616d20efcee114de06bc23f842902e6077c71d8a66936b0d0c0fb89b5132928d64be8a6e93a329e44bec7ab14f5259e1a181f7127225f429a852f0a52274451f49578f5229da1a1ca6912ae0d0c49c8a3512d225bc44f85290a6a1dec4b38960946b1a8451a8a65867e2e7a52bc6d30e0d28d65348957127229dc3a494111022240c9b089d692af0d0c53481d90d420f6c49c8621004a007c2ca845312e21ebc51a82a701ba295c0808a6512ad295e35083db0c42009449c8a35054e23bc52b4a6581d60a3c8254a578d42076449c8025003e295c529852d0da203e4add895094af06bc61d95ef12a222ac9e594a4946b525c19c855f1d3a1dd42398a5312a210442ac49718f6a295a1a1ca690d4224e45328a3506860ef40958950868731142ca820f08fe38ec2f58a6d13e225443a581730a5a14cc1a18a5312e22912622cee10432250a51aca650d423b8453b8a6908fe38ec0d786a11272165461d8a35082253d251ac9392bda22aca328a35149529963508ee114d2076449c8025003e314407c8c450f5e038c218877b1dc2083c23f8e3b035e0f6c310802514ca3164526855f054e26e462d87a914e5316e36888ef20ad316607185eb099e4b5c9a14c5184321a82622c7af128530de4c987af133529a64da86a1133629a45cf87af13252e7e1e3957095e7266c3d4899894d30cfc3504a5b9d0a1ea45cf4a578f5e29f24dacaaf0d4125f6350896d83fe007c982857318b5237e07289748d4325b44da86a111be14bc4be496d83ee25b429789b4948f0e8c9aa49b58d42295c52d85350a5207dc4da8211186e25aa4dac1f7127226d44e883a9148e24d49a28986948f29a425085090f62266a4e8c4a1149e25242848994936b166c0fb89390402291c99193f90ae6496406d89b5149e25244e88a66936b12844da8505099e2bca4dac3a9111220043d88951136a27c261bc7b112dd302e36980dc96d31ec43db8a7c95e71ec45294a698f62254252dc1f7147e1a843d88a448aaf059c2ab4a578d4207dc4b68a378f7625f63d88a7692db384c53748df83ee384a350c6a1126207dc7098535143923667aa83711da1227e2cf8f2c8d4307dc51083db1272005c29f801f0b8a17c42978a0f0b32227c4bf897d0d42080475f855f0da64c1450887a103a6167c38b80b51432237ca1e489f92e61f36108895c8d430214507810308fe005c012801f12fe080498285290bfa167c50880d912ba024c46f80b918a1157e23f848301ae5802284c1af02da51721c4c0e50a0d07de28481f711b2157c49c87cd07121a8444f896c946707744cc496d87b651844b68597146615544cc8a690bb616d2519c6210c461e1c9fa489f927214241c4855f11b207dc3d587cc8d4324e428483890abe23640fb87cd0d42)))) (q (q (ReplayFast.packedGroup 6 0x12d4247492981460474289806b01f5248e01e8e78923f104c5814919806653fa489c03b29f524360168dd2832b16740ca48f58bca4d4246fc0ad165d233631c8ca6916317844de489f887a53422d5c03f0b551f362cf92568df711845804475804a11d2221c0250885082615982088417082c4d546a187924caa0bcc1fb02f1195e08b957a8bbf18e47bf45c5816656a22ddc0b31a2916d628c80728b4f0c8c19080848abf0cc4a8e455b8b3a56e2285c00f2add131e16788cc896f0ed437d44798bba22c203ac59100e911d601193b688e317845d244438046514221cc1672a9510a69ab963287cb1d44333948487af10b41f243bda4f60bc406e439b88b64a9a1c1c18f00f90cee04c80c286071114557844c841b18dc913420985ee027463e4203a2a61d7c8ab41f78c6e54620efc1df23120c1483641df85fe0bf485441db8596076c17f82fd1f9d076e7fd83051f8d07667fb901f062e3f220bed17923e60c5c843412b8256438c17c90dc82570bfc17990f481ff2f745eb871b17b50236046939480e701cc0ef40898b1e14e42f584a126f901ce039808902fa25c2044c08902fa076c0394089842214d409582170376074c00b802501121384abb80d8811302240ec80730eb604ac311861b02fa184c44f8745042e03fc3ac85f127d2169c2c4935b028a24e4294893512c251ec51741df82fa01cc0ef817d16d201ca0bec12b02fa07d695c80dc83c34ae44dc417d82fa0784095808900e607d41558203002e009498780d903ee2932101c1f5002e009415584e101b2396ca639321153a0dc43818e1083ef114ca6241f58eb6588c2e241e182561e044c58a3700e505f64d7812a82bb1ebc4f0412b80e604ac0ae8a010f5e28220aec5350a5e0224039812b127208444fb892912e6256a044c073025605f404489f50f622822044c089025605740be896d140105f60ae80890bea01cc0be8e5b03b7255c539417d81124db404481c102fa01cc0ed8201246e077e51287a91459076e0398089038205f45b4415d82ba02220bbd33506e2154a0aec0730f5e04ac50480730f5e1ed42fa820c811301cc61b85f1025625ec0398e5b15e501ce039808902b20574095817712f602244cd897f0be2396c3d6899882ef01cc04485a911c6076c0ef893902ee24c40718a19011214a42978a11141e163456a80770f99077e0bb8073011216a449c847f1eaa051410888e312ba24c429789bb141d076e0398159011105de03980890cca05da0bec5f1090614fc72a417780e6022449c817713e214a44f4852f13ce05f449184a1261608444ac4177811217c40958177138e278472d87ad13b905de00f861b04ae00940ae8101083a113c49c862101d605dc22182a920d641d418586f1214905de49c80eb083a113c00f861b04ae00940ae810101121884378844b214a41ac17f830b1316420c83a833524a902260448a7703be02240bb8a1d025628040ed877702ba264c49c81e1082210ec4eb89ed01d605cc3a692ff0f4d07860448177143a077c0ae899312721884012861b003e529407c894301c6275c37884392149077e04489390dca275a0edc073011229cc0959383140105de044812b140229741818e5a82bb05740448177025628042fa8e5b142e29ca0bbd3e500e5057603993e5011228740ff80890256280421e81c102ba009400f80fb03e9057604480730256057429a8a0103ee28720aec07327ca04ac044815d0bea280472d8a5c82bb022429a8a76811324e4310861b011205740bb81db03be0784378820303fa4c1a101c61b003e095c0fe85dd0a6629142c989e10c42009457f85f91156221478780db06220c5c82690dd06760a920f0c12b1411077e49c808902ba05dc0ed812b03be14cc4fb8aff0dca271a0efc073011205740bb81db127207843d587b30dca077a0f0c7b3127207840fbc43d07aa11d20f0c5f708fe039ca818533141e409c44289fc83bf272c23889dc83b7294c09589f91272188430d87b314221bc44e786e5041210f49839125139e10d44f4417782ba0224095893903b605dc4cd86e512e905de49c80730112057429985eb122605dc0ef8a0f142228b44f284a10b2605cc21b874d2bde22ac7de88990b7a4f620efc08902ba14cc49c87b314a629144f885dd0b2605cc0f085f882ef077c2cb816d02ee1ecc52995ef03c322ac7de8cb313c1077e0ef8177945a05dc4e541df8f66039c6f9896e83b714cc0ed81df03c207dc57f8a530f56588c52841f78a6629140bb89cc83c3078452287b3141d078657f8a530f6628420efc533130e2bfc4c141db93f22bfc4fb415d811201cc095893903c2077c0fb86210c46186c309815d133229f40bb89da82bb1eac4cd85df1412294c4f080e703b657b4455962128ca25bc0ae8a6c83b710cc4f89319148a164caf881db187507de0f085f7025624e423f84810a6e16b434a84cb00e207dc071820283ef07dc101d38312f507de23f9503270627e44ff9465115622d471b87f30dba512408980b9063a295c4d041df80e6080c0fb81de840701cc0ef85f51cb6039a0efc2030256281c0ef946113e9077e09581de84071e2410180e6868716b4265420383ee04ac3d58a0883ef009400f843d03fe03eca5741e1825624a44a881e10bea396c2dd41e19272254448c891f02ef03ac37284390ab6) (q (ReplayFast.packedGroup 6 0x3b7a4dac0310462206c3ec863b1c62207445486311bd63b7c4948ea312f7196c33c4919817e0aac1178dfd05d61bd4a898ede8c7f02fc11785ff0c7e0baa3f1c0310462204c411809b1d8e190c1348ea28c870bfc420463f8a7a12cc25a8ed309ea56b2304c5cf0a8214f433c867725d612cc25a875b1dc63b4c32694370e8a13d43ce4231817e0aac11845ff8a7a190a1a5c60912f50c9e25a8918817f0c9c38180be864f03744e38eca817f3b0476582c101b9026e11780bf1d4608a476587e31d821174160834b0cce26d440c881510a220dc2ff8327013638c41828edf1396150429f863f28a5026e7658ec108ba14f4956837d04d60eac6e68189031e393c73481cd05ce026a2ffce691d82273c718806b1d9611742ff49cf821209ac6e645ff8cce095c135837d1b9a0eac085818f0bfe37f24dac7e31d823b2c1608231046626d431b8eda86971f8c7608ecb058208bc1a589cb85d203721a5c34b1cd126d629e803f006e3b4c0638dfc869726d46e687e31d823b2c1608ed70c6208cc40e88a911aa272c262834a939726d46e687e31d823b2c1608ed7045e3b4c4e582e701b9272e05f8ea300ca1f8c7608ecb058218c4119881910a2010409481cd1c9e272c2598093139b062409b49cb8fc63b0476582c10c6208cc40d886f017e3a8c11485410a7e37c42ef8edf1dc619b4a2a49b58fc60e84117807105151f8e3f18edf1d961bdc4e388e9866a03723f1c0bf1d46098c1328dcd1dae00c431886551399190e25984b52b8e3b4a31dc057021201ea2ffc1cd1c9d0d2e023853d285e4de424d8ee309c219243b18edb2a0e19da123c2eb01b904de3b28463076102fe1a5853d0bfe206c3ec80bf0c7a18dc31d86311da63b6c7718ed7018e54046fe8dcd006e0164474807b00f212cc0c7854f1c9d02fe1a580bf026e049473441378bfe04dc1bf8ec50a820df42a1835d1d960f6c40c885f048d02fe2ff813706fe3b142a0837d0a860d7476583db1032217c05f82479d8211741608406817f02fc2ff86431da600fc4e740bf8bfe190c769803f1c620b6476f805b017e37f46e6824702121bf47604247936a274a09bcecb1cd202fc6fe85ff10322144409882308be0eac0e68e4f1396063c6e689d11c62016c9ed82471dae0bf413e8ec0817f17fc40c88511d961f8c77180bf06fa117c3b083ac817f02fc1a585ff1026208c40c8ecb045e150c2a082cd026e3b141ae83db10be275a3f1c22f069617fc4098823017e3b2c16681371d8a02d43f149d788be101a3f1c5d106d2075209bc37f026e393c05a85d10a7a074c0ad87e305ce3b0422e809a8fc70494718805b04fa4f6c76b4137816a1744ad240bf8bfe190c769803f10361f643f1834b048a0e846e6805911d201ec7348dcd11d200fc117853d1d960b341408137024a24ec7188487017d190e40d87d90fc60d2c117853d0c8637f401b89d71d960b344ec8dcd00b223a403d84b3092e138406249db896619e24ecc53d098a125c27a82ef01b923a608288e893af0d2c02380511b9a393c02c818f136a2434474c10b1c6239a40928ec08c872074454881b0fb214f402688e91dae54043218dcd096600c402c838313a70e7c72748e98a7a013432d86790cee12cc3b1942f1dc517fe2ff853d11d10d2e29e834b104220544e988e98c7a18dc7698edb018e37f447482cd1d95274e1a58821102a17fe11b803b006e393c6fe839f839a39a21a5cecf070214f41a5883d10260e7c9ed824d1dae17fc11b803f00623b4ca808dcc873f14f40008059046e579c6e6863d1dae5404769434b9d963b3c1c08577074215e4122839f0ba2173c2a0854307f60d7476283dd06920d2c004934893a3010429f8543014657224e7c27d1dae18c432d89cdabce207445492e093970e84a2749c7859e0ad476d49c19cae063c6ed49bd9ca6063c6e849b98ad655224dac031031e3aac11b49afa9da1ba24d5d0f90fa526a61579034934326844d48ffd057a40524d4c2d3057e463a4d0d01d232e0aec8ed499b93360b0c16582b12275266e4cd8ff1055a402a4cdc2b3058a3f924c5c371040925be4ba8d3a824b07b4234844b1502147c0f68469089225bc09249878a7a1762092c4690c1204924bbc01f004a03da304c75b0c1225dc3d78986931316349b2438d871a0e3c61e497b92ee2622092c1ed08d2112c2248a81024a1c144c5851f0e06087454e897a932b02b4ade498b83da11a422584490e0a2a04092851f0e06087454e93991313355c73e8d54930f1ea46a8496f86a225ba4c1cd790f7235ca4bdd39912ef18243d987b10f5a36da4bac9891b2925c605680f692df06ec3c08a9d2a2e0ff24b6c7b11ae125ae6a48d4b0f5235324b3cb0b0f5a2c324b0c7b11311256e3db87ad1b29256669b8d350f6a34e24abc019004600940519274852b1a8c185829492ab087c106921692a30fc4740494da06e4584168922082eb05d480c4949ab860384a2c415d929205744ec4949926a275c0398519139e1774290851d139a11fc2418481004a007c4a4950313a6121c2f488ad0cfe1e0c38b894d01ee145437a87a0929b24d44eb847f1292540c4e980730a3a273428c89cf090e25344e58ae9188125264f0894913b925364f089350f66275a0aec93502ba275a4a4c9350f56275a49cc71b2b6924d628f8072891f) (ReplayFast.packedGroup 6 0x30024f0c5eb2b1d2776a4189dd20720ac48d949dd858e0abc80749db8d0a4e824d4c9a91de2380c15d8ec2935326a476682c71bfd26a615882af1c1d26864d089db13ba0ac44d449dd93b646bc163900a93b70b2416582b32005276617e9172933723bc88a491faa822f32219c99b0865243668f828f197910ce219890d05a23062486cfe705723ff2466c16d25a914062438c4088e3133c23844dd8c1a4ff21f1c7d912190f7e07984dc87a714041f188cd07be439a0d2c3d329b60692219c99b2296465c15b901c884f0a942dd82a3038a1762209c413123e2764213843317912766a798bbe93af469c3af91a293a71cfc9f349cf8aee492499e49cd9da2149cad149cb828a156a4e3c59b10ee2004a1484b88a2701842898123135526d631a8039091926ae05680fa92f725ec2118425176525ee64f842117c924f62d1858691c32ee43d58bba83df01a40f742098566042417b820918be0caa468d23528f2162c2c88b8c919f44743c69120919b0f8c884485f8b72511a427c05b0cb60bf498e484d86120c448c3484ba2ee0c5c8ee472b85ce1c8ea4380dc8c7f0ba457e80dc8c673af4039412985fe04a2304c4c526f1181e182832a8c03016c39545ff85963cca22ec45d1ea114fe7308f5d0a8e3d2222ecf5d0ec63c8a118c2ff046110263c686bc87571e547ab439f8456150429f86ab0c96189a04fc2fb013d0bae32a862d0ec619da118c37f0253197c12440c78f2a376a05fc2f90c01026e99d8678810b02141cf8608810b182476580bf1d82026c74385d10b9e14f47278129010a117420284011d8e0d7c1b683fd1dc61e5476d82e5018e30b42a38ed2810b04a41d58e4f0c123b2c05f8ec101363a1c2e885cf0a7a08ec04282c908063b6c0638ed304620d7c1b683fd1dc6151c67942319d9604a41d5809b1d0e08ec04284031c9e17442e785790ad63b1c1188ed704ee37340d4818f10960bac5a442319d8e182429e80bf1d823b2c1d5809b1d0e08ec04282c91db6031c76982270c5e08c44e8825d1c623a8c32d81a1105222a44ed80bf1d82026c74382270c122744718825d1d46068441288511d960eac11d808505923b6c09684f9139a4fba175c3fd06ce3b8a118c6751d8e393c04d8e870af215ac6e681a90462063c2ff8b5882530eac76580bf1d82026c74381291db60b241758e4f02523b6c05f8ec11d960b2404d8e8706be3b141b68ee301ba182404d863f1d0d04a6727860901363a1c29e80c71da604a41af836d1d8a2334771412981363a1c1d58ecb017e3b042bb85791d8e117409483671d8a102413b825d1dae3a8c1ce837f199a1cd43b28cca8813393c04d8e8702520d9c762813d0756182476580bf1d823b1c22e853d018e3b4c01e85790ad637340d4818f16ca1cd40a58b630fea1d9487c8ed704be3a8a094cecb017e3b04763845d0c1214f40638ed30756393c2bc856b1dc604a42a3863916be10240d443ab9c9e026c74385cf0a7a15e42b5844f078e3b1c30383671dc6213409483ab1da6151c31c840903521e6c5c444098c1202fc760809b1d0e089c4e8827704ba38c476b8ea30ec6068447087228757026c74383671dc6182476580bf1d82150429e854325a6031c2708edb059218cc36188cf11a2213c42f840907b60d741be83aa82533b1c04d8e870a7a063c6e681291da613143fd41299dc6026c7438ecb017e3b040948edb12330b241c1412981363a1c304818f1b9a39a4094818905ca13e413b93ef1dae12cc3b18922909b3b8c425c78f1d95181e7278ec50c0e0f1c763844f0c1202fc760809b1d0e089c0c78dcd13a2097413b8e311d463b5c1bf81a1104a21443b283ac8c0f393c762813d078e3b1c22789191d460dfc1d5884b109a208c41e87f7069a58243038001049924667628e4f078e3b1c05f8ec101363a1c12e825f1b9a3b5c01796090f96214c09b463f8a7a233476980d725a5182605f8ec11d9637f4163809b1d0e0e0e11d80dc85d73b1c22e823b010908c629e85750ad6132c27b92d2845f02d409040bf81363a1c11d80bf1b9a026c743822f06e2393c017825904da09c47518ec71dae016432d82311da612d41c187d3104609341bf83671d8908c602c809b1d0e0dc4727802f0a7a1fec2598367070626ac762422f817e026c743853d1dc608bc12c826d04e23a8c7638ed70c5a1d8c11892d309ea13dc7658edb1bfa0b4c06e42319dae196c6e6805901363a1c76984b50cf622fc411824d06fe0d94762422f81363a1c117826d1d8d08be05f8dcd1c9e00bc04d8e870a7a063c12c82711d463b5c02c865b0c5a1d8c49e8ed30ff612cc88141218ba2075205fc09b04de3a1a04dc09b1d8e0bac13c81211c9e02fc117839f05cd0486175809b1d8e09e404d8ec705d60484718803b0c123b5c76082311026208c48c81a18cb64b9a090c03b0c123b5c17580bf01363b1c11781211cd206844bd8231103a22a4173804113a2507411484b30c7e3a8a4bdc09b1d8e09e4175491984ce3a8a090c121022e0b9a3f1c0472bc518fe318897a8c130bac04d827f1d8d0bae30482eb1d82026c13d8ec68c130bac7608dcd0062026c7638ed70c6208c440e88a90c12196c1308ea285d7373418e82eb0c7e271a175c31d017e08bc4da82eb12321bd43f149b59b9a26d44e3ced70df21f8e76b8dcd0fc6))) (q (ReplayFast.packedGroup 6 0x78611594f908820d6c23786270696384c0f04ed38d623b3a3f0c02d020a1f8204dc09b181d3b3e16b9444800322fc460882310d2092c000848c9d974cec6f547e1a9021f8405e4ec783da195a762d35325a5130e2619278817f02fc00192268c7700cc317863b293e37aa761ca9d13e10a5e179865b0cf222a414b4ec1823a5332103c64329da081a303c1090c0d3afe4118230818700e4061848c98eb18ac2718c7498f30dc476e4bc78c92500a5d6cbd12b9e34ba330cbad18f22f1a119c6310465017e330805f04953af602081d49d5719fc4c44d479a6a351c2438d289d470aac06c4e9d80c20104a5b851d28393a1e35995f29c4b3a1c71280e101d62b4a743ca8f17aa03945d84e8597da2fec2438be49d071aac72492df0551086610793090432573493b85d700825012740cbe3090e2fe2546c419151939f673e8d3b082e342a5e5c96f1cfa2f2c20c8bd29cfb10942188cee9cf706bcac94e7985d239c4737ce49254136fe6df8bd29c9b01dc2cd887710023932734c8ef2239398e26b82a49cbf40948a782b72341318688e8c6121b13976812914f05a24802308c0411645182e308860a9cb70c1c8c74e5581c25852727d4d51fc139369f889be9c7330043d48bfc8eab0cdca58435b8eaa0d6c9d84e3381ca3c3a718d1c90586453a714d11f061643aa616c23d1859385e1b38a2c9c1f3e8408290809c071a8c02c865f0616092ca7686e69bff538c8194dfd863e0c9455843e387c6206a5a0c42308322eba1d2c3a5168137ee38b95349be726c44144df18c7a08da6d7cdaf1019379636a8f749bb317749f942078cbe081a4cfc5cd133d374e1da947c92af00444ab448f8c5e123a11cc031047126d627189b491bf047c46f44438032110a6e6c04d1cdd31c60ff8c709b8b12ccb094cc78376331a2afc3c70abd2cc60568b3098a30bf49144bab98a22eaa0e2c1c509b24d2a6d7c88b1e1d366eb058d8b976e03945f84d899e1e4e3cb1c4d878f5a2e4a57fc6e515fd36163d98d1e9aff0a4406e4ac58902120c5624251a4064684188908e830b0614128839c978f2eb45e38bba98df1ee43d98b0e983b30745844c6598ca1ecc6374c6598ca300220ec41d19d53456993934c9a27344c68a4d5ba49e58d2699c751267a493c9bb4d138f5a344c6d64d159a2636ba682c75307724bd266ac6d501b92b562c68ad499971b4ca4b83352a6d32ce2f593bc988331041ba4ca788c647ea650c6ff0e0a0ef263ed33d2a5d1d3e3a8874f166531be3dc8c0698cb1eb45ff4bad88462eb2631c4a12b0d31861688fe0983b1eb45834afd866a2bf2554caa906460c9460e4aa995520c7c55b4c5f98be1eb43d98d8e98bf36443dc8d9698bb1c5c1d0855098b71c5c9a64c4f863a313a62cc3c30aa1312e3d68c4a98a3108c20c8c7e988f311c3d687b319c5312e3d98b8e988f33ac3dc8ce4988b2e5c3dc8b90978f108420d8bc6975b113c20f8de5175931069168372987b094c1414c3b894230de442934e985b183434795e8983312848884be7915a57ba045c08b05092f368409339231d212e4259080976718bc4274ba589e217624ffcba5221910ce17489fe848f10cc1234ba588c643f25b9c65304673c6c1194b69a9f218fa0dfc1bf01ea00a2597c7b71b352c0e3db8b8896034e1c08646298c522c043d88a491b5d2c066d587b31b652bfe072963290f71ec45c54805900a21ea57ec697047657a2579d441282e5702536c80d0fe2043248ec5d30f3505ce0b9874b123910a69b086e501ca10a2535ca6d14d600a2574d46329b12b1628a80728d1b1a343b54a49958a1ecc5244ac59a921ebc6a64a4b89ee0bc2524cd4d0f7636ca105cac51b16082c6c287af0f56361c6c48a4b149251b2562cafd1a65082e1058be7158a34cc5748af316e6082c5f38ac51a662a2c49d852f1ab6147c4b98d7e95d305646c3420b95d2362c10587b11a65082e2978d5b0a6a24ec6c587490416147c6828d7f094232849b086e501ca5762579c5fd1dc22f9c5798d3295fb362c5798be70f621ecc6c393e51b092bce5628d850f66362a562cd8b15fa2dcc5798d870b522b14982852f19aa085428f8d5b074624ec9a28d7e95fb2bcc98d8d8695e72bcc1088b7295e7328457987bb1b092bce21085351276038491e80770a5e356a574d3e51b0d2b1633287b11b0d2a06072850494f729ec540915d05a63fba540c2cf05a240ca53dd03d22d20b3490d4a698b8a25420bbd27902ed299e8f381ed21111c9639287a094bb2d9c6238b6094af344c6a34a5194a21eec3d98cbc94a332e43d88cb4949f293c52882c1058640e2528d4f123bd293e8b1914d058e3fca526c2fd253e0682520c0590cb6528251bcfa1056a3e5251ac62d0ebe213a2b8c56f0ae219ca519d1b1060a41ca517cfd31ece063c8094a2d8f020ff2510c03321dd285e8eb90190576464a504d2b10659281e3b291a09407280450182b505824392501d0d7055e4352500d0d921d60ab487e49ff81ba27f657e89fd13fe0abc164913a93ff452c15e912e93fb2bf4a4582cf285927e64d080dc93ef27dc4fc9013059240aa4fcc2d3058e47424fbd1c9204a0b2c90049f1814e4b944f7d3fb0f3927b605382a693d70f2ca0f49e9854a02c40e949898bc226224f3c63d05b1278e2908072923f247caa08bb5085e) (q (ReplayFast.packedGroup 6 0x11ec8a191db0c6e477434f870703c213243209177283a1a5c4d890210e121d120f3c8df2239052e3b2920281f70ef431f80a701f60aac06f814b1d2606aa0a5c0df05560ef431f80a7058a3ccc0d540fb877a255407d413b85fe4a3207dc0ab077a03ec8b081e71f7204ec84e87071b9a09ac90c9187043e0bf440a88370652118c13f9202827702ac07d8fb900c20ef4096863f014e01040f3916104561c1c6e684c92432507434b827f007e087c0c48211166220643fc820d0c4200a40a8813b0296434a106c2a9153a0d2a07dc0ab077a03ec098812d1f0503ee055863f077a03ec06e954300823e3c1628fb681f702ac15580fb22be3e3c1069061060a1ba48ae862b1226453c133912d2902314442788210f6e22ec46d46e984d644b4628846304fe453a106c0ab01f63e3c8af869f077a034c155863f0e0e0784264912d283a09fc32f82ff0422453c29b846309fe0ca43748863107503ee15580ab077a03ec10687068f9b1f3473cc1cd27f126be32a865f2305244e32a876508c64aca453cf7d039a3e0a106cdcd114e244c106909b242e10fea4092cb043d083617f865f1b9a18dc21f821f041a58940e6911892273e4c8c09069043e0c1440a88370652118c13f917c914f37341358fb31ee2087c1828815106e0ca423182691f5503ee07d80ab1f6e0aac1de863f0e0e07846e69185242e09fc17f821f2402205423192e281f702ac31f870703c203ea21fc69f1026207440a88a711aa20dc76f41f7a30210fc8bf40fb877a3734069863f014e08ac07d8fb3230255e4264806105fe50740ae81511e9503ee31b869f0556087c409881d102a229c46a88370d7a0e6c3c481f71d5e3ac407d41f78cbe0bfc76d40fb877a034c31f80a704563e4c8bf95790992018446f81b5283a03ec0e8851f1cf21a5c7a28f0302a1078638383bd0556029c33395bd00d64ab413480fb0d2e1a3c0f040ab8156244c270914323b6477434f81f705563bbc778863f1dba0ef24aac0d701b9244e4aa8e930c7e0ef405580d7122603724aac3bd0156035c06e82c51e6618fc489c0df1db907de31b951503ed18ee16c918483833d6496795bd03824a821a7c4b309310bee25a863a81571c1c05583bc83cf488416291608157079c6e6863f05f60d3c8a191d723ba02ac840948110423b84aa1804912264302055c34f23b6477434f863f1d860474aa18049001e477405386990d2e02ac27f851f0dce0c5477d946f23aa10f41a546e78cbe26bc42046b3839217621a7cdcd069e1a5c31f86b3213648848af92170062279a359c0dd058a4584830869f0cbe190c17f81091052208c43188350dce0cb43d890d902623b0c4b3434f8c7e029c08e9543001e01241a784ff0d3202aa1a7c0dd0c7e0d3c91082070d3a0a921a7c2c522c21a7c10340ab8a6e03e4055820103a10bee02c8dcd0c7e0aac17d91431de23bbc8ee803112aa204c4119481251a420418a91d5069e43f217dc2ab1dc60bec772909d22c20bf4359803125262552772c6431042208c40a883503ee181c8304ee3a442457c32180312596255217dc2ab05f6456c8b086350d3e197c32182ff104220a441188bb10c620d476fc6bd1db71b9c3d6832885f70aac31f803112aa204c40a8823106e190c79c8f3705f6484c1a7911e85f7116c17d83289037206c89646b5831e582214ed3a10f39079e0f38edb225a37348ad803322c2450c31f86b504d241848a7805702120c14231829d06593b6e0f380dd1036037406f8dcd0c7e09a435a8c331db63b7a770c13121f93b7e7778edd814e06aa76dc03101ba042416292012442485c23183050c7a0cb441c8817046d38fe86881cd223930ce84082c521351ad67ac8a9d0d69206e8bb82c523091ad608e95430d2e09a446e8b2528de147c1ad834a8d670424195443f843e4a4c1cd4409a3b647748ef869f08110d3e08e89c30a1e07244a88e7883cf0aac038869703ce45dc8969185230e0a040fb8c33102a1e2441b8607073641a48bf90e1023a270c233851f0695079e34786970d0a0aac6e68269087e079c8a1915b22c2453c83081090066181c02b829d90721f5c03c818f2162073486c41e785560a74155821f103a235431e863f03ce1e241a786b30d3a1af48ed81090d691ace54e94f8869f4274619909a853b00c490b91fd23ae425c31b84631dbd079e01882ab0c7e18f41a781e7089e11bc6de881b1dbe18fc14e8ef11dde1aca40dc63f053a38fc71e86b386e6072c73c41e78c7e0a74155821f102a20dc40d87d90c7a00c435980571db611240f380790d6a3b5e8e4818f21fa073486046b5843e205441b863d0062181c9ee84632405079e2fa863f053a042477790fd03ce39e2359c63f0d661ad414e82ab1c7e420484e909b073630cc3c69095213e4144224955503ce261a1a7c21f102620f431e80310c7e08aca7c83db1dae113c23b846f1b7a10ec12b801f0c4e07343848edd069e3b7e08493dc869f47141a790c09dbb42341a790469daf08ac1a585f10a3e01cc31385411dae29a410f8815106e18f476dc0311db6181c084921308b64f7276dd1c923ba47543d2831908b2325276bc5f1043e205441b9081213a0e6c84a84418a3e29a221fc2690d1e1a5c34282ab0c7e029c08e806b255a52dc07b81e18a3e0784359835b0f3a0d2a1adc43f08dd) (ReplayFast.packedGroup 6 0x2b6c3d48ad8896f08eca6e419b869614d437c819a888309049a5419b8a3e54ac039956d298a17ec0dd81d504021ac42f886f101fa183430c86690cd630ac51a84410b0e0dac25b819b051111ce35885f1182a085c2b5851f08e6137c15289511ce12e6661990608e2702ac38983c717313db605380cf05492e6605587130c7e0ef4053847708de07345cc83729ed70a0c33695e89c07236c8284c5fa7f21f360e6959a8e270d2c297863f077a1ac438986f90a3e54ac14287cd103f13743784713877a0d2c40f852f042214d42f8863f014e1be428f84df2a560a14020941d0126006c51a806325520ed438985d9037648fa389d433014e1c4c1bc81cd24b248fc1f886fb1c4a425c84a948f1b7d1c4e1f9871306b928d67978eaf1c7a28d479d481f8a5e084429a86f90c23184414547598096035c0e487848e43231442883b186ce0ec41d691c5031e0dfc7d0825d22ed1a7e1b691c889230b6c4f84173a4960e72055ca9f0155031662f875881571c8428c80730a5a138406280ab0e0e19140b991db23ba1a7c11382750d0a09dc12f847708de4fac7d09177041e197c2489015138642043f0c0970fc1124612f917704ee3e8413a91c90a52138432284f7039a475c8608635031e12444d8876123bd1c8606280ab02e6476c40f852f042e49e423b91d706d61c84860481f815605cc8ee8707103e0312451c3672389207e32291db0d3e089c13a86850d3209dc12f91c908ee549c93c8fa122ee07fc29b91d70cbe13fc31a86e706160c5c8c7908112ee51bc14e95b1202a138c24891df0ec21e346c94491806611ec1108367238a0dfc40f882110d2228c24887090a8a1d12062c70701560314294851900e61914113868527d60d2a062c0ab0e0e05cc13a80c48e4318d401e836d06be477c39091c4818b0314297927923ae147c03982110a6a4724383864523b6089c342827704be0a747d08e03202a138c7b68f6b12dd3db669c8d9307522de2701d1dd22ee197c110805924f2475c31a847b0d3e012cad8918f1c060c2c125882111461c247b588d90e8a477c3b08cba9ed71eb43d48d2b15b201dc5b140c58e0e1914113868506960a74060ce1314ee28743d88a6e8007030400180c49a3702b407c806925352f061b892748e2b2f0414444d789fa07962aa87fa82ef1e842e1879d0a9e509a0b9c17701561c1c29485190a4a14b433a864500e63dac26b836b1dc21c540eb950503aa535c23381ad03764f1cad3836d0766014c24d8f0b02e64a2468d85891b76338c5ff8da103ca35d226bcf6b02ee1464039852d0a4a14a438380ab0e2a11dc23789c309ae09dc17644d79dc23c2c34084d68e2b1914770834b0d02135c9ae80530aaa126a26bc6451eda089c2aa87fb09fa4f1c26b81d5267a189c99383650e293db62e9958509fa013c0b3849a9ed705dc28c807301561c1c322852d0a52089c3428697053a035c7abc0dd1e160c845534d1b83ba300c600c7af180d05ce7ab81730f5226c45fe8d731746367a0b9cdb91722368c6008d771a3633942ce81729eaf07743d587b5180905de0bb87069e8b0f1ca934f3f805a01ea79bd03705fe3fe2796c3710ed53c0e2aa92d2978326541764177815609dc0bb49f981c62b524d0cbbd1a51244e1178e0a8eb334e469d87ab1a6914463ac818f0a211d668688fd509c643320bbc0ab04ea05dca93869702ee14d44f180ab0c8a089c342829d069510e621c92d28dd32f0456d45119ed23edc2718fb285db3c0c7b481071ee1081e085903082ef02ac489817683df0bb44fc417784ea097c34c86850d2e3b84374847703fe083c5cf853708de08ec06e89a113ee05dc2d981ef040e3c0c49d94ef15da2a145828ae3031e1402103d51b1ed105de9ba81771eb249ac2b7851483df08ec2f984ff015a14447ac82a512ee07bc6e9861f0d3a1d642c38f371d5e081c6ed4f0ba9de49c45854f038212042c7e54ee382163ee24d8c9b117251ba63748ee18f420dc42e146e9847e49e411d80dd134227dc23186e90a3e084478e80731dc63b843b08d3716c635246958d4115b202e4772c5910bc201dc9624ee3844e0dc4aaa9275298e00641534ee1a0720b2c91146e98dd2169c86f4ca788b6329a489c9130e0d322e3b8856f0ce5244e48982770155244e383891301561914113827513c614d4342813108ee0a7434b834a9227244c055406980d203e2390c5470f1a1c82489c7070c8a244c56282270d0a0a7402595b11b9a1a5c34c891304ea102423182fd016a3b8428f8b9f191632246438c911926567c46c8c8c9dc31a5c5534edf83da087276dd5ab100f201cb104a339e763cac2a38e569227012c0518912800f20ac00349b1a9522e32489c23b01b1237e32182ff251d236e0848f828dd32b6c56c87b515ad179e2f38c928c8301ac32084768d7f121c7d9464183fe03da264c2f9122510267d5908f240208248d042fd94660be417b909c841b46b47da921b0412426207dc2c5243502ae31f83bd014e03ec7788eef0156078615581aa81570ef405580fb1f42476c8ee869f228608340f090810e0e373413591d7087e45da106c63709c213dc35f946b23ad078605580fb1f4201841de812d01ba01048ed91dd228618dc34f94f723ae087c40e88d508121af43c480fb01563e841de8041025a018431f94f723ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa243b2961d1c364202248d1db0c562a740b58537096619e446088bb09220aaca6e918f03de43dc592908089232a743d0878923b61b5c361918f092240542e184e30f9e475a306c12d050915663ce8a9d274200941544219844e08ac31f416b8c7e1ac45b4407f815601fc3d08e9902d6086477084ad86e2102609881d084332a7431f83bd019e27c20b5c79d0efa174c2e485cf153a1e8474c816b2bba16d46f280d51d8618fc113864f06e21464a0a849d03a2487c939836d0cda19a42928529051212b4b0e82f31c8a083ca7381ff0b66024c929844c82d71e8439a816b1dc20ef2106cc910f5e323a0b5c6fb173e1bec3ce86ad153a2da402587a10c9e55b411387750b92173c74c86dd0df2102406c960506ce0dc410c83c701460a7499f81d129ce0834336866908221134179839d02d6156463f8ab119462ed465481af2b1915663068c81194a32ac5db8559156518363d78ba888131e743568a9d04762da2106c7a10f3a1ab454e8b690c9e089c37794cb0a3a0a7424c801f02ba024c179860d1c82083412d84b508121e1e3b28a3e8df71e743568a9d16d21e8437d852f04221c561b687a10c9e089c3ce877d047658149f7829d093a560237dc7a10f3a1ab454e8b690c9e55b411386fb053a19b4377823b0e291d665288e448e2b2c9425682f31c891bee709815d143a0c8c4a145b9819e0372288c2731e59066e15582a281f72c9c3b8407f8156066c07d807e8a1b087473442098d6639a207dc52d0a32149407d83bd03de1ac4a95820915363a5c107804501260064951420981f60ef429685290476143207dc6970a3201cc292852d0a521d6c06b84f701ba03ec1138f770f0e08242888a9b07aa083c0ff81c90eb211bc3b592490822193caae933d1a2a374ca97866d26d2162417985b90dd72adc55a87ab156116e63758cb9167631dc64c8ca9176a1d340b785b901c656aa375c1dd11c11446294852d01ae143625686e90b4e179a256c0dd15521ecc6fe4441ac3a4da428681b50dd503ee06e863f01f62764a9583590c5e206c4278b9883f3446c870950920a101fe05581f9033601fc220815903de1ac454d83d5041e07fc1098f75077a1dac0f786b1044e49e429b86ef06e212b40228093003e3452256c1ef0e2a116c2568aeb15de1eac57844ad8a223bfa22dca89150e1eac54144418d2e066a03fc1f903de0ef40cd80ab00fe147435886f10b5a11020c0c6b113564da437881812ab617d433484ad25a50cf64d0848714ad01fe0fc83bd24f202ac0cd86f903de1b7422d85350a420314a9583cf00fd059619e8d4480ff399c08183bd044e0a2477f807100fe048c09a846302ca075c4d08a57028a121c94386fb212e54248c0445b877a1be40f786b118de147c92d82010cca49e43ad8ecd01fa112c13982ed1efe116c9079095241a28847d84f7f889603f45478e25291e4252637c3bd24f207bc35880c50a6e532c37782271cce3dfc32786270e4e3f1c2318eff04e60bb46374fc79342295c37484871f7740c408390969eff1dac13982ed1eaf1ba4637cc6f183907e6055819b03f23d5c37c8f7f0a3a01cc1138a9b07aa35bc0e4876b0afa193c4e74f7f9efe3e1e1e595269eff05647ab85370dde1bb47b6c2270476581468a4f578c7e3d5c28e85ad0d621bc41e58c6a9eaf1be431f86b11eda0f5451a46fb890e585c90b86bb1a8507e605586f903363d5c1138f770df607e4297851d0b5a399c11d80dd0f0e1104378860f1efe39a2220c44118d53dfe0e489cf28153b062fa96368df73ddc06781311cd20372286c66d08c907e6055819b1eae3ddc0fc85f10a3e496c0e4823b01ba082492483cf1d9911061b6937a83f302ac0cd8f571eee1be476085370be6143437786ed1cce07e406e8e6901ba082435984412aba4d32220c04b01b20294113844083f3399c7ab804b044e03240fc88db1cce089c11e933d1efe50ac22486fa91b703a492c46fba5821bec3749051222e236c209809304e64a2a7bfc22703764d2a0fcce671eae0724064804b044e08f499e8627269650ac2a0821d0d6607e4aae8c590889399e0738a7714e61eb47334f7785b649a20fcc0e903f13d5e1e7863f0d623d5c7bad3170a3a19a43784f578df218fc93480cf14693b3637885370b5231aa51ac61127323daa0cdc19b0a5228d45538c3301ba14b41908f0a986708ec1de4a35833614a406b80d11ead27668ad82c5242d03ee07d915c925314a41a548a7a6d2227ca9e466b8096501217bd5bf0d650bce17b907305e641a20cdc19b1e8a19aa3c3cf3505663b32389c7ab1b2919ae389819b173e3c2c553832107050bde17b89d88c1b3dc417b8f96871b4da40ff957684133ccc159808483371c4c1a5852f0a6a02ac0cd82090df2147c1a581ef18be012c2f880ab0c1a096c60a838d0cd61bc430c84dd0f0e28d460d460d869607bc62f8211015624a40f7804b069617c4306838d8ba2175c11d940484130d2c297819b03de317c10885350df2147c49481bb03de0d2c2f8860d04b6305433586f1071a07440a288a721d644741049050871b06ec1a582010bf60e32335d2492aaa28d21c6c66b06be0fd41fe838d0895305611d8b24925308ec9f7460d83de0d2c2f882890cda24a43788409249255542318ab91e663cec3c68d548337066c25b44df95ba) (ReplayFast.packedGroup 6 0x10a40fd16120c20c648ac47cf9fc20efc86c465d8cba487418a920e8cbb197418a9161077e40da32ed159077e40ba239c6550df50efe32d86310cee52cca884043867e010a07dc3bf2632268c28a8536808703744a682ef01f616ec1a585e70682010c13082630aa211cc2488319103a36f44d185af0f9e0dca248d09b1f960b44830447386823d642398994808703ec2f38e6701ba2534177822b071a0c4c18a80ad103a04940eb84910086018432e449189220d2a40ed1592422109e168902e86270c4c21382d124420c5c84d438d871a4612055c0ab2309206e8ae82b9235912de03f833f096d1cde4a48bb88df32b943d58ae089bb1c7c84d44b780fe03ec09986f90666580cb0280dd096e0d2c40d85e7053a098426e85ad2c7618fe635825689bb179c14e82610aa2098c09995fb09ba18fc2d18737267a1dc240dc0fb026603740518b2501b214740248041009a31a431f4787824a074231fc0c50c7e486c7db9217096a0cf411ecbbd047a1eb46bb463f82d61aec31f471fa0c20ae48394715860e049473446fb8c623c6c11c46f9866a01fa36bc29d0bcd1ab67cb882d1ee119867cb8fb906223dc22f3c5e7155632dc3d98cbe8c7f144411e46378a7a24f2187ce2921c10c1e31b830f230e0c1c8d84637a352484c185917e861f0c541879172896f01fc19f84b68b5f14541a185368a230cf42438d1289574cf433984ab09bf12bc29b44b781f63b3c09982d70666554c020834b009a12dc24884dd8c2e098412b940d0a0614dc2b784da896f0b5c77d81332aa601041999547069611cc248c3cf050d11ce59088dc884f458418b9060871b3fe4168912c862740dc18b8fca85df0bbc2d7429d853a461c8b9831120d103ee34b80fa853b0a74426830b21390a768d8831720e505ae8ad82b9235503ee19f834a815744b415c917280ff03ec0c0807f015614a43ce85350a5e1e043d0816b0e6a49e48eb879d0f023a648ed8b9f053a40540e984e3040211245e591d4853b084438a87a081f7060418985a92646056414e85290a3e14bc29a807f01564da48408e25084e0e343a980fa871b112c1c644279dde3bc431f816b0d6229a476683b9071b19848ea431383020a7403f91d9015614a428f852f0a6a0c4c8ed8b9f0432109c23981ef182a42041c691df2aaa207a239ceef1de21ac47bb84b70de2531433484dd040217ec68d91df071a4202213d2791e390c4e8ed863f077a450c35880a718be50cc378847323ae137410c91df0ebe1e341c6871f1b2635e46d88ad51b490a7637c80aa8433137c104c9670f6e1ec45874181830201fc8ed849123b218ac055829d06263bbc77883d50aa208240f786b104325774213421984320a742488181015601fc18983d50aa2193c8ed91d90c5608240f786b10c0a405454d821303fe4da4840820f0a2118166b7851d00e64cf2288c6b124f214dc8eb86ef08823e840228093003e4c9a220c097020a31d2104ca9b042607fc9b491d90eb63bbc7788f7703921564924866d0de214647b64181892202ac03f81810539030e27180c283033bdc10481ef0d6240548ed91d90c560c4c3ad81810a32149437886530cee230443481e5202a47648ed91d709fa30442ea8fa10a2207520c0d1db23b218ac06284e323ae49e4a8684c1096614cc28e86371f4206048bb802d2102041452042099dee082211ecbbd1ae9082673383131eee476c8ec862b0eb63bbc7788219047a14b428c80d709e2037422085590cda1bc43568208847b47643ad823d020614cc096811d24f23e848408a2123ad08f67bb91db23b218ac3ad8eef1de218142d6851d0c6e15649b494b7164a06d4996823d139d18de3ad91d9096619f446387d92c7619b412e825b04ae3e848e48551281a01543e792c32181181629b86ef0dda34522acd08122ee4b2402d941a89231a5c14e4313877a18fc0b591db0d2e06ec778926901ae029c4cf91d9019e034c15591430c6e1d6c7778559092245dc14285132102016ca0d831312a24752248c6372a56099c28e8fa10472207446a88a90cfa19dc25a860523ae1af49f084908ab328d4b1d8f6a895b383c80a44918f1a477a1c6c75f0f1a32ec0728da4853b01fc05584ad1dde3bc41c68e991516492437c829d0de2194c3368490853b2a740b587a10c9e1be48ec8ef11dde3a6492482190dde1474a658519053a156493c815d2592475c12e825b1f42472425a8786871b3d1437c86d723b22a9c7778ef11e160e3428c85250df6463c0f780d709ee03748eb828f11764da4b0e889f1f42524425a8cfe8df73ddc45394d7210203940708bf31b161ea45fa438d8dae3bbc8ed8ef110361bec0f7838d11774b24336825b0de2564423b438d871a2c9237dcf77114e4054840810501c23e8437d950d23ad206e36b91d923b61474a6592792102475c07086fb202a3ddc964825d04b63e848e48477096a1d940ff8be08df7138c87e81ff17da2fa43d48bea8daf3bbc778863f077a05ac05392690376035c4cf86d707e2539236bc6b32aed109e11d84268d8735746af87b51ac112b603f91db043202ac1a58e990f422a740b5864f0df24764060829d0ca619b43778491020614b429984ad24f240540f781d323ae48fc09a809518ea3e82248d17723b64764315879d153a05ac3d084912bba3ddc8c7836d2392)) (q (ReplayFast.packedGroup 6 0xa74021812b00960b941e3847708de28fc14484f92c0a036410780a327de046425f8a35284a19cc18185770afa1e043354a3f8dfe010a51ac64b044e1b144e949df93423e82140c29d00860d2c14086d301ba28fc08e8759113f277c44f82b1146928fe021834b0da6037414e875913be0c7c2d381aa8e2b012cb18460d83fe075a14ec33f109a1d62095c29d0e5604ac38a86970c191c56095871504260a745528714946b45cc17f91b082330bcc55340cf82321cac0678a0101b91c56095829d0e56010c1a586d301ba0a0408c8a0085030bcc3ac412b853a28d4095869707aa0a0a095c043053a28d438a872b154e0bcc18389df0256119c557865705011c5639586d10da628fc06e96032c0a004435b8a21280a1c5493e4a35853a1cac51a85e706960bcc34b8283050a0f6474e4a35853a1cac02186d10da61b3451a80dd2c060cccb02801101461adc510940505e61e5c38a93a10eb250c414287512786024a528c20f012528fea388041078e0a0251ac29d0e56010c36886c50da61b34a3896032c0a0104142868513a50c3e2bc81a8853b0a74187833f053a28d41878758853b0cfc14e8759053a28d690f85e694433a4c77782ad01090ade8ac91a9056e40ba4efd177231e0c2c8ee49db83aa06d410e49d9918619da4eac11913a902fe17c8329107220d440b882b017d19be72790fc85fb0bf45e643e587aa199c33783e51ade18424eac06b03da551a459c8b3087653724e7d08123b2472407087652bf22ff24cac1ed132927268a18fa123ae268475049c19f4242048e491d723b21d9451049a1a3ae12d48ec499f885e354a4c1d39907ca095a4b3c4b32839144e2898706895b2acc55887af156d0bb617684ac929b426c159907292870bfc94f8642927b18bc33b48dda0663f2ca718bb2917701dc7c144c7898e3e3a40ece0321f91c962c294848df712d47368c0e8aff22fc1bf882327b513c6315805b0eca0c5ca0d44dda422049488e44c7843e3eca179c2f3259112ae3b286fa871b016479f4313a84e1e7211ec5a30b5a1fea0f2cd3b1a6a1ebc69b41ab95b22b743d78ad6830301dc0c78c97187e32620bbceaf1e320dfc78440a193823c6203fd1a124020ae48a740438302028412c8181067e02840c0807f05de010c382852502ee0cd413080dd0b76379c27e81ab0a9e08f20d5c1d5088617440d5414b80d626aa050c1810296079416a807f008616ec29284fd0ff6028429e8167088606aa0f2c181067e052c0c0807f1dc2010c37e85250696179c0f2829d060e04949ae423d8ed60d2a0a5c181067e010c2928181008601fc17781770dfa0cd406e838d0bce253418a8313103a3d6409294c480ff060419f81810dfa01fa055c23d134101fe02185250086035c06e80cb09c2060446e851909e213dc03980ab045209641308263117601fc76182a51df6495430781bb1372259c1a5407f863201fc25584b5181e21bc46386790cfa19540a540ab8302010c46e84f10a32032c06b80ab098e137477d9255037626e405081ab12860d2a26ec0d7098e0604136822700e603444c1834b0bce03f43b58307036a0dc40f681d0898f060476187a11d320dc439a81d10eb20a7409283068157060402188dd0a3201cc27880d701ba03442bf961d04f2131c055822b130502ae26e831901560a7402d8724898f035c06e8ec3098e137402d80aa8aff15fc02188dd09ee035c06e80cb09c222ec143893d07b23b0c1a5457f8302010c46e851900e613c406880d50afe024c95f8279003a015426389828e4b12ac39249838196035c1a585e7053a0a9477d92550c1e06ec4dc89678ee2250c2be8d32898f035c06e930d261e3b0c3bf84c7063202ac14e87650956506a2bfc04311ba13dc27880d701ba032c27088bb050e24f47618efb24aa06ec4dc80cb01ae03441a585e70786250c0d585f50afe15f42bd8eb11e72087422583151ced250e2bb940a927b0c64055807f0956196c25a809a91c3260c3dd87b71ae923763828180917737746ed81ab0409229e8b082b92361206e41690608d5b4874416909882d71ab47dc407f82d6485a021c0430dfa01fa3e7cfcb20d242641df90608e631f3c8704725a1be1d6ca0d44ab8c5618c48af43199036486a186c6310eb62dcc99342059f1e3edc15c8f96808701fc02182051dc20cfc13882e102660964255420580fe0cfc021879d0efe2a743d08e9900fe0cd41a080dd245e0814b0296030e2a12ac39a833501ba0984263826306820814b0196050eb20c3426e80a3164a036428e8049009a074409284b708b20b8c147842f235a3e5c8d584b51a5d0c363ac830d096e1114129873e861b0c6418691b08957580cb02879d153a48bc3bf8e990e621d6439284ab0ea219cc2578b248e630a7418380a3024a31b406c47159546276a255c7a10e622b1414e84ab13be27543d989c88b5f48748d683112131131e8a784c7240112de8d4915905724842255c4ab0e49010e03f833f096e010c03f826f04e20964136833506821c542dd834b0ed6268c4538f030b5d229e1b881d72b0a3d64092927e8e2b037438a876b0bce0dc414e8307024a075a38ad0df0e2a0a7244fd0371ff20c2c801484d853a0c3e1838125061d1b5e6898a56896f01fc19f8043009601fc170813301b2028caa982590dad010e03f84b7066a) (q (ReplayFast.packedGroup 6 0x7f42888487011631a42638b3302ae106c3388255030e112c794863683f348648ad921508e63eca0f5c0430da602ac02e82290e9e096c155826704d2197419e8487011607e4599838b0ce217d40f58636865f0f1c05b41f98cba12c42638839103e0cbc4ef85aa816f02dc0218dc300861c8405b80b50a5a14cc098847703f20c7e17e875883f31ae490f85510e761c5c06280ab287e1b5a09acf97055a3e3a05bc0b700ba07e412e813500860374a4386ab13d107e60218721016e2a2c06e81030a5a1bfc2998521051649e432589c10fae1aac2e286db11ae1e0490f802b26a61d6418f81f91e562a823ebc9c105fa0a8c39386ad0eca118c504879883f3351c0fc87cf9a5e1ebc69547998c5e19f433b84b50caa3ee2393c727206102de4f1810300ba08a402182ab0daa02dc12e826b011e4bbc096813508ee27fc32e87698daa1b4c1a580c50e9e4ed419e465da062456c90a865d23ad02de02186d30e42017405b82e505be0a2c34b873185fa2a9a05bc6d50556040c37f8533051649e416e89c1016e118c356d203204a3a448d0416b907220d440b882b02d6087c90c9097105a46aa0b5d161103644d205bc1030e56097c299927913820cbc41c883511861f5c41580b702d61ab4393862f096a37acaab909c8e4f486474891aa8d5b1ab48d647218dea010a263c4b110720cae19590811f42015c4e444b1902e21ac26384b10472456c384c033091d197601b94a28ad3017412d952689bf045cb0e424985be092225fcc7903ad12c68ae821f242911967f5821f206110fe7858aa70642273a1dfc2211c22521c1d88042854746b4158903280bb010c37a805c850b02e4a4c41f983ca121c5248d4682471e043cd8371298d022e2d187270ed10176021805d0116048c35582dd0e12010c02e8a3f011606ac091852d0d560b7432586db051207e41b6836b169d07e6972813106d64d6a091ca3f0356010c02e86ab01160b74325812303f21b6c2928c2704e60a8a0fcc05d00860b741e38289008a1b44ab686ab054a009400c822b11ae2f049904123947e06ac02e80430116192c355822b02460d2c733933d050a09cc0fc428588ca0d2a091d21f0116017402186d12ada28fc0d582dd01ba04ac091950d04e630a414280b903cb07944b787b10f663632142d0151ff22374818412382561b44ab682dd024507e66458d14811728fc021805d01161b5436881ab0a5a14941428283078e0d2c1ec819903ef0064611412398520bb2045ca3f008606ac14287310556022c0818533026a048c97781f922ee450c8ee9081087e475a045c0430e621b3c02e82df055606ac51f828307420a1403885690d5608ac390875b07aa0f0c1ec80c51cce1d3c25f86270a82137c10e884d077e1e6408387cf015a3b7c045851d25de179c32e918703ee44b2045c2850a6e12c404585ad1d811e6637487990bba3072426d0151e6e179a26fc75b09bd0efe8bb9143077e4762390c1ab147e0a0c2b487209077475c161915a8e63010c02e86ab0ad21b6c32381ab269a1cc23ccc6e908b6311c0b7879918391cc651f82830e430f1c1a544df8e62446a25fc673097e137a2b4c1ab147e010c02e82850da61aac2b48709826a04b44f44569850a1b4c06e82490ab3384411083b187621b4c46b43b18f0206ec931438595420cb628785c483571c0c021412b835604ac3d887bb16110a8e15280110032294423b429d88760a8a124c0a726c508867498eef0586382a095cb0d0f662c12094c8751ade024a02ec12b04760a74095804300ba04a4110826f04e61544196844f0eb603741b8873b070a092427a87e284930d9c124855922ee47648e491d72182196c31793e307611566158855922e646c48d08569233919ae8ec91c921821c8433e4249a02a40dc7fc90250492408c2b4cebf117d0e1613782730aa20d9c54d813508de0114325822709f21234b0286db039207fc30b86a924a203ec226432d8252017411089ea860f0dfc1d6429d82523a5c02e412982560a74196812900ba010c1c283070246399c022822704e612342b4874f262e50aca0e4569808a018434b82730ed6399c11380dd06e20d9c2b48edf03da561492293991d1d15a69e2941d0a4a0a42246c2e50146503a183c3070bcd0e1617985e6865b01740958221053a09cca0f429d80ba088409484648503276c0eb42218d2e0172094c129109a179a094c05d025609c4136941e82333b8c81b40f985623e5a05bd037200620b47e5405d85022a2c02e405f9faa40c42a3903880bb0a0414e812b14ae0114139847708de017408c81ed01fa1474107941c80bb0a0414e812b14ae09cc23b804500e228fc335844f00861e2436886d32a1a037444f8aaf01f2088406d8559117e230446288a9104621a442888b710760cb402e82b1016e02e48d591ad234218bc09b848d0312259a02ece0d206e3fe4704810d20664094946805f02521fc4a71813700ba0e143de85970ad1156612482b1236246ac8d691a1135e18bc9704249a06e40c481989af29c624f2110c29d113e12b47dd8221020e0ac4839422191ba3fe207cc89f22ee463c8ee901523b247248eb822101321a8c4d7876508f618bc2ac86772756083c03088bf0e125074411882b0a3a092414d80f906fa0dfc1ed802106ba471252bca3f05020a74613466b8502) (ReplayFast.packedGroup 6 0x2bc06780b7020203e61a5806b0e56551c2fa80a30da651c406e8049144206d40e889d50eb204ac66385a7231e475414782e31756108c3dd890c816f033c057805d011601ac07c80b681f712d410340cf815e0244045805d008603ec08080cf0e55040661486d3069503ee07d811d0e5503ee0358c2924be02b43aa8521020103e6aa383c706b655fa05bc08b00ba010c057872b24be01ac19783c7135902be048805d0116010c12d80af0146047438a8641069502be04880af069603e4057804300ba022c0c3825b04be024423b846f13861bd428e851924f22a9c78580fb016e0c8414289a10d8503ee0d1811923b247244d087651ae635e43d58d7a81f302bc0488569069502be048805d0116010c36886d301ba02bc07c875902560a140f240f98116049c25f40af84b608a423b846f151607b44bb80af04a61cb49bf40af82461132048c05d011601ac34b809104ba099c4c181eb0b5a02bc08b8610815f010c02e808b0122099c2a8806b03d602bc2d185ad0d2e260c12e815704521cac3558c2905561b543f180f9283a005c07b9215061a456a07cc08b00ba010c3958c29055608a4081811f13fe19747338768815f097436886d30f2e30a4057872b012a4d8a048c3cf012103de07c80c4812303dc34b805d011601ac021828b243e061c0f5823d01221c840c080fb03390246045811d012107ae281863e833b1a5c048921f00ba022c035898301ee3b7c33789ff0dd10606a06805d011601ac4c185e701563e7c4d08ca70dd201dc52e40918086017404586970516061c90f929501ee01ac08187210a5a14cc093950f13fe024411d81810db6168c30b850304ad061e16e8c2883030cf406240f78d2e1d6c02e808b00d6010c22783d508ee15444c1828b08de07b44ea8f87132a03dc90f92c706e2110c969940d0dea0a2c38b819d01ba061c05b81f90642042c1519031204a12d40c08b36816f02dc7d041878e2e0a2c49d845b0122061c0f581f9934219aa0f5c6ad0546063c25a8c3f15c1067611d828a823304640859003206640c40ce902483473ed47d08f971f723eac7d9819d8c5e13220c3cfa11f2e3ee47488f6882af11bc598847713aa1caa07dc04b0919025608b825d0e55024639391d68117017404a826301f6055c1a581570e4203ec021808b1b861cc2045c09500ba099c237825d0e56010c23b844f02ae09ac39080fb01162a9c78581f9055602441be835b139e061c0ce830520c24b6c847419da13a041c81b40918daa36f4133825d04d60194af486530ce207ac048819d034614dc2f985150b9a4bb20fcc0dd11ae10f421f41eb855607e425984c503d647748ec91432a2640520f5c1871f7618bc33c88c1102a119410f81ea82af1c84562809500ba03ec0458043063e055c17e85e682af010c02e808b012a03ec3908ac5063e0194133826b13064a5411486ab02ae4cf4a1181f70ee206642d186d50dae179c05580c5090e425c90c830523ad0c7e133825d04d60194237831f0e560f9428d8138863f0194133826b1306097411486ab1b7a055c0fcd3ff06e506ae0649245039a52fa07dc05d012a098c07d808b00861b4436980dd0e4206ac09581e50eb20bf46e182848357017404a8721008608a456286d30d9a099c12e808b08de06ac0208dc303f21e049d08253060506ae06e825d0ab21caa07dc05d012a09ac133941e812b06ac04a8043063e370c39082fd154e010c18f8dc30e420bf404a808b00ba179c34b83d509f20a2c172816b0666185c35480fb04ad0c7e04a808b05da3c2c3908ac505da0254045805d0452010c375869705fa0c7c1768f56863f1aac1ea929508de0a2c99e82dd0ee2235c2dd856b0ada2542128c6fb15c21ed45724095a43e022c02e80430656370c18f82650dee0964130833f0eb219842d7809504a218c401887650716194c756438b80861b4436996050d8a1b3402e822913a50c7e021832b1b86487c1c58721063d0e2e021808b0656370c90f805d07760bf4256881d03921bfc1c58253078e370c237828b06061e041fe836726410e2e36886d3066658141c543bb8da21b4c19996050cda1bcc1c5ca3509da095a195c0430e06487c04582ed02560bb402186d3243e022c02e8721095a0bf446b819900320cac1e3812305150cbe1dd8b2a8657199c1348e6483f31b4ca3880dd0152029435b8a210bb107ae0839060830f40cc083909882d7192c17286da82af4a5499e9316827350ac98b861081f3144405540b781f23da204ad16120c20c4489a408b8682010c04a8dc300ba02dc04a81310116037412d8a00812b0cbc04580dd0e42017405b85330a5a096c0818043290e025432484990022066204ac04300ba096c06e94870d5609a48a482670272055c01c816b0db6191c527875f0f3223043ef8869030e066404a81eb091e3e841618f8e83d700e40f588e1090e02f20f5cc3512b1061e06280ab1db214420b5c05d01ba096c1df4157a02a3f2c7b482fb206d04e641d903081171c8402e80b704d214cc296826704b6040c02182ab01160b7c5e382fd02d60caa045c0430d9e02dc299852d01161264293801100ba096c39580430d92531c154408b865e010c369834b0e42017405b826904b6099c155875b03f2010c4f182290e9e0f0c1ec8139065e1b4c299852d0206031405581eb188e)))) (q (q (ReplayFast.packedGroup 6 0x320a203c597080e2bbc7de8a588663116c5cb8b55167a2dbc19881af15d103c66db8b0b197626c425e81dd0b2e37646c94005800a03c40c483e780364c6419c8753078e1a5c9a6823b1842157c14181390e52319c00b825316650e4e19c832f2632035c36a81ef05e2392426b42e79d660efc57040f185ce0014021878f078e006c19c93192abe0cbc107845b16a22cec5c88b6b035e171c078855510122df45c2867f0a3226245ba42e780861e4c1e3801b0f560b9c19c94e92abe0cbc20883931e860f9ca558eb287cf321468580e11db50e4e37588f315990b9e3d5800500861e4c1e3801b27aa0ce498c955f065e083c173946316e1001600d82e90cce55dc1078393160a32d468b8b8d01c2171c0b6880b101a001440087f107ce35cc03b89bf028a0ce4086823b016a08bc633872b2b0a3a0a1f3c2e907262c1400d95770cce345c02181af041e2e343c587930a4a36344b2851d1b3d0e4e00d9577041e199c17487ab10ca165c7858aa7097a07742b443318bba18fc9b98b7885d3006c9ea875b05d218dc00d875b2aee083c17483c70cce4f542f78453160e2e3c68c8cb70b3a05b40d785c7085a2024408885712060cc42378dbb0e921dec12193610f4e368436e85191b1e08ec24f816706e60d141ca839307220f9c2549311051a0be418581f72af2419a24fcdad1e8214e496b81cd11421334a49849e85d31d6c00d93d50f6a38e4021878b0f521ed41e3801b0eb6199c7859491154e296caa08a75067206bc2e3846f1012090c42b867f0476168432c81671c860dcc397834507220f9c141828d0d0a2ccc17446598f6a1d6c32e949c872f365c65f8dd91a410b9e5448397163d006e00d80cf842e55da00dc0cf0d0e006a0a4c149028e1f0a00dc3c729d20ce457e869704761984475850b00360b9c0fb93ff11da54c22d0c0d70daa558200dc01b0026024c4d64407952e19ac7598aca832b154438b8526819f0654a5d80cf032a1a1c1e384070b421134a7445a194de059c1e3944f03764dd4afa960d01921684397833929d208eca98835707d200a4174850b0d0a2cca203c0cf0d0e3c2cabb89b10b2e101a067c19529761a1c1e386591e164f242d3833908de1044067880b0d5a58a2067c80110923d7c0678071048a47e2356cfa9154d1a460b381d68cb30f1c348955e832b1a1c1e388d100863c2c19c955f03fe06544d88bc3080e36ac6db8db917fa1e4c3c78aa728b6202411d8c2d0cfe3d040a285ae880f07fc20d855903ba16aca1c89b2832b0f1caaf81ff06723c2c3438691080e169c7858aa7032a05149994407878e53a4aaf81ff0d224f24b14949d00862344227878f0b4e0e9c0b7879325fa05143d485ef0a72519c1558aa7089a3ea41ed95f51012202c2038d910cfe22e444e885d127256cc24487671186196433c469188a6156232ec65d26e11a1e19c820f154919c673782a88cdf17bc73d8eb285cf1844173466b959610b455a466786720cba330c7510b5a1a1a32ec1451e8119062f08c1e8c7f17742ed820a8c2b12f430a46378ab22ffa315c90710b6103a312cb5308a62c4a20fc9e1083d1856a488d168c1346448f38311210516fe27a8a4a8b5f16442a645a78b4e33822d5c7131b2506565ff8b8f1f5248e40ca45a799ca1ea467141a98e4a06a22b4cdd91b291566afc87b51801149ea3292431311141e07286e528ca22ac44288f70a0e16fc26c4161a71205841a5451b863a304a288c0e5182513b6116938a89cf2af43d78ac0897b17dca4884bd1a39106e20d87b508361eac67444e5845a185411386250e8a0dd220dc41b19d513663a684351e7913263d58cce898f0f3c1bd44bf96c61ebc5b342438c1e090c3678e70897b1eac68f40b78bc22a42048c0b7012112c626c8e62808f011ca7b44ada572332a239c57708e51296ab48608819f0e9c067448d823a1232251c62b1bd5071627d8bc68047008c0e2448f879e2bf2239c56b28150cee15f833a88cb521cab3927a887f23bc89144319a8a1ebc6a044298dca4e1220fc8fb26c1106e3d78ce688332f7c2298d56822f106408b43e5879e1ce434843d78bba02e460943c5835e0f5ca914187830e34b20f5c71d03d5061e56d818716c9099e24385e104cd0efe97c898887771edc5bb438b8f6e2faa1adcc3b10f90c1638b8304867b23d447c949a865750dc96c876a863f133c250889910fa1392186c02f0d6902562c68094860b223c4c442dd81c657b43f582dc85fb2214aac42dd81725232151c6750e2e22c2142c59b100a574a133c4a11211095e72687ef045301dc08a42078b360f32006c59b0bc2152c2438989028e052427384b9097a134c25184a5001a4baa0fcc75302f60f141ce40f195fe505c07841eb8946129445241cf96361edc58e41a383462e543db8b9683471ec46c3419d81c606043f58494830f35546a1897317b9060671b87a52bd9055e3a484288117178c04541279122574a08fc27304ba0e7208cc4251681003e0da800f003e073a007c1b5039e07dc007801d00c2236a08bc431085e2ec2080c09115b903e65ee8437199902460488a8e819f1d2c9dd40b7884a2a32057c41f084a2f1204ac5e1258902462188ac281171794105405d9b963242021c0430e0601740458043012202bc12e826702ae040404a80f8815f024402e808b0086) (q (ReplayFast.packedGroup 6 0xa76155829c91270aac4594891855627a20e0c2ab038112c615584b0910354c406e448f891e0372256c4ad01b90666155819890eb0aac4f8486bac1a037242dc2ab2499215e1558efa8ccf199c06e484d85562c92424c2ab18511e16155878490770aac63848399bca037240fc2ab1339206e155922e902f0aac7ac45bb855616ea407c2ab2c052016a4b80dc8fc7522406e47d78556235a3e1c2ab2a851ed615594dc8f4b53f406e435985560d623ccc2ab27dd1da615592ce8ecf0aac935475585564952172c2e501b90b6e16d80dc85c30b8406e42df85be0372069c0d301b90b5616a80dc85af0b5c06e40c981920372150c2ab05411b2636480dc8db70aac36d42a785560a9a152c2ab054903c607880dc8e7b502439e8ed08e9f13342e98c388e671ccca81940913991d2e3a4818a8cdf1dec337418b890e178429c8095248221f444093591126062c2a5473f857a4742398ce991bf64d02397d2950e6a18843cd472d80ee3e52012c20f0049035e06b80dc8e4f021439382af055a3a4a393ceef056a3a2a392d0410ebe40f2391cdb70806345a390c0051afd1c76002821313d11c4e37b9011055e3ffa37bc2c70576462a312c62516a11b6636c85478a8e0b1c1578f648db31bdc16382bb0db11bde51782af2002063c7e846f3aace27ba36cd18d031e42da36ad01b057646522a3cf6705763e521c9d2010ec6486a19cc2bd232105d60ba86d523dd05d615782c92375017e4ee817525ba017c15890b90a8e46aa0bac339072605d236ac2bd2329001e41180068da73a9411b46cf831e3c1c03e46cb90ca4f22361c6b10b4d005e00b86ca81e3005c07841ab802e06aa0b9c01702e51ad600b88da8d5b005c63e46a1802e3452346c0171ab506fe00b81be8d17005c3464687802e274a335c0172679199e00b8b328cbb005c9bf4659802e1cfa074c01701d118fe00b962e819b005c0664637802e4d2a319c0172b0518ae00b952c827f005c09f4627802e4af224ec0170939188e00b868a8c43005c9d0461b802e4f02309c017264d054600b815082d3005c0b445ef802e49d22f4c0172489171e00b924e8b6b005c92845a7802e189a014c017005116962d29169056a46ea2d2c2cf057a44e22d0c2af1f15165e00294448837106c2d342e9800a0ba406e4569859e0b4c7f4455f901e0bba011c0170045135e08b95d117bd12f677a93af1ca5127e4bd8bac890755145c74397872e318201dc03b029d12068ca9009058e46b223fc70305dd0cd611582272aca1c8a0d2c7812bc1057699280dc81cf038c536954e803705b4ad5801b1016118c9d140d98402529a060d4ad01b901ce00b822b1659009e3c0922e804b005c984815b0d4206e40db81a4802f24d40738017004a009c52d8a78804f039c3da897c804b005c0738a5b14dd007e0da820103a5005e039851f002e039c06040178c6616d400b8027004a007c0028a8b01b23c54a6b80730906120425e40e793c6039c49a833502ba29da19ac0e7126a487c539415d926a039c24f87ad1439039e24f815d0f12039a0aec15d14fa05742da85f709ae127c19a847f002e009c012801f2a0629ac5228a530a020514b1580d9050105763d9815c89af1474039415d8abe135c2cb849f066a11fc3108025126225fc51295030b6a057450c8a110c6657bc9fa89f5055222ac4578775085e23dc43b85690dba1e9c2b1874d13ca31242d683cd141d15a649885972bde22d43f9807308fe005c00f8ac50a3a036c0498a0f00ee121c24a8f9b05f23f022afc4d70b2e127c3d98a250b6a2844af788ab1f7a504431989f489af127c19a807312ba147c4e28968897b25dc28a86f50dfa07ba24fc33f000a005c3108025093e16d406c82a503dd127e90f80050c42184c2da86da866b0cd424f94b4866b07ec19a44a988c2010a19ac0730be630c43118027066a18cc1ae84a8866b12f40ad84d7066a127c61944d787a2009437a86ff158a55e40d444bd82b60f440398519093e188430986db097a188401282a505dd12f630986210db61a5c24f8621004a0a940f7826f035316c40d444a987a2056c39a8376893f01cc2f98c31002e009430d85b5091e0362211c447082643fa210ccf319da121c6774417882e2ebc642842518f5105e20b84211bdd105e5e784231791105620b841517750f26969955106f5069e0b385a51c760f24ae6820f0d42303423f81a715be4aba06bc0d70db10c4624f912b0622417224fc3170616417a216c2532ac5101e15e905e87cf0f9c7e282d320c90f9e16782cd1f990e5e1cb82cf059a3f8a1cbcfdb05a6436a1c9c2af1fa2151c8034339858e0aec85b854723250cde15d919085d349ec77d89fc800b001419b8f44847707fc23b4005800a0ce4369823b05d10cc60708dde865f2e843af8b9a85e347243b291d885d30ba400295370f390ba695c8004818718d406140f1a742530a067d4c9181a0bc2002c0cf0009006eae295aa800b006c9ea82e9000a03c4601899713320cba078c00505d2006c9ea80f117fa26444c9832fa6260f9a078c01b000a4f5402187ab0ab21e3c98c839317ca2fb4293855517f50016174801b078e0aac2278043000a0ce41978477041e03c498c8393066218ac3de4331a7aa0cc42cb8407072e10b47de88ab0aaa588431f85e91ac110b60b6945b2822) (ReplayFast.packedGroup 6 0x21e43e884b90aca065c22f846311d2475a191ca6317d10a8e3d887ad0a5e14d40078be3130204345f041f38cba18843ce41bf95aa041c04a41b183ea1ec46868d072bbe33fa0aac915021b16a430d40d98ea615541dc893b0eda0a8c3b840cf9b362bdc54a80eb1565022e7aa959b2ad649e493d80ce801f055406480d9003e02d40a2820127f24c149b5857324b2036c045800f1276043443d807707522c02086c20127f2003c045856702aa25b4064400f8a52003c0aa80c901b2007c0248201260a15cc92c889f011614a43db89610f6208049b5856716e2159c100851f1ad61784982857324b2036c2c480d9028a0ea46be8c0b0f421c5ca3b92fd111e159461b400f81160804982857301b2496406d856726d6003c28f81550192051408681b10a96223c4428f0f0f6207cc5c141b18402496c29487b112e90436045852902aa03244b08201260a15cc92c80db01b205142a5888f110a3c3c045851f02aa03243d88afa811714a406c801f00920804982857324b2227c06d856726d6003c2c4851f27f2055406480b5028a496c0df808b036204345768a8515ee25144a38487031630642389617287a1c2c465410d89122ddc03b88bb021a117c9c341b18a52159c100925b02aa032428f808b003e02d49fc936b260a15cc92c80db037e14e406c8049113e16240a28d5f147228f46b38d790bc2133c60581f5100a35ec3d081b119fd022e00f80b504024fe49b593050ae6496406d81bf001e162406c81450116122c6af8ae31ace133c25d87ed02220c8c64d44bb90fe19fc27594770d721c5c3ca88ce8917122c5768c6315ed122e4ad84898a96223c4428f0f16fe07ce03b8dc4837f24ec5c38d6d041636246cc41558a520014594883a8193007c05a820124b6159c2cc80c91a5614a469b85fd0a3e4fe45b18d411dca3522064c1f30f5214a469d856701b2007c02481f309121c6c05a8201091634bca1f86bb019228a46a280e90d6a05540df448b8912007c05a85672b3e34ba244c2010f52163a0f9c20109121af43a4848b0b32036400f8049016a159c0da82010a524c142fe851f27f215cc2c48b5f041634f4693925903e601dc25084cf01b6227c208850518162014444888d11161dd443b87f311fe12ec08787a70cea313a35ec2010b1f4fe46a6448ba7f2352a244c5990ace1224697801f016a14a42fe851f16ce35147728d3a8913163c29c80d9003e012405a81450ace0804294874b1a4634b45068a0b0bc24c1428f85731a4a496426780db113e302c0fa88050f4233b40d8c7750e2e51dca1e9113111e122c244888519664d3ca4d81b10366129c36f87c911a61af23a5c20126d61d242cc80d9003e01240a28567036a080429493050a3e15cc92c81f3113e10443a58d3112d2350c2a592871816201444786750eea23dc4748c568e97007c06c80b5028a14a43a58d3903ea33bc0ab8c888e97163c243891b1831166600f80b50402496c2b3852915a22b6456785990bfa147c9fc8a7f15a62b743a5893a92d3349403b8b5c8de322cc3784967946e3e324aec08512b3256415782bd1df9256677782b31e6524f61f0918c926b4f8c1d6473782061cdc4a48df692632c5c59c8b1091d701bc014407f80fe23ac89982cf234923ae15a82bd22a90b161628e8b1d360b2474942c5858a0b041678efc858b3ccc1628eee8757173c2e688eb07563cba486c2cf1fe524263d48d2e91f74ffc75e809291f3058c0aa802891db23e447d88ed1f1923ee16282c91f1d23e67d38f9105823eda476c2cf1f4119f61e886ac891b12bc128c685284906661b8864f04a2430437f81991fa60aec85b86ab0db61da47e98f7b005a4314822810509ea123486190bf0de6096c859448d89c2431427a88ec833309441b886ff218a43047bd804b06da0d9c85f8199217a42dc1f088f92192123482288fb105e13e446187650cfa12cc25a93e121851236025848c91f71a8c04e8d0891f30dc41b690bf218a193c35286db09c213ec476c76511d9094637f88fb06e2242416382af1fa21aac47c825102121da47e1425192120b1c47d83710dea193c1578fd10d561b6c47c8fd909c248ec292852d0a523f5c25a825092130dc448486f521a524261b888fb1faa23e4085890904ea097c86590b508c6250a484c64f06e223ec7ea82b121721aac36d88f906e2433c7ea82b121721aac3b4904705f613d486648fb86e2066447d8909121a0dc435386a91cae1acc856490d921206641b882af0d4e1aa447d80850d6642aa484c64f09f21b6a47dce59055e394247cc3711efa0b1c1578f631ef20666053819891db43147bd86fb218523ae7a98f510bb10c3e2b5830e8d87198c36143b786a20edc1b948e18dda1c1a46ec3c31879236e49d8acf090e2b42264cccd0992332246bc4d7082d17d62fa8e2c918b36843d68da29173409c13388870f1a3aaa360c58b13c22f9a1c4c6e507110ce6360833923ca0abc8dc433985920ce2360d21123520acc8ea46358c6a1b0245bc3b5088922ce34295809163475481782b123511bce31784b514810aae15586f2914b0aac4f6460b85563b722afc2ab0abd009e155802688cb0aac30540dd85561192067c0cf01b9005e00b80dc8b7f16fc06e4005800a037244fc2ab1885090e12180dc835706ac06e433385560cca1d8c2ab0761))) (q (ReplayFast.packedGroup 6 0x80c3b0876522d505ae0b58e31059a0b1c8a0416ba02640941608fe882830dd41f4814081270a3c802402192ce0b040104013878e004a010c5a11f19004e7798dc30026085c74f4013802600140108093009605ac44f86a90d4e1a9419f85511d2a2a9c7858293064245ec35940938026024a010c0130042024e1bd81cd1d190086009879b0efa1094276847126421e24002833300961c5473a92d31d460cfca738e8d0d0a008410781ff039a0ddc1ae8391021a0a2404984b30086066415781a7019e275c3b282f78ec246f20d3d07d20862e9c491907683330cbc067908b208a248c84240138dea0664002833f2a4e1b14407865903320cfc2378dc3000a11dc0ff81c92a4e203c3cb95710ada069cad7804b0082004c36282f70666073410784af072a10ec4d643958c321cd49a983730e220e541c8954d0ce6188c2d941a78d8a191c2bd86b706ce069c343456d8aea1504393865d06ce069e1288a2d08990666323800508ca1b6c35486a70332073402481cb18564d9c4dc88992b5e11dc2be87010ee1066632380050db615b4aaa81a70a7a1a9c35486ab11420d9c19f8e95042e072435989b907fa154ca86804303321b2c30a88bb1b9e063c76448bb855e0f8477448a18a7a0d543598e948adb1a9c35488990ada1acc54d456d8ada15f471748998ad615dc7174897858e0abc8024893a5221b6a198c331176a03945f745fd8bfa4092445d16720760b3490848838e6e252454b487ba4020afc812483b896a303c0198fdc8fdf23bc85747ed83a653140dc82a08fa3013c02581d68e3f15e42ba854311d512de2b184b6880f4e0438f82cf080d1f267c582bd1f21101e20393808edb239400245698ad239723aed13320020b348d0474ba37e488415a916c8e7b45bc82082cd24451cc67998e1d059a3a6a397ce5517ea03945dd471b8b7625442e245a5a8320af4167913e8633169418c470b8e1640fc3b090288e171d7c5ce46f3934e1d740df46df88ca54e223fc47f0e551b0e355864b0db51afe8009013055e4092178c2f10d7b1af416382bb0daa1d948c642f185e237fc1588a0723591af635e9013055e400235ec68b0eca1ad6157901a8ad315a481582cd22a91a2e3b290088bfb400415a8fe88bd72ae48ff875f240917162dd881b25be0a822dec51f01f916de355825689230f9c24845998042004c751458f8b6231aa2b3ce5b23a9159616091368ac7158c15e82b522cd158e89b82cf23711416013879c832b0e840ca44bb800a2a7443a83bc83e7185c0f944718f3611c43d041f38c3e07ca25cc5c5298210ca258cc0b11d22a7a236c1b508d9123622f8042849f37cc127418b8b36062a245c8e904851096276868a86b753e421943238d12237218fc0330de50c162588004855b08ac361429d853a0012151c8930009095e1528004838313b439741bf8bd60c7a0d8c0ad038106ae06981aa817f0ab405f419dab5a4b4ca1983bc82ab121c0df810b02120d6c9204127912a005c4c7401d824e262200bc8951106223c44284870bc249040828f0e802b17b429485350a5e1ec40aa842504ae05b400a801d002e2b8c576859b0a3e2bdc0ce932f274e2b242db85bd153a49cc35c893b04ce121c3d1831e833b1ec40aa8257002a007400b851f0a6a14bc571852915da2bdc250859b02da17b440688111116409c3d188a10a7249cc49d40d99b5e56aa00bc51f0f62005429780d9147614a46af801d02aa095c21285ed1ace038c98582dd099e56ac9a18563100a302c0d888110eea06bc48187a725ae23a436e8d6d0e0e1cf43428016821b1bbc24640d984ae01dc2cd801502aa10943d88535001e006c28f8d9a803b00540aa82570f621eb429785350a522c2c6bc8d932bbe147c6d2401582aa095c0b687ad0a5e14d42f685290a3e16a400a801d15de2be4572859b0942155406c893b157e14e43a68899060a4d3200ec0150b5214d4294801d1266186a00ec5290a6a14bc0aa82570a3e16a400a87331276007429c84250bc2133c3379383124a186a00ec9370c35005628f825702aa1eb42978529002a487c6b08d81033a118c9a240158a3e055412b84250f5a0a8c191859b00ee006c0708cad00ee147c29782110a6a14a43999573021a007400a81a513f629540498a6307fe1afa244c5a90f361e849bd84718efa1972191c5a90a3e14bc6b48a310c350a8e0aa8257084a038caef82dd2b562034445949b0dca298c3d6852f1939095e0aa84250f5a14bc29a82110a52095c0d18a8716f22dbc28f85a917021284a2b85032b31095e0aa84250f62084429a852904ae2a145bb832305ba0a8a191c7b10a6a084412b8a850a5e2db42948b7702aa07d45a98af30547147c5bf425794c6147c0aa8425042214d4294810d12be243c16e896282ab1ec43d68535001e08440aa8b1d12a6043458d415584ae49cc12b81550f6214d40078bf7131a043212bc1550f621eb429a800f180615545fc415585461eb429a800f0a52055454b8beb00ee147c5f982298e6e2b520aac54505461ec42978535001e084429495730646055403b832508e2121c05c82290e62095c3f78145138e075422f87991f6511c62948be9130a0432191c7b10a6a003c191815582aa2a52191cc0b0f421c5c29785290a8a55cc151859b0f6214d400780770646121c4c48895112e) (q (ReplayFast.packedGroup 6 0x97c34d8013137a0f841ce8b53074a2d22172c2bd05763872149c23b0ad615d426581b704e23bba11dc00906ce06dc11d826f1dce3bbc1b6864f044e17442ba85770af209dc12e8ea7073a58b437a8f010ce60e7c2da808507c20c2c639423b836e0e0c1378eef1dfa257416981a71c0108be01c84e3067626d20dbc00906ce0c740db822f010a048411d895907050956790837f1d7108ee11389d104460b94157827704ba395c7958f2f1e1238f4757803d08f604f404e8601034108be2e881a703a9071e37a8672836f08bc2ba856b099606dc0d389130dfe246470e41b78ad615d4265831d07061bfc4ae4009829a002409081a7010a3c140db8f3a829b15d42b5808f84e209bc26540098242069c04285250966071c25e8e531dea177c01e886710da21c441187f90fb608ec0048103011e04746e883471c69002672980850096227c71a814f029a002409e8ee706be3bac4de827704ba3be4753865b0612092a11dce530bbe21bc46986391dde0b9495d8efc838f04840e38a33047604c4739423b8a7a24ec0d38525070625741928321002632320e3c121034e02140dbc2af0705069e29285d1081255b20b5cf4d0f2a3caa0a0ce0b0f2a388a061c099018504de0598084823f388c70a8e071c0237e470c8ded0c721d8c42740b38166382c1578e0081670aec1588eee810717f415d875c80bf1f5c39540358b4244dc166829280270cfc01a822b00260014041805f0b6e006400885ef06e24c843eb4063834e088202fc035078e020c2db80112ae2001400980430d5622440b5820f0e3a1e24227806307b6102c42e88c300be45243b292851645017e0318083000a004c01a85b701663844355889100be071c366822b0d0a18da041c3c7006a1aac00284650db6192c323846f053a0502031c0350fae001202fd585298e07542e8885a806b004c19f872b00be0db4009833f0e56017c002837106ce18343258335047e00d435286db0cb211bca6388b30cd217bc031811f089900d619f80130e56017c1b8823f066a17bc01a8013067e1cac02f800506e20d9c11d8713036e075c1098217065e1cac1b88fd10d7e04f47fe95850c96095436d80830a8e1b6418687f50f9620c44298391026e097c1ca408380c2020c03384db0a6d095602a8ffd0e56192c19a86c50d0e3b143428255084a0e5434583910c5e0bfca0d4035800a0cfc009872b00be0dc4ac2836704760b1c38981b70c960cd41b6857b006a1b143438ec503aa08fc32986850afa17a48ca82f100aa095431791710afe19da01ac05f067e004c395800506e20d9c11d82c706da1c4c0db81d70426085ca82864b0db61a948cc80350eb61cec969857d060e120422d80b916f61eac5ba4307800a15ec163872b089e1b6413b825d075a45c432a862f06fe24d201ac00504760cfc02f80130e560db42bd837106ce1c4c0db82c7216e04f401a81d70426085c3069505089e1b7c2a29375029a1fd43e5883d10a60d2420184810db209dc12e82f1060e45c2240ca8701722de21a4d0b7027a18941a486d906fe09748b8423b867e004c395805f06e2075c10b8042836f0cfc009872b00be00141b881d7042e06dc1578042836f08ec19f80130e56017c1b390110026001419f872b00be0dc411d901503ae085c30695050c960f841b684810db606dc352873b065e4b4c50b8fd3007a1d6c35f90150e561a5c1ca86550c5e19dc45f88c1107a1fdc421960906fe1b6412e83908903017c19f80130e560db480a800506e256143258335089e1e2436286871d8a102c3298685142e217435e83950c5e27620dbc72b06da1afc1f0834506e2075cac2864b13520cd436d86df0d521a949ba8987065e18940dc81b70db2011412e85ef0722020c1bf830b0c6631ca11dc013000a0cfc395805f06e2075c10b82bb0085017e002833f00261cac02f836b06ca277432589a9066a08ec2408e95042e071c02182c70af60aec04292910db611c4329868509da4652240c6f7238a0ac48ce43ad89020aec15891d884770cfc009872b00be0dac23b823b000a004c19f89dd00be1cac1b586bf0ec216cc9a681450d72085c1098b0515da387c2808af70a3a2b8a11dc00500260cfc4ee805f0e560dac35f876106ca15b43868e7525a6113c081823b0c32085c23780430f1e109431c92970ee6215443083ad08160df4311c3db0899186619f872084770cfc009872b06d608ea2d9c005067e004c3958e750c3224ec2d981ff0521186619f80130e56017c1b58ef28b67001419f80130e5639d4105805f269a0dacae689dd020602e435f876117ee2e1c14882171b56588445a87f32a1632c202fc3c700260cfc00289dd0e5639d4969805f0416075c109893b01721afc2d98321269a1d8465845b3800a0cfc009872b1cea4b4c02f820b13ba285c31c800503ae084c49d80b9202a3ff435f82170c1a54144ee872b269a23442d98a2f04ee097436a83910ec6386c1eb8daa8b672e1458c8453170d168615b82bb052515f650b82b1058e46aa19bc897066d15ee16382bb231915b6389902289db18b4975878f0e1a2324460439187223fd2212ca17055e401a197c32f20190e5680486b520650e467fb82af1ff10cbe80f82af206d0b064588897202d0a4e15b9005056a3fb2101c3211d11069e70082c11be906662f5870b059a) (ReplayFast.packedGroup 6 0x1b9455640c78bca3152061c58d0a7217949ac81bf111e314a059c015004a14a4568892b125a02243ad85f701661e242978489136e1ef428f8acf0e2e24ec46d8905120e2b4c2c68989287a14e43f3888f112a221443c8f0f204e574c02b80970f461b9401687c101da05c49ac4089804a0054044821114fd02260128219002a0324294852f15b22a3c5688acf0e9216740b692731276030c0a2851f15a6062c04480b50e2e2d3a061c5390a5e2b3c2948ad10a96223c9ac851f15a5009606383cb004a031c06186891dee1cd40e040c3818e27ac012c0c702b2009422d811f03fe1a5c1ea8551067e308406e864f06e211bc2aa823f06ce24ec29c85910242030c226874d02de06ec09c866102361c1c00984f9298d046e37c8617067e11bc20880250bda1b7437788b3023607dc250825711360ff448087750f4d04e630985b50d5604b6358870682430f542a88697067e30840ac93190a0605fc216862b0c26110c00988e10a6d03760ff833f07aa1a5c285828b08de037422695e90376198447d40dd87aa0cfc2378697051600143a99319087604e40fb80dc823f2a6c063411b95f21eac57a40c7818e299478540c794ca046c0638aaf1525031e08d80251506048455d80c7158e10ac0968af502de2c143a4811f156104b60638ac724e624ec28c8aeb00263a543d081ff0e2e2a4c28e82e68243031c08d8ac7277224fc0f98687160a1d240128a8327aa2a4c558891f02da047c0868af4823f06bc9b080eb07ed046e06380250f5e2a1456492731276046c27393d5189a2a5208dc7af018e2b24939893b004a2a140b7842b1d2a07fcaf28a94818f2a74987801281872aec3d58abe816702cc063894f018624bc08d89470f564fdc4a540c7929e02cc488890b0f561ebc4a58947136e24ec063863f1241031e05985db018e14ec23e84370cde4e0c493411b81661ebc4a740c7929e02cc06387af128d031e48b80c3125e253c05980c70f56252a063c1ff0d25030e4a787b301672504059892f002a253a059ca65128102860408028810b0cfc13680850e0614f42bb856b0e0a1dc4314808f8b9e14f43ce896b002a36d43db8db2810b1c0c04783650ba2075429e80090ff6023c1b38a330b9e1e7c050826d044e15dc2b5804b04e20b843b782bd010a0964053826f0e3e046cab6833f12510286047853d00121fec1b283670a7d023e0508f13011e174479980b3010a075412c8ebb023e09b4791837f05aa089429e80090ff63d2423d8371025a18e438680c307b64a9442287c7104a22f4063869d0ed2391a08fc5410cbe196c7ad8f510c8a0ab2063cebb00b60932061c70d06fe1ed440b8f5b1c8e197c18b805b049e1a740cd40b39e663c4c1368f230a7a00243fd8f490b9a13f42e885cf051a06dc1f083fd000a117c21040a184b209bc09085cd0a7a00243fd808f09fa17442e780a105aa02141fe83710f3e02cc70a8e0b1c0a05041f081c28167173c2e882d507fa02142bb857904da0e742e6853d00121fec27e879f0166030c795814d1e3d030e2bb8579073a00e427181c702ee335a059c5cf0ba20b541fe853d00121fec13680850f3e02cc063816b0ba212d413883aa814309bc09085770af209b41ce85cd0a7a00243fd808f09fa17442e780a10186047c1b8837f0f3e08bc1698f2b1bb6138c6688cd7096a37041d5422f8a7a00243fd8e150282335c2438cd2838f026493787dd0fca20ac46a82990c6a0f843ca8f168243023c090411f9c0e0b4c78c40c39e120b4c70240a19d5e0b4c6fc408f844e17442e7804b0142023c13783fd07f2096405387870e3d023e1708271009609b400482270ba2173c2a185750af20dc43cf83fd07f209640538ed3005209bc037811b113e04940ad84e1038e39fc2bb856b0ede14f400487fb0186047c04741c78aee15e41ce85cf0f3e17441d58de11e220954a908b44823f047c0e384b5181e21bc46384a31ec21d8c79241c79bae1d8c6f4411f8aee15e41ce86fb1bae37546e480c7023d030e78c8f2b1e5e3cec6ed87630df5028617081c7010a02841b8822f057a030a117c5770ad609b4138876f0b9e1e7c0e380851e2611747998f5d07c21e3c68e40a1838e0214138826d0a7a00243fd826f061e08bc7a48f231cc23c4c7a88de3096a063c05083e1169508be17082bd0141071e170804b044e0964053881704de1c7a050c27104da14f400487fb0aee15e478c8f2b1e123cbc13782592462376c050839d1d5e12d41bf8b42807b11ec01e870921e2219a0dbc2e51e660afc705412d9c460b4c7ae411f86fe339a004c0090a7a1494969400980120e0a063c0c71bd1030e0e68e72816702cc79580c31c1502ce2bb8579073a02cc08f8795029a08bc702812d1bf105367868eb5025b0f841bf8cc2823f3d341178e228167381c1178f1e811f15dc2bc839d0ad61dbc7a68f1f1e1a3ad47a3879506fe1d8c6734009829a0022027c12d1c1638741648e00801315dc2b5800906d60dc434c85750996023c0598085009e150caad825d00e6047c09681c7073d04b609685ff1ddd04b616382d31df9023e2ba856b011e04b20d3c515019d04b600485250aea15ac34c84cb039a04b4ab68290801314942e885cf0aea15dc2bc856b00120d9c1b681b70476132c9238383052604840d38271010a0ff44ae8eeb1dce))))) (q (q (q (ReplayFast.packedGroup 6 0xc1201fc03b1f6e00dc84d915f047609f490d82630c62461411b8333008e00fa11bd09b230a00dc8af84f7007f485c01f82d8807701c401d42178472486c6e6821f242d00ee01b8fb72136457c018803b04ca37348c289e7242d00ee8af909b006e3edc88e81cd21a200c402b921b0c62085c1309201031e08dc3678819096612d43fc921700761514ae34217a2be486c3188fb7006218ec84d41058086085c88e4037a1360ef43828335242e486c8af8631206a00dc1b78fb7020a015c25a86d286df0ef4131915f243618c481a80370c750cd690d8335206a457c31883bd06de09848c24335a2be486c3189035006e0ef490083351f6e041402b83ad21a20edc03d84b306f2153c91143b7a2be40d401b92990fa90eb601b818f07c6579a1bcd21b0caa18c41c98f1b182d0dbe01b82d8866b457c131863a862309948c24305a902461213cd21b063e485c27b819a847744740cfc2150085066e038921b048a196c18f8f310512485c4149279115212cc1b6814d8cf218b491140ef8a6a010a031c4b3096a126490b405f81de488a011c64706e205343958e1100c61aac11086db0046017c182819a80bf0dc40a6805e833725441b7846e80470dc40a6872b0d56191c11086db0a52018c7088335033621243f681e1103e008c1a5866b0d02067c294864706de1ab42b9852d28020872110c371029a082e3958e1100c60ec20a6c3711b8605320e1c29311ad069e8a282af0ac906660dd817b9b863c9a0a6c1cd140504fe4a69080822f053409f8765057a275a058c0a311f1000632d80010cf101fe0248ea280cf019c03f808f8866029c1db407f80fe019c04780b1269a08ea03fc0b10f42023c9a690df008616943c7807f040a1bf43828101063219543af92eb1aaa23042468293102a239411084b7182e0984092831080ff09e413e807f0632117c3b2817a811f019c294852f18be50cc199800f0f4217c4058934d022e069caa3808f0416070c28f81988387029c3e181e1009228cc3c8853e834f003c29483332a8e17c428f86fd1106101c05387c303c201247138e3d1c8e392c8768e2a811f019c294852f18be50cc0588333001e17c49a686bb0a3e371c0cc80a70f860784024853f011d066620383ad1c49045e03385f108660226162860a80cf32841ea801f0b7a12449a68a7b00ce1cf43af837880cf4d3405883d50f42045c0e183c30a5e007c10882ef077a379c1d585bb01b6022413c81f711f606642af8067034d0f0e3c882d308aa0f846aa408987aa007c3d0934d01120f841bcc51f019d022616891631f1e1e340828088822f045c1ea852905de0ef42dd8de707d20fbc1f8837906ea09ec13c8a7b130e074c092852f0e36124476a873107863cac70584411bb50f8653d94cf0ebe243439243d98dc2324a08bc3d50162045c00f8448822f0bbc1ea881709221e84058934d0386086400f8417022e147c39743d581624d343d0834a8797389444183ad8f6e033a1cbc3e91a02066a058c3ad05de0e5c15080b10796085c0e943cb875a0bbc1cb8de700860f0c2e24397875a0ef417785bb1bce0eac1cb846b042e010c1ba83f30bb20f0e39882cf05a637d21cbc397075b0eb4053833f076f037c16281e0875b0cfc21943ab8ba206ec2e243a591d20a2a1cfca5d189631121cac5592c510e4662384c8806b1f5c01a434989ee01343e14347814e07243598ba52b510a461e1829086770054397408981122c3a19bc5290a6a1662096c12d03dd0c2620e8c0683bf13e400941db84e23f7a0cfc19f290907664f98403144505f60be81db10960b4c0ec417d83be05f2077d1df059640e202dd197210e45e404e830900b6196c07787e924cd0c9e16482bd216d0c5e1938316865f42ec15790c6862f51cc18b91f4864f51cc16482af23810c5e15e919a861f0eb41ca430780d6551a160c8b1066e0b020b8c62f02e10bde5d58c8f133e33d2173c6d100250b9625f8b6085c306ec34642cd8eaa16ec35942c7966a2d242178b6682e312d432d81710cf5091e05680a3048d0afe2d883d918d50ade3c78791225100d601a82b6857746d47cc84b5236d0ad6113822b08650ab62be842483f3012c44f41018e9607e415e82cf227902460488859020108ee053823a840b08143e482cf056a3e72155c6870db50a6669880e317a50a4e22a804285231d4c12ac5a90ee103e607c8d58849f36942028d40849b46148d7909b1c36486a11dc1bf069508be3e78d28844b0ffc2028a0483530f440d442218e0601fa0fcc8a70e95071e29480428387222c0e182d3059e3fb20e1c42722b107062d8867c810701fca388082837f2a7415540838106397a0dbd1fb240e0b3c8a8418b81662b720bfc4191aa505ee19f8d5482ef05dc0bd82bf05a646820bdd001057a21ea0bbd1a520560aec9004171896a230446388690fb2303c05c838c82d7486c193921682b3429c84c82bd20f105362f5813f057a0bdc4eb4141926203b209fc13f24161d7c904413f8eca1d849124139879e4c52031c06304420b1c1668e8a823f02cc587411b836a52e409f81d081db02cc54440dd82f64e541a883b704ba07e2059c025011204ac05987b30f5a2c1c0219383158e03261ff8a628167009404486e9243e04aa044c0890aaa24ec00a802501662b6c2948ad10a3e14bc5698acf1172) (ReplayFast.packedGroup 6 0x1cfc8c64069a10e0af4837405d81ae14a4368961905de10cc06880670196035437e87050a324c3c080831900861d64036805d05c601a43b2828f059e020c1b183b5226211141ee84b680db0a4c24684b7116e020a034c05d05c61d940418363076a11148cf40638e5613e4219406194ca0844076800f0a5214bc02a818b002a2b9c5878af1153205b410c80610a3e24ec57d8487079e0c043a380c280c301542aa821880ab14bc10880ed001e14a402a87a1153a1c5c0c58091002a2b9c5788a99159a3acc0d788090cfe262449d873318be2c344e585c280ab0844076818b0a3e003c00a8a9902da14bc573859b0a522bc435c8afb24e624ec90f8b0d099e128429c85e1090e1bca01dc56722ed00e626f806113560bba018c7451856154a016c9872aa900a60a180a0801734c45688d3717a6348c4b98b5a800707dc474826f0f32078417740018006010c005801504760844076852915e20004910852f15ce00a42d4851f0cca2bec37e8ac1204e099c444893b1002337c04540298476000c021800b089e003c1048a9d01221124908400b8086000c11d8a650315001e0598b0c8007010c28f800321364474100810504760cec71240038006080488e40038002488411d93688003001c1c180070016461412f921b00023edc01891db0006042484d810b206a08ec0fc803f09c2485c607862f096a3b2a005c0011f6e00c48ed8003021640d4084909b000e447411d82ff0c8620843fb8869001607e401f81cd09c2485c868816b11ce09d4911920106ce0c348fb400b8062476c0008fb711be00047db803123b6000c084909b223a002c0f6864310424a0c003810b206a0b6c8d7829507b61a8c17f80a3020a08ec7998f350dce13fc2238dc700d201b401485fb0b0e118c1c792008053028c0f680691dbe0f040e68955248e14da005c03123b600047db8643104620d41cd9210800700047db803123b6001c36e80030e0e097c4a191848007000c900803108c6476a001c0011f6e00c48ed800704ea096c90d9185063e0bfc32192171042209c3ef87f70fb209e40cd903509c20dac016838d017a4344259800b253a1fea000c007007608ec022800100525072000c031000e09dc90d8039230a00ec8ed8003235e0be435181ef047612cc26292170c5e000414b84e103f100ee0188003000e00ec12e91848077426c8ed8007048a197c9738821105209dc41f88a904e6486c90082eb24460dc41b390d123ee0dfc09e834d0c061d941264003800e00e48c28273000500e612e80068007001c01c82db206a00c48ed803b10421f7c02a909b020e025c0014055806200e401d8823106a476c17f920103ce484422b83288077476c32f9201013e520490881e7213500e6003803123b609dc90d865504e6097490091850072426c01d922305d622fc411809f046248448fb83e9102d00ee003804504ee486c139920104ba461401c909b00c201cc11d837106ce06f44b84039800e06844108829107e22a4175922306e243441b391f706fe04f41a686030eca213a018c007006209bc7db4031800e00c490b81c724f200de29780428063001c138921b04b2461432f862f096a00c4270809a8063001c01882d5047609c490d826d240209648c2956d206a1d940b84031800e46bc136826f04e209649008fb7243646144d780590616210441388290fb222a40188037242e18bc25a867b25860e4c8688371244500de00380530ca2018c96190d106e20532018c007235e09bc7db8259230a0c2c4208821250609c4136911d0d4613840b584f7206a026414d8031024a1f8484d4031a35e0c2c420882510a248040039211233e0e041b38365244643441c9818f075d000e00380bb000600e4270950d242d00a61088042800f00ec8c28007077a10cc0148f331e6a00dc32b8fb70c1600c201bc03b230a44740148007048e0ef421982b51e663cd40f481e112aa00c41968fb700c200da01dd11d0052001c12383bd08660ad411d8f331e6a01ac183814b03d2143c01bc6b30eaa3a1c1f981aa8063001c1de91db22be190c9658216800f447401d8fb70052001c1778037006201548c280590ed21a740929211062a092c4148863194223c490d40558b7608ec7998f35036100de32f8655006d00c6003903522be015490d826504f646142069201005200c48af405580763edc8af82391026208c014805500f2461202acf31062a1372003c03b1f6e00a48af8055042e0b5c40991af000e4614132921b0caa01e613084ab2401015611d8043008f14a428f884c807f13dc026889e807700fc177802900c208ec01d94b6807f00a4030823b135600ee28f8042806f0c4490d4031a5a21372014d09b0076476c0148fb70212457c0188057006e10cc11d803f031201e43ea8815042e0d246f89216807f426c01d91db00523edc084915f006200dc219823b01da00fc1a492170c7a015490080470c7501560c78e3e808f00ec8ed909b00523edc01b823b08660d2490b82fb04d2486a01fd1db042e205441b8606805300ec8ed803722be00a402a8065230a04ec4108815007e087c90b8dcd24ba486a01fc0410866029c11d81c71d4500a601b8041007610cc053909b23b60ad436e80290e0e09ac13f8043230a480419b846318a100ee01b909b00763edc01f82d7235e20b441787c504c6)) (q (ReplayFast.packedGroup 6 0x85430d80c315ce15846be40f381be040405540c981ae032400280f301da035c2948d63020a496c28f8201042a030c5f28ae7093e0b72082c0ed1af6147c29480ed1ac603cc080853515ce02e406b83250f6e35f454e8781037617c406182dd0e06104422a83fb1dde43f41a39014820303b406a8be481e7035c06480f30fc603b408281010a3e327c00280ed17ca018406b80fd11d2199422594d2820b07d40768d7d0f6e035a080c0ed1af503ce06b80c90fc6003a040d3091d6e057c04085e881db035c00a80c881bf035c2fb80c881bb0c8407283d681af001406b80ab01ba487c5de40dd800a08bc06bc00501ae16a406e88e3159d03760028d2f0a52348c28f80c304222d6406a8bd102da321c071945b0dca562a06bc0050a52348c28f80c304222d6406a8bd10a6a2b3c06b8d2d01ba1dd43c08ced035e25942f0936f1a4d037600280d517a214a4691851f018614d456784cf01c6035c6968d2f030221f43f5879d0f36201435c80b909d204442758485063a17841108f551a4d035e00289091a55035629a800e81a3056c06e40cf8d2e0f3c1c183a4819706340bc8f4b01e60542064c00501561eec3d9804301962ef46bd80c91a05032e05587bb0f66032c6bd40ab800a02ac67e80cf1a5102ae6bb80051a5203440028d29000a010c06480aa81a31ec46b940cf9aee1ec46b980cb800a4e0c05540c3800a34940618d65002a35aa061c0051a4a1ecc6b540bd82de291a022c041008a0ef205dc647112502861de88a50865027e364812c813700141c840918192010a045d0c125ba04f4451407b886607bc7d0805701b601ec40e81cd21824b74961869e80db08442948b7880d305b49aa406380b220ea016d1e31f4612d48f04013895212348e5400595160f1c0098004804b55541524013802614a419f802c800b009419f8433077a029c00280df058a0b3423b405b8442531a016c02d08de11dc01280050376016c1f4837306ea073401183bc80b711bc23b8025000a1c9c219872b0d6e004c27981cd07da0dca027c76b0ee21d443094031822e17aa012c33f154a013c0e4808b29ce119c532802d067e013c00280250b2e3ddc2dd83f107d20734307861f13720ddc282870706921a5c01840258116539c2338a65005a10f419f804f00960014021806d004a0ff41b387a1062e1e3c3b0855100863c2c55383951b6e0c840708069046a227a012ca65005a089c00294e7067e022c3c082410b8e10f40278091000a010c227868502ea1c1c33686ef004a0abc164917520f6018c526402580860014034888300c61e44375802500b603ac54c40918096270c28c889e8117077c027406391060cc43d5872e809f0cfc5cf83c708ee083c03183c729ce00b421e843b01224dd4a63814506e21544468804f011633846db8cb517fa36ac7d485e3185e010a045c8d12c4e026c65b8ce301164aac5c7409ba89a4dc43d4888f197254fc672404f812200b41e3847729ce013c21e94c706e2154411a855880c70f1c0168091298e0dc42a88f0a809f004c0f78227009e02441e3824100c63c2c9a686970e5204b438385a704ae070430281f71165018e02783c7000a27dca73802d087a10ec048806303de104404d809f1d2e1a5c1518706813f010c0f7828d154e0e5420d832101c2078c406883306360dfc80882d3238d026e027800529ce010c11f8241005a10f404881ef044e09dc289812d04ae006404d8aa7072a0c8410180e105a6421a04dc66b0251013e00281ef009e539c2f8871a8123048c0164063805a0d5c1a8835f00c60cfc002846f072e07ba031c02d067e004c1af835106ae0014237839707d60fb409b89a909dd00b619f806305ce00b2031d4e5013e00b40318aa508ce10440ff8213041e192c00980050d8e028404d80430e461f5c17882770121028611386a1269a1ab41b3842d0899027e0ef802c80c7027c19f802d00c6004a04fc0050fae00b619f802c80e701cc00090b90566430204cd1a105664722039c327065d00b604c800510ae02641e38477039a07fc237952700e600b4219804b013e15441b381210899027e0ff820f0822026a04cc33f000a07bc1de87b50e0e1a5c04c409b8ab21854785886508a6077475988070b55020e1868ea9258501ce19f8083078e01ca04bc7a11316170a041c0050f423a6443a953b097501cea938433056a1e84039879d0c9e1882016c33f005a07fc552402d805a1134a72406d81060af415791d0805b00141d98c091de601b40338355012e00b4604806d05d211a43b6409785d211a454d402d8ece141414e881b075600b2036c3b31de64f54002833f08ee083c036827700861a5c04c80970f42024634c8090813314143da8857102e097c0be8aa6812f09dc32282270d321a1404881f30cb10246b148f0b0c2a2a9c24183c5051e0c843968d7480db0ecc23b8ef327aa001438387b526d2010c4ae81ef02ea07340e4804b012201b49a683670241024602582270be61bbc37687852c2219643d0408b99c62e3c1d38db68107463416491a480f34c840dd8e1680e710cc552846f0f420d9c0ff8073089a094c3ab839d0b060942039c1ef08662a9423786630cda0a247638005008605d43348ef70f420d9c74c820f03fe11340c288fb0a3a01b603682af0592469483d8765019d01b603480cf0eca) (q (ReplayFast.packedGroup 6 0x23c0778007004a3bbc0838230805f0acc66c82b3004a023c02580ef039a07243c282c3005e00ec27b8439051100ee8ec91770002071c04780ef004a475c4ef90e900aa0bcc01d81f90a2e270a017c001038e0b0c8bb8059231e01cc017808f056a00946e682750c8a0264079849d23ba0c2c09542c38002071c0778007004a042409f803f04610ace3058024811f023c012418f8a46010a04cc001038e01cc0c78098856314c402141c79f420acc7cb402581de009207dd27927da4b4a056cddb1e5612d4797405f8a56010a012c1c70586001c17680fb03de0d6405683bd00020ac43838043098614bc46c805500ee09d434b89f70592009402f42c98f1a1d841088b928587001c17680fb03de02b40df40fb81f6001c17688490e5503ee00382c301f5020e86091c50106472207dc2b10dfe0c3c021852f00aa49e407d89de8587001c42482ec85630bb47d08ddb1bba3da416482c3056200047c78f970d5602b415381c7070a1b0a167c00111da0accab68f96859b23647688f55004623b2118c325020608c40218fb30a52147c297800f066601546e3881d1ee21f3414c8265090e038c112423182120c9408181c70666010c28f852f0422003c02a8c5f1b8e01dc1189097090e0822165d1ad096a46aa164cfa105963da2033d27928864f8403342878086047e29a811e8283001c28f833b04f1047e28f85290e0a0e84108800f0a5e015408f9279050d047e07e80070e0a024438186fd0002047c16480770282426425a909685933ed42788f70831704846058a9d029f053c6c28d16829f1ec4776412ba2ee477494688210fee58240a791c506ce4b7208fcfb9243212d490e40919f26460425a918280c31a142d340078122047c0309383000d02ce25a805480c301843ad812a812302cc0308acd0316047c048812a823f047c0c54235837608d40e842c782c601040eb411f823e1eb43dc806116110b161e79434846308c403b81dc855b14bc02a4005800a0f2a005c00500150666002819882f700140bd42a3800a0bda07cc00501f10a7600282e48533001414c418b800a062a127c005049d05fe002817e853700143144297800a25a20b2c00502c9061e0028186852b00147104293800a135a146c005082d0a06002842282c300140b0427d800a10c207bc00501ed04ae002812a84f7001414041e5800a0792106c005041909e60028e2484ef00143ac4273800a39f2135c0051dbd099e0028d4684cb00146df40ff800a03fa130c00505c5097600286d684b700141cf4257800a104a129c00512dd0946002855c80570014015424d800a2852125c0051425091e0028a2a848b00145134241800a287a11ec00514350876002821c847700146984239800a2f4a11bc0051a6d08c60028ad0845f00146a04225800a34f210fc0051a8908660028b5c842f00146784213800a2f52107c0051a7d08260028b5e840700146a441ff800a350a0f4c0051aa1079e0028d4a83c700146aa41df800a34e20eec00516b507660028b62838700145b241bd800a2d9a0d8c00519ed06ae0028cc083430014677419b800a2d220c6c00519e906260028a28830b00146ac4181800a11220bec00517b505e60028bd882eb00145df4171800a2f5a0b5c005179105a60028bb082bf00145ee4151800a2f7a0a6c0051629052e002844a828700146ab413b800a353a09ac0051aa504b60028cfa824b001467c402192ce008409a412384ee09fc1bd869704fe09dc93083728217001479340818a8e12d4156405d800a0f6400a8cbf0f6e32f2029c1230ba2172c2eb803500a613ec02e872b0376216a02ec0530d8e0174040869702590206002812500a7001401a81230bae14a427b83bd0a4a1944029849b2baa042a01ac00500ba048c2eb85d50b96174429480350276050c136826f068217d430581bb0396072404084490fde143421f82c708a2266a0a1c13b006a048c29480050bae17542e585d10bea182c0dd8449038612da09dc0350246172c294852502760eac23f413b800a3a6408587fa806b001402e81230a5213ec36386d10e0200d41a5812d847a013a01ac005036a06ec0e184490069017600281230a52089c115805d008606ec096412389ea048a096c005044a0762092c6d11251048e09185250ff614a409241298e821e82092c0050aaa49cc1a5412389ee0ef408285250a9e0752090c0050695045e00286850c420d2a085c5550695041e29e80090ff504161a08066820300142f340c5800a0312079c70f2c1d03b66058e9881bf4fb43a08557268221ac24c40d78ba61e72064c0050316032406b80050f421c5c2c98527191a2f5c6ec8a9d19e5035e00280db0f421c5c377818b0c3a17742c985270bf2323445a80cb0fe62d7c24a87af064212c46a440c9800a1e8438b80c90a4e3532064c0050bee062c64a80db1d321bbc257861d0c2e17742c984b3136e1e743c082e32be637645ef80f507be032c0b488fb16ce170c0e88077016a07b428d8f9e818f174c3a7879d0172302a027c3cf009d030e32c84708157133c29c858d090e32cc0634055800a032407680d71a06037c05582110a522dc46b180f327be06bc0808d7b0f6e35f429a805526de35c42f081050a3e030a082c2dd12ca1dd4402410181da03cc06f80ab0a52358c0648d031486035c92d85a90a3e) (ReplayFast.packedGroup 6 0x15a009c073000e00fc080807d0026083c0728024802700fc03980070026010c474807d03d2018c12e878f0f22146406280b9287e0162012c0390086004c474803f00fa07a4031825d024200f4201818d004a096c2c8816f0a720f3c3c5807b0e9a17b4039800702021b9426c833d11fa031444e8053094256dc02a40398242010c00988e9007e01f40398007007a04041378087009e020c107803901ca0f9c7698406809f004c1318071008623a401f807d03d204849a687290d2e0f9423983cf1346018c12e802b080606343c7878b0f2201ec18e8073000e00f4080804f0c2e0b84062808901b6039426d820e811302e4a1f810f00aa1fac28e88f709b2083a043c7030025013e34b804f0ae21a82012c1bb07ca0f3c34b858f0d5e056c0e081a90b8e042c14f802480fb0404021803f002623a403d843502421a5c1be803d091a1eb41ff83cf07ca34640dd807d04b61abc0ad81c10352052c13793a5036d01f601f8043002623a403d87ad07fe34640dd8121269a1ca434b83e508e60f3c0318dad00fa00ac2468101086a1d3418e8073000e00f40b78591010e1ff43ff88470cfe0e1c1a28089018a14643468da10cc21b949c2805481130f3c2f089890a92310402a848504de5032043c16f079e23a434b9469017a065c0a2805500e25034292870325a60f242b4407b826a10146dd401386fa01cc003803f020204843ad804300c609740098461064207a409a878f086a1a5c1e7848f0706185c32982bf0cc2184428582c500aa0ef439593ff00e2508c0fb8cd505522204062826707d202dc119916480270df401f81210eb6010c00981351b7612342028697079e123c1c191cf0ca608cc8a0401380fa040421a837d00e6001c01f803d024201ec01b814b01c247a487f90830e72087407e81c107a21bb4009808680f701f4080843500560df40398007007e00f40908043036a1abc12d8697079e0f949a684730e5201ec0f480890dba3dac0418383041e100c0728429031a0cf402a80c50cc21a32044c073000e00fc0808087041e03943728a672209021e0908697008600fc0f4879100c60974039800702021d6c28e851900aa099c0ce80c523d647b4a1f86e3017208cc1c1914680f704841e786971346018c0398007007e00f4080848d0f5a004c87d826b20fe03946d080830a3a135403d40838dda1bbc350407d98b6048203dc19d01ee4732039c53300aa14b4062852106820484021855504ba067407b805f08aa12a424691e1239a0ee40a581fd2201017e01f810103d204d410786e5117100fe01f80550a6600fc02a805f0a4a031202fc12100e6155412e858b007e0154b1d87b90f6612a400385ad0202017c6d4813901ca1d441eb848e80e7001c090803f00aa1a542d6810100861554b1d825d0136017c0b281390b021d44247832101ca162c2ed85070bf2061445688b50f1e19fc3f98783090a4bdc1a1405f807e016628e8054807f00fc12d8161007e096c12e81210b6204049cb942b0a061c5c2c2809b187e05149e2808d000e2cfc0fd803798ca00da01fc121007e016403b800700c6097402f852d0189017e62d8526807f048440088af28ca00fa02cc59302420164031825d0bb65194456867f00e6017c0a2819118ba1532039c25d28ca22bc2598121018a03dc0ca89c680c71554090405f8202176ca3288b50fe6017c01b823511e604b43d5812480bf06d423687a503aa001c19093cc80b3164c09080430f661ee42468555269a06440cb825d0e2e05140b7816d0a4e026c63280c5164206d469083ff0f49015e682825c807f155412e403d94e208f43d68a7480771e3ca1f4037852a057a01ac3cf06e500ce015843301120ef2017c5c7021500a60148293051900a608c841505190096043802880030094000803504e209641368043050e14bc7d591fd016647fa000c02f000200dc01a80a7008617c429781e1015a0152017c705004900060178033006a009400082050572010c1568705059500ce0128705006a456c0178f8f063212d40194037807600dc01a802f0002328453d80430a5e015425a903105a2456a01dc0250e0600d401e803b006e009402185350a5e001c02a826d00ee02441438eff23fe018c8fe403d84e2009201dc259004900de0178001008600947b482d11f1e0964136811f1f5500d60218037004a00bc01e8043006e009401d80350a5e019c0088051298e0a8201ec2ef04b209b408f8176806f009401a8025009a00ec3e1802f113e3a8c0548e69039a00dc0a9403b80760134028819f03ad00ee01d82b100be125a01dc025033e04cc348402f8e060096012802f007600dc0e2403b81de00bc37f8025000e08c44ef8033806e0152017c02501de023c015803b005e097c02c803f13be015401e8033031e55b201ec059004a023c015803b005e097c01f89df00aa03bc0c781f8806701648c7813f013a3e8402b80ef000e2074111803f004a023c015803b005e097c0e680730106009402c8fa100ae463c01f91d70066023c015803b005e097c4ef91d900f601f401e8ed7027a0d7c8e240839f42475c019847b23b21f4c3ea87bf10d2022c384403f80b23e8404780ef000e009401f84f70692207409f927925a610e40e680570966130499b83670105016601280ef000e08c401f84f7069204fc08482ce8077)))) (q (q (ReplayFast.packedGroup 6 0x740218049000a2fc45fb8d9b15a9001600e83a9000e003c92d89a500aa010c024851f00ee014c02780fd076a00148274053875201540b787b717e63a04142404f8f6e2f12024c529008b0e2c5f44043803a0054294925b04a60074294851f000e003c4d2805500ee51d410880431b8a121c0fb952520aa496c007851f0009010e92d851f007e2cbc6cc403f934a015492d8973094226ec284814526b6344200ec5290a3e001c007925b134a01542cd807728ea0844005801d007e08944b98202807f2694108800f0a3e14a492d800b00aa001c03b803d9b8a121c0fb952504f2415200ec055042605c413280ff003900e67c4905b220d008e02d932080430ec401481810581004e0148181034d0026004921f002500260098021261e1e040f29321034a2a740dd81f50e2e191c35c86c51e9e0aac14d8023000e02e4a1f80550012531c381822080131a0c01586c525d2147460d856b0012581c12487030e4d008e0fa8a9d034a4c843c08341019a008c0cc94c6804b531403f935a804300842908013007e0984939829b004214b40f2803d047a03340bc81af027600e413b4021807e00f4010820f000e098409d81350e920094292805502ae09da012c277008a0792010c013007e09849dc803d047a07cc34381350ef617b4939829b0a72146437784af03ca17840108179035e010c01281b90146255c0e9815b043900960098025007e0984939829b0a7200f409a85ed0ef64ee411e81f30d0e1bbc257851903ca17840108179035e010caa0800701720a9c024889f04ee06040494049802600fc13093b9007a08f40f99273053614e409a85ed0ef61a1c37784af0a3207942f0802102f206bca378043800e004c28a84cd2876031a010c013004a010c01f93b9007a08f40f98687095e1bbc28c8007036a032c1ef829d054e012402788f903aa3a8c020804b004209ac15185630e06069a010c51d0a2a015406b80770e060082027c1b5277207cc34384af0dde146419980f5012e075428a870304422472024c1b529720ccc313403d8026009401f927305364ee4027803d03e61a1c029804904f9014e0098025007e09849dc804f007a07cc3d78053000e0d04066817f02a211d41538277030200a414780eb20ea04741604053804a014c0f28277002649cc14d858b01b9014e009802524e60a6c2c585db0da2014c18980b504ee0c84288404f802600fc13092730536050c027822f00ae001ca3288ab110a01640f2852500aa2bfc13b4059899e0e2413b405782861dec120801324e60a6c066852d02fa07940d786c0809f004c012803f277209040f9868724e60a6c024c51903ca148425786ef0b16176c00395ef017222b443f80c70a3a145402a80c9090e1ae423c403f804a010c1ff814e807304d410787490ef6107a01bc8e907060d6a012c8e900260094605818b091a12a43d0879d0efe010c1ad836706e20db4ac291c305b624f2012c01318161e840128007068216e42e18371077900960098037007a302c3ce8039022e004c605879d0efa00dc01e803901e20984012803f026a1d243d0883903ca09dc022820f0dde23a43834045899e1b949b080e5212500fe00987af02fe07ec14e93b90b2a004c60587a10f3a20e40f285dd0bf222b433f88ab110a037c00987af048a091c60587a10f3a20e40f285dd0eea1c5c3c48043053616bc293840f00aa217428e821f099e1b0413b8a810366129c0a4403d83121ebc11e40258026302c3d080ed03a20da40ae82610f3a1df43bf803901e20aa4012818107a500960e8836902360c0c3ab81d103a60124074802526be05ca01cd3b9002500de09d801318161e843ce871702520a6c61f8037028a001c06081312b0900de0098c0b02520a6c09d81430f421e7441c81e50e2e519429388ab00aa221428e822f099e0e24106402583e2074403580b080270484009809b0ea650ac021803f004a00dc02b801301360484b1d80550772123422a8073000e00f4080825b00ee00e40c1804f008a3eb40f68f6f01ca016428c88c480b3048401f803d00e6004c04d8025008600dc02b80452c760154003825b00ee0ee4031848d01ee0cac7d74045877258ec34b8c590e5223a41c183231646199c022405787fe101468c404f836a3e040f882c7283900e610e8181221d00de009809b02420094b1d8055091a010c22a8073000e04040688b2104b600dc07088cd2b550096090869700ae0094021803f03d21e44090801301361d4c03980072732096c28e8055007201dc3b587710b46016413394371f7e1c0c0278fa480b3146401240578026026c09083b90242004c04d8753262e015402b88950fe201c4009809b024200940868c590d2e00fc0f48073000e00f40808043009e044c06d80e1006e0e640c68115080602d4474848b013e1ca42d340578242004c04d85030b4609740128043007e07a43c789890a320312027c1210026026c28185a304ba0094086869700aa010c01f81e90f1e1e440398007007a040418e83210a320314a1f80b5013e1a8201cc12100260ee404d40258026026c09083b9020201cc003803f041e039402181e90f1e1e4c09a81210026026c3a9931700aa2bfc443888d0cfe1fcc0128503285616242d1825b04ba01dc2a6814504f602d4b0f8954804b0484009809b0ea64c5c02a80c500be) (q (ReplayFast.packedGroup 6 0x8442f88383097200a4030807b0bb200bc1da935f06c2052c00982df056e1cdc0279052805f016427280310d1e1a14039402980220e0c00c80d300120574982856b24b64fe415682110be20164042802900623d0437f81cb007e10ca014c0110706002428f80d500b20d4c00c80d302ba0ab49fc802f260a15cc2b7856b24b602d41da862300fe00cc21986ff0dea0174014860908020bd402b90a120c6429483a862f017d00ce00485f1045601e4035803f0e0e17a413f826900dd00a600493050b12496c9fc82ad01aa00a4230808680630a2c141806500bd00664748011807a0024982856b055a084406a851f0be20164015800100321c0c01880110fa207840334031807a0024108925b016a016c05280a703a2019c1b88030805700f40204019807a002415680b527f2496c982858900060204014856b042201643c7840300c207440b1805b0032028c02f803900560dc40194029807a002428f80590052077c0f381e303fe1d849d44081807a0024982856b0a3e17c402c832521fa0ffc22a845f00f643fc87d836b0102280a02cc059001100de1ed8036807f0f6c338400b807e002a043c3db050102161ed824281070f6c139408194d2002a03fc3db04ad01f61ed825080f74d6c005407987b64b92039c5c7001501ae1ed923e80c306ec005405781ca03841094051a98e002a027c0f9015e013a025ca9d0015012600482ad001200d61c180490c9213d401a834f00220144a63957508fd0126474802c806b0134030402f809a2554010402d870616fc1de804d069e0084326859f1cf24cda014c51f03fe084406a81c3268a057a003c009000e015c0e681c9040200b42d480350a520cdc15686970cca1c0c0a583cf07ca15543948c6b079200bc005835d0e2200a48cf826f05760af4000402d839a001c0ed84c6800f002410882010392015c003804b00d617c405a80850a520ab428f80310c964a44016403184de0004136827100060c740188d9b009204443f588851e1e08dc0078d928097002410081cd00ae001c039808504da012c1b3864f0be2000c29482ad00b60d3c9158f1d0e1e2d32039c21100d714a43818067855a147c1a98407126201dc10280418082017c00c805a8057000c01580ba806b08b4113803480af029c3aa85bb00ae021401586b280af370c05382a50eaa16ec42b81050012000c2f881bb0d66261caaa869708e5004e1fa800b80ae004c00580090cca0054662405780161a5c004800b00260a440d5401380260354004401380ce05ac1be82570012019c00580130a52147c02b82ad0342085c07180d880cf002c00980090746005406a851f00ae0ab45e793451a1d002e004800b0362004c06a851f055a05ac10b897300b1002e009800901aa14a428f8015179e094c68782ad00160162031c16703a9004e0098009033600545ab405780ae496a030c955069d017e0818e6a80b7040c7514007825e001a02cc535000d015e10a800680ab178c05540538b1a049a027c30903090126001824e808f17840aa4043800612b201fc00303e900b600186da804f1e84011c003181500862598496803f4d1422c801a801f10140004005900a000e00180051d321e743d0877f0f0202841b8800f10ea00240e882010052060419c400f801e001601187d7000a000c09b89a90046002400f8020804700140018022800b1b44002401384220022002c0050082009c7518009042214bc0fb40058006001415a879d0f421dfc3c0877d014200fc004836d0e0e147c378400f800614140f74005801200b400080270086001400781c900261e040bd401380064b940094043805a000c105402d80861b4401380472ada07e407d80790012000401380030a5e003c02a81410052060401682af20e9011e02186d10002009c001823f001214bc02a8067008e020418740478006008c3eb4043844e1b1434280c2807f191403040278a6a0022001c02700061c0c04b4027804e1c0c3ce40038006029c0df8dc300071c0c0998705153a1e843ce85cf0b9200242978529001e011c108814100aa57ec014818100063dcc0ac84b5214100f62948008804b0ffc000401d802a0022005c0e328824d1406c888d08ae1fcc24a4005801e001c108851f0a5217c44d28055000a4c142b5859f2ae6002c00e8015004a2fec7428bf5163e17840aa8077220237143818002804b007400a800b000a14a44d293050b3e55cc02a925b001e001c108851f004a010c01f8b8a804b001cab980551b3a2e0c6d3848700ee512c7c28d0f03ee00940fa401d8016001429489a5260a167cab9858900aa496c00780070422147c00e8049052e00f41124049800e01240218208809351044448877094225cc1e68202803b0154003814d02e2084c03b827915a9005e03b816d13761904112400ba4b6269400782110a3e14a40054005a7f20012005c00b002a25d2002c005134a14a4a3a805524b6003c108851f003a005c0e78049009e010c1dd8b78809f2e043db8b7e8087001c071804280932c0c5c34043890e428a00bc055000e07740c382090432076400b8938803b00144d28055001e001c108851f0a5200740ee8209043227e40a6401d800a2694294805524b6003c00382110a3e073c00e87b716ee2dfc4fc8b86803b2e245bc89f9170100164d2805524b6003c003851f00ee) (ReplayFast.packedGroup 5 0x2e0c0b682ad0b36016403b8d8300020184028814503261ffc33f854b00c63672001c00901aa147c00340018012035428f8003000a0004003c213003a2fd2002c03d0006002428f823b003a360a000c0030012000428f800503fe00746d4400580120ab40018005039a001c7aa82110a3e008c013804b0e2e01f40068219044a0efc759400d8046012c0d78003016a002428f8059003a49946574003800a073400482ad000e3d5400080b50422016400180e3001a0064a208077111a20443f98111008e2e2410480230926012a006c03d0006000405a8009055a0164006806d0026077a006c03d00b2000c0718009055a02d410880230096020caf687eb2c722dec00a81dc800700f400080b500120ab410880d50006003411c801d17d900362c68059090e0254a1e80770e2e009c58e4003800a073400482ad000e3d5406a8003003a2fea003c03d009a00841a7864d2b45000e0008007000a073400482ad01aa057c0b88003004600b47aa4001807a00140e680b500120ab406a851f00b2004403b859b001a00041098239012a17940b8959d2759000601e800d00120ab402c801100ee02d406a851f00020a6411d963901ce12843f585c105f900060068009055a01640088077000e00140e680b50422147c00c800f0056000435d878f287e089416695a30e8653aa007c05900120ab405a801100ee00640698009055a0164006801100ee1e240038005039a02d4108851f043e1ea411780351eaa0894243800f1f661e4401d400f80b2048c1c183cf0061003601e8009055a01640088077000a073405a821101aa147c00e87b7001e00a40098d831b4e298452f80350cca3d5466d8d9d017a1ffc401887f0cfe21e4006401380ee004a014c03d0a3e2fb45fa809517f600d47aa401381ce128400985c12ab1004e03b8889111a20043f9806908c60452008c005039a02d400482ad0422035428f8059002600740088028801f00ac0074029807a2dec58f8b83003351049c79448802301c40078010802700f40ee814d04321794a20888710fe490424284871eaa0822008c00900e21e2410880cf0345001e002800711d1001600888e9007a001400880d300120574982856b24b64fe4156821101aa147c2f8805906a6207402f8065070612e4021801300c21764017805d26be0bcc16f88cf06a61cdc828401380120ab41088059000a147c06a8353103a00441c1804301a6017c032815d260a15cc2b7856b24b64fe4042801305e60172009c0090be200fc01981cb1e810016008801300460014025877f006d004e01e80090a3e035402c835300320044069815d260a15ac92d93f9055a))) (q (ReplayFast.packedGroup 4 0x5a2007c03d047201640b885e1090e014c2a48717004e03fa003c03d000a002406a823900060ab402c81510ef6001c0a2855502e2003624380530a95001e01e800901aa0014000921f02be08e400182ad03aa06b402a821b02e1001601e8009055a000c250800100b20014003859b02da26ec9a28ba312e605141d0867500a206bc284885f046e1d1c12a4007807a00140018009055a084402c81dd037a001c0e1802315e6012a003c03d0012084400281bd00b2000c15681dd2882221c33f887f000223d43d481d900922bcc02881450a96082439d8ed8800b00f402c8009055a000c002801d01c608445bd9441111a204424995db00162d1c33281a2800b038c03b859b003d000e0008009055a084428f805900060014011921f004e012c2e18717035e01f40a28007003a2e0c2ad8da6800f00f40a282190476059c00b4005807a000c004851f0422001410c816d055a166c02c807704760004003806100a205140c987ff0cfe152c0318224800f00f4004851f000a07fc10f87a9045e0ab402c823b0006084410c816d0b3601dc125824d28222024405867f10ee20040c98555044a25e44c4820700ea051c26884d30e3207aa002c00300120ab410880d50a3e016400e8b8300ee166c002807d0e5e006a002c03d0006007400482110a3e) (q (ReplayFast.packedGroup 3 0x40058167007a167c02885532b1200d425280248017001c00e80050006000400482ad01aa0164008800d028a01440ea81ad001500360078077002600345fb40138f6e0ea497d8bf8802300f402c80770046170c6028bed17f605141d492fa80170024156805900ee001c002800301aa147c007800b04522fe2007c03d0089002e3db877900aa2fda003c0050012035400182ad000e002c0af800f02a21ddc0b4803d02a208e466e866502e9003e00480d5000a001c005815f02fa1ea40a8400780120ab4108800501aa05342cd805900ee000c2508007001e309401e800901aa0ab4001800500b208e443988851c66) (ReplayFast.packedGroup 1 0x3d0012147c02c80d504220ab40018005000e00745f68b1f00ee00045fd872f15a900062aa8007003a0014004821101aa2c7c0038009055a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37913 : (runProg 6 (evenMask 217) (s37913,get4 s37913 0) p37913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h84 h87 h90 h94 h104 h110 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z6961,(R u1 Z3 1)⟩,⟨(R u78 Z807 78),Z4536,(R Z7737 u94 94),(R u78 Z807 78)⟩,⟨Z1523,(R Z5306 u127 127),Z1523,Z1523⟩,⟨(R u49 Z2491 49),Z6054,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3674,(R Z7109 u94 94),(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),Z4745,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5539 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2659 120),(R Z6280 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z352 u87 87),Z3885,(R Z7336 u16 16),(R Z352 u87 87)⟩,⟨Z1156,Z4892,Z1156,Z1156⟩,⟨Z2008,Z5723,Z2008,Z2008⟩,⟨(R u120 Z2879 120),Z6482,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4218,(R Z7532 u94 94),(R u107 Z556 107)⟩,⟨Z1365,Z5040,Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z5821,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3141 109),(R Z6769 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z6980,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4580,(R Z7791 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,Z5447,Z1580,Z1580⟩,⟨(R u113 Z2516 113),Z6092,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,Z7145,(R u1 Z213 1)⟩,⟨(R Z1089 u87 87),Z4806,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5560 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),Z6344,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z4003,(R (R Z7368 u16 16) u94 94),Z385⟩,⟨Z1204,(R Z4952 u87 87),Z1204,Z1204⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z5752 u127 127),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R Z2971 u26 26),Z6550,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z608,Z4328,(R Z7588 u94 94),Z608⟩,⟨Z1413,Z5215,Z1413,Z1413⟩,⟨(R u107 Z2270 107),Z5845,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R Z6820 u94 94),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,Z7032,(R u65 Z62 65)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4616,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1610,Z5471,Z1610,Z1610⟩,⟨(R u113 Z2550 113),Z6140,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3794,(R Z7229 u94 94),(R Z271 u14 14)⟩,⟨Z1106,(R Z4848 u127 127),Z1106,Z1106⟩,⟨(R u104 Z1874 104),Z5653,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2759,Z6402,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z4031,Z7424,(R u65 Z440 65)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z4991,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5771,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2991 90),Z6616,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4360,Z7628,(R u109 Z660 109)⟩,⟨(R u84 Z1447 84),Z5251,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2310 45),Z5960,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,(R Z7073 u94 94),(R u65 Z115 65)⟩,⟨(R u84 Z1020 84),(R Z4671 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u64 Z1640 64),Z5496,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3842,(R (R Z7311 u16 16) u94 94),Z308⟩,⟨Z1133,Z4871,Z1133,Z1133⟩,⟨Z1943,Z5699,Z1943,Z1943⟩,⟨Z2802,Z6440,Z2802,Z2802⟩⟩,⟨⟨(R u90 Z501 90),Z4092,(R Z7458 u94 94),(R u90 Z501 90)⟩,⟨(R u90 Z1336 90),Z5016,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2218 43),Z5794,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3065 64),Z6702,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4420 u87 87) u127 127),Z7660,(R Z748 u16 16)⟩,⟨Z1471,Z5282,Z1471,Z1471⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R (R Z6923 u16 16) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z6966,(R u1 Z9 1)⟩,⟨Z811,(R Z4552 u127 127),Z7759,Z811⟩,⟨(R Z1541 u26 26),(R Z5419 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u49 Z2499 49),(R Z6065 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,Z3683,Z7115,Z182⟩,⟨(R u84 Z1040 84),(R Z4750 u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1748,(R Z5543 u87 87),Z1748,Z1748⟩,⟨(R u84 Z2663 84),Z6300,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z359,Z3890,(R (R Z7344 u16 16) u94 94),Z359⟩,⟨Z1160,(R Z4897 u127 127),Z1160,Z1160⟩,⟨(R Z2021 u40 40),Z5730,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2893,(R Z6498 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4227,Z7561,Z565⟩,⟨Z1385,Z5045,Z1385,Z1385⟩,⟨Z2242,Z5826,Z2242,Z2242⟩,⟨Z3158,(R Z6777 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z6996,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4586 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,(R Z5453 u127 127),Z1584,Z1584⟩,⟨Z2522,(R Z6108 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7167,(R u65 Z227 65)⟩,⟨(R Z1094 u87 87),(R Z4812 u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5567 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),Z6356,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z390,Z4008,(R Z7393 u16 16),Z390⟩,⟨(R (R Z1223 u20 20) u56 56),Z4959,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2089 104) 120),Z5756,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u90 Z2976 90),(R Z6572 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z615,Z4332,(R Z7597 u94 94),Z615⟩,⟨Z1432,Z5220,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R Z5852 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3265 64),Z6826,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7054 u16 16),(R u65 Z66 65)⟩,⟨(R Z958 u20 20),Z4626,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5478,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2554 113),Z6156,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3800,Z7235,(R u78 Z281 78)⟩,⟨Z1110,Z4856,Z1110,Z1110⟩,⟨(R u104 Z1882 104),Z5667,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u120 Z2764 120),Z6412,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z474,Z4040,Z7429,Z474⟩,⟨(R Z1275 u26 26),Z5002,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2176,Z5776,Z2176,Z2176⟩,⟨(R u43 Z3005 43),Z6638,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4382 u87 87),(R Z7643 u94 94),(R u78 Z699 78)⟩,⟨(R u90 Z1451 90),Z5258,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2320 109),Z5974,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7086 u94 94),(R u65 Z125 65)⟩,⟨(R u84 Z1024 84),Z4688,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R u113 Z2612 113),(R Z6242 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z318,Z3849,(R Z7322 u16 16),Z318⟩,⟨(R Z1143 u94 94),Z4877,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1966 u40 40),(R Z5706 u127 127),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2810 u56 56),Z6452,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u90 Z505 90),Z4104,Z7479,(R u90 Z505 90)⟩,⟨(R u90 Z1343 90),Z5023,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),Z5800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3099 u128 128),(R Z6722 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z755,Z4484,Z7665,Z755⟩,⟨Z1503,Z5289,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6022,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3388,Z6936,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z6971,(R u65 Z20 65)⟩,⟨(R u78 Z816 78),Z4560,(R Z7772 u94 94),(R u78 Z816 78)⟩,⟨Z1572,(R Z5423 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6070,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3708,Z7129,(R u84 Z187 84)⟩,⟨Z1051,Z4778,Z1051,Z1051⟩,⟨Z1756,(R Z5548 u87 87),Z1756,Z1756⟩,⟨(R u84 Z2669 84),Z6312,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3975,(R Z7355 u16 16),(R (R Z377 u16 16) u40 40)⟩,⟨Z1164,(R Z4923 u87 87),Z1164,Z1164⟩,⟨(R u104 Z2029 104),Z5740,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u113 Z2928 113),Z6514,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4234,Z7570,(R Z586 u16 16)⟩,⟨Z1397,(R Z5050 u127 127),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z5831 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3173 64),Z6789,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z7002 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4594,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1588,Z5461,Z1588,Z1588⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R Z7193 u94 94),(R u65 Z237 65)⟩,⟨Z1098,(R Z4821 u87 87),Z1098,Z1098⟩,⟨Z1833,(R Z5574 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z6368 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4012,Z7412,(R u104 Z394 104)⟩,⟨(R u84 Z1238 84),Z4964,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2093 104),Z5761,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2983,(R Z6584 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u45 Z637 45),Z4340,(R Z7602 u94 94),(R u45 Z637 45)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5225 u87 87),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2278 107),Z5860,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3271 64),(R Z6848 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R (R Z7059 u16 16) u94 94),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),Z4644,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1626,Z5485,Z1626,Z1626⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3814,(R Z7261 u94 94),(R u78 Z288 78)⟩,⟨Z1114,Z4860,Z1114,Z1114⟩,⟨(R u45 Z1898 45),Z5672,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2774 120),Z6420,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4048 u127 127),Z7445,(R u78 Z486 78)⟩,⟨(R u90 Z1281 90),Z5007,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2202 u110 110),Z5781,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3033 107),Z6674,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4396 u87 87),Z7648,(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u90 Z1455 90),Z5268,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2324 109),Z5982,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z6904,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7097,Z141⟩,⟨(R u84 Z1028 84),Z4702,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5508 u127 127),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2617 113),(R Z6256 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3866,(R Z7327 u16 16),Z331⟩,⟨(R Z1147 u94 94),(R Z4882 u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1973 104),Z5710,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6460 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z525 43),Z4194,Z7489,(R u43 Z525 43)⟩,⟨(R u90 Z1353 90),(R Z5028 u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z5806 u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3103 u128 128),(R Z6739 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z772,(R Z4512 u127 127),Z7680,Z772⟩,⟨Z1507,Z5295,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6036,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3395,Z6942,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z6975,(R u65 Z24 65)⟩,⟨Z820,Z4568,(R Z7779 u94 94),Z820⟩,⟨Z1576,(R Z5428 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7140 u94 94),(R u1 Z200 1)⟩,⟨Z1067,(R Z4783 u127 127),Z1067,Z1067⟩,⟨Z1780,(R Z5554 u87 87),Z1780,Z1780⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6332,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z381,Z3984,(R (R Z7363 u16 16) u94 94),Z381⟩,⟨Z1168,Z4931,Z1168,Z1168⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5745,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨Z2952,(R Z6534 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z591 u16 16),Z4248,Z7575,(R Z591 u16 16)⟩,⟨Z1408,(R Z5208 u87 87),Z1408,Z1408⟩,⟨(R u43 Z2250 43),Z5840,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6810,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7007 u94 94),(R u1 Z42 1)⟩,⟨(R Z908 u26 26),Z4609,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1592,Z5466,Z1592,Z1592⟩,⟨(R u49 Z2530 49),Z6128,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3767,(R Z7218 u94 94),Z263⟩,⟨Z1102,Z4843,Z1102,Z1102⟩,⟨(R Z1859 u40 40),(R (R Z5580 u87 87) u127 127),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2734,Z6382,Z2734,Z2734⟩⟩,⟨⟨Z400,Z4024,Z7418,Z400⟩,⟨(R u120 Z1242 120),(R Z4972 u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5766,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2987 90),(R Z6592 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4352,Z7608,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1443 90),(R Z5233 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2306 45),(R Z5867 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3280 64),(R Z6853 u94 94),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R Z7065 u16 16),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),Z4656,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1632 64),Z5491,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2578 49),(R Z6200 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z3821,(R (R Z7298 u16 16) u94 94),Z296⟩,⟨Z1125,Z4865,Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R Z5686 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,Z6432,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z496 78),Z4076,(R Z7453 u94 94),(R u78 Z496 78)⟩,⟨(R u90 Z1287 90),Z5012,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2210 43),(R Z5788 u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3047 u127 127),Z6684,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z724,(R Z4412 u87 87),(R Z7655 u94 94),Z724⟩,⟨(R u84 Z1459 84),Z5272,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5992,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,Z7102,(R Z162 u20 20)⟩,⟨(R u84 Z1032 84),Z4724,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1678,(R (R Z5531 u87 87) u127 127),Z1678,Z1678⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6264 u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z348,Z3881,(R Z7332 u16 16),Z348⟩,⟨Z1152,Z4887,Z1152,Z1152⟩,⟨(R u104 Z1985 104),Z5715,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6474,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4208,Z7508,(R u107 Z547 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5034,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2234 107),Z5814,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),Z6751,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z776,Z4524,Z7708,Z776⟩,⟨(R Z1515 u94 94),Z5301,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6046,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3417,(R Z6950 u94 94),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R Z6962 u94 94),(R u1 Z4 1)⟩,⟨Z808,Z4544,(R Z7738 u94 94),Z808⟩,⟨Z1528,Z5310,Z1528,Z1528⟩,⟨(R u49 Z2492 49),Z6056,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3675,Z7110,(R u84 Z177 84)⟩,⟨(R u84 Z1037 84),Z4746,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5540 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2660 120),(R Z6284 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z353,Z3886,(R Z7339 u16 16),Z353⟩,⟨Z1157,(R Z4893 u127 127),Z1157,Z1157⟩,⟨(R Z2017 u40 40),(R Z5724 u127 127),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 (R u104 Z2882 104) 120),Z6484,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R Z7534 u94 94),(R u107 Z557 107)⟩,⟨Z1366,(R Z5041 u127 127),Z1366,Z1366⟩,⟨(R u107 Z2239 107),(R Z5822 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R (R Z6770 u16 16) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R Z6983 u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4582,(R Z7792 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,Z5449,Z1581,Z1581⟩,⟨(R u113 Z2518 113),Z6094,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7147,(R u65 Z221 65)⟩,⟨(R Z1090 u87 87),Z4808,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z1792 43),(R Z5561 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),Z6350,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4004,(R Z7373 u16 16),(R u104 Z386 104)⟩,⟨Z1209,Z4956,Z1209,Z1209⟩,⟨(R u104 Z2086 104),Z5753,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R Z2972 u26 26),Z6554,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z609,Z4329,Z7592,Z609⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z5846 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3216 64),Z6821,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7040,(R u65 Z63 65)⟩,⟨(R u90 Z927 90),(R Z4618 u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1619 u87 87),(R Z5472 u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2551 113),Z6144,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3795,Z7231,(R Z272 u14 14)⟩,⟨Z1107,Z4849,Z1107,Z1107⟩,⟨(R u104 Z1875 104),Z5661,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R Z2760 u56 56),Z6404,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z455,Z4032,(R Z7425 u94 94),Z455⟩,⟨(R u120 Z1247 120),Z4993,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5772,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2992 90),Z6620,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4366 u127 127),Z7633,(R u109 Z663 109)⟩,⟨(R u84 Z1448 84),Z5255,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2311 45),Z5964,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7074,(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),(R Z4672 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u64 Z1643 64),Z5497,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2602 113),Z6220,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3843,(R Z7317 u16 16),Z309⟩,⟨Z1137,Z4873,Z1137,Z1137⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨Z2805,Z6442,Z2805,Z2805⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4094,(R Z7459 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1337 90),Z5018,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2222 43),(R Z5795 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3067,Z6714,Z3067,Z3067⟩⟩,⟨⟨(R Z749 u16 16),Z4472,Z7662,(R Z749 u16 16)⟩,⟨Z1477,Z5283,Z1477,Z1477⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3378,(R Z6928 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z6967,(R u1 Z12 1)⟩,⟨Z813,Z4553,Z7764,Z813⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5420 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u49 Z2505 49),(R Z6066 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3684,Z7116,(R u84 Z183 84)⟩,⟨(R u84 Z1041 84),Z4769,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1749,(R Z5544 u87 87),Z1749,Z1749⟩,⟨(R u84 Z2664 84),Z6302,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z365,Z3895,(R Z7345 u16 16),Z365⟩,⟨Z1161,Z4901,Z1161,Z1161⟩,⟨Z2022,(R Z5731 u127 127),Z2022,Z2022⟩,⟨(R u49 Z2895 49),(R Z6500 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4228,Z7567,Z567⟩,⟨Z1391,(R Z5046 u127 127),Z1391,Z1391⟩,⟨(R u43 Z2243 43),(R Z5827 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3162 64),Z6780,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z6997,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4587 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5454,Z1585,Z1585⟩,⟨(R u49 Z2523 49),Z6110,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3758,(R Z7175 u16 16),(R u65 Z231 65)⟩,⟨Z1095,(R Z4815 u87 87),Z1095,Z1095⟩,⟨(R u107 Z1818 107),(R Z5569 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z6360,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z4009,Z7398,Z391⟩,⟨(R (R Z1224 u20 20) u56 56),Z4960,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u104 Z2090 104),Z5758,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2978,(R Z6574 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z617,Z4334,(R Z7598 u94 94),Z617⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5221 u127 127),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2275 107),Z5854,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3267 64),(R Z6839 u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R Z7055 u16 16),(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z4628,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5479,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2555 113),Z6158,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3810,(R Z7248 u94 94),(R u78 Z282 78)⟩,⟨Z1111,Z4857,Z1111,Z1111⟩,⟨Z1887,Z5669,Z1887,Z1887⟩,⟨Z2769,(R Z6414 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4043,Z7430,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),Z5003,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨(R u43 Z3009 43),Z6640,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4384 u87 87),Z7644,(R u78 Z702 78)⟩,⟨(R u90 Z1452 90),Z5260,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2321 109),Z5976,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R Z6892 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7087,(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R Z4690 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1668,(R Z5502 u127 127),Z1668,Z1668⟩,⟨(R u113 Z2613 113),(R Z6244 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,Z3854,(R (R Z7323 u16 16) u94 94),Z320⟩,⟨Z1144,Z4878,Z1144,Z1144⟩,⟨(R Z1967 u40 40),(R Z5707 u127 127),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2811 u56 56),Z6454,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z512,Z4112,Z7481,Z512⟩,⟨(R u90 Z1347 90),Z5024,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),(R Z5801 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3100 u128 128),Z6724,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z756,Z4488,Z7668,Z756⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6024,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3392,(R Z6937 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z6972,(R u65 Z21 65)⟩,⟨(R u78 Z817 78),Z4561,(R Z7773 u94 94),(R u78 Z817 78)⟩,⟨Z1573,(R Z5424 u87 87),Z1573,Z1573⟩,⟨(R u113 Z2509 113),Z6072,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3710,Z7130,Z189⟩,⟨Z1063,Z4779,Z1063,Z1063⟩,⟨Z1768,(R Z5549 u87 87),Z1768,Z1768⟩,⟨(R u84 Z2670 84),(R Z6314 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3976,(R Z7357 u16 16),(R (R Z378 u16 16) u40 40)⟩,⟨Z1165,Z4926,Z1165,Z1165⟩,⟨(R u104 Z2032 104),Z5741,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u113 Z2937 113),Z6518,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4236,Z7571,(R Z587 u16 16)⟩,⟨Z1398,Z5054,Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z5835,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3174 64),(R Z6797 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7004 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4596,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1589,(R Z5463 u127 127),Z1589,Z1589⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7203,(R u65 Z239 65)⟩,⟨Z1099,(R Z4823 u87 87),Z1099,Z1099⟩,⟨Z1837,(R Z5575 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2725 113),Z6372,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u104 Z395 104),Z4018,Z7413,(R u104 Z395 104)⟩,⟨(R u84 Z1239 84),(R Z4965 u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5762,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨Z2984,(R Z6586 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z638 45),Z4342,(R Z7603 u94 94),(R u45 Z638 45)⟩,⟨(R u90 Z1440 90),(R Z5226 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2294,(R Z5861 u127 127),Z2294,Z2294⟩,⟨(R u64 Z3274 64),(R Z6849 u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R Z7060 u16 16),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),(R Z4648 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1627,Z5486,Z1627,Z1627⟩,⟨Z2575,Z6186,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z290 78),Z3816,(R Z7262 u94 94),(R u78 Z290 78)⟩,⟨Z1115,Z4861,Z1115,Z1115⟩,⟨(R u45 Z1899 45),Z5678,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2775 120),Z6422,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u90 Z488 90),Z4054,Z7448,(R u90 Z488 90)⟩,⟨(R u90 Z1283 90),Z5009,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2203 u110 110),(R Z5782 u127 127),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3035 107),Z6676,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4400 u87 87),Z7650,(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u84 Z1456 84),Z5269,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2325 109),Z5984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3652,(R Z7098 u94 94),Z150⟩,⟨(R u84 Z1029 84),Z4704,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5521 u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2626,(R (R Z6258 u16 16) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z341,Z3868,(R Z7328 u16 16),Z341⟩,⟨Z1149,Z4883,Z1149,Z1149⟩,⟨Z1979,Z5711,Z1979,Z1979⟩,⟨(R u120 Z2867 120),Z6464,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4196,(R Z7492 u94 94),(R u43 Z531 43)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5030,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2230 107),Z5808,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3104 u128 128),Z6740,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z773,Z4514,Z7682,Z773⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,Z6944,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z6977,(R u65 Z25 65)⟩,⟨Z822,Z4570,(R Z7787 u94 94),Z822⟩,⟨Z1577,(R Z5429 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,(R Z7141 u94 94),(R u1 Z201 1)⟩,⟨Z1068,(R Z4799 u87 87),Z1068,Z1068⟩,⟨Z1781,(R Z5556 u87 87),Z1781,Z1781⟩,⟨(R u84 Z2674 84),Z6334,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z382,Z3990,(R (R Z7365 u16 16) u94 94),Z382⟩,⟨Z1169,Z4934,Z1169,Z1169⟩,⟨(R u104 Z2079 104),(R Z5746 u127 127),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2958,(R Z6536 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z593,(R Z4252 u127 127),Z7576,Z593⟩,⟨Z1409,Z5212,Z1409,Z1409⟩,⟨(R u43 Z2251 43),Z5841,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z6811,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,Z7012,(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z920 84) 90),Z4610,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1599,Z5467,Z1599,Z1599⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3773,Z7223,(R Z268 u14 14)⟩,⟨Z1103,Z4844,Z1103,Z1103⟩,⟨(R Z1862 u40 40),(R Z5584 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2754,Z6386,Z2754,Z2754⟩⟩,⟨⟨Z406,Z4026,Z7419,Z406⟩,⟨(R u120 Z1243 120),(R Z4974 u87 87),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5767 u127 127),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u90 Z2988 90),(R Z6594 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4357,Z7623,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u84 Z1444 84),(R (R Z5234 u87 87) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2307 45),(R Z5868 u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3283 64),Z6856,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3599,(R Z7066 u16 16),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z4664,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1634 64),Z5492,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2579 49),Z6204,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3823,(R Z7303 u16 16),Z300⟩,⟨Z1127,Z4866,Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R Z5692 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2785,Z6434,Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4080,(R Z7454 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1293,Z5013,Z1293,Z1293⟩,⟨(R u43 Z2212 43),Z5790,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,Z6690,Z3052,Z3052⟩⟩,⟨⟨Z736,(R Z4414 u87 87),(R Z7656 u94 94),Z736⟩,⟨Z1466,Z5274,Z1466,Z1466⟩,⟨(R u45 Z2330 45),(R Z5994 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R Z6917 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3660,Z7103,(R Z164 u20 20)⟩,⟨(R u84 Z1033 84),(R Z4728 u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5532 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2652 u20 20),(R Z6268 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z349 u87 87),Z3882,(R Z7333 u16 16),(R Z349 u87 87)⟩,⟨Z1153,(R Z4888 u127 127),Z1153,Z1153⟩,⟨Z1988,(R Z5716 u127 127),Z1988,Z1988⟩,⟨(R u120 Z2873 120),Z6476,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4212,Z7509,(R u107 Z548 107)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5035 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2235 107),(R Z5815 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),Z6752,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z804 78),Z4526,(R Z7733 u94 94),(R u78 Z804 78)⟩,⟨(R Z1516 u94 94),(R Z5302 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u104 Z2479 104),Z6048,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3418,Z6956,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,Z6963,(R u1 Z5 1)⟩,⟨Z809,Z4546,(R Z7739 u94 94),Z809⟩,⟨Z1534,(R Z5311 u127 127),Z1534,Z1534⟩,⟨(R u49 Z2495 49),Z6058,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3680,Z7111,(R u84 Z179 84)⟩,⟨(R u84 Z1038 84),Z4748,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1731,(R (R Z5541 u87 87) u127 127),Z1731,Z1731⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6296,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z354,Z3887,(R Z7340 u16 16),Z354⟩,⟨Z1158,Z4895,Z1158,Z1158⟩,⟨(R Z2018 u40 40),Z5726,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 (R u104 Z2885 104) 120),Z6486,(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4222,(R Z7535 u94 94),(R u107 Z558 107)⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z5823,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R Z6772 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R Z6992 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4584,Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5451,Z1582,Z1582⟩,⟨(R u113 Z2519 113),Z6096,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,Z7149,(R u65 Z225 65)⟩,⟨(R Z1091 u87 87),Z4810,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z1793 43),(R Z5563 u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2708 113),Z6352,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z387,Z4006,(R Z7374 u16 16),Z387⟩,⟨Z1215,Z4957,Z1215,Z1215⟩,⟨(R u120 (R u104 Z2087 104) 120),Z5754,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2973,Z6558,Z2973,Z2973⟩⟩,⟨⟨Z612,Z4330,Z7593,Z612⟩,⟨Z1420,Z5217,Z1420,Z1420⟩,⟨(R u107 Z2272 107),Z5850,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3220 64),Z6822,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,Z7041,(R u65 Z64 65)⟩,⟨Z936,(R Z4620 u127 127),Z936,Z936⟩,⟨(R (R Z1620 u87 87) u127 127),Z5474,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2552 113),Z6152,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3797,Z7233,(R Z273 u14 14)⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨(R u104 Z1876 104),(R Z5662 u127 127),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u120 Z2762 120),Z6406,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z459,Z4037,Z7426,Z459⟩,⟨Z1254,Z5000,Z1254,Z1254⟩,⟨Z2155,(R Z5773 u127 127),Z2155,Z2155⟩,⟨Z2993,Z6624,Z2993,Z2993⟩⟩,⟨⟨(R u109 Z664 109),(R Z4368 u127 127),(R Z7634 u94 94),(R u109 Z664 109)⟩,⟨Z1449,Z5256,Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R Z5968 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7078,(R u65 Z117 65)⟩,⟨(R u84 Z1022 84),Z4676,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1656,(R Z5498 u127 127),Z1656,Z1656⟩,⟨(R u113 Z2603 113),(R Z6236 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z3847,(R Z7320 u16 16),Z310⟩,⟨Z1140,Z4874,Z1140,Z1140⟩,⟨(R Z1964 u40 40),(R Z5701 u127 127),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2807,Z6444,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z503 78),Z4096,Z7461,(R u78 Z503 78)⟩,⟨(R u90 Z1341 90),Z5019,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2223 43),Z5797,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3070 64),Z6718,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z750,Z4476,Z7663,Z750⟩,⟨Z1490,(R Z5284 u127 127),Z1490,Z1490⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3380,Z6933,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z6968,(R u1 Z18 1)⟩,⟨(R u78 Z814 78),Z4555,(R Z7769 u94 94),(R u78 Z814 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5421 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u113 Z2506 113),(R Z6067 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3688,(R Z7119 u94 94),(R u84 Z184 84)⟩,⟨Z1042,Z4773,Z1042,Z1042⟩,⟨Z1754,(R Z5545 u87 87),Z1754,Z1754⟩,⟨(R u120 Z2665 120),Z6304,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3962,(R (R Z7353 u16 16) u94 94),(R (R Z375 u16 16) u40 40)⟩,⟨Z1162,(R Z4902 u127 127),Z1162,Z1162⟩,⟨(R u104 Z2025 104),Z5735,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u49 Z2902 49),Z6506,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,Z4230,Z7568,Z568⟩,⟨Z1392,Z5048,Z1392,Z1392⟩,⟨(R u43 Z2244 43),Z5829,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3169 64),Z6781,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,Z6999,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4588 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,Z5458,Z1586,Z1586⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7179 u16 16) u94 94),(R u65 Z232 65)⟩,⟨Z1096,(R Z4816 u87 87),Z1096,Z1096⟩,⟨(R u107 Z1819 107),(R Z5570 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),Z6364,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4010,(R Z7402 u94 94),(R u104 Z392 104)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4961,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5759,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u90 Z2979 90),(R Z6576 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z618,Z4336,(R Z7600 u94 94),Z618⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5223 u87 87),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2276 107),Z5855,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3268 64),Z6840,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R Z7056 u16 16),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),Z4632,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5480 u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2556 113),Z6160,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3811,(R Z7258 u94 94),(R u78 Z284 78)⟩,⟨Z1112,(R Z4858 u127 127),Z1112,Z1112⟩,⟨Z1890,Z5670,Z1890,Z1890⟩,⟨(R u120 Z2771 120),(R Z6416 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4044,Z7432,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),Z5005,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2178,(R Z5778 u127 127),Z2178,Z2178⟩,⟨(R u43 Z3018 43),Z6646,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4388 u87 87),Z7645,(R u78 Z708 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5263,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2322 109),Z5978,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z6897,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7091,(R u65 Z127 65)⟩,⟨(R u84 Z1026 84),(R Z4692 u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1672 u94 94),Z5506,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2614 113),(R Z6246 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z3860,(R Z7324 u16 16),Z321⟩,⟨(R Z1145 u94 94),Z4880,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1969 u40 40),Z5708,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2816 120),Z6456,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4116,Z7483,(R u43 Z519 43)⟩,⟨(R u90 Z1348 90),Z5026,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),Z5804,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3101 u128 128),(R Z6732 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z758,Z4496,Z7670,Z758⟩,⟨Z1505,(R Z5291 u127 127),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6030,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3393,Z6938,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z6973 u94 94),(R u65 Z22 65)⟩,⟨(R u78 Z818 78),Z4563,(R Z7777 u94 94),(R u78 Z818 78)⟩,⟨Z1574,(R Z5425 u87 87),Z1574,Z1574⟩,⟨(R u113 Z2510 113),Z6074,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3712,(R Z7137 u94 94),Z194⟩,⟨Z1064,Z4781,Z1064,Z1064⟩,⟨Z1778,(R (R Z5550 u87 87) u127 127),Z1778,Z1778⟩,⟨(R u120 Z2671 120),(R Z6316 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3982,(R Z7358 u16 16),(R (R Z379 u16 16) u40 40)⟩,⟨Z1166,Z4927,Z1166,Z1166⟩,⟨Z2048,(R Z5742 u127 127),Z2048,Z2048⟩,⟨Z2942,Z6524,Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),Z4244,Z7573,(R Z588 u16 16)⟩,⟨Z1399,(R Z5055 u127 127),Z1399,Z1399⟩,⟨(R u43 Z2248 43),(R Z5836 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3176,Z6806,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7005 u94 94),(R u1 Z40 1)⟩,⟨(R Z906 u20 20),Z4600,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1590,Z5464,Z1590,Z1590⟩,⟨(R u49 Z2528 49),Z6122,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3764,(R Z7206 u94 94),Z247⟩,⟨Z1100,(R Z4824 u87 87),Z1100,Z1100⟩,⟨Z1853,(R Z5578 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2726 113),Z6374,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4020,(R Z7414 u94 94),(R u104 Z397 104)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z4969 u87 87),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 (R u104 Z2095 104) 120),Z5763,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R u90 Z2985 90),(R Z6588 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4344,Z7605,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5230 u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2299 45),(R Z5862 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3276 64),(R Z6851 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨Z88,Z3587,(R Z7061 u16 16),Z88⟩,⟨(R u84 Z972 84),Z4650,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1629 64),(R Z5487 u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2576 49),Z6188,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3817,(R Z7294 u16 16),(R u78 Z291 78)⟩,⟨Z1122,Z4862,Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z5681,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2776 120),Z6424,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4056,Z7449,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1284 90),Z5010,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2204 u110 110),Z5786,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3041 107),Z6680,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4402 u87 87),(R Z7652 u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u84 Z1457 84),Z5270,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R Z6908 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z156,Z3653,Z7099,Z156⟩,⟨(R u84 Z1030 84),(R Z4706 u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1676 u128 128),(R Z5522 u87 87),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2628,(R (R Z6260 u16 16) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z344,Z3875,(R Z7329 u16 16),Z344⟩,⟨Z1150,Z4884,Z1150,Z1150⟩,⟨(R u104 Z1981 104),Z5712,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6466,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4200 u87 87),Z7497,(R u107 Z542 107)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5031,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2232 107),Z5809,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z6741,Z3105,Z3105⟩⟩,⟨⟨Z774,Z4516,Z7683,Z774⟩,⟨(R Z1513 u94 94),(R Z5297 u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6042,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3412,Z6946,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z6978,(R u65 Z26 65)⟩,⟨Z828,Z4572,(R Z7788 u94 94),Z828⟩,⟨Z1578,(R (R Z5430 u87 87) u127 127),Z1578,Z1578⟩,⟨(R u113 Z2514 113),Z6086,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7142 u94 94),(R u1 Z206 1)⟩,⟨Z1077,Z4803,Z1077,Z1077⟩,⟨Z1782,(R Z5557 u87 87),Z1782,Z1782⟩,⟨Z2681,Z6336,Z2681,Z2681⟩⟩,⟨⟨(R u104 Z383 104),Z3992,(R (R Z7366 u16 16) u94 94),(R u104 Z383 104)⟩,⟨Z1201,Z4935,Z1201,Z1201⟩,⟨(R u120 (R u104 Z2081 104) 120),Z5750,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2963,Z6540,Z2963,Z2963⟩⟩,⟨⟨Z596,(R Z4314 u87 87),(R Z7579 u94 94),Z596⟩,⟨Z1410,Z5213,Z1410,Z1410⟩,⟨(R u43 Z2252 43),(R Z5842 u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z6814,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z7027,(R u1 Z44 1)⟩,⟨(R u84 Z922 84),Z4611,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1601,Z5468,Z1601,Z1601⟩,⟨(R u49 Z2532 49),(R Z6134 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3774,Z7227,(R Z269 u14 14)⟩,⟨Z1104,Z4846,Z1104,Z1104⟩,⟨(R Z1863 u40 40),(R (R Z5585 u87 87) u127 127),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2756 u56 56),Z6388,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,Z7420,(R u1 Z414 1)⟩,⟨(R u84 Z1244 84),(R Z4977 u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5768,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2989,(R Z6596 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z657 109),Z4358,Z7625,(R u109 Z657 109)⟩,⟨Z1445,Z5247,Z1445,Z1445⟩,⟨(R u45 Z2308 45),(R Z5872 u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6860,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3601,Z7068,(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),Z4668,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1636,(R Z5493 u127 127),Z1636,Z1636⟩,⟨(R u49 Z2587 49),Z6208,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3825,(R Z7307 u16 16),Z302⟩,⟨Z1128,(R Z4867 u127 127),Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z5696,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z6436,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),Z4084,(R Z7456 u94 94),(R u78 Z498 78)⟩,⟨Z1306,Z5014,Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z5791,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3057 64),Z6694,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4416 u87 87),(R Z7657 u94 94),(R Z746 u16 16)⟩,⟨Z1467,Z5275,Z1467,Z1467⟩,⟨(R u45 Z2331 45),(R Z5996 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,(R Z6919 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3671,Z7105,(R Z165 u20 20)⟩,⟨(R u84 Z1034 84),(R Z4732 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6276 u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z350 u87 87),Z3883,(R (R Z7334 u16 16) u94 94),(R Z350 u87 87)⟩,⟨Z1154,Z4889,Z1154,Z1154⟩,⟨(R Z1994 u110 110),Z5720,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u120 (R u104 Z2876 104) 120),Z6478,(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4214,(R Z7522 u94 94),(R u107 Z551 107)⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z5816 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3137 109),(R Z6755 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u78 Z805 78),Z4528,(R Z7734 u94 94),(R u78 Z805 78)⟩,⟨(R Z1517 u94 94),Z5304,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6050,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3432,Z6959,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6964,(R u1 Z8 1)⟩,⟨Z810,Z4548,Z7744,Z810⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5312 u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2496 49),Z6062,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3682,Z7114,(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z4749,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1742,(R Z5542 u87 87),Z1742,Z1742⟩,⟨Z2662,Z6298,Z2662,Z2662⟩⟩,⟨⟨Z356,Z3888,(R Z7341 u16 16),Z356⟩,⟨Z1159,Z4896,Z1159,Z1159⟩,⟨(R Z2020 u40 40),Z5729,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6488,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z559,Z4224,(R Z7536 u94 94),Z559⟩,⟨Z1383,Z5044,Z1383,Z1383⟩,⟨(R u107 Z2241 107),Z5825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3153 u127 127),(R Z6775 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z6994,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4585 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5452,Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z6102,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7163,(R u65 Z226 65)⟩,⟨Z1093,Z4811,Z1093,Z1093⟩,⟨(R u43 Z1802 43),(R (R Z5565 u87 87) u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2712 113),Z6354,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u104 Z388 104),Z4007,(R Z7379 u16 16),(R u104 Z388 104)⟩,⟨(R Z1222 u20 20),Z4958,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 Z2088 104),Z5755,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2975,Z6560,Z2975,Z2975⟩⟩,⟨⟨Z614,Z4331,Z7595,Z614⟩,⟨Z1423,Z5219,Z1423,Z1423⟩,⟨(R u107 Z2273 107),(R Z5851 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,Z6825,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7044 u94 94),(R u65 Z65 65)⟩,⟨(R Z957 u20 20),Z4624,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1621 u127 127),Z5476,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2553 113),Z6154,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3799,Z7234,(R u78 Z275 78)⟩,⟨Z1109,Z4854,Z1109,Z1109⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u120 Z2763 120),Z6410,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z463,Z4039,Z7427,Z463⟩,⟨Z1273,(R Z5001 u127 127),Z1273,Z1273⟩,⟨Z2175,Z5774,Z2175,Z2175⟩,⟨Z2999,Z6634,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),(R Z4380 u87 87),Z7639,(R u78 Z698 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5257 u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2319 109),Z5972,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z6887,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7083,(R u65 Z118 65)⟩,⟨(R u84 Z1023 84),Z4684,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1657,Z5500,Z1657,Z1657⟩,⟨(R u113 Z2605 113),(R Z6240 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3848,(R Z7321 u16 16),Z315⟩,⟨(R Z1142 u94 94),(R Z4875 u127 127),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1965 u40 40),Z5705,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2809 u56 56),Z6450,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4100,Z7464,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1342 90),(R Z5020 u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2224 43),Z5799,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3076,Z6719,Z3076,Z3076⟩⟩,⟨⟨Z753,Z4480,Z7664,Z753⟩,⟨Z1492,Z5286,Z1492,Z1492⟩,⟨Z2382,Z6020,Z2382,Z2382⟩,⟨Z3382,Z6934,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z6969,(R u65 Z19 65)⟩,⟨(R u78 Z815 78),Z4556,(R Z7771 u94 94),(R u78 Z815 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5422 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u113 Z2507 113),(R Z6068 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3707,(R Z7128 u94 94),(R u84 Z186 84)⟩,⟨Z1044,Z4774,Z1044,Z1044⟩,⟨Z1755,(R Z5546 u87 87),Z1755,Z1755⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6308,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R Z376 u40 40),Z3974,(R Z7354 u16 16),(R Z376 u40 40)⟩,⟨Z1163,(R Z4903 u127 127),Z1163,Z1163⟩,⟨(R u104 Z2026 104),(R Z5737 u127 127),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u113 Z2924 113),Z6508,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,Z4232,(R Z7569 u94 94),Z579⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨(R u43 Z2245 43),Z5830,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3171 64),(R Z6784 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R Z7001 u94 94),(R u1 Z37 1)⟩,⟨Z883,Z4592,Z883,Z883⟩,⟨Z1587,Z5459,Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z6116,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R Z7184 u16 16),(R u65 Z233 65)⟩,⟨Z1097,(R Z4820 u87 87),Z1097,Z1097⟩,⟨(R u107 Z1827 107),(R (R Z5571 u87 87) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z6366 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z393,Z4011,Z7411,Z393⟩,⟨(R (R Z1227 u20 20) u56 56),Z4963,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R Z5760 u127 127),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u90 Z2982 90),(R Z6582 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4338,(R Z7601 u94 94),(R u45 Z634 45)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5224 u87 87),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2277 107),(R Z5856 u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3270 64),Z6841,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R Z7058 u16 16),(R u65 Z69 65)⟩,⟨Z962,Z4640,Z962,Z962⟩,⟨Z1625,Z5483,Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3813,(R Z7260 u94 94),(R u78 Z287 78)⟩,⟨Z1113,Z4859,Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z5671 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2773 120),Z6418,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4047 u127 127),(R Z7444 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),Z5006,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2201,Z5780,Z2201,Z2201⟩,⟨(R u107 Z3028 107),Z6648,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4392 u87 87),Z7647,(R (R u78 Z719 78) u110 110)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5267 u127 127),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2323 109),Z5980,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7095,Z139⟩,⟨(R u84 Z1027 84),Z4700,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5507 u127 127),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2616 113),(R Z6248 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,Z3861,(R Z7325 u16 16),Z323⟩,⟨(R Z1146 u94 94),Z4881,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z1972 104),Z5709,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u120 Z2819 120),(R Z6458 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4120 u127 127),Z7484,(R u43 Z522 43)⟩,⟨(R u90 Z1349 90),Z5027,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),Z5805,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3102,Z6738,Z3102,Z3102⟩⟩,⟨⟨Z767,Z4504,Z7678,Z767⟩,⟨Z1506,Z5293,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6032,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3394,Z6941,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z6974,(R u65 Z23 65)⟩,⟨(R u78 Z819 78),Z4564,(R Z7778 u94 94),(R u78 Z819 78)⟩,⟨Z1575,(R Z5426 u87 87),Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6076,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R Z7138 u94 94),(R u1 Z195 1)⟩,⟨Z1065,Z4782,Z1065,Z1065⟩,⟨Z1779,(R Z5553 u87 87),Z1779,Z1779⟩,⟨(R u120 (R u84 Z2672 84) 120),Z6320,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z380,Z3983,(R (R Z7362 u16 16) u94 94),Z380⟩,⟨Z1167,Z4930,Z1167,Z1167⟩,⟨(R u104 Z2076 104),Z5744,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),Z4246,Z7574,(R Z590 u16 16)⟩,⟨Z1407,(R Z5056 u127 127),Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R Z5837 u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3189,(R Z6809 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7006 u94 94),(R u1 Z41 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4604,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1591,Z5465,Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z6124,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z259,Z3765,Z7215,Z259⟩,⟨Z1101,(R (R Z4825 u87 87) u127 127),Z1101,Z1101⟩,⟨(R Z1858 u40 40),(R Z5579 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2731,Z6376,Z2731,Z2731⟩⟩,⟨⟨(R u104 Z399 104),Z4022,Z7415,(R u104 Z399 104)⟩,⟨Z1241,(R Z4970 u87 87),Z1241,Z1241⟩,⟨(R u104 Z2097 104),Z5765,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2986,(R Z6590 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4350,Z7607,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1442 90),(R Z5232 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2301 45),Z5866,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3277 64),(R Z6852 u94 94),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7064 u16 16),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),Z4652,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1630,Z5489,Z1630,Z1630⟩,⟨(R u49 Z2577 49),(R Z6198 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3818,(R Z7295 u16 16),(R u78 Z293 78)⟩,⟨Z1124,Z4863,Z1124,Z1124⟩,⟨(R u109 Z1924 109),Z5685,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2778,Z6430,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z492 78),(R Z4068 u87 87),Z7451,(R u78 Z492 78)⟩,⟨(R u90 Z1286 90),(R Z5011 u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2206 u110 110),(R Z5787 u127 127),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3045 107),Z6682,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4404 u87 87),(R Z7653 u94 94),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1458,Z5271,Z1458,Z1458⟩,⟨(R u109 Z2327 109),Z5990,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,Z6910,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z7100,Z159⟩,⟨(R u84 Z1031 84),(R Z4708 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5527 u87 87),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6262 u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R Z347 u87 87),Z3880,(R Z7330 u16 16),(R Z347 u87 87)⟩,⟨Z1151,Z4886,Z1151,Z1151⟩,⟨(R u104 Z1982 104),Z5714,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2870 120),Z6468,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R Z7503 u94 94),(R u107 Z545 107)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5033,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2233 107),(R Z5810 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),Z6745,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z775,Z4520,(R Z7701 u94 94),Z775⟩,⟨(R Z1514 u94 94),Z5300,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,Z6044,Z2435,Z2435⟩,⟨Z3413,Z6947,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z6979,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4578,(R Z7789 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,Z5444,Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z6088,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3721,(R Z7143 u94 94),(R u1 Z211 1)⟩,⟨Z1088,Z4805,Z1088,Z1088⟩,⟨Z1784,(R (R Z5558 u87 87) u127 127),Z1784,Z1784⟩,⟨(R u49 Z2682 49),Z6340,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,(R Z3996 u87 87),(R (R Z7367 u16 16) u94 94),Z384⟩,⟨Z1203,(R Z4936 u127 127),Z1203,Z1203⟩,⟨(R u120 (R u104 Z2083 104) 120),(R Z5751 u127 127),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2968 u26 26),Z6542,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z603,(R Z4316 u87 87),Z7584,Z603⟩,⟨Z1411,Z5214,Z1411,Z1411⟩,⟨(R u107 Z2269 107),Z5844,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3209 u94 94) u110 110),Z6815,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,Z7029,(R u1 Z45 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4612,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1604,Z5470,Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z6136 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3793,Z7228,Z270⟩,⟨Z1105,Z4847,Z1105,Z1105⟩,⟨(R u104 Z1870 104),(R (R Z5586 u87 87) u127 127),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R Z2757 u56 56),Z6392,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4030,Z7421,(R u65 Z434 65)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z4978 u87 87) u127 127),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5769,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2990 90),Z6612,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4359,Z7627,(R u109 Z659 109)⟩,⟨Z1446,Z5248,Z1446,Z1446⟩,⟨(R u45 Z2309 45),Z5956,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,Z6865,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z7069,(R u1 Z104 1)⟩,⟨(R u84 Z1019 84),(R Z4669 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u64 Z1638 64),Z5494,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2588 49),Z6216,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z3830,(R Z7308 u16 16),Z306⟩,⟨Z1131,Z4870,Z1131,Z1131⟩,⟨Z1939,(R Z5697 u127 127),Z1939,Z1939⟩,⟨Z2801,Z6438,Z2801,Z2801⟩⟩,⟨⟨(R u90 Z499 90),Z4090,(R Z7457 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1335 90),Z5015,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2216 43),Z5793,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3063 64),Z6696,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4418 u87 87) u127 127),(R Z7658 u94 94),(R Z747 u16 16)⟩,⟨Z1468,(R Z5276 u127 127),Z1468,Z1468⟩,⟨(R u45 Z2332 45),Z6000,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,(R Z6920 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3672,Z7108,(R u84 Z173 84)⟩,⟨(R u84 Z1035 84),Z4741,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6278 u16 16),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z351 u87 87),Z3884,(R Z7335 u16 16),(R Z351 u87 87)⟩,⟨Z1155,Z4891,Z1155,Z1155⟩,⟨Z1996,Z5722,Z1996,Z1996⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6480,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R Z7531 u94 94),(R u107 Z554 107)⟩,⟨Z1362,Z5039,Z1362,Z1362⟩,⟨(R u107 Z2237 107),Z5817,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3139 109),(R Z6766 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u78 Z806 78),Z4532,(R Z7736 u94 94),(R u78 Z806 78)⟩,⟨Z1521,Z5305,Z1521,Z1521⟩,⟨(R u49 Z2490 49),Z6052,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,Z6960,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37913 ok37913)
