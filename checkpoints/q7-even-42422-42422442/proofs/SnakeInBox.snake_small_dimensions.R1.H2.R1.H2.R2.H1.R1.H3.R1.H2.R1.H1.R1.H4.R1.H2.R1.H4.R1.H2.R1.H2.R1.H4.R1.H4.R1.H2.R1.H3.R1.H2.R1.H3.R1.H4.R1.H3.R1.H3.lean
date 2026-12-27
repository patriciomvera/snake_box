import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s38701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925325) (lf 7674638246268285353998) (lf 57349)) (node (lf 7969714099905612644488) (lf 3473761) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 64325255864371) (lf 7822194189957278826520) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724082829) (lf 8855392020763685584954) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 40134926082057) (lf 112434528969722038816768052) (lf 882795697656070180) (lf 40134926082057)) (node (lf 1351717) (lf 1008913529116033048) (lf 1351717) (lf 1351717)) (node (lf 94298575369917379513745432) (lf 900806791724957726) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709085524113) (lf 950357387305697292) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1171471) (lf 3326211) (lf 8560081973902582349860) (lf 1171471)) (node (lf 128105521160357) (lf 954873085252239432) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638576148511) (lf 9150449844055423057960) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272217) (lf 6936714436824497684488) (lf 15101272217) (lf 15101272217))) (node (node (lf 1812111379) (lf 3375413) (lf 7674692308155511570480) (lf 1812111379)) (node (lf 11476983951) (lf 927820693310439440) (lf 11476983951) (lf 11476983951)) (node (lf 7822338331541218279556) (lf 1080969471201902644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1071944681640542220) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 1597575) (lf 13503521126143666995278) (lf 846764700808478740) (lf 1597575)) (node (lf 10805797013) (lf 3260783) (lf 10805797013) (lf 10805797013)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967755) (lf 7822347334334842257472) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 110511187370117) (lf 16712130791) (lf 1098971778305130538) (lf 110511187370117)) (node (lf 125355601207428) (lf 878307491728326696) (lf 125355601207428) (lf 125355601207428)) (node (lf 1116994424628641944) (lf 8855274911780210950174) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 102762974726248130400632900) (lf 1098994318561935396) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 113810124955787) (lf 3293455) (lf 7674701308757696561188) (lf 113810124955787)) (node (lf 10994520700901422022666) (lf 1080987063388209187) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715))) (node (node (lf 10182981059645083369476) (lf 3244351) (lf 7231970454783723536440) (lf 10182981059645083369476)) (node (lf 35737416605737) (lf 7379562399781945344016) (lf 35737416605737) (lf 35737416605737)) (node (lf 40136939708425) (lf 1117009263874179124) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 6567806579146423091212) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 9463472261) (lf 7584211025) (lf 6567806583544469602324) (lf 9463472261)) (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 8855301930079440338968) (lf 101717107957911) (lf 101717107957911)) (node (lf 44535523123217) (lf 8855365006862502707272) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 80396297311661228071944203) (lf 136905641238713) (lf 882806692772347960) (lf 80396297311661228071944203)) (node (lf 26940786663461) (lf 1116987273641484332) (lf 26940786663461) (lf 26940786663461)) (node (lf 103916399648939) (lf 7822338308443889827870) (lf 103916399648939) (lf 103916399648939)) (node (lf 974919) (lf 950373883201585212) (lf 974919) (lf 974919))) (node (node (lf 10035389073414974177288) (lf 3522841) (lf 6567833617236861780010) (lf 10035389073414974177288)) (node (lf 26941055082509) (lf 711647909451644944) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691421857) (lf 9150449846254446313516) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101198496) (lf 7674701293364533772296) (lf 15101198496) (lf 15101198496))) (node (node (lf 10671562903) (lf 3375433) (lf 8781587031169715273788) (lf 10671562903)) (node (lf 11879686313) (lf 8855355968876922372112) (lf 11879686313) (lf 11879686313)) (node (lf 114912455598217) (lf 9150485880549023481910) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 9002803818478277361676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 9597689991) (lf 16174948529) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 10805829777) (lf 918841536031588368) (lf 10805829777) (lf 10805829777)) (node (lf 66524279136309) (lf 8855446045267516456984) (lf 66524279136309) (lf 66524279136309)) (node (lf 114912858317001) (lf 9150539936938691559502) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 9887652990688889487364) (lf 1949886) (lf 6936723459416915230756) (lf 9887652990688889487364)) (node (lf 57728186064937) (lf 1116999922186387510) (lf 57728186064937) (lf 57728186064937)) (node (lf 11658630518499585720364) (lf 7379472340983537303592) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510288981) (lf 720657313366704136) (lf 6510288981) (lf 6510288981))) (node (node (lf 114908697043081) (lf 3260711) (lf 8781496949281563050026) (lf 114908697043081)) (node (lf 11879686285) (lf 9150341744470226436112) (lf 11879686285) (lf 11879686285)) (node (lf 1630403) (lf 864791188308672564) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163))) (node (node (lf 10330573028832560988180) (lf 3391829) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 63225878437907) (lf 7600770210677578252312) (lf 63225878437907) (lf 63225878437907)) (node (lf 13758980235) (lf 9150449853951027707962) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 765699907113009166) (lf 9150666052579048063176) (lf 9150666052579048063176))))) (node (node (node (node (lf 90119) (lf 16175112397) (lf 7231970431693979353102) (lf 90119)) (node (lf 7969822190145161560200) (lf 3162467) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 819738698689445912) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432133) (lf 9150666026733141884986) (lf 14027432133) (lf 14027432133))) (node (node (lf 79791760605869320014209030) (lf 16443662549) (lf 1098968479770247204) (lf 79791760605869320014209030)) (node (lf 55528894308389) (lf 107212987334686) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288719529) (lf 1008893184392462366) (lf 106115288719529) (lf 106115288719529)) (node (lf 8855378520966094717072) (lf 950362884998135822) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 43432789794827) (lf 3547567) (lf 7674647265562168016932) (lf 43432789794827)) (node (lf 128104984289417) (lf 927853686511222860) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575611) (lf 9150593959243499175976) (lf 12953575611) (lf 12953575611)) (node (lf 9150593986187708924056) (lf 9002749773083725561864) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 12013723795) (lf 3408183) (lf 7674701315354766327856) (lf 12013723795)) (node (lf 16040419471) (lf 7084369458605781860368) (lf 16040419471) (lf 16040419471)) (node (lf 1630279) (lf 954873077803057204) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 6567779557548658819084) (lf 1876165) (lf 1876165)))) (node (node (node (lf 873778601320824964) (lf 16175194319) (lf 1098966279941685268) (lf 873778601320824964)) (node (lf 12684845205) (lf 3457393) (lf 12684845205) (lf 12684845205)) (node (lf 34638441930803) (lf 7379535382582227583000) (lf 34638441930803) (lf 34638441930803)) (node (lf 1071971074416656582) (lf 8855392024062220468288) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 110512261177481) (lf 2023607) (lf 855780696961564720) (lf 110512261177481)) (node (lf 10847144912192706764834) (lf 94562496708652) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 34638710399027) (lf 7600923336363444011038) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307415701) (lf 950360687853895722) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 7600770206283894702214) (lf 3457297) (lf 9002947946860493013028) (lf 7600770206283894702214)) (node (lf 10994736881380117200906) (lf 1117024662070427760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 35738356260913) (lf 7379535393577343860780) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 6936804508817045258248) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268876933) (lf 3408193) (lf 9002857885863061717048) (lf 10268876933)) (node (lf 62126769446957) (lf 8265006115321614434320) (lf 62126769446957) (lf 62126769446957)) (node (lf 57729259970569) (lf 7084387493895012302902) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7231889365801174908940) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 10000375941) (lf 7584161841) (lf 9002776801278559600660) (lf 10000375941)) (node (lf 10551960982613777367054) (lf 3539321) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107859607) (lf 8855337958876459368472) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395977) (lf 8855446071655795523656) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 13624254603) (lf 1121531563521802424) (lf 882808891795603516) (lf 13624254603)) (node (lf 26940786663433) (lf 107215269134388) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911211163) (lf 8265069173412979130398) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 6272523563778688778248) (lf 1777875) (lf 1777875))) (node (node (lf 79724190736521) (lf 3473695) (lf 7674638261661448142890) (lf 79724190736521)) (node (lf 97318390292621) (lf 7526983229984559317008) (lf 97318390292621) (lf 97318390292621)) (node (lf 106115557171377) (lf 9150485875051465343020) (lf 106115557171377) (lf 106115557171377)) (node (lf 942181) (lf 8560226073697495678984) (lf 942181) (lf 942181))) (node (node (lf 12282159251) (lf 3539273) (lf 7674728344649111994430) (lf 12282159251)) (node (lf 11879653521) (lf 9150512881256066826256) (lf 11879653521) (lf 11879653521)) (node (lf 128107132035209) (lf 9150512902146787754038) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 6936804511016068513804) (lf 136905372803303) (lf 136905372803303)))) (node (node (node (lf 11208351879) (lf 7986913395) (lf 8781496937186935144468) (lf 11208351879)) (node (lf 12953329817) (lf 1080971122617221136) (lf 12953329817) (lf 12953329817)) (node (lf 31339772715033) (lf 6715389548831227346974) (lf 31339772715033) (lf 31339772715033)) (node (lf 132505178595529) (lf 9150666041026793046100) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 9887797121270329483268) (lf 8121098305) (lf 6936741473815424745508) (lf 9887797121270329483268)) (node (lf 92919941079177) (lf 1008913531397734458) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288969) (lf 765699906710355976) (lf 6510288969) (lf 6510288969))) (node (node (lf 97317584773257) (lf 3195179) (lf 7674728333653995716650) (lf 97317584773257)) (node (lf 6936768500368374268044) (lf 7084324422609508073488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 55531042054213) (lf 864793387331960884) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891))) (node (node (lf 88520954929301) (lf 3539285) (lf 88520954929301) (lf 88520954929301)) (node (lf 92487031319405306755432466) (lf 6346436649659320827928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8634004080183119200394) (lf 8265042167208377647162) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579047833768) (lf 846764700405825550) (lf 9150666052579047833768) (lf 9150666052579047833768))))) (node (node (node (node (lf 548883) (lf 1876173) (lf 7674701296663068655630) (lf 548883)) (node (lf 3959676955) (lf 3309923) (lf 3959676955) (lf 3959676955)) (node (lf 33538930286613) (lf 918817891967991832) (lf 33538930286613) (lf 33538930286613)) (node (lf 936861435992506508) (lf 8265042170506912530496) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 110510650499207) (lf 16443547861) (lf 1098969579281874982) (lf 110510650499207)) (node (lf 88255274414894044227608610) (lf 918841536971112478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 136901614297241) (lf 7379517371482252951582) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728595) (lf 116009886548010) (lf 1728595) (lf 1728595))) (node (node (lf 9731956875) (lf 3293449) (lf 7674674287159932289060) (lf 9731956875)) (node (lf 8560081976655523119240) (lf 954876383787122766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575583) (lf 864785690750517292) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 6789167505832317108232) (lf 761883) (lf 761883))) (node (node (lf 29138736029715) (lf 3211577) (lf 7010591508201761865778) (lf 29138736029715)) (node (lf 16040583311) (lf 9150404794865009737744) (lf 16040583311) (lf 16040583311)) (node (lf 13893181639) (lf 927853678659469364) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 2483101701) (lf 1958123) (lf 6789140490831622602772) (lf 2483101701)) (node (lf 12684894349) (lf 3228021) (lf 12684894349) (lf 12684894349)) (node (lf 34638307680295) (lf 8264979098121896673304) (lf 34638307680295) (lf 34638307680295)) (node (lf 1071970524325265550) (lf 9150666030031676768320) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 7379454313395251101828) (lf 8121131113) (lf 1071953479075741744) (lf 7379454313395251101828)) (node (lf 12282306727) (lf 864785690750451747) (lf 12282306727) (lf 12282306727)) (node (lf 67624059232299) (lf 9150449838557864919070) (lf 67624059232299) (lf 67624059232299)) (node (lf 972894631594852500) (lf 950373881993625642) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 44531361898509) (lf 3227925) (lf 6936804525309719674918) (lf 44531361898509)) (node (lf 1417261) (lf 7084234350616960499728) (lf 1417261) (lf 1417261)) (node (lf 4362592305) (lf 8855274919476792344620) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 8560117987306438590472) (lf 778319) (lf 778319))) (node (node (lf 954846693886673028) (lf 3522881) (lf 9002947957855609290808) (lf 954846693886673028)) (node (lf 62125695639569) (lf 7600959357463881646096) (lf 62125695639569) (lf 62125695639569)) (node (lf 99135754527527676485877768) (lf 7379562420672666271798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 9002776796880513089548) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13221666949) (lf 16175194345) (lf 7674638249566820237332) (lf 13221666949)) (node (lf 105014166282383) (lf 3383707) (lf 105014166282383) (lf 105014166282383)) (node (lf 135801968418983) (lf 8265060162915189489688) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750395921) (lf 8855365009061525962828) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 11476885643) (lf 8255332411) (lf 1098981673909780540) (lf 11476885643)) (node (lf 57727112241161) (lf 131954482479156) (lf 57727112241161) (lf 57727112241161)) (node (lf 855787295844155546) (lf 9150539910550412492830) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1728711) (lf 7010393326728413020168) (lf 1728711) (lf 1728711))) (node (node (lf 88520417992841) (lf 3195173) (lf 6936777505910978658346) (lf 88520417992841)) (node (lf 11611234469) (lf 8855148803294062952464) (lf 11611234469) (lf 11611234469)) (node (lf 869299194305118384) (lf 8855364991469339918380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 6051171644292049518604) (lf 942183) (lf 942183))) (node (node (lf 6715326495144419672198) (lf 3539277) (lf 9003056057440805912656) (lf 6715326495144419672198)) (node (lf 106114751733905) (lf 8855446040869469945872) (lf 106114751733905) (lf 106114751733905)) (node (lf 8560262138234951729288) (lf 9150593966940080570422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 7674692288364302270476) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 1122313) (lf 16577880243) (lf 9002947938064399990804) (lf 1122313)) (node (lf 15101075617) (lf 107212584681496) (lf 15101075617) (lf 15101075617)) (node (lf 35737953542169) (lf 7600833264370896437278) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178595473) (lf 950356287525617672) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 13758472331) (lf 3187075) (lf 8781415881189735350308) (lf 13758472331)) (node (lf 128104984289447) (lf 918841539252813888) (lf 128104984289447) (lf 128104984289447)) (node (lf 12685107373) (lf 864783491727261736) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 846764700003172360) (lf 5973286937) (lf 5973286937))) (node (node (lf 6493974569610265067656) (lf 3506477) (lf 6789203556619568693296) (lf 6493974569610265067656)) (node (lf 16040468651) (lf 8264916043329066860560) (lf 16040468651) (lf 16040468651)) (node (lf 97926681115941660810297348) (lf 1008908577555300404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 765699906978791436) (lf 1876069) (lf 1876069))) (node (node (lf 101715094462601) (lf 3490135) (lf 101715094462601) (lf 101715094462601)) (node (lf 102266796662930) (lf 8855193843688383250456) (lf 102266796662930) (lf 102266796662930)) (node (lf 51132458639373) (lf 7822338323837052616762) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958123) (lf 6936714440123032567822) (lf 1958123) (lf 1958123))))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 765699907515662356) (lf 1204357)) (node (lf 1532059) (lf 3309929) (lf 1532059) (lf 1532059)) (node (lf 64325255864341) (lf 1080947480969248792) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 7822338327135587500096) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 84122371432581) (lf 7986798647) (lf 846770199171924010) (lf 84122371432581)) (node (lf 95119098552453) (lf 1080971123556745246) (lf 95119098552453) (lf 95119098552453)) (node (lf 136901614182553) (lf 9150404802561591132190) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990867) (lf 950356289404665892) (lf 1990867) (lf 1990867))) (node (node (lf 113809185431687) (lf 3195149) (lf 7674692301558441803812) (lf 113809185431687)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 1564859) (lf 1116987273641361452) (lf 1564859) (lf 1564859)) (node (lf 1007691) (lf 8560054936911655288840) (lf 1007691) (lf 1007691))) (node (node (lf 46732801155093) (lf 3244349) (lf 8560136024794692288562) (lf 46732801155093)) (node (lf 1071961176731369614) (lf 7822257235954015617040) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893165191) (lf 1117004865827602484) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 9002749775282748817420) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 4630618117) (lf 1958095) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 103364831690900) (lf 3252619) (lf 103364831690900) (lf 103364831690900)) (node (lf 93696104703966975552176150) (lf 7527136356769936703512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843434573) (lf 8855355999663247949896) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 1138699) (lf 113643491687329514818043960) (lf 936846589766008882) (lf 1138699)) (node (lf 127004935774343) (lf 954870334929666092) (lf 127004935774343) (lf 127004935774343)) (node (lf 94905178124558541550665770) (lf 8265042151815214858270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 729159) (lf 950362887279837232) (lf 729159) (lf 729159))) (node (node (lf 26939175837705) (lf 3408153) (lf 8560136018197622521894) (lf 26939175837705)) (node (lf 33538124898341) (lf 7822104113566684741648) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362543153) (lf 7600923344060025405484) (lf 4362543153) (lf 4362543153)) (node (lf 123709622460577) (lf 8560136001704948105224) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3691192343) (lf 3227973) (lf 8560172059089269456956) (lf 3691192343)) (node (lf 11216124826914660876304) (lf 9150485859658302554128) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 128107132035271) (lf 8265006136212335362102) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 7010555458514021908492) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 1006706695) (lf 132507192074417) (lf 7674647256766074994708) (lf 1006706695)) (node (lf 855771900802187406) (lf 107212047810576) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1515577) (lf 8855364980474223640600) (lf 1515577) (lf 1515577)) (node (lf 62127843385361) (lf 9150539935839179931724) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 24740152582155) (lf 16577847487) (lf 1044949473497514064) (lf 24740152582155)) (node (lf 31338833158153) (lf 878307492667850806) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222026797) (lf 774711498374479912) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 6493893499862860808200) (lf 1630359) (lf 1630359))) (node (node (lf 114909770817679) (lf 3326245) (lf 7010609518202224869418) (lf 114909770817679)) (node (lf 103915728511141) (lf 7600815242275805528080) (lf 103915728511141) (lf 103915728511141)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7010402336126691033100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 31337759285257) (lf 3457359) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466419) (lf 711652307498156056) (lf 1466419) (lf 1466419)) (node (lf 5302231115) (lf 7600923351756606799930) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 7674701295563557027852) (lf 136905372803273) (lf 136905372803273)))) (node (node (node (lf 40133852209157) (lf 64329148440629) (lf 801730904363253796) (lf 40133852209157)) (node (lf 303139) (lf 900827138058944536) (lf 303139) (lf 303139)) (node (lf 66524279119897) (lf 9150359766565317345310) (lf 66524279119897) (lf 66524279119897)) (node (lf 132506252353741) (lf 936823495659749384) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 13758505101) (lf 3252619) (lf 6936768495413189017636) (lf 13758505101)) (node (lf 101716705222821) (lf 1080971125838446656) (lf 101716705222821) (lf 101716705222821)) (node (lf 1564735) (lf 8855256902879259574312) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1098966279136378888) (lf 16711885013) (lf 16711885013))) (node (node (lf 7674638256168252850312) (lf 3162419) (lf 6936804530807277813808) (lf 7674638256168252850312)) (node (lf 12819243151) (lf 837748699420852240) (lf 12819243151) (lf 12819243151)) (node (lf 125908377215173) (lf 918839882200645684) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 846764700271607820) (lf 7852564549) (lf 7852564549))) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (node (lf 1089973376620322962) (lf 7084324427007554584600) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12249052440094493458444) (lf 8265069188806141919290) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943787) (lf 6936741461720796839950) (lf 16040943787) (lf 16040943787)))))) (node (node (node (node (node (lf 90117) (lf 1925293) (lf 6936777490517815869454) (lf 90117)) (node (lf 7969822190145161576596) (lf 3490145) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834789) (lf 8264916047727113371672) (lf 33538661834789) (lf 33538661834789)) (node (lf 13758980293) (lf 9150539925943575281722) (lf 13758980293) (lf 13758980293))) (node (node (lf 79790579942186610048679940) (lf 13724904574675183108148) (lf 936838893184614436) (lf 79790579942186610048679940)) (node (lf 29140078370853) (lf 1080971123154092056) (lf 29140078370853) (lf 29140078370853)) (node (lf 94300641436780481776877608) (lf 918821190502875166) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 132505178546321) (lf 950362884863918092) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 17043571204107) (lf 3350935) (lf 9002803831672416895012) (lf 17043571204107)) (node (lf 128104447385737) (lf 1008916280780783688) (lf 128104447385737) (lf 128104447385737)) (node (lf 1432179870104240182) (lf 7822320299542938452008) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 16711885001) (lf 7231862342004387381256) (lf 16711885001) (lf 16711885001))) (node (node (lf 3422724115) (lf 3391797) (lf 8560136023695180660784) (lf 3422724115)) (node (lf 16040419495) (lf 954842291477315600) (lf 16040419495) (lf 16040419495)) (node (lf 8412634141899923931268) (lf 1116998268757737524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1098966279404814348) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1204363) (lf 1648378493627318350) (lf 882793497827508244) (lf 1204363)) (node (lf 10805797005) (lf 3285391) (lf 10805797005) (lf 10805797005)) (node (lf 93091568025198314593337380) (lf 8855256894083166552088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858300559) (lf 8265069192104676802624) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 110512261111941) (lf 16712130743) (lf 801737501433020464) (lf 110512261111941)) (node (lf 125355869642884) (lf 1008913530189774888) (lf 125355869642884) (lf 125355869642884)) (node (lf 9150449853405433495704) (lf 9150422816960100646942) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 102762089264516544363790356) (lf 950352991003951142) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 13892706443) (lf 3375377) (lf 7674728330355460833316) (lf 13892706443)) (node (lf 10994736881380184383522) (lf 1080987063388209219) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1564831) (lf 8855256905078282829868) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 6936777487219280986120) (lf 1728667) (lf 1728667))) (node (node (lf 10182981059645284720644) (lf 3277119) (lf 7674692312553558081592) (lf 10182981059645284720644)) (node (lf 26941055115281) (lf 7527136352371890192400) (lf 26941055115281) (lf 26941055115281)) (node (lf 57729259986953) (lf 1080987063388209204) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 6789167508031340363788) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 10000343173) (lf 7584210993) (lf 6789167512429386874900) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 3449251) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 9150449835259330035736) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192783) (lf 9150512912042392404040) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 9597722763) (lf 136904835801273) (lf 936849888300892216) (lf 9597722763)) (node (lf 31338833174565) (lf 1116999921515298860) (lf 31338833174565) (lf 31338833174565)) (node (lf 103916399648923) (lf 8265060166213724373022) (lf 103916399648923) (lf 103916399648923)) (node (lf 581655) (lf 936853181668393022) (lf 581655) (lf 581655))) (node (node (lf 10035389090457605750796) (lf 3359007) (lf 6789194546121779052586) (lf 10035389090457605750796)) (node (lf 33538393350157) (lf 6715326490739862650896) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691389105) (lf 7600959372857044434988) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709555343520) (lf 8560145008904202862600) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10268893319) (lf 3408201) (lf 8781695117560772362300) (lf 10268893319)) (node (lf 12953460909) (lf 7822347307946563190800) (lf 12953460909) (lf 12953460909)) (node (lf 128107668906181) (lf 7822338321638029361206) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 6789203536828359393292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 11208302727) (lf 132506789224625) (lf 7231970434992514236436) (lf 11208302727)) (node (lf 12953329823) (lf 927848735286345744) (lf 12953329823) (lf 12953329823)) (node (lf 35737953558569) (lf 9150666008041444212760) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573325) (lf 8855446074954330406990) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 9887797105876965343236) (lf 16510730430) (lf 6494019616045590200356) (lf 9887797105876965343236)) (node (lf 57727649128457) (lf 878307492936286266) (lf 57727649128457) (lf 57727649128457)) (node (lf 1423172670715281452) (lf 7527046293573482151976) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 6936642379230459625480) (lf 5973385289) (lf 5973385289))) (node (node (lf 97317584773261) (lf 3309863) (lf 9002857878166480322602) (lf 97317584773261)) (node (lf 103915460010125) (lf 774698304234946576) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 1008906378532012084) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351))) (node (node (lf 84628054252196339615170568) (lf 3424597) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 92484965266054652776169490) (lf 7822131139562495524888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15772278987) (lf 7527172404258653405242) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 792721504877281294) (lf 9150666052579048063144) (lf 9150666052579048063144))))) (node (node (node (node (lf 155655) (lf 1974477) (lf 7674692289463813898254) (lf 155655)) (node (lf 1269787) (lf 3195235) (lf 1269787) (lf 1269787)) (node (lf 64324987412517) (lf 837753097467363352) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 79791760605869320014209028) (lf 16712114405) (lf 765703206855852070) (lf 79791760605869320014209028)) (node (lf 55528088969221) (lf 878304192522305566) (lf 55528088969221) (lf 55528088969221)) (node (lf 136902151184567) (lf 1080950779504132126) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855446076609906966672) (lf 950349691261059092) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 43432789794823) (lf 3178761) (lf 9002812838871671652388) (lf 43432789794823)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575607) (lf 9150666016837537234984) (lf 12953575607) (lf 12953575607)) (node (lf 778333) (lf 6936723444023752441864) (lf 778333) (lf 778333))) (node (node (lf 12013756563) (lf 3424567) (lf 7674728336952530599984) (lf 12013756563)) (node (lf 12819161231) (lf 7822239221555506102288) (lf 12819161231) (lf 12819161231)) (node (lf 5302198343) (lf 1008916274136809524) (lf 5302198343) (lf 5302198343)) (node (lf 1876133) (lf 6789140486433576091660) (lf 1876133) (lf 1876133)))) (node (node (node (lf 1089541) (lf 1974511) (lf 6272631656766815633428) (lf 1089541)) (node (lf 12684845197) (lf 3482023) (lf 12684845197) (lf 12684845197)) (node (lf 31339772796967) (lf 7527109335172172431384) (lf 31339772796967) (lf 31339772796967)) (node (lf 936862535504150670) (lf 9150539929242110165056) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 110512261243017) (lf 16577781943) (lf 882802294725836848) (lf 110512261243017)) (node (lf 10847144904496058220550) (lf 107213926858796) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 34638710399019) (lf 7822284265248361283614) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771093) (lf 950362886877184042) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1187857) (lf 3522833) (lf 6936741474914936373286) (lf 1187857)) (node (lf 12550774955) (lf 5829855753602429288464) (lf 12550774955) (lf 12550774955)) (node (lf 4362592317) (lf 7600896322462261133356) (lf 4362592317) (lf 4362592317)) (node (lf 6510321741) (lf 7010591485112017682440) (lf 6510321741) (lf 6510321741))) (node (node (lf 14295441557) (lf 3440961) (lf 7674701319752812838968) (lf 14295441557)) (node (lf 62125695672337) (lf 8855301925681393827856) (lf 62125695672337) (lf 62125695672337)) (node (lf 57729796874249) (lf 8264979114614571089974) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674611223571009454092) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11074117765) (lf 62129454063665) (lf 6567833605142233874452) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 3187075) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015642841255) (lf 9150485864056349065240) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 10403045515) (lf 9187586568371679461560) (lf 936852087324147772) (lf 10403045515)) (node (lf 57727649128487) (lf 112163272884276) (lf 57727649128487) (lf 57727649128487)) (node (lf 102816351084699) (lf 8855364983772758523934) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 6493884492663606050824) (lf 1777863) (lf 1777863))) (node (node (lf 88520417992845) (lf 3490079) (lf 8560081977201117233194) (lf 88520417992845)) (node (lf 11879686315) (lf 7600770206279531741200) (lf 11879686315) (lf 11879686315)) (node (lf 106115557171361) (lf 8855355984270085161004) (lf 106115557171361) (lf 106115557171361)) (node (lf 827459) (lf 8781587002582412951560) (lf 827459) (lf 827459))) (node (node (lf 10671546503) (lf 3375437) (lf 8560172060188781084734) (lf 10671546503)) (node (lf 16174686377) (lf 8265096187314162008080) (lf 16174686377) (lf 16174686377)) (node (lf 8560262142083443769540) (lf 8265096208204882935862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 9002839847275296391180) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 11208417415) (lf 8255348851) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 15100813465) (lf 1116999919636250640) (lf 15100813465) (lf 15100813465)) (node (lf 66524279136297) (lf 6862963501421172195358) (lf 66524279136297) (lf 66524279136297)) (node (lf 114912858284177) (lf 9150666047623862812768) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 9731940491) (lf 8120967233) (lf 7010528450110397169700) (lf 9731940491)) (node (lf 128104447402149) (lf 1080971125435793466) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953559227) (lf 8855211866882985787432) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 792721504474628104) (lf 8120967257) (lf 8120967257))) (node (node (lf 114909770817673) (lf 3244331) (lf 8560172049193664806954) (lf 114909770817673)) (node (lf 11879669927) (lf 7527046280379342618640) (lf 11879669927) (lf 11879669927)) (node (lf 55531042086981) (lf 900822184887795764) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 6936642381429482881036) (lf 1925315) (lf 1925315))) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (node (lf 92487031319406406267060242) (lf 756688303771942936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1679437) (lf 8855337977568157040698) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 855771899660582926) (lf 9150666052578913616040) (lf 9150666052578913616040))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1876141) (lf 8781587005880947834894) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 3342691) (lf 1302683) (lf 1302683)) (node (lf 64325524332597) (lf 927825091356950552) (lf 64325524332597) (lf 64325524332597)) (node (lf 1695823) (lf 8855337980866691924032) (lf 1695823) (lf 1695823))) (node (node (lf 92919001325703) (lf 1117027414004498644) (lf 792727003643379754) (lf 92919001325703)) (node (lf 88255274378863047984037892) (lf 927848736225869854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288604825) (lf 7527091324072197799966) (lf 106115288604825) (lf 106115288604825)) (node (lf 696403) (lf 116010289201200) (lf 696403) (lf 696403))) (node (node (lf 113809185431691) (lf 3326217) (lf 9002839860469435924516) (lf 113809185431691)) (node (lf 8560118005452542083208) (lf 1008919579315667022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819325111) (lf 900814488306352172) (lf 12819325111) (lf 12819325111)) (node (lf 680011) (lf 6936741458422261956616) (lf 680011) (lf 680011))) (node (node (lf 46730922074131) (lf 3277113) (lf 7674674294856513683506) (lf 46730922074131)) (node (lf 855780697633505422) (lf 7084387473004291375120) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15503794375) (lf 954875276826345524) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7674584201973245181964) (lf 1892455) (lf 1892455)))) (node (node (node (lf 4630585349) (lf 16040911055) (lf 6936714443421567451156) (lf 4630585349)) (node (lf 12684796045) (lf 3277173) (lf 12684796045) (lf 12684796045)) (node (lf 93694038668630720082395158) (lf 8855274908481676066840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 7600977402648716738632) (lf 1712209) (lf 1712209))) (node (node (lf 7379454317793297612932) (lf 8121131065) (lf 1098975076840013872) (lf 7379454317793297612932)) (node (lf 11342766215) (lf 864785690951942188) (lf 11342766215) (lf 11342766215)) (node (lf 34638576115755) (lf 7527172388865490616350) (lf 34638576115755) (lf 34638576115755)) (node (lf 1098997070630109332) (lf 1044951123436044330) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 26939175854089) (lf 3277077) (lf 7010609516003201613862) (lf 26939175854089)) (node (lf 26941055131685) (lf 7379382255796850196496) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738222010417) (lf 9150422824656682041388) (lf 35738222010417) (lf 35738222010417)) (node (lf 778271) (lf 7010609499510527197192) (lf 778271) (lf 778271))) (node (node (lf 1237015) (lf 3547567) (lf 7674701321951836094524) (lf 1237015)) (node (lf 62126769446929) (lf 7822320286348798918672) (lf 62126769446929) (lf 62126769446929)) (node (lf 99135754527527676485861384) (lf 7527136373262611120182) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 6567833600744187363340) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 13221798021) (lf 16175194321) (lf 9002803822876323872788) (lf 13221798021)) (node (lf 105014032031887) (lf 136352529055779) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361651925142) (lf 8855355973274968883224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843418129) (lf 9150512914241415659596) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 13624500363) (lf 8255266875) (lf 936856485370658884) (lf 13624500363)) (node (lf 31339370061861) (lf 136347495333923) (lf 31339370061861) (lf 31339370061861)) (node (lf 846779546229620890) (lf 8855446048566051340318) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 97316511015049) (lf 3227941) (lf 9002812842170206535722) (lf 97316511015049)) (node (lf 103915460059277) (lf 9150296708473952649232) (lf 103915460059277) (lf 103915460059277)) (node (lf 869299194305118368) (lf 9150512896649229615148) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843843) (lf 6272532573176966791180) (lf 843843) (lf 843843))) (node (node (lf 1253401) (lf 3359055) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 9150593946049359642640) (lf 132504104607913) (lf 132504104607913)) (node (lf 8560262142083443769480) (lf 9150666024534118629430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 8560136003903971360780) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 13745036271623) (lf 1108019665060905138) (lf 747687708834709540) (lf 13745036271623)) (node (lf 106113677861009) (lf 878301993096364056) (lf 106113677861009) (lf 106113677861009)) (node (lf 66524816023605) (lf 7822194193255813709854) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709085556937) (lf 950362884595482632) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 9731940485) (lf 3195139) (lf 9002776810074652622884) (lf 9731940485)) (node (lf 101716168335497) (lf 927848738507571264) (lf 101716168335497) (lf 101716168335497)) (node (lf 1548475) (lf 954855485616848936) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 882793497022201864) (lf 8120901657) (lf 8120901657))) (node (node (lf 7674566190327676371080) (lf 3178801) (lf 6936777509209513541680) (lf 7674566190327676371080)) (node (lf 12819243175) (lf 8855211853688846254096) (lf 12819243175) (lf 12819243175)) (node (lf 97926681115943859833552900) (lf 1080966172666970164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 792721504743063564) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520954912905) (lf 3539287) (lf 88520954912905) (lf 88520954912905)) (node (lf 133053390700723) (lf 774702702281457688) (lf 133053390700723) (lf 133053390700723)) (node (lf 12249052440094493458500) (lf 8855355991966666555450) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925323) (lf 6936723447322287325198) (lf 1925323) (lf 1925323))))) (node (node (node (node (lf 1597573) (lf 62129856929871) (lf 792721505279934484) (lf 1597573)) (node (lf 10671579283) (lf 3342697) (lf 10671579283) (lf 10671579283)) (node (lf 33538661720085) (lf 1116976278525083672) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 8265060184905422045248) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 92918464454789) (lf 13798705064518622167094) (lf 882798996190953514) (lf 92918464454789)) (node (lf 94569275629700) (lf 1116999920575774750) (lf 94569275629700) (lf 94569275629700)) (node (lf 864792845495894168) (lf 7084387480700872769566) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728659) (lf 950357388916310052) (lf 1728659) (lf 1728659))) (node (node (lf 10671497359) (lf 3244301) (lf 8560136017098110894116) (lf 10671497359)) (node (lf 32438613270539) (lf 1080980466318344259) (lf 32438613270539) (lf 32438613270539)) (node (lf 12819325087) (lf 6863008545114027376684) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 6789194527430081380360) (lf 614427) (lf 614427))) (node (node (lf 46732801122309) (lf 3277117) (lf 9002857882564526833714) (lf 46732801122309)) (node (lf 1071961176731336846) (lf 8264979093723850162192) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8486430125394151096454) (lf 1080977167783411764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 6936723446222775697420) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2483200005) (lf 1974385) (lf 6567788569145960087572) (lf 2483200005)) (node (lf 103364831690892) (lf 3277175) (lf 103364831690892) (lf 103364831690892)) (node (lf 93696104730989123407757334) (lf 7600923333064909127704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 44535523155985) (lf 9150503904843137646664) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 1006739467) (lf 136905775554793) (lf 1098976176351641650) (lf 1006739467)) (node (lf 15503646887) (lf 1008913530458210348) (lf 15503646887) (lf 15503646887)) (node (lf 94905178124558541550665754) (lf 8855337962174994251806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974937) (lf 936845485086998576) (lf 974937) (lf 974937))) (node (node (lf 44531361882121) (lf 3424537) (lf 8781496947082539794470) (lf 44531361882121)) (node (lf 24741897609229) (lf 8855121781696298680336) (lf 24741897609229) (lf 24741897609229)) (node (lf 11806208975238779568176) (lf 7822284272944942678060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101264080) (lf 8781496930589865377800) (lf 15101264080) (lf 15101264080))) (node (node (lf 2080563219) (lf 3260741) (lf 8781532987974186729532) (lf 2080563219)) (node (lf 11216124835161333661712) (lf 7600977371862391160848) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 128106595147913) (lf 8855301946572114755638) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 7231916387398939181068) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 2617319431) (lf 132507191877809) (lf 9002812830075578630164) (lf 2617319431)) (node (lf 855771900802154638) (lf 878304191582781456) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35737953558581) (lf 9150512885654113337368) (lf 35737953558581) (lf 35737953558581)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 42332338626571) (lf 2015470) (lf 1098992669026058320) (lf 42332338626571)) (node (lf 57728185999397) (lf 927848737836482614) (lf 57728185999397) (lf 57728185999397)) (node (lf 33539064504365) (lf 6715389554328785485864) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023575) (lf 6936615357632695353352) (lf 2023575) (lf 2023575))) (node (node (lf 114910844559503) (lf 3162407) (lf 7231970447087142141994) (lf 114910844559503)) (node (lf 97318390243469) (lf 7822176171160722800656) (lf 97318390243469) (lf 97318390243469)) (node (lf 565315) (lf 8855446056262632734764) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 7674485122781442850828) (lf 1892581) (lf 1892581))) (node (node (lf 48932092846089) (lf 3539279) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439284441139) (lf 7084261376612771282968) (lf 32439284441139) (lf 32439284441139)) (node (lf 7181279307) (lf 7822284280641524072506) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803241) (lf 8781587004781436207116) (lf 136905372803241) (lf 136905372803241)))) (node (node (node (lf 22541666230281) (lf 66528305913909) (lf 828752502127525924) (lf 22541666230281)) (node (lf 319523) (lf 918841536568459288) (lf 319523) (lf 319523)) (node (lf 35737953443865) (lf 819741997224329246) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709085556881) (lf 950349690724188172) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13758472325) (lf 3260675) (lf 7010555471708161441828) (lf 13758472325)) (node (lf 97318121808009) (lf 1116999922857476160) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356244535) (lf 8855274917277769089064) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 6272631650169745866760) (lf 14564368537) (lf 14564368537))) (node (node (lf 7674638256168252833928) (lf 3195187) (lf 7674674293757002055728) (lf 7674638256168252833928)) (node (lf 16040583345) (lf 864770297587728400) (lf 16040583345) (lf 16040583345)) (node (lf 117111478853765) (lf 927847081589604404) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 882793497290637324) (lf 7852564517) (lf 7852564517))) (node (node (lf 101715631349897) (lf 3375457) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286643) (lf 7379472332187444281368) (lf 33538930286643) (lf 33538930286643)) (node (lf 12249052440094493409292) (lf 8855364999165921312826) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15772246187) (lf 7674611224670521081870) (lf 15772246187) (lf 15772246187)))))) (node (node (node (node (node (lf 155653) (lf 15772262573) (lf 6936804512115580141582) (lf 155653)) (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 8855211858086892765208) (lf 33538661834773) (lf 33538661834773)) (node (lf 112713566560397) (lf 8855446063959214129210) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 79791760605864921497911300) (lf 13724918087123332661300) (lf 1044925284241702948) (lf 79791760605864921497911300)) (node (lf 24741763391493) (lf 1116999920173121560) (lf 24741763391493) (lf 24741763391493)) (node (lf 94300641405253634983526424) (lf 927828389891833886) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 132506252353681) (lf 1098994316951322636) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 17043571204103) (lf 3482023) (lf 6789203550022498926628) (lf 17043571204103)) (node (lf 101716705222793) (lf 1080973874818842696) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691405495) (lf 8855364989270316662824) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564270233) (lf 7674584199774221926408) (lf 14564270233) (lf 14564270233))) (node (node (lf 10134659219) (lf 3506485) (lf 8781496952580097933360) (lf 10134659219)) (node (lf 12819193999) (lf 1080943082922737680) (lf 12819193999) (lf 12819193999)) (node (lf 8412670170696942895236) (lf 918844280247222324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 6272631652368769122316) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 1597579) (lf 16175194347) (lf 936836693356052500) (lf 1597579)) (node (lf 12684894363) (lf 3342703) (lf 12684894363) (lf 12684894363)) (node (lf 93091568025198314593337364) (lf 9150404799263056248856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405666967695) (lf 8855365002464456196160) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 92919001391241) (lf 2023667) (lf 828759099197292592) (lf 92919001391241)) (node (lf 1368103) (lf 1080971124227833896) (lf 1368103) (lf 1368103)) (node (lf 1116998273120665752) (lf 7379562407478526738462) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 102762974726248130400632852) (lf 950356289807319082) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 113810124955783) (lf 3408145) (lf 8560172045895129923620) (lf 113810124955783)) (node (lf 10994736873683535806474) (lf 1080987068958376032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 7674647250169005228040) (lf 1663131) (lf 1663131))) (node (node (lf 10268876947) (lf 3350935) (lf 8560136028093227171896) (lf 10268876947)) (node (lf 62125695672361) (lf 7600923328666862616592) (lf 62125695672361) (lf 62125695672361)) (node (lf 57729796874309) (lf 1117015860944044084) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 6936741460621285212172) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 11074084997) (lf 62129856716849) (lf 6936741465019331723284) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 3473785) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 7600959361861928157208) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750412305) (lf 8855392028460266979400) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 10403029131) (lf 1121531563521933528) (lf 1044936279357980728) (lf 10403029131)) (node (lf 22542605918217) (lf 107214597963828) (lf 22542605918217) (lf 22542605918217)) (node (lf 103916399583387) (lf 8855355976573503766558) (lf 103916399583387) (lf 103916399583387)) (node (lf 974871) (lf 5239505895649074839560) (lf 974871) (lf 974871))) (node (node (lf 10035389090457605750792) (lf 3408159) (lf 6936768498711723900970) (lf 10035389090457605750792)) (node (lf 33538124849165) (lf 7084261372214724771856) (lf 33538124849165) (lf 33538124849165)) (node (lf 106115691389089) (lf 7822320301741961707564) (lf 106115691389089) (lf 106115691389089)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877))) (node (node (lf 12282175639) (lf 3424585) (lf 9003056046445689634876) (lf 12282175639)) (node (lf 11879686289) (lf 8265069165716397735952) (lf 11879686289) (lf 11879686289)) (node (lf 128106595131529) (lf 8265069186607118663734) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487591464) (lf 6936777489418304241676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)))) (node (node (node (lf 13355786375) (lf 1085498367650955440) (lf 7674692292762348781588) (lf 13355786375)) (node (lf 15100813471) (lf 954870333050617872) (lf 15100813471) (lf 15100813471)) (node (lf 35737953558553) (lf 6346436652957855711262) (lf 35737953558553) (lf 35737953558553)) (node (lf 114912858316945) (lf 9150666037728258162766) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 81000834017446539126980612) (lf 16510730430) (lf 6567806592340562624548) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 900827140340645946) (lf 97318121824421) (lf 97318121824421)) (node (lf 1423171021246464044) (lf 7600833269868454576168) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8120901717) (lf 7674512142180183867400) (lf 8120901717) (lf 8120901717))) (node (node (lf 114909770817677) (lf 3326247) (lf 7674701312056231444522) (lf 114909770817677)) (node (lf 12684992677) (lf 6715389541134645952528) (lf 12684992677) (lf 12684992677)) (node (lf 1613893) (lf 1080963973643681844) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 6493920523659648335884) (lf 1990887) (lf 1990887))) (node (node (lf 10330573028832560988168) (lf 3473749) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 92487031319406406334308386) (lf 8855148807692109463576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893197963) (lf 7600959380553625829434) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 801728704132038670) (lf 8855486620552901755048) (lf 8855486620552901755048))))) (node (node (node (node (lf 155659) (lf 1974445) (lf 8560136005003482988558) (lf 155659)) (node (lf 2080595987) (lf 3228003) (lf 2080595987) (lf 2080595987)) (node (lf 64324987412501) (lf 864774695634239512) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432077) (lf 7600959383852160712768) (lf 14027432077) (lf 14027432077))) (node (node (lf 84122371432583) (lf 16712114389) (lf 792724804620124198) (lf 84122371432583)) (node (lf 55528894341157) (lf 878307491057238046) (lf 55528894341157) (lf 55528894341157)) (node (lf 101717107875993) (lf 1116979577059967006) (lf 101717107875993) (lf 101717107875993)) (node (lf 8855446076609906933904) (lf 950352989795991572) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 9961593089371192508422) (lf 3211529) (lf 6936804524210208047140) (lf 9961593089371192508422)) (node (lf 6789194545579406164104) (lf 1080976073842098252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953575607) (lf 819749693805723692) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 7674593206973476683784) (lf 761931) (lf 761931))) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 9002947953457562779696) (lf 7748434236364146507923)) (node (lf 16040583335) (lf 8264961079325340647440) (lf 16040583335) (lf 16040583335)) (node (lf 6912860231) (lf 1080973869248479284) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 6936714439023520940044) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 872488965) (lf 16175194319) (lf 6493992585651732906004) (lf 872488965)) (node (lf 10805747853) (lf 3178869) (lf 10805747853) (lf 10805747853)) (node (lf 34638441930791) (lf 7600896311467144855576) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074416656526) (lf 8855446067257749012544) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 6198790635083801870468) (lf 2039929) (lf 936845490254381104) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 878301994438541356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 33539064487979) (lf 8265006123018195828766) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 950363986388828202) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9346855575561) (lf 3178773) (lf 6936768496512700645414) (lf 9346855575561)) (node (lf 15772115115) (lf 6346364587667236257808) (lf 15772115115) (lf 15772115115)) (node (lf 35738356228145) (lf 7822257251347178405932) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 7231952413996934955016) (lf 6241820749) (lf 6241820749))) (node (node (lf 117108257235077) (lf 3473729) (lf 9002866893062316474424) (lf 117108257235077)) (node (lf 35737416572945) (lf 9150449830861283524624) (lf 35737416572945) (lf 35737416572945)) (node (lf 99135754527527676485877828) (lf 8855274924974350483510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8560054939110678544396) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13221601413) (lf 7583965233) (lf 6789194534027151147028) (lf 13221601413)) (node (lf 88521357615247) (lf 3219847) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015642841239) (lf 7600977376260437671960) (lf 105015642841239) (lf 105015642841239)) (node (lf 44535388905489) (lf 7822347340931912024140) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 11476787339) (lf 1121531562716496056) (lf 1044938478381236284) (lf 11476787339)) (node (lf 31338833174537) (lf 113262784528436) (lf 31338833174537) (lf 31338833174537)) (node (lf 855787295844221098) (lf 9150512888952648220702) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2023641) (lf 6789032397843495747592) (lf 2023641) (lf 2023641))) (node (node (lf 97316511015053) (lf 3522847) (lf 9002803834970951778346) (lf 97316511015053)) (node (lf 103915460059301) (lf 7822131135164449013776) (lf 103915460059301) (lf 103915460059301)) (node (lf 106115557105825) (lf 9150503889449974857772) (lf 106115557105825) (lf 106115557105825)) (node (lf 827427) (lf 9002947931467330224136) (lf 827427) (lf 827427))) (node (node (lf 12282224791) (lf 3391821) (lf 8560226103384309628990) (lf 12282224791)) (node (lf 16174817457) (lf 8855391997673941401616) (lf 16174817457) (lf 16174817457)) (node (lf 7969930299079227113608) (lf 8855392018564662329398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 7010609501709550452748) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 13356032135) (lf 7852679219) (lf 7674701299961603538964) (lf 13356032135)) (node (lf 12953329809) (lf 878288798956634136) (lf 12953329809) (lf 12953329809)) (node (lf 66524279136281) (lf 7084324430306089467934) (lf 66524279136281) (lf 66524279136281)) (node (lf 132506252353743) (lf 116009886015530) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 95117487743115) (lf 7584096321) (lf 7674611236765148987428) (lf 95117487743115)) (node (lf 101716705222823) (lf 1116999922454822970) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953559227) (lf 9150359772062875484200) (lf 12953559227) (lf 12953559227)) (node (lf 6510288921) (lf 801728703729385480) (lf 6510288921) (lf 6510288921))) (node (node (lf 114910844559497) (lf 3260715) (lf 8560226092389193351210) (lf 114910844559497)) (node (lf 12819243179) (lf 7600833256674315042832) (lf 12819243179) (lf 12819243179)) (node (lf 46734412128261) (lf 918836583665713204) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 9002677717688710758412) (lf 1990851) (lf 1990851))) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (node (lf 133603213631667) (lf 7600815246673852039192) (lf 133603213631667) (lf 133603213631667)) (node (lf 42336231399437) (lf 9150485882748046737466) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 936836692953399310) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 1106053) (lf 1679533) (lf 738678309751390228) (lf 1106053)) (node (lf 1269907) (lf 3178857) (lf 1269907) (lf 1269907)) (node (lf 31339638464533) (lf 954846689523826712) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 9150485886046581620800) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 110511187370119) (lf 2023543) (lf 801734202898137130) (lf 110511187370119)) (node (lf 88255274414891845003001860) (lf 954870333990141982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 136902151184553) (lf 7822239229252087496734) (lf 136902151184553) (lf 136902151184553)) (node (lf 1745107) (lf 116011094507580) (lf 1745107) (lf 1745107))) (node (node (lf 87420906365063) (lf 3391755) (lf 7010609514903689986084) (lf 87420906365063)) (node (lf 8560118009301034123400) (lf 1080977173353726030) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105015911309471) (lf 1008900880973856812) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007699) (lf 7231889363602151653384) (lf 1007699) (lf 1007699))) (node (node (lf 46732801122323) (lf 3391803) (lf 9002839868166017318962) (lf 46732801122323)) (node (lf 1071961176731369638) (lf 7379535378184181071888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 13490512007) (lf 1008918473160097844) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 8560027917512914272268) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1409392645) (lf 1958119) (lf 7674584206371291693076) (lf 1409392645)) (node (lf 846764701211852940) (lf 3309941) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 93696104730989123407855654) (lf 9150422813661565763608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523156041) (lf 7822338331533634011208) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 7379454317793767399558) (lf 66528306077753) (lf 828760198708920370) (lf 7379454317793767399558)) (node (lf 15503532199) (lf 878307491996762156) (lf 15503532199) (lf 15503532199)) (node (lf 67623924949035) (lf 7600959365160463040542) (lf 67623924949035) (lf 67623924949035)) (node (lf 1098995421161226388) (lf 1071972721200316458) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 44531361898505) (lf 3293461) (lf 7231970444888118886438) (lf 44531361898505)) (node (lf 33538393350187) (lf 7526956208386795044880) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362575929) (lf 7379562415175108132908) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 7231970428395444469768) (lf 1843297) (lf 1843297))) (node (node (lf 2080579607) (lf 3178821) (lf 8560145037491505184828) (lf 2080579607)) (node (lf 11215908654132547092496) (lf 8265042144118633463824) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912455614661) (lf 7600923349557583544374) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 6789194529629104635916) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 7231862348606289805445) (lf 16175194289) (lf 6789203541226405904404) (lf 7231862348606289805445)) (node (lf 720663361889681550) (lf 878285499884830736) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9076626847213796245654) (lf 9150503878454858579992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192777) (lf 8265096220299510841420) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 7453250302387237781643) (lf 2007229) (lf 1044942876427747396) (lf 7453250302387237781643)) (node (lf 26940786647049) (lf 136347495456820) (lf 26940786647049) (lf 26940786647049)) (node (lf 1548349) (lf 9150593953745941037086) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 7674476113383164837896) (lf 1728663) (lf 1728663))) (node (node (lf 114908697059465) (lf 3260709) (lf 6936804527508742930474) (lf 114908697059465)) (node (lf 12684992683) (lf 6346436645261274316816) (lf 12684992683) (lf 12684992683)) (node (lf 869299194305052832) (lf 8265096202707324796972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942187) (lf 6493893502061884063756) (lf 942187) (lf 942187))) (node (node (lf 13745439023113) (lf 3408207) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030800529) (lf 9150666003643397701648) (lf 132503030800529) (lf 132503030800529)) (node (lf 8560262142083443753096) (lf 7379562422871689527354) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 8781496932788888633356) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 40133852209159) (lf 2007157) (lf 765702107344224292) (lf 40133852209159)) (node (lf 123705863905425) (lf 878304192119652376) (lf 123705863905425) (lf 123705863905425)) (node (lf 31339638497305) (lf 8264916051025648255006) (lf 31339638497305) (lf 31339638497305)) (node (lf 132505178579145) (lf 936823494854443016) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 95117487743109) (lf 3219847) (lf 6567833613938326896676) (lf 95117487743109)) (node (lf 128105521160359) (lf 954870336271843392) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581245) (lf 1080956277062271016) (lf 1581245) (lf 1581245)) (node (lf 15101272277) (lf 936836692550746120) (lf 15101272277) (lf 15101272277))) (node (node (lf 7674638247921714299016) (lf 3211569) (lf 7674647272159237783600) (lf 7674638247921714299016)) (node (lf 11879637135) (lf 9150359758868735950864) (lf 11879637135) (lf 11879637135)) (node (lf 117111747322053) (lf 1116994970222805044) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 801728703997820940) (lf 7047258181) (lf 7047258181))) (node (node (lf 101715631349909) (lf 3391835) (lf 101715631349909) (lf 101715631349909)) (node (lf 133053122240658) (lf 6715389545532692463640) (lf 133053122240658) (lf 133053122240658)) (node (lf 100344237589254090412032012) (lf 9150503897146556252218) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925291) (lf 7674593210272011567118) (lf 1925291) (lf 1925291))))) (node (node (node (node (lf 1138823) (lf 62129856897103) (lf 801728704534691860) (lf 1138823)) (node (lf 10671579275) (lf 3162479) (lf 10671579275) (lf 10671579275)) (node (lf 64325524299813) (lf 7084369463003828371480) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644900102929432590) (lf 8855355995265201438784) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110510650499205) (lf 16712130803) (lf 936842191719497770) (lf 110510650499205)) (node (lf 125355869667493) (lf 878296496611885096) (lf 125355869667493) (lf 125355869667493)) (node (lf 1116998273120780456) (lf 7527109338470707314718) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1744981) (lf 950362886474530852) (lf 1744981) (lf 1744981))) (node (node (lf 113810124972175) (lf 3293453) (lf 8781496945983028166692) (lf 113810124972175)) (node (lf 58827831877675) (lf 1080980471888609364) (lf 58827831877675) (lf 58827831877675)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 6936768480020026228744) (lf 1007643) (lf 1007643))) (node (node (lf 10182836929063844724740) (lf 3162431) (lf 9002947954557074407474) (lf 10182836929063844724740)) (node (lf 1071961176328683662) (lf 8855274904083629555728) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1646665) (lf 1117005965339246644) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 7674593209172499939340) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 4630683653) (lf 7584211049) (lf 6936723450620822208532) (lf 4630683653)) (node (lf 103364428988556) (lf 3375481) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015777091763) (lf 7822284261949826400280) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750412361) (lf 7822347338732888768584) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 2885787659) (lf 136905775456441) (lf 846777895753318456) (lf 2885787659)) (node (lf 1035927981128999046) (lf 1080971124496269356) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 105016045559987) (lf 9150485867354883948574) (lf 105016045559987) (lf 105016045559987)) (node (lf 729111) (lf 828760193541537842) (lf 729111) (lf 729111))) (node (node (lf 44533509398541) (lf 3473689) (lf 9002857875967457067046) (lf 44533509398541)) (node (lf 33538124898317) (lf 9150269686876188377104) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691421881) (lf 8265006130714777223212) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709555343520) (lf 9002857859474782650376) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3691241495) (lf 3293509) (lf 9002893916859104002108) (lf 3691241495)) (node (lf 11216124835161333628944) (lf 7822338300747308433424) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311039013061) (lf 9150449851752004452406) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487820872) (lf 7674638245168773726220) (lf 108807751488355205487820872) (lf 108807751488355205487820872)))) (node (node (node (lf 4764803079) (lf 16175145169) (lf 6936804515414115024916) (lf 4764803079)) (node (lf 855771350710796430) (lf 878307490117713936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772813353) (lf 8855392002071987912728) (lf 31339772813353) (lf 31339772813353)) (node (lf 101553901350691461298454544) (lf 9150666036628746534988) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 42332338626565) (lf 16510730430) (lf 1099005863165591656) (lf 42332338626565)) (node (lf 57727112224777) (lf 1008913531129298998) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738221977645) (lf 6862963506918730334248) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108004269683425430) (lf 7010402333927667777544) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 88520417976457) (lf 3211559) (lf 7674692304856976687146) (lf 88520417976457)) (node (lf 11879686309) (lf 8264898028930557345808) (lf 11879686309) (lf 11879686309)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8781289767206029213708) (lf 1925349) (lf 1925349))) (node (node (lf 10330428896601853558792) (lf 3293521) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439150206995) (lf 7379409281792660979736) (lf 32439150206995) (lf 32439150206995)) (node (lf 13893214411) (lf 8265006138411358617658) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 6936642382528994508814) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 40133852274697) (lf 13724918087124272316500) (lf 846766900637040676) (lf 40133852274697)) (node (lf 352291) (lf 927848735823216664) (lf 352291) (lf 352291)) (node (lf 66524816023577) (lf 837756396002246686) (lf 66524816023577) (lf 66524816023577)) (node (lf 132505178579089) (lf 950352989259120652) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 13758734477) (lf 3293443) (lf 7231916400593078714404) (lf 13758734477)) (node (lf 128104984289445) (lf 918844288233209928) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356244511) (lf 8265006128515753967656) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 6493992579054663139336) (lf 15101272265) (lf 15101272265))) (node (node (lf 1204243) (lf 3227955) (lf 9002839867066505691184) (lf 1204243)) (node (lf 16040468623) (lf 900799095143563280) (lf 16040468623) (lf 16040468623)) (node (lf 117111747289221) (lf 954868679756480564) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 936836692819181580) (lf 6778560549) (lf 6778560549))) (node (node (lf 119309428072601) (lf 3408225) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339638579237) (lf 7527046284777389129752) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082885) (lf 9150512904345811009594) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974507) (lf 6567833601843698991118) (lf 1974507) (lf 1974507)))))) (node (node (node (node (node (lf 548869) (lf 1974501) (lf 7010609502809062080526) (lf 548869)) (node (lf 7969822190145161576584) (lf 3539297) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 64325524299827) (lf 9150359763266782461976) (lf 64325524299827) (lf 64325524299827)) (node (lf 13758980237) (lf 9150593969139103825978) (lf 13758980237) (lf 13758980237))) (node (node (lf 79791760605869319544422404) (lf 16712114419) (lf 1071946882005975076) (lf 79791760605869319544422404)) (node (lf 55528357437477) (lf 878296495940796446) (lf 55528357437477) (lf 55528357437477)) (node (lf 94300641436780481642561560) (lf 954849988058710046) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8855446076609906966728) (lf 950352989393338382) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 43432789811215) (lf 3514795) (lf 6936777502612443775012) (lf 43432789811215)) (node (lf 128105521225897) (lf 1117002671837872200) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953575611) (lf 8855446054063609479208) (lf 12953575611) (lf 12953575611)) (node (lf 16711884953) (lf 8560027915313891016712) (lf 16711884953) (lf 16711884953))) (node (node (lf 12013707411) (lf 3359031) (lf 9002857881465015205936) (lf 12013707411)) (node (lf 16040583339) (lf 1116971880478572560) (lf 16040583339) (lf 16040583339)) (node (lf 8412670172895966150788) (lf 927851479636181044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007269) (lf 6493992581253686394892) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597587) (lf 16175194343) (lf 1044923084413141012) (lf 1597587)) (node (lf 10403094669) (lf 3375473) (lf 10403094669) (lf 10403094669)) (node (lf 1499191) (lf 7084387477402337886232) (lf 1499191) (lf 1499191)) (node (lf 131405532717199) (lf 9150512907644345892928) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 110511187435657) (lf 2023655) (lf 846773497706807344) (lf 110511187435657)) (node (lf 10846928731713944436742) (lf 1116999921246863400) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1531963) (lf 7527136360068471586846) (lf 1531963) (lf 1531963)) (node (lf 102762974708232082422267924) (lf 950357389318963242) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 13892706439) (lf 3440913) (lf 8560226089090658467876) (lf 13892706439)) (node (lf 90068884532266470469812234) (lf 1117015865977405536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356260921) (lf 7084387488397454164012) (lf 35738356260921) (lf 35738356260921)) (node (lf 14094516378) (lf 9002812823478508863496) (lf 14094516378) (lf 14094516378))) (node (node (lf 14295408787) (lf 3375425) (lf 8781496956978144444472) (lf 14295408787)) (node (lf 35737416605713) (lf 7822284257551779889168) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535120437257) (lf 1117024657037197364) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 7010528436916257636364) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 13221568645) (lf 7584161873) (lf 8781415872393642328084) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 3506553) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 7822320290746845429784) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434513) (lf 9150539933640156676168) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 11476770955) (lf 1121531563521933496) (lf 1098979474886524984) (lf 11476770955)) (node (lf 57727112241189) (lf 107214866432052) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911276715) (lf 9150503881753393463326) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038938879508502) (lf 720652915320127496) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 10035389090457605734408) (lf 3440927) (lf 7231916403891613597738) (lf 10035389090457605734408)) (node (lf 11068316686594672459788) (lf 7379409277394614468624) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 106115691323553) (lf 8855337969871575646252) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645))) (node (node (lf 10671546515) (lf 3457353) (lf 9003083068043453907004) (lf 10671546515)) (node (lf 12953460905) (lf 8855364976076177129488) (lf 12953460905) (lf 12953460905)) (node (lf 128107668971721) (lf 8855364996966898057270) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205353373736) (lf 9002812825677532119052) (lf 108807751488355205353373736) (lf 108807751488355205353373736)))) (node (node (node (lf 10134610055) (lf 1990771) (lf 8560136008302017871892) (lf 10134610055)) (node (lf 10805780625) (lf 1008913528579162128) (lf 10805780625) (lf 10805780625)) (node (lf 66524816023607) (lf 774706000816341022) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573321) (lf 8855446078252865290324) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 9887797121270128132100) (lf 8121098337) (lf 6789167521225479897124) (lf 9887797121270128132100)) (node (lf 101716168335525) (lf 927848738104918074) (lf 101716168335525) (lf 101716168335525)) (node (lf 1423172670715232300) (lf 7822194198753371848744) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 5973385241) (lf 738678308946083848) (lf 5973385241) (lf 5973385241))) (node (node (lf 114910844559501) (lf 3162411) (lf 8560145027595900534826) (lf 114910844559501)) (node (lf 11611185293) (lf 6862963493724590800912) (lf 11611185293) (lf 11611185293)) (node (lf 46734412161093) (lf 1116992771199516724) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547))) (node (node (lf 10330573028832560971784) (lf 3490133) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 92487031301390908245950482) (lf 9150296712871999160344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15772246155) (lf 7822320309438543102010) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 828750301896310798) (lf 9150634525732254580904) (lf 9150634525732254580904))))) (node (node (node (node (lf 548875) (lf 16174915757) (lf 8781496933888400261134) (lf 548875)) (node (lf 2080595979) (lf 3260771) (lf 2080595979) (lf 2080595979)) (node (lf 33538930286629) (lf 900803493190074392) (lf 33538930286629) (lf 33538930286629)) (node (lf 13758931085) (lf 7822320312737077985344) (lf 13758931085) (lf 13758931085))) (node (node (lf 92918464454791) (lf 136905641205973) (lf 846768000148668454) (lf 92918464454791)) (node (lf 88253503491431971867082756) (lf 900827138461597726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 136901614297257) (lf 7084369466302363254814) (lf 136901614297257) (lf 136901614297257)) (node (lf 8855446076609772716176) (lf 116009483894820) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 87420906365067) (lf 3227913) (lf 7010591500505180471332) (lf 87420906365067)) (node (lf 8560118009301034123428) (lf 1117004870861127756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1581247) (lf 837764092583641132) (lf 1581247) (lf 1581247)) (node (lf 1007709) (lf 6494019600652427411464) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 3178809) (lf 6936804531906789441586) (lf 1220629)) (node (lf 16040386703) (lf 8855256889685120040976) (lf 16040386703) (lf 16040386703)) (node (lf 5302181895) (lf 1117002666804314164) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 7010501415318493364236) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1409359877) (lf 16040943823) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 12684894357) (lf 3195253) (lf 12684894357) (lf 12684894357)) (node (lf 65425170178103) (lf 7822257240352062128152) (lf 65425170178103) (lf 65425170178103)) (node (lf 1071971074416623758) (lf 9150593972437638709312) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 7379382255801213173892) (lf 8121147497) (lf 1044931881311469616) (lf 7379382255801213173892)) (node (lf 10847144912192639614982) (lf 878304193461829676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 67624059232307) (lf 8855301933377975222302) (lf 67624059232307) (lf 67624059232307)) (node (lf 1098997070630109380) (lf 950367284923760682) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 26939175854093) (lf 3195157) (lf 6936777503711955402790) (lf 26939175854093)) (node (lf 1053944578930204810) (lf 684626311687372816) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 4362592313) (lf 8264979109117012951084) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 7674674271766769500168) (lf 794719) (lf 794719))) (node (node (lf 14295408773) (lf 3506497) (lf 8560226100085774745656) (lf 14295408773)) (node (lf 62126769446953) (lf 7527172381168909221904) (lf 62126769446953) (lf 62126769446953)) (node (lf 99135164195684672269221896) (lf 9150422830154240180278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 11074183301) (lf 13577312605488242360368) (lf 6936768486617095995412) (lf 11074183301)) (node (lf 105014166282391) (lf 3416479) (lf 105014166282391) (lf 105014166282391)) (node (lf 100617327796375) (lf 7822338305145354944536) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192781) (lf 8265069198701746569292) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 13624270987) (lf 1121530463204868280) (lf 1071960076145508412) (lf 13624270987)) (node (lf 57728185999399) (lf 123158389325876) (lf 57728185999399) (lf 57728185999399)) (node (lf 855787295844221082) (lf 8855392005370522796062) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777815) (lf 6936606350433440595976) (lf 1777815) (lf 1777815))) (node (node (lf 114908697059469) (lf 3178789) (lf 6789203553321033809962) (lf 114908697059469)) (node (lf 95119232770189) (lf 8264852992934283558928) (lf 95119232770189) (lf 95119232770189)) (node (lf 106115288670369) (lf 8265069181109560524844) (lf 106115288670369) (lf 106115288670369)) (node (lf 876647) (lf 720654015100207116) (lf 876647) (lf 876647))) (node (node (lf 12282159239) (lf 3457357) (lf 9002947961154144174142) (lf 12282159239)) (node (lf 106114751766697) (lf 9150539902853831098384) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560226109437932765320) (lf 8855446061760190873654) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 7231970430594467725324) (lf 136905372803301) (lf 136905372803301)))) (node (node (node (lf 7305658333200028598407) (lf 16443662515) (lf 7674728321559367811092) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 878296495538143256) (lf 15100813457) (lf 15100813457)) (node (lf 35737953542185) (lf 7379472335485979164702) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709085573265) (lf 950352988990685192) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 11610988683) (lf 3162371) (lf 8560054952304818077732) (lf 11610988683)) (node (lf 97318121824393) (lf 900827140743299136) (lf 97318121824393) (lf 97318121824393)) (node (lf 12685107373) (lf 819747494782468136) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 828750301493657608) (lf 8120901705) (lf 8120901705))) (node (node (lf 114910844690577) (lf 3326251) (lf 9002947950159027896362) (lf 114910844690577)) (node (lf 11879669903) (lf 7822194185559232315408) (lf 11879669903) (lf 11879669903)) (node (lf 97926681079912863791333380) (lf 927843783054671924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1089999768121016514) (lf 738678309214519308) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 101715631349911) (lf 3473751) (lf 101715631349911) (lf 101715631349911)) (node (lf 133602945163411) (lf 7822176175558769311768) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535388872717) (lf 7600977394952135344186) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 6272631653468280750094) (lf 7449960491) (lf 7449960491))))) (node (node (node (node (lf 1138821) (lf 1080992568731861164) (lf 747685509006147604) (lf 1138821)) (node (lf 1269899) (lf 3211625) (lf 1269899) (lf 1269899)) (node (lf 64325255864357) (lf 1008889885857579032) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 7600977398250670227520) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 110512261111943) (lf 8121147447) (lf 828755800662409258) (lf 110512261111943)) (node (lf 88255274414894044026257412) (lf 1008913529518686238) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 136902151184537) (lf 8855256897381701435422) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728707) (lf 950352990869733412) (lf 1728707) (lf 1728707))) (node (node (lf 9731956871) (lf 3178765) (lf 7231970443788607258660) (lf 9731956871)) (node (lf 8560118009301034107016) (lf 1117005970372755534) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819325111) (lf 1080958476085526572) (lf 12819325111) (lf 12819325111)) (node (lf 679963) (lf 7674611221371986198536) (lf 679963) (lf 679963))) (node (node (lf 29138736029701) (lf 3178813) (lf 7231970451485188653106) (lf 29138736029701)) (node (lf 1071953479747289230) (lf 7527109330774125920272) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 15503843527) (lf 1080976068271767604) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 8781388846397831544844) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 2483134469) (lf 16040911055) (lf 8781388850795878055956) (lf 2483134469)) (node (lf 87971266199692) (lf 3342709) (lf 87971266199692) (lf 87971266199692)) (node (lf 93696104730989123407855638) (lf 7379562404179991855128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 8265060189303468556360) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 7379454317793767399556) (lf 8121032761) (lf 846774597218435122) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 900827139401121836) (lf 100616656707719) (lf 100616656707719)) (node (lf 94902964506261946789871642) (lf 7822320294045380313118) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778329) (lf 1098994318964588586) (lf 778329) (lf 778329))) (node (node (lf 44533509398543) (lf 3375385) (lf 7674692302657953431590) (lf 44533509398543)) (node (lf 26941055131661) (lf 7600743184681767469072) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362575921) (lf 7527136367765052981292) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 7674692286165279014920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1677910023) (lf 3195205) (lf 7674728343549600366652) (lf 1677910023)) (node (lf 11216124835161333661736) (lf 8855337954478412857360) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 128106595147973) (lf 7822284278442500816950) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 6936768482219049484300) (lf 66528037642281) (lf 66528037642281)))) (node (node (node (lf 1105927) (lf 132507192074449) (lf 6936777493816350752788) (lf 1105927)) (node (lf 855771900802187414) (lf 878288798419763216) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9076653869361651826838) (lf 7822347312344609701912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750363153) (lf 8855392030659290234956) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1155085) (lf 1999036) (lf 1098986071956291652) (lf 1155085)) (node (lf 57727649128485) (lf 136352529055796) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222026805) (lf 9150666011339979096094) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023623) (lf 720654014831771656) (lf 2023623) (lf 2023623))) (node (node (lf 97317584773263) (lf 3309861) (lf 9002839863767970807850) (lf 97317584773263)) (node (lf 11611234445) (lf 7084306408210998558736) (lf 11611234445) (lf 11611234445)) (node (lf 869298094524989600) (lf 8855392013067104190508) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 876611) (lf 6936615359831718608908) (lf 876611) (lf 876611))) (node (node (lf 31337759301641) (lf 3440975) (lf 31337759301641) (lf 31337759301641)) (node (lf 8855301943827363070096) (lf 6346391613663047041048) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1663051) (lf 7527136375461634375738) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 9002857861673805905932) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 13745036271621) (lf 66528306159701) (lf 792723705108496420) (lf 13745036271621)) (node (lf 8265006124671624741008) (lf 878307490654584856) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 66524279119913) (lf 8855211861385427648542) (lf 66524279119913) (lf 66524279119913)) (node (lf 114912724066449) (lf 950373879711924232) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 11611021453) (lf 3227907) (lf 6789194542823244169252) (lf 11611021453)) (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 1548461) (lf 1116985074618105896) (lf 1548461) (lf 1548461)) (node (lf 14564368585) (lf 1044923083607834632) (lf 14564368585) (lf 14564368585))) (node (node (lf 7674638256168252850316) (lf 3244337) (lf 9002812845468741419056) (lf 7674638256168252850316)) (node (lf 16040468647) (lf 819734300642934800) (lf 16040468647) (lf 16040468647)) (node (lf 112713432342661) (lf 900825483422728244) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 828750301762093068) (lf 7047258149) (lf 7047258149))) (node (node (lf 101715094446217) (lf 3539291) (lf 101715094446217) (lf 101715094446217)) (node (lf 133053390676114) (lf 6862963498122637312024) (lf 133053390676114) (lf 133053390676114)) (node (lf 12248998395249496195084) (lf 7822347331036307374138) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943819) (lf 6494019603950962294798) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1204359) (lf 1648379043718709350) (lf 828750302298963988) (lf 1204359)) (node (lf 12550660251) (lf 3211631) (lf 12550660251) (lf 12550660251)) (node (lf 64325524299797) (lf 7600878297068635340824) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644899552838074382) (lf 9150503900445091135552) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 92919001325701) (lf 2040055) (lf 1044928582776586282) (lf 92919001325701)) (node (lf 1026915284316102788) (lf 878304193193394216) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1116998273120780440) (lf 7822257243650597011486) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 64327135043605) (lf 950373881590972452) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 13892722831) (lf 3211535) (lf 9002857874867945439268) (lf 13892722831)) (node (lf 58827831861259) (lf 1117009268907638868) (lf 58827831861259) (lf 58827831861259)) (node (lf 1564855) (lf 7379517379178834346028) (lf 1564855) (lf 1564855)) (node (lf 104576584825608356753915930) (lf 7674638242969750470664) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10182981044251920580612) (lf 3211583) (lf 7010609525898806263864) (lf 10182981044251920580612)) (node (lf 1450033) (lf 9150422809263519252496) (lf 1450033) (lf 1450033)) (node (lf 57729259987013) (lf 1080980466318344244) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 6494019602851450667020) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 4630814725) (lf 62129856913457) (lf 6494019607249497178132) (lf 4630814725)) (node (lf 103364831641740) (lf 3408249) (lf 103364831641740) (lf 103364831641740)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843434569) (lf 8265069196502723313736) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 2885804043) (lf 136905641238745) (lf 855785095008075832) (lf 2885804043)) (node (lf 1384489) (lf 1116987273641295907) (lf 1384489) (lf 1384489)) (node (lf 105016045559979) (lf 7600977379558972555294) (lf 105016045559979) (lf 105016045559979)) (node (lf 680007) (lf 936849883133509688) (lf 680007) (lf 680007))) (node (node (lf 44533509398537) (lf 3490073) (lf 7674701309857208188966) (lf 44533509398537)) (node (lf 33538393350181) (lf 6346391609265000529936) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115691421873) (lf 8855301941074556616748) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101264032) (lf 7231979435594699227144) (lf 15101264032) (lf 15101264032))) (node (node (lf 10268893331) (lf 3342661) (lf 8560226102284798001212) (lf 10268893331)) (node (lf 91882494649641645356941328) (lf 8265060158517142978576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 128107132035269) (lf 8855337975369133785142) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 8560081960708442816524) (lf 108807751488355205487820840) (lf 108807751488355205487820840)))) (node (node (node (lf 2617368583) (lf 16175145137) (lf 7010591491709087449108) (lf 2617368583)) (node (lf 10805829785) (lf 900827137522073616) (lf 10805829785) (lf 10805829785)) (node (lf 31339772813337) (lf 9150539907251877609496) (lf 31339772813337) (lf 31339772813337)) (node (lf 101553901350691461164236816) (lf 8855392031758801862734) (lf 101553901350691461164236816) (lf 101553901350691461164236816))) (node (node (lf 42334217707533) (lf 2015422) (lf 6272640672762163413028) (lf 42334217707533)) (node (lf 31339370061833) (lf 1080971125167358006) (lf 31339370061833) (lf 31339370061833)) (node (lf 11658630518499585720364) (lf 7084324435803647606824) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777753) (lf 7674485120582419595272) (lf 1777753) (lf 1777753))) (node (node (lf 97316510998665) (lf 3227943) (lf 8560136020396645777450) (lf 97316510998665)) (node (lf 12685025453) (lf 8855193839290336739344) (lf 12685025453) (lf 12685025453)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 720657313635139596) (lf 1990885) (lf 1990885))) (node (node (lf 10330573011789929414664) (lf 3375445) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 32439284424723) (lf 7526983234382605828120) (lf 32439284424723) (lf 32439284424723)) (node (lf 15772262603) (lf 8855301948771138011194) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 738678309348737038) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 40134926016521) (lf 13724918087124272316468) (lf 855774099891798052) (lf 40134926016521)) (node (lf 417827) (lf 954870333587488792) (lf 417827) (lf 417827)) (node (lf 66524279021593) (lf 864777994169122846) (lf 66524279021593) (lf 66524279021593)) (node (lf 132506252353737) (lf 950356287794053132) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7674638258362913259556) (lf 7527046280383705464964)) (node (lf 101716168319113) (lf 927851487487967304) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356211743) (lf 8855301938875533361192) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 6567779555349635563528) (lf 16711950553) (lf 16711950553))) (node (node (lf 1543675923) (lf 3277107) (lf 7231970450385677025328) (lf 1543675923)) (node (lf 12819194023) (lf 918813493921480720) (lf 12819194023) (lf 12819194023)) (node (lf 8412670172896167502018) (lf 1008911876090232884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908965) (lf 1044923083876270092) (lf 1908965) (lf 1908965))) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 7600833261072361553944) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432139) (lf 8265096210403906191418) (lf 14027432139) (lf 14027432139)) (node (lf 16175161517) (lf 6936768483318561112078) (lf 16175161517) (lf 16175161517)))))))
set_option maxRecDepth 524288 in
private def p38701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee0298791054121f643e835110fa3c5c956896711e24b2c95d44e3932e138a43ec87d1e4a49ec0278ee5080a4b22967c8f912bd4b363ac890314254b2e198927b10fa3c944408f1f0096013c76a8ee506864b2620692a0a58f005c93d52c587fe100477292bf1e994b0e1b282a2a58307d477a52bf809e1e3c151487d90fa3b9402792bf24f5495e92b8f16a57f0d4478b8331255a259c47892bb932e0d9495d8f36a57b1fcc39352bb9102138c78f52b98ae23d12956c881255a3c7a95bc99f0a054ad64ad8a4b12e54ace2b18726a563073c22b487d90fa3c5c1a892a9a5521d743af878f1e9a107c79b84c107ee008c19752a98546005c00c92a907ee1da419752a98546012c0c784c1099608f2932c04b1daa005c4408f1f06863cdc516c4c1251521f6932842725524abc7a684191e5e0c047a4878b255e3d343b988811e3e0a8c00c804b00a60fd476a8f4510ce4a8c34f896711e228b4458887ca55f1e3c43782a300320fd2954c2bf25523cbc1808f490662220478f836506ce3cdc76a92a312ce23c44b988490a6e0eda271c53709c5499615f88811e3e49949548f2f05ce0c047868f490f360aa44ae88f512d24ab695192ab86ce3b52954c411254f0d9479b5265a54e3cbc20c92651e994a9e15f88811e3e0b9c1808f0d1e921e6c154895d11ea25a49518ed5254b012c93d52a3817a0cdc1905265857e220478f878f10de0a8c00c801b00960fd476a80bd066e0c844b488f512ba49941588f0ca4cb0aa43c9879d0ede1fc47a5488186ba4994797927f1dca2204208841925433cdc94fc8d51e994a764ae929b949a25a2440c88105ca4a5e1ae9262926b25e4478892d034122064408f4d126a4a4a929c18307c524d649a8f4111023d343c7835d252e129c25492531e494a5e1ae8f0d126a3d0494b8f1724ca3cbc293842d04f60dc41b78f4b1dbe1e7402f82af12be23e44d08502a5330864267529786ba499479789351e82149c78688811e9a1e3c13d84ab25224a5605e833d09be0c849408996926b22047a689352527235479b4935926a4a4c1b68f16a52722047a6878f06ba0cf4948ced524bf012c151493586ba499426a923324be0d7468848819e1a24d41ae92651e5e22047928427085a3d04926887511ad4a3e2af80530f22160a946c55f00a61e442c2528b8fea0cba49ad27f1dca0d7449a869f251524d649a8f0ca5173d14942c0530f220a8a49ac93505fa3d243cd835d24ca3cbc45a82bf04f64a243b98a2d110924d693f8ee506ba499479792611e8a1de434f92851e9222d4945888491ff23fc49a528b859e1e6c13d8a2d251323c4943c95b05514a161ae92838f0a0a72940ca4b12cd220613d927f1dca0d749328f2f030621b421583e712f223c4516928124c23d143bc869f11662202940c35d24ca3cbc215827b10da49fc772818307ce25ec47a895d057e0bf47a4879b055149fe1ae927d809e49ee3c582a2a4f3257493bca4d12f549d60b18ef4a4e708cc79b52719daa08b477a526f80160f9a936d209047924764fc891ca4d71bdc3595251a4a2259a934c91b147226e2928c8f124a1499e43783f6a4cb0be4931c78b053949860298791053d497e2a38ef4a4bb28e44a9525b8ff6034c1975259830e21bc26083f6a4af130479b52558f1e494e43783f700320a8a104cee51cee3c14915842108123d34792886f09820fdc011818b04120cba928c91701cd493e47c8a0d0eb1493625e924b87e20fcc00c875f0545492637a873ca48f09f402f82aaa48b1b3446d5243924649065288942a47f1e0c3f0523d843213cc268523b8d8e251c52189eca473147c24f523799ae2f540838e64a45f21bc449522b9e0a3cdc20d8ee497632ec4917922b0c9618d45e34bb1a46e48ac5db8639176148de91b8e390c76390291bc6530c8e38ca91ad235235614ac8d152358a5e14d48d952339e6e14d47975231842a08641fb522f8cb219343208e50a45b2e1c60d807d1b1d48ae5dd8bc10c7e2eba914c05b0f360aaa913d2090052061c11b52259c2a312c2388d8e861b0c5418687850fc1488e3bf87e0a443032c0678726a43f09bc3378740a43b1fc42b186070ede20cc2f44a458e76241e3648726920b29145238905120e271c49f85b10d86078a90dca2b138d1fae37e86810e79045608a92128fd31fac3ad87e8a4331bfc39f52178cc648562ee862aa427084c12a50df84f609e413e90dea423170c2db86dc8bab1e6c15645cf8baa1b2c2e7520f8abe1ab43c68586a41b1dcc45887c2a4171fdc3935209842a085c01452078e0a081a3e3ca4f13c11f163e387450f8917d62ec85f4a40b179431852038dfa199c39d52018b221774330862aa3ff0cac27884d0a3fb164431751fb8ce61cea8fcc4f7047d47de0f291f59286294449b42098ff61c9a0ffc2090d9e07fa262c4c523e7034419751f1900220443b751ef9006204c3b751ed843e095a8f5c45b09f647a61ed8436a3cf1b5c36691e5815617428f1c3db09ae10928f0cad70edd477e27f91d88e17080410180a509391ade34986b70e161a928eec21304ad476e8ee91db1b7a117c6c151dd9886309422d8c1aa3b711c42328d66a3b306f412240c5818a032439351d7809e0a8a8eac27d09560c8a8e9c18707e93e4613c82929da73e4401b80311da53e467c8802d1e05) (ReplayFast.packedGroup 6 0x25a447a895d054e002c000896711e2263c496926f1e4a0c543c28f2f09c63c7c2968483116622b47a6886f1282224a980cf0d0f3a3d2c3c987530e9e1d140bf8881062a1e14797832b1e2e09f43a682bf09c63c7c980802b0096014c0278ed525ea3d1477280bd072249bc1928f411e4a259c296842d11e225cc4c789b5076e120c41d88ad061a16742b8869d0d3e48bc7a6530182fe220418a878505454bfe7a592c787223b7a910d221258d49be1958f0d1e2e09f43a6817f057e138c3a787510f360c947a4896912d60c0447a88f91e5e25744be926ea4430cac7868f1704fa05fc15f84e324423c9497e896912d623d447c895d12fa4bfc3a8879b1e920c04797926f885649bc15352ff865622049108f2525fa25a447a8a1f12ba3c3478b827d02fe0afc78f82a9248e10ac2188edf1e5e3d0418083911e923d2c41f87ef103d4bf61958f1704fa4ab425692a6a4434bf41b28f3702fe02e4011832b1e1a3c5c15f8e7706ce3b541a6924724423b7a1a6c17f06563c5c13e874d057e220478f895b12ba23c447a897312d24ab419284a709561fbc1f88f411e9610f41c88f2f1dbe14cc1a652fd86ca3cdc05c832b11023c3478b827d0e9a05fc15f8f1f0e9e1e743cd83251e963d244b38969060223c447a8f2f12e6267c29983b506ce3b540978edf07223d04255842d0a054bee3f78f4aa5f3259c929c8f1132e137a477c8ef002515062a08ef4869b04bc1da432b86a20cac797874d02fe0afc27188811e3e0d3417587851e1a0a8c02592f5070a3d0429692651a22256c47887f5132e494c97bc74d09c6129c27684e11e6d4bd676a874d09c6220478f8edf02ea04bc5b1434d86a20cac3a6817f09c6220478f8f49062a0e0c7a5883f06994bce13d842b07c94bbe932805f1e824bbc15552a991e6004a195c32b094e0d443c592a8a4a7005c197434f90de3d32195c35102fe0c047a488811e3e0cac7a5883f0e9a138c1a6c8651a2d0cae1a68f2502fe0c047a482e71e1a1e6c13d874d057e138c4408f1f07123b7c02f82ab12b623c44cb83871e820cac68784c11e6e14a4270432b9dbe138c4408f1f069e0cac76a8175025e2de21a6c17f057e0b9c78683011e921e6c1a688f112b64bc2264c2511de90d360bf82e71e1a494c2188f41069a4a943a684e324f6343c02784bf099208f21a6c9970e9a138c1a684e51e6d494e979817f05ce3c3413d84e307ca494c4368ee51e9a013c3c7835105454bce0bf82bf05ce3c341808f490f3625ec47a895d25e309ec15482ab0862017c7a083851dbd1d363c5833111023c7c3a68f3706864a42977c79d070e3d2a932c27b085a0aa4153879d00be3d2c1c48ede8e9b0cc43a6802b05451d363a68e799daa39d61188ef49ab31a7434f8f4513ef157c4dcc60f0b0d250634e81a0926b156c3bc869f0ae51d3619891d71dca4a7c19888811e3e0cdc78b87f50e9a0a8a441c6030e4d1d364408f1f066e3c5c19884e3002e014c932832f1e8a3c94253869f04fe21b40c1893507d105fe96492db1e6e35647a6874d25da0064015804b1daa014c7a2804f02fe3b920c0ca4b12f105fe34f87791e5e138c4408f1f1cf239d40bf84e709ca14a42538f41030228d40c18f2510d710f41f8418190ce21b4792843d07e905fe34f87790ab6266447c8931137228c40d081a30ae215cc441817f03021bc42f885ed10d61c7c4fb81e5121324244a04a359106068447f8a34a5db1e2c15052e9871a3d02960d2c109491d3696d8f371ab23d344408f1f0a664b7476a92e90e8e1d343bc8f4524c20d4478b80bd064a259c47889971e6e138c27352e98f164ba415052eb8abe161a974c8811e3e4b6c79b85331ab23d342718053009e3d14772869f09ce266447c8a3111662212973c06d0db94b963cf87e4a5c722cc43f52e193764b7e5118a32a5bb012c1b3829aa5b71e2c1b2829c9ab335641a892c4a5ab2464965ca4d12e94b163c7829c9ab31e3c14e8f170f1e0d9479b8d59094e12b4792926700320a826acc3671daa0d9479b8f1704fa138c4408f1f0a6e4a52271d2cb09c6129c6ac92c50f160a8400c92d51e9a499c1a883651e4a3c5c2568f36a5ab35643c582a1009e3b94962841f254d49469288324a58b498c6acd2cb09c6129c96a8d591e5e4b1479292551e9a106496d4d59a5aa4b2c27184a71ab21e3c1518019009e499c7728f25080a4a4a954c2a3002e4a2a6accf4d2552356479252a9a5aa103493e8ee49ab34b5496584e3094e492c6ac92a925b73b94027818705461d7c1fb4d59a5aa123c1808f491e2e49ec7a688811e3e39dc0258053009e3b547a28ee50d6a0cdc34f88b11ab14b5696584e306a23c5c96a8f2525b63cbc95384a709563d0421e83f307e221bc0c38f4d083e3b9296dd2d51e4a4b2c27184a706ca3cdc208841325b33b947a692d7830e499a96ad2cb06a2138c78b84ad09ee3cda969cf17057e0b9c1808f0d1e921e6c154929d06494b46525895aa59709ec13e827f1e1a3c5c79292cb05ce3cbc968834d1e6e10442098ee51e9a061c1959266a5a309ec78692cb05ce3cbc13f8f2504fa3c5c9548ee5009e061c151875f0f1e0fdc7a684c108263cda965c27d1e2e21f63c583510539138e43e84e325930cc493144e390fa220478f878b053a0d941a88f371e2e4ab44b388f109c5)) (q (ReplayFast.packedGroup 6 0x60c15e8f2f1dca0054460920f101e1f8a440c0031e0a1d36201840b254115064a780031e0a00dc13c87771f220a5c16b82db1e3e3cbc1af817e865701b415e431f80a2483a0bfc0031e0a3cdc9158403083a3c947a6843f00af21bc8e9400391023c7c0bf82bf0e9a0cac78b827d00060b9c1758f2f1e92015c2a08f370a660c7c7a084ab255a259c4788973076e0ed441f8f4b06ce3b540978753871e3b7a18fc0572556220478f817f00060b9c79785411e6e14cc1758f4906563c5c3a682bf017a0c7c001832b1e2e09f43a683250fde0e347a5454186ca015a271c8b71e5d015e001832b1e2e015c3f78f4b0f160a8c025838f25e913264818a36869b231c36688ce80af05fc00182e71e5e220478f80571e8214b41958f1705d63d2413e874d057e138c1588d0d08523c9492584a706460c7e4b388f112e61d5a02bc0571e6e05fc00182e71e5e220478f85390e9a138c2a08d10801f0c94007875880af220478f817f00060b9c797853309aa0cac78b874d09c6344402b8f25095a343c28384cc80af220478f817f00060b9c797853306563c5c13e874d09c6015c7a084ab25f20c8a02bc74d09c64b1a001c8811e3e0c7c00187531e6e13242948f41087a015c28c924a80af0d9c3a98f3711023c7c2648ef50a523d040bf82bf0e9a0cac78b8f0d063e0c047a4879b069a4c044788973244209f476a80bd064a25a447a895d143e0aac92380571dbe09444a08f4b107e0ee4410812b0c2604a24a0cf0d02fe0c7c1808f490f360afc1958f17110209f43a6834d1daa02f4192896911ea25749238edf1e3e1d4c79b84c90a522aa2264c7531e6e05fc15f874d06563c5c7868881063e0c047a4879b069a4c0447889731e3e0ed41db883f1e9625041b38ed5025e132476f8aa987223d024a0c17f063e0c047a482bf0e9a0cac78b8f0d0f360d3498088f1132e000c2718d1109124bdc925475382fe0afc3a6832b1e2e3c34440831f06023d243cd834d260223c44b98f1f06ca1d4c3abc849076d1d4e001831f0ea610f49264753863e0cac440874d09c60d3478b827d02fe3c7c7a08393072a3bd43a992d3017a08c476a475389fe319c415811b1a2e0ecc5b1434d91021d342718f1f069a4a8c7a087530a6234423a9c4e3063e000c1a6874d02fe0c047a484950912346495788b11e990d361958f170fde3d2c3ab80031e1a05fc18f83011e921e6c13e82bf06ca0d9c79b8ed5017a13247a083911dbe017c923895d069a23d40be818711e64ae2264c32b11023c5c13e84e31e3e12ac294929480073c340bf831f06023d243cd832b1e2e09f415f8f25000625a447a895d0552491c2188edf1e822aa47928f0d02fe0afc1958f1704fa220418f83011e921e6c001896911ea257415484311e82491c76f82ab00ae287c4b388f112e648843a68f1f07223d2c41f83b9104204ac30984c90251000e786817f063e0c047a4879b06563c5c13e874d057e138c97e8753095a12cc79b8f412522256c478892d25460c94001800d017a3b54025823305463b943c8878f034225047a252a386563c5c3f78f4b0f164c0a948cf0d02fe0c7c1808f490f360cac78b827d0e9a0afc155924700123b7c1928aa987224bea3a9c27d06460c843aa8009001a0aac93c83e8863f0cac4408f0d1e2e09f40bf82bf1e5e0c543c28753063e3c9421582a912ba23d44b4897b25fa0cac78b827d0e9a138c8eb8ee503060f9c3aa8325017a4a4218fc7531e5e0cac7868f1704fa05fc15f831f1e8210b4154895d11ea25a455492ad09564a9a554c17f057e3cbc786831f1e8210b427188811e3e14b41958f1704fa1d4c154895b11e2263c24188ad0e9a25cc1db883b12ba23d44b489b5062a1e1455482a3072a00ac0258053009e1e7c76a8f451dca0c3405e92a30b3a0c94253874724aa15c44a0c69f1e990c7e0bf8881062a1e1418f894126070a8c1c8804b25e94b1e9638d1092833d2c4408f1f06563cbc0bf89410e9a0afc78b8f0d0ea61fbc98088f112e649ba980c27d12b6259c15592d580120c92963c50b0a0e492a4a0c8810a723c7a18fc7531e5e0cac4408f0d1e2e09f43a6817f057e3c7c18f8f4b0fde25041558009064a259c478897326063d2c0bf88810e9a0afc78f926f90860eda4a0c32b1e2e3d2c3f7827d0e9a257447a896912810c7e4408f2f09c63c7c18f83911dbe0d941b38f371daa05d4299812f0a162dea18fc32b1e2e09f498092ad258e0c7c93752c782fe0cac4408f1704fa4c0495684a707e2061c7728f2f0e9a0afc78f836506ce3cdc76a80350a664b1c1da92d501c124665268918a58f220478f812f258d4c060bf875306563c3478b82bf12d223d44ae9247258d1d4e4408f2f1e3e1d3c980926f12ce23c44b98753260714cc95352b9802600d4772526f86563c5c13e874d1283250419247539e5e3c343a9842d1e8205fc980879d1e9622043a682bf1e3e0ed41c88edf025e4aaa3a9d30106563c5c3a98941817a4aaa3a9c17f26020a64786879d1e961e4c3a9874f0e8a3cbc910832b11023c5c13e874d057e138c78f926f064a3c944b3896911e223d44b9898f136a2574153800100ae017c76f83911e8214b44a083b709061204772883b115a074c0c381b1061a00a434e859d0abe4ae24a0cf0d0656220478b827d02fe0afc3a6874f064a) (q (ReplayFast.packedGroup 6 0x3d34772877b0076108414b895112aa29345118a17126606840ce869d0d3e074c7a2849f0936161445682bf060e0bb42ce8f491e1a4b1e3cd87c2a573000c782800f25563c5c19c8f37255b0cec73c52ab866239dc92d83491e6e1fd426287268693000c782834506923b52953c34506723b5478b8349818e1fd41a452a380be0aba950c4ab06460c843a78009055d356634f8f450f1200646ac434986920cba94ac595005126e643380031e0a09e43bd803b052e25545118a3310fd1d5e05e80e68a83219c3b2875f00063c143bd84e990be1f8c456887e8733156c34f8570801f3c7c0018f05001e0b0478682bf087e0b5c7a487a5057a01ac036801f1cee0fd43af88710dba230c25087050fcd003e78f80031e0a09e42a0843f0732129c9508f17066613a44dc92a3057a3cdc17a92211e924a54433886f1e9a1d5c4a78a4b12ce28243ff800f017e1d4c7a5475780063c1413c82910eae0a4a94ac0031e0a0ccc13c91d3252a3b947a5803b071e0a4c76f894f017e292c4b383209373000c78287650f521e947a58f490eee4a52274c4a700d226e476f886f09d23d32950cf1f0a820e640018f0507060dfc2608f4b1e823cdc19f884325414a560018f0504f20ccc3f7832312d628e44a982930076474c77249b9887e007c1fa44e980063c143bd8279066602fc190896b1472254c274829105263cdc3abc42113710e662a0843f252a0e643ab52958a8210fc3b283f2946f02fc51b47579e3e150421f80031e0a09e415e82f51e921ddc94a8f1706660fcc1f8886710de062c0c481871e9a3b9401d8421051e253c4a88a4b149a259c5048975001e3d2c1c6838f1e82097476f80bf0ffe1d5c27e84fb18f5003e3f78795001d4a8e0018f05066613a44a78a4b12ce28dc05f8edf071e0e2c7a58f4123ab1fbc8ea52959e923c7c2a09295087e000c782838306fe3d2c7a0883f25463cdc19f92a0a5470fcc3b48355065d4a86274852912a24b2c1db5295887e008c1f84a3780063c1419f8279064a1ffc3f784ab25d23d2a2a0cf1f00063c1413c85411496253c2748f37145a488451b8292a523061c0018f0504f2474c1fb8427094e13041538f1712ba4a6c190522180063c14687c77b253d28b60018f0506620d041998ed51e2e031c5164aa980063c1451bc03b137300dc77282331da913a60018f0509aa0cfc2db8f4d10de13a40018f0504f239dc3c388f9051e0a4c915877d0eee474c7a28f490886157c02886ad2422161247cc78700063c14015803f007600dc7a28ee51daa157c35689b88b6f09e43bd841d052115067868f1f0b6e259c4ad80031e0a09e42138541054e1d3c3ce800900be3d2c76f8a37064a23e251bc0031e0a0ccc47cc3891e2d16de7868f1f00063c142db83f107ea21bc7a688f900063c143bd84a704f223d478b84c709823d0479b8529083a23c414848f592ce256c19183210e9e002415545b792ce3c7c0018f0504f20064013817d0316061c772803b0b6e23d41f9875f10de3d343bd8421052a2554511893300063c14210803b1cee068434e869f143f3d144a0c8830b0d240e0018f0506620ccc1978f1691eb000c78288f511f30cfc199925691eb129c0018f051dca00ec13c83231e2e131c2608f411e6e48ac29488f1051d16de0018f05030e3b9401d896712b63c3478f82790e8e1d3c155800900be3b7c2db84a70ffe3c5c26384c11e823cdc915833f0a520a54478c953117728e4407c99909bd1ffe13c8333064116de0c38ee500463c7c1f9887110de3d340018f050842000c782803b04f21d1c14a8953147226643f685b71e2e1fbc7a5839111bd16de1c2832f1e820cc41aa8f370a52139a2a0c0031e0a09e4213843f1e1a0b041544319817a000c78280371e8209e44a78319064a0c843a384a7095612cc7c88f371e4a0afc1af8f1f05ae0b4c1608f491e5e3c343d2843f057a0e6600f83f08633253c0018f05006e3d0413c8e7712d623e44be83191e1a0e6414b828f0e921dc43bd87770efa0afc16082c31e9a3d247a28f1f1e5e230442f835f0fd21f8c79b85b70b861d943d084ab0dba13a4792843107c913a6220818907e90e664b588f912fa0c64786896911ea25744a780031e0a00dc1cc8f4083f31e0c24e84a50882110c0fc844fa4221b743d187e68733000c782827907323d342278f910e8a0aa421384311e4a21bc8e983f309e248aa227c78700063c1473b82bf05820b0c1638f1f1e5e3d2442f835f11823cdc91587e30fd2100c3b287a30f423c948e9889308821bdc36e439980063c143bd841d1f223cdc160835f1e3d0c664a7831900063c1401b8f411cee15047a487a5101e3c9422788bb1f220afc1cc87ff1e9a105c20e84211e5e3cdc772843f030e0af48e983f100d601b443884e90dba230c24e47ff857e21bc40687fe917f230479747ff8efe1f8c3f288bf0b9a15848f743998f061e940018f051cee1ffc7a68417083a10847978f371dca10fc1af82bd23a601a4035887107324844463c8510fc922ee0018f050ef61df47a68f450fff21bc2af91ee889f1e940018f0504f239dc14b828f0ee21dec3be82bf1e9a3d14437855f0ede1ffc3f187e511764844227806b0579203e2a08f490f4a253c0018f05006e09e42598881052e0a3c3a487710ef61df415f83e507d23d347a284270852) (ReplayFast.packedGroup 6 0x1d143a7829109d21aaa6acc27912b625745258a4d129e25a414887470d55287e0018f0505860cc413c8f41085a0d7c79b840f1462292c4a785b78b6e0a3c47c8f4c9337288c4cd493186c23b52355c0bf0649113e3ce9300888748cc27043ef91461c0c3ef88ca864f09e416182a883f3000c782836b06da3c347a082c324c9003e00783ef03f108d63c388d683f3287c193843f1e1a10f47a0823507da110c2208427001e07e42278d591e2d1506525894f0529113e0018f051dca00ec9158f3704f239dc19c8a311496253c14b89310ef63d242278f4c83f3287c79b823500063c1473b85411e8a495c78b83391cee003c11a8a1f0a823d1492b8f17064e10fc786843d1e823cdc21380031e0a09e45188a4b129e1aac8ea89310ef63d247a6830703f11aae00186ab1e09495e02884cb1106483c46b51d5943e3cdc0018f0504f239dc14b82931262107415f8f491e9a07e646081f88a83287c79b8327087e3c3421e8f41046a0fb4213800f00063c1413c85650efa00fc9438f17067215044a78a4b1463256c4b392a08a833cdc0018f0504f20a5c1498931083a0afc7a48f4d1182217c3bf85409283000c782833904f247544a083208f471d3c15746ab806e49c22a0c8930fc61fa435587a30b99113e3c0844e89d34a044a74327846a0864193434f90de0fd2193c4e9046a003c0018f051cee0c9c2f5888313723d1476a877d007e150448b834e937b27e44de491780063c1419d834524ad0d3e25380031e0a09e4073891b122e28e4525895312ce0a5c1a78f3709820c8478b4541817a02ec78b836f1dbd0c9e11a84a7001e0c9c198835f06960d842688f171daa1504944434f80063c1420e834f07e915060018f05006e003c2a1896b1472254c51889311e923bd4007830709d2000c1fa849b10de07d47a6922b0a810c9e1939287846a131c0078d5986e2238246ed2d1129d0c9e11a80031e0a3c5c193833909e63cda193c32700563c5c11a84a7001e23742688d59250e4ae64a78a4b12ce4a260018f0504f20dec97d8322a50f13a44988f490efe205c3b483f49ab3000c782827910be21547a48f4b12621fbc4a78a4b12ce0c8a46ec4e9046a2374007432789d208d4007832711bb12f41fa875f0ed221c440b885511b924c60018f050eee09e46ac4327801e08d478b9287094e4a2476a832700063c149438f371e2e0ce4007823509a2150c9448ed5006e02e427484a71dea4ae40ab80d50bce24c440b52b980063c1413c83d7057e0c1c7a483210eee25ac92e8292a51339dc06252879e2e003c9438ed524ea03fa943ca1f046a129c0078e77064e4a1c95e8816a50f13a4498c75f07e90c9e05e80031e0a00dc79b833904f2217c42a88070ffa3d247a589310fde0c9c4b58a3912a6356614b829302fe356250fc4f3046913a611a80031e0a008c00c818b030e13a450f8f37098248869568f16943f0cc400780031e0a39dc26a83451daa26e407f8163047126e630387269263000c7828e770efa1ddc7a28f491106217c40b44e980063c140c38ee5007608d40c5817d004e006425382791cee26e479b922b09d23d343c384e5133228e44a98931052e06843be869d143d13a60018f05007609e43bd829712aa288c49984e9034148464a98a39133213924dcc0031e0a061c772803b046a129c007922109823c5c4dc8421253d35661638f0c9373000c7828279052e253c525896706460c843f78941817e3d2c1be8ede89d339dc34e869f1e8a1e244a044e785da0af2227c3071182113a1f7c54f1de908d695c800f00063c141f785250a92153c79b84e91e920c1c11a84410886122c4dc8f4d083a139a4dcc86f24ce48c40c3823889cf000c78282791cee1dec27389991472254c14b885f007e1fa49088f44846b000c78283f307e2219c437817d0316061c7a68ee5245608d43bd803b1ab228d2274c00f07de152495c800309d20fcc1f8886f030e3d34772922b116226e2274c0031e0a1ddc95c8427087e3c343cd82c709d2253c525928689d3000c7828279052213a4149528780063c1413c928687df4ae40018f0504f24b4c213843f1e1a0fbc27492f91e921ddc3cd82c705264a244a752f9a5a6110c220800f1cee0c1c97c8f4d10de499c4608781030e113e44984a50df6113c35852f987de000c782841d08423cdc97bcee525eb08bc77a52e9817a0382274c0031e0a00ec01b8ee51daa061c11992671e6e10747a643efa5a610fc78684430882109c95c800f00063c1413c8e7707de0fdc933875f0eda3d343bd84e9052e0a44015803f007600dc1638f451dca3b547a49211044e160c302872689d3000c7828279129e292c4ad92e912aa288c51980031e0a1dec43387650ebe0c1c27443efa5a610fc786843d1e82110c22084272572003c0018f0504f20064013817d0316061c1f78ee500764bd47a692f725f21a740d089331446255414b828f0eee488415f8f49047a08e442f836102c60f5a97cc0031e0a224c460848f1e920b1c66c8cf109ee14ac79b52f780063c1413c87710f020a5c7a4894f0f360b1c94452f580063c1401d82790ef60a5c4a789551496288c4ad893303421a7434f8f4525ea1e0c97452f580063c1413c8e770b0a4844974cf490f360b1c15452d3a572003c0018f0504f20fcc1f8875f0eda21bc00c817d030e)))) (q (q (ReplayFast.packedGroup 6 0xe0476f846b0ea7150476a446b869235640078f2f00063c1418c8f1f05a611aa2a0c7f5018e0d5c19744c1801e3cbc18c8f1f0a5a0d246ac80031e0a0b4c1998451129e25445258a4d12ce25d41db83b509820e3c76f8a37025e39e479b44c19e3e210c7a5446b868204bc22883b508874b2c4a84349801e3cbc0018f0506323c7c25383491e8214b42358f1709823cdc207833f11e2110a193c42d0f3a0c9a235c00f1e5e0c6478f84a700063c141698279066611ac2798f370886253c525896711ea0c8478680bf0ea511ae1a48f4106323c7c0018f050666003c797852d094e0b4c13c8f4b0fde0c8c4b48a4d12ea49ba228c00f1e5e000c78283191e3e0b4c4c74443801e3cbc0018f0506323c7c169840f0b6d0d2625384c7097a003c79780031e0a3cdc20783191e3e3c5c199853305a623c42db4319801e3cbc0018f0506320d242078d59097a3cda1a4c0031e0a114476a803706920c64007827908d6129c25e8917051e254c51c899908863cda235c46b1e6e26441a485b7129e292c40785411e2d203e1b6831881a30344393446b8632000c78284511daa00dc1a4800f1e5e09e41b688d51e2e3d3419d88b3051e253c4aa8a4b1446259c51980031e0a114476a831906da3c5c19d877b10fe1d54235445188a2203c4c889a2901f0c641b68f17101e268e73a8f36901f0d242288d590b6e253c525854192ce0c64241c37b25f611ae0018f0504f20de419280bf1dbd114618c84c71e2e000c78284bd1e6e0ce4253800f1e5e103c1a492b90b6d0d2618c800f1e5e000c78282c306e63c3218cc34908a2245c76a80031e0a39dc10c8e751e6e0ce478b89b924ea0d2422889171daa0c640078f2f00063c1413c84c1018e3cdc07f840f005601347a2877d06d607e4786895b05861502228c00f1e5e000c782845108d6103c2418f3688d7114418c846b078e3362235c34908d6109c22884a71e82003c79780031e0a09e41618f0d06ea3b7c1b58f17017e138c19089a3144625b2271c5250a0512061b589411e2d11ae228834908d60afc29284a70902263c4a984eb1472203c79b4481801e3cbc00184811e0911ae228831908d6003c79780031e0a120466c446b801e3cbc0018f051cee0b0c16d8f0d1e921e9415e83cd003e01b403583f50ebe21c43f287e30e061b72228c31908d611440078f2f00063c142408d111a1a118c66c445188d63d0418c800f1e5e000c782852f19be0b0c2288f0c88d70d24253800f1e5e000c78282791cee0afc2358f1709c63c3447a8a4b129e263c20a8417081e3b947a68f371552130c149877d1e8a0144441920e931f000c78282790b6e0a3c5548f3689c70afc2358f170692129c0078f2f00063c1413c82f11e921ddc15883771e961fbc191896b1472254c1488481882a105c77280571e99114622888de88d70d247a08319001e3cbc0018f0509823cdc20785271a210d267a08319001e3cbc6ac8349057e11ac79b8527132216dc4a78a4b12b60f1c69384ab03f23c5a235c46b1ab20d247a0800f0632120479744838a9a3bd2240c52f078e3442235c0031e0a0d240078f4108d60c4c1b5922088d70afc6ac800f1e5e000c78282f11e1a10b44c7846b1e6e14bc915848288d7003c797842d1ab2000c7828279132216dc4a78a4b12b628c49328f16869311ac7a08319001e3cbc0018f0504f20d2416191d51e1a3c5c1ba8edf017e120479b8527132212ac5fb832108d225a452692b68903003c79780031e0a0b0c78682db1e921e9492b885f0efe1f9438188d5119221c422883f286933d0418c80031e0a0d2478b84811e6e4ab418c800f1e5e3bd42a6852f19bd12064c884ab19b90d267a0848106923cdc6ac800f1e5e3bd42a6852f19e112066ac831919b111ae6ac8f4109023cdc4c884e308d63c5c51791d5801e3cbc0018f0505860dac786446b9322003c79785270632000c78282791cee12ac66e82c305b63c347a487a506ea3b7c05f832112d229344cf846b084e140a235ccdd1a360af4235801f00da01ac69983f90e0e21c436e44e3878e120479b8991001e3cbc7a085271ab20c6469384ab1e2e138c15f8a2f8b6e253c525895b23a9138e0078f2f0632138c4c8c003254e3c12271c52700063c1466f8d27058612ac786836b1e2d12067a08319001e3cbc0018f0509023c3427182bf05b63d2442f877f0f4a1f944c8854d04ce0f5a4c8c1ff240e061c0e283f089c7003c79784811e1a14bc0e98d5900063c1491989931322288c5268955145e138c2a681ff030e4b5c1fb8f4d10ce1dec97144e3801e35642718707250e0bc4678528780063c1413c8f49119e1ddc47c829489c7356492b8f4909c6360a92bc85f0efe1e9417887e2a467003c797852f090e48ae459929e8903074c6ac800f1e5e000c78282c3085a12044c7c279131e264c5258a2312b6255415482a70e8a000414a44818a5e12028eac00f03f23cba271c00f09c535660078f2f00063c1420a841725b1113e3f7844e943f3d2c76f89318fde1aaa18cca1f1e1a0dd476f834b1e2e02fc50f8f0d06be3cdc1b983188b6f000c78282790b6d0c6619880031e0a09e47a084ab0642259c52583191261287e1a58f170662003c79780031e0a0b0c50f83791dbe02fc02f84e9082a105c2078ee51e9a3cdc437929089d3017c13c8d590556) (q (ReplayFast.packedGroup 6 0x3b52036c0071e82003c79280031e0a09e40fc8f4d08161dec436806d094e12cc78b836f06d60dc476f8f0d1e96017c218879d055e256c4ae8a4b149a253c4bd83e7000a4aac14b406d801e3c940fc8f4d10da000c782877b0816001c7a082791cee082478b82851e1a0ddc1ba83191e963b7c05f832912d628e44be8a0d07ca0fa4213842900223cbc3ac87930f2a139c7a4925700da01ac45e88c30db90a161048f17001e3c940fc8f4d10da000c782840b000e3d0413c843107ca25fc511896112da0a2c76f837d1e961fbc3ce8284851702fc02f87a3065108260078f2503f23d3443680031e0a102c0038f4104f20dbc1b583711dbe3c347a5843100be1e741f29279055d07e60038f41001e3c940018f0504f2082414587710e8a1df43bb8f451e92217c0fc836f06d60d2c3fa8edf1e1a205c218805f0c1e23541578ed51e6e256c1a284a9080614ac92941f984120a2c0038f41001e3c940018f051e2e12cc0fc8edf06ea3c341e6843112d628e414443cd800e3d040078f2509660f32144c7490e8a09e44af897d05520a241f241f9800e3d040078f251e2e12cc23580031e0a082414587771e9209e408080bf073a0ca492b896b12d2230451c8a4d1e5e257c4cf81f888d708241458745000e3d040078f2500063c1413c837106ee0df478b8f0d1dbe12cc218805f017e0abc94e83288413001c7a0800f1e4a000c78282790e9e0c64786843104123d2c1b8837d1e2e3b7c259805f055e25745268969079b25049494209801e3c940038f41041212a4949420980063c1413c83191e1a1d3c0078f25000e3d0421887ef1e2e0dbc76f805f055e2574526897b06961d541f2840304124bd479b431986d60ddc97d8f168517001c7a0800f1e4a0a2c3c98319084e10c42148f0d1e5e0ddc1768f4b0f2a3d243c088c10fc60f3423543198f26001c7a0800f1e4a000c782827906323d2c1b8837706fa3c5c7868edf09661e6c02f80bf1e920ca43c0885912d628e44af82a7057e0b0c45f87e286331d440038f41001e3c940018f0504f21e743ca8f0d1e920dac1ba82f11e2e3b7c25980bf065225ac4b48a39149a25f44cf83eb07ca138c0c183fd1dca3cbc46092c083f3001c7a0800f1e4a10a40fc852f1e2e12cc281428b91f20c647a4828b25250d2641e881e8517001c7a0800f1e4a000c782827908060a2c19c8f1706de0dac76f8f0d00be10c416385d511ba0a5218cc8f9000e3d040078f2500063c1413c885f11aa3cdc254840305160ce41a28f171daa0dbc1b58edf1e1a017c21882af12b6257c5258a39129e2684198829524ea138c15f83d68517003c79280031e0a100c0038f41095209e414b894f1496256c4b3832309023c5c786836f08624a8c76f4285855e0024194400780063c1413c8319057e0a2c78b800706660ce419d82871e3e3cdc76a837306f20dec29f8f0d1dbe3d2c16182c700be02fc3f7879d1e5e3d24142832912d628e44af8a0d055e109c235800f1e4a000c78282791e9a0d244368758850b000c782828b1e2e001c1998f1f06320dcc78682c71e920dec7a5879d0fde0de476f80bf00be0cec76a83391e6e0a1c142800f1e4a09e446a8f4d10da0d243ac8a13134a259448082af07be004a1a4c77f1cee15642ad8f450c1e01342c185870b8608cc359428b8632000c782836d06fe3c7c1608f0c800f0c640018f0504f2001c51c896b09063c7c1608f0d071a0e2c50f400786320afc0078f2500063c1413c895312be2834145834906e60de41bd8f0d1dbe3d2c16182c700be1fbc3ce8f2f1e920abc2a18427000e11ac7a6400784f2102c4368007052d11ae460849c86930a2c4be895306320afc0018f051e3e0b4c16082d71e5e3c347a4800f1e4a000c782827906923d34205886d052e001401d803707d23b9476a84ad24e50d2622280031e0a09e446088f9052e0d240bf428b92fa0c640078f2500063c1413c87490ef60a247a6828b1dca060c1f484ad25250d2629e849c8517000c782877b1e9a1df47a2831905161d1c13c8051241e17ac3078ed5017a494218cc00f1e4a000c782827906923c341b9837f071a0e2c78f8f171e963b7c199893112d628e44a98318889f09e44a9895f052600041534349869211ac79b434986923c5c0078f2500063c142018339089d11ae0078f2500063c142358451089f0d2478b80031e0a263c274894f1dbe292c1c8844f1e9511ae1a48f17001e3c940018f0504f20ccc78f837906f63b7c7a587ef0f3a491c4ad895d149629344a78a0b08d623547a6877b10da0a54003c0070eb111ae0078f2500063c14228c40b253d0d260078f2500063c141b683871e3e3d2c3ce92f112b6292c4a7834906820cfc76a8f37097e15021a4c00f1e4a000c78283198e9a263a007c0031e0a09e40078f2f06323c7c16983491ab21304228894f1496256c2358f0d101e3d0447a8f17070a4bbc76f48f5901e3d042358f0d069235642608451129e292c0078f2f00063c1418c8f1f05a6113c27492fe901f11ac78683491ab21304228894f1496259c4ad800f1e5e000c78283191e3e0b4c13c842d24ca0aa41538f170e9e4b52235c46b1e820d246ac84c108a2253c525896700063c1413c837f071a0e2c50f8f1689830c6478f80031e0a0cfc5168f3688d7003c79783191e3e14b41a484c11e2e) (ReplayFast.packedGroup 6 0x23c622c88cc917f20c441a876e917701f42d745038b6e33a437f81d30a06337c44f8875153a2234445852d19ce336446f88db0e761fc440b84f90cc60f34672879f0e6223343a4849b0a4231923d1c6930ea70664352452d913e14b22dbc5030ea514b6443888b0f45140e44f88db0a52140c1318c648a07113c66e8529153a1ccc3a2826904da33a45f48b55036a14b44a18a5113f616dc2818cea8b6f196c19587290b6d14b610887330486041c41c8ce48a5314a4296888189f2203e44f88de8a5b14b463287ff0ea71d4c66f47ff913e144446f452d8ea6337c2278cdd04221cbc44f8875153a22346738cd911b614b41f48be90e0e125c466879f0f5b1fc41e647a391b61d5641288270edd1d4e44f8a9d11b61fc41e6882711da33aa1f4c6e10d2606d40cc824507d21a921eeca5113f5087638383dc822b072c08a410f843a043c12a474988e21d22235c6e70d2611aa3a6ca05135d1d2e13592188e931a4c37381b50332078449b893914a2293c4a189e1048a1c4435247478e061f6446647458dfe170a2eac32d0edd145628a81cd23d9170e138873e8b6f223467345178a2e05fa2c3c1a9034a00a2296c7290a5348646744503904e20941e644f18b22174a274c73309fa084412244e787b61092271c5b309c32784260ca4f1385120e1ed84ba8903290c4f1446b8d4a0784228c9e1149e24e2227c89f0a12237a1f4c9e1149e25121f2c79f11b50f8e44f87c90ede209446d43dd838a080a1e6c88711161dba1ddca0512950e064a18a51134d0d4e2f38726869f1be4464432b8dda1cda149c03f05250c8e37b86b0855f15d4358428b88fa1bcc0f24289810a256c525890a84131eb43d586dc82ff22a446f406d8ee622c43df400d869e21bc013876e800f1eb41954005801e3c940018f0504f201b478f8209000a0d0419f8ed51e6e08cc772803b0812060c003800d052a253c525897907d221b494f400d80da3c7c0018f05000a0cfc6878f36800f39dc0368f1f00063c1400283331e2e0cfc79b83310fea13141a08ed513720b5c7a4877f102e214400388e0800b08240368f1f001e3c940018f0504f205fc14582891e1a00147a482d7131e253c525896712f20abc1f4800d03061ffc1c08ee4855f0a2c0368f1f00063c140028f4905ae263c4a78a4b143a259c1448f0d041209e43aa875106463c5c1c18f4b107e207a002c28b00063c1413c83bb000a1dc43c18297007e3d12002c06d1e3e05fc14583bb000e3d041578f370a520a247868209001e3c940018f0504f20d4c77283cd000a13844cb8a4b12ce0c8c1c0cf1707023b7c0979270800b09e43a3875500090f360368f1f0516001c7a082af1e6e14a410488bb12f90d4e0368f1f02fe0a2c1dd898f07620a2478683531e5e0bd43d28209001e3c940018f0504f200ec0c182970e8a1d1c3a4877b07d23d344bf88c114461f8c5108851103e3d2a1ddc28b000e3d040368f1f055e3cdc294820911e10d4e0038f4100da3c7c1578f370a520a2c104800f1e4a000c782842905a60d4c2db42af851608240368f1f000e3d040078f2500063c141578f2f08520b4c296898f06a7253c525899d0a050abe145820900da3c7c0038f410a620abc6b484f11a210a2e00788811e4905fe0368f1f000e3d04298817e851301b478f80031e0a0b040078f25000e3d04218820904f2263c4a78a4b12b625e4153800b07c505fe104806d1e3e001c7a0800f1e4a000c782827902fe3b7c1448f0d071e0e047a58f170fde0c8c4b48a4d12ea210c1dd428988620b041da897714720a24227417f80da3c7c0038f41001e3c940018f0504f205fc78684310582017c1da92b5054d05fe145817f1e5d0c663bf87e2851701b478f800f1e4a000c78283fd05a60ed4221898e82ff003c79280031e0a0a2c20492f702fd0a2e104806d1e3e003c79280031e0a09e418c8f4b07063c5c05f87ff12d625a451c8a4d12a625f44ba828b1e9a1dec4368005852e00141f4431984f2210c1dd897712e628e4525895312fa287418c8297000a0fa43aa8751103d0c663a28747103d0a2e0368f1f00063c141da83bb057e0b0416b883b10863c347a48f4b0f5223043c087e28413001c0fccf41001e3c942598f1703f20e04036820902ea3c7c0018f051daa0d0476f812f05160afc1698f2f05ae3d243d28f41001e3c942598f1709523cdc25387f506aa1314197801d057a112412e8b3f09fa2da4157c54b1de90a2e0368f1f000e3d040078f2509663c5c0fc83811dbe082476a812f00063c1401b834102ea12a479b827905160a4c4c7877707fa3d24797835505ea2d52145c06d1e3e001c7a0800f1e4a12cc78b81f907023b7c1048ed5025e02ec0018f05006e0d041c18f4b09523cdc4a88953149a28e44ba891b0772039441d883f0bd61fd41aa8f49050b1dfc40b4209800e3d040078f2509663c5c253854083f3001c7a0800f1e4a12cc78b84a91e6e129c0368f1f00063c1413c8f0d08620b040fc8edf07123d2c3ce82a912b6292c4a7875300063c14160800f1e4a0d04228898e83f301b478f80031e0a3c34160800f1e4a001c7a0843109523cdc2598f17094e09e4080805f07360a9c3fc895b12ba292c526894f11e607e44c783dd04123b5401b80bb05261d2c0094209818e0d4c19741f980063c141a08903018e))) (q (ReplayFast.packedGroup 6 0x11fc37686930e5234440cc887b0d4a27845278a3f127222e436281e2a6431ff48ea531f99c2350298ec0eb00514c6e3228d38a63311a40dc846a8e7b19cc39e53178372347298ac875069913062c585f50b5e13044e6531389c216b2988c56510ea1aba915d22b11714c3e34180a704021b642e9530d918a1ec4427530b8e6606d4122530994420792983ca431389252e4038ce48e9b252c3a6853aa60b269c29d53038a46337a4beca3912f94c06462877f25c94bfe451849111994bf64ec8d3aa52329444a192911a3a4bee454851f11bd343e41488db0dae047c68752f98f7601fc2b385b2a5ef14840bf52f581ae17e2978d26f13814bbe34986a2a5c71abc4c78579102d4b6643d846aa5ab01fc0a352d38b1616c2938c6330e663d2c3368679259634d469c8d371382041c2c585d914a249c2965cf4b0cda34d46748d38a583041c69c52b98df2276295bc8a309222322956c89f11914766399888123b14aae69b85671a754a9e9008d3891fb004c4fc88fca54706d40f052a18a32337a94fc6492527202c69b4f1f8c6619143288d391e3e34da948c73323b24a2627c8cdea50f07fc10081c5093949e637587370c6e34e42c889e293cf486c49e49b3940a279a495c9b3125549d60ee92739442249a938c9d30c3149be52889d2a4d70ebc1d68b7283cf140c05a8f1b00f601fc5fd41dd83ce1af40ee526591920d3436988a1113a1dfc39387f30edd494e44f852d244f231443983e299db28844d549d98d2a27624c7c695131d0abe34a82ae99d31eec377807f0b1619042d84ce191ce34fa66fc82b11c128a65158a2899bb1b3c36d88c898cb1c9c3fe880b0bd12fa645087c911892d562bc86ae941b262c46449d9911a1aca4c5c8070ffa287a300c0710ba5140e674860104e233a4300850319da337c4c58cdd04ca09bc1358c6516aa2fa40da84e9128625245288a2b126e2764145807d19c21bf4506498b8a2e262a674d22719d149462ee87269dbf175c3934ce7912222243b74ce3836a11aa300d22724a22fa42818ced0de6494c63281b519be11f43008cdd09d2250c528893703ca33a493286fd19c201f476f8b548c0333a493286f519ce1bf467086c90432494c632925117d206d466f850319da11f4279823904761c9c0c7926b0e5a338c3008740a4d7140c67686f303c224e452789e10d261a8c2b389b919c5499639f8ce8a4a7262c0e6852123b93b7e66f850319da23a476f525199b633a666f850319da23ac6745233a41208da915c7c7147d023604c808d0051489e4c592219152143446f52078422481a907c69524d5481e21b84bb131226565278994a3db1a4c2b386a0a323010407f4f2b94a2261a675c3db2321336e380873e953b20c48ea498b9e56140c67684f5131633a413887410e7e1b3437e870119c22fa446b88db0f0e214c3f88ceb0fd2205c3da867b16aa02d403e8ef693d729444f586c693173cac27a8cdb0a0633b454e88e719d6235c3c387fd134631948ea898b11be08442848cdca3ab2294453876e9347098c4d14f2f91ae1fc43c388169347268c28886db11bd133e27984ce9e573cbc66d850319da337c23388e911d633ac674826f04d609945aa8be9094631940dc86f309fe3d2c67080b500fa0794795893714a2250c28c895b19b93d2e33f8f498dfa1cea4d8c9b313613d1651589d89e5f336c2818ced19be119c47488eb19d633a439f87410dfa1c043428ce1016a2fa42518b5500fa3bba66cc07d03c92836399850319da23a45068cea931706f4399850319da237c27c850923b233744a38a4313163b9466c4f1f90521644786c5dd0c513b9644b846123d113b628484ed0aa93b7e6758e798d0a1d0273bc19903bd175634c872687db144c26784d107da175273ac7a50fc93566075823a9a1f19c43174cf18cf21cea3e7c7cf19cb1ff43b74bf789da235a554c6c303bd28de03e81de9467159c869421b843600a2518c6e90cae1cda4a6c9b3129928be521898a945b27fc510ca431275287e450889d0edd284e27988d6941b1cec31986850cf219b433f8b5519c6339467085d9020e162c30c4a038bba278e4148628938706e428089a0934714448ee43dd87ba250a4d0c6ed0e5e08444a9824490e71a6443945038a06337c4cfc89f0a1e237a4cec77f0fc9264634a86b2931f15d4357497b81f219942ee861092b706f42744931839a24c22dbc6950d5d140e2db8525113e140c54e895b118a232446f88db0f3e25ec46b84f30fe21dfc40b876f01f21a64439843d07e2126c00f80230032099c913497f940a280a4bdc89f0a06256c4bcc8c512db214446d496984de1cfa4b3c7f110a20a124afc18707e1256e281870717d21be467386df11ae13cc66e8cd908e2066447c8c65036a13a44a9d1f503c125060da84e8926309848ee49178a46240e41588e28b6f16dc47c8c64816f165436e40b5816a005405b48f9913e23d629188de87c71f3c1f145b796aa23d45f481b5113e140c46f88db09f216dc4a18a51134e23e446b84d50a761164464834d0e06231e3cf877f118d23d65aa889f0a061c1c46f88db119213e422c849119b606f447a85b7128629444d3853b11f30ecc4158cea8b6f1ccc27482490b6e337247ac4d511ad16de0838ce50a3214a641c88e48a07140c5f4852904d616dc67448f38f62) (q (ReplayFast.packedGroup 6 0x9f4192432184fa0c82194c27d065115be2ad856e8ae3156c2b845738ab615ca353c6930d4d0a4613c8290852f09e414b46198e621862352c6930d491a8634986a084971ccc12542438e66090a124c7330491187e398861e8c3b1cc430e46178e62185a30dc7310c350a5613c8294851f09e41474901940a240247bca3911ed243e51c890e93df29344f74a09949a4aa24dbca4d136d24be526892e92a329344a849cf9456273a494ca2b1251245652189149407290c520471f949e1c7a060ca4f0181273652789cc9307293c4c149a5934a28924fcc9a5143526fe4d289be93bb27e44ee492193f22482488c9f91221226e511889a9327288c4c94933944624ca4f9ca4b13e523be52588ee93eb292c50e489b9476226a3acca0f0eb127ce504875893e328443ac49ef94161d6238fc9f50e3d1b1e4f786c693db27cc363491593da1b1a480c9f10d8d030648a80c08027240400948fb91f6004a47bc8f7002527863cd82ad84f60ab24e9c1bd048b1ccc12249c78dda1cde3978736938b084c12f81c104ad250e39991de92771c1c97f421d89220872191c695064524d601e893487df123c1f748cf8f1e48ba2bfc55f0afd16162af8584831b1a6c0c646b58d2a1ad2358c6950d6117a62b185e88b03157c2c045838abe160a2cdc5610b351f3e0018f04801f003c792473d8dfa1cf23dcc8a510e50ec637e91fa8657099c07980eb022f00a42c381bf04010446053826701f205cc08881170b0e4cdc39292090aee18420f3c50317f20cac0f38d4107623d2c69a86af16d21ee439f87410d9e18cc965866d0cf249c44e08d391a6e31b452887310b16176490989d3020218623dcc6af16d23d2c69a80810de611fc13286b318da24f49388a2b0e76271c36586f519d234ec69c8a031a6e1ede32692f88d5f09bc73c43b197f2079c6a086f30a0634fc3db86af16d20f5c03d83b10f9e1bf439f873b04ca31b40da88ce8d5f09bc3f589690e8234d436686f50c6619bc33d808111b634ec69c8d371032159c398858b0bb2185c97885b283cf2fe428186ff12d21cfc39d8b6904ca18cc03d8c6d0e66079c7a58cf10cda34d469b8d390de2162c2ec81070c32274c52889c1124624dc2d8814505c21aca0f3cbf90a064d1c28186ff12d22da469f83b117f201ec1eb873b0e7e099463681b5119e02d47388d350f723c8437886330d66079c49d893d1182290c5158927138e05142d981070aca34e435786632555233e399863323f6199c69b8d390bb2041c0a2892314a2250c4e982490c3613e440c88e08f9f02d43f48f208d6709949a281e48d471ec41a6447581f208ea195d3110d662fe428186a3268e34f423a8bf90a062da403d8ab5119e34d432b832b1146228444e8d1d03724c8c3948d3b111a1f3a195c8cf1a6a1bb439789e126460cac36189ff1486271449d85b103ba1ec446686f9267634ea4f0cab50e5234ec4ecc6f913b1233e37687030fb2233446788a31a3a06e40f28939149e34444f0875288eb2fe42818b6900f634fc1eb83b10cb6344444f847503ce45ec78d87030b922332351cd3d0a061a8c9a3c4751a211a8e55a93471a7e4d2469a80810d4634ec37c89d9111a228444e87cf8f9e0d32351d3491a6a4cec3515349956a1c0c3ec8683119a233c36b88a1113a172c3c68ce4a68f227c9a093471a6a020432a93230e5234ec37c888d11914d1e38188c91a2221d444692fd1a761ca42355345836a31b298bd31703c14d0e28b8d2711be084427c930aa6231acc9888d3ca68306d40dc8c6d1262347299fc5930db94cf6462887508b211ac99dc1991a214ce601481c724254cde07c8236a66b2ad40c781af034e07840d981b518da098408a893ea667090c38d8618a663164433585d2a65f17642f9532d93fa293c4f086930d4221d4462532b9a3a06e4991c6ed0e5e0794516832aa62311645fc93112645276634a888d13b21abc46281af0f064c964058582a6232fe422c86f91a76344424d819926211a8e39486930dda077449c8a4f13c21a8c2b39292a647344424d92fd2623145c40792f71a4e13e463689a1836a268297ec18f03324bf294fc703235f1f6446247538dda21d44468d3b0d261ca43a9493f821e00a2359c4a50d6524c629089308d6734f435986cd127e2fe42818d351a821eec23f931f11b620a469c863d10a2214c8d7493f9a8234f437b8d3b0e52140c94f8bf88d672fe469e86b3127d2d562c486008d6735043598ce0931f06e421d49878d2a22445aa43e5914e0f92359d3111a76140c688869508fe1bb455a898f11b6238444a88a9114a13e468e81b9264613542798d2707e63b941ed8987216a29441178981147a24dc35981e510ea108c16e88b8a647235c4489320931f1a5455a88291a724c64359898f11ae34dc11788530c6e430a98cc89111121d52988d3110a054b660cc92d8a6231ca494fc47f1a22066443d846b2632291e0da8d1d25ee31b249fcd3d264634ec5fc85031a6a350498f9325112a1a5404087bb08fe1bb44548d1d0372079449e893f145628144e38a47253e22e498885b2a64b140c5fc8d41263e4c9469a532981e606bc11b5327847208ec0d781a726394c9604087bb0dda1cbc46d8819105234e431e858b0b6227044e28a511486274c4ff86170e1a0caa991cbf90a0634d40408d410f76) (ReplayFast.packedGroup 6 0x1f3a351cd350d3a4cdc69b85810ace41ba221c18d0e522fe4376817908b201740f38ef50e6e02a44fe89ff1a6a1f1c9838a210d4a077c43a86c30d4507566a08d3d0e522fe4376873703ce01c40c689fd0f8e4bbc40e8d3713f649bc920805d1496293c636418d8d3a05e402e81e717f22ad40c781d91dea023c04d80a9241234d499b8d370b0228ca0bcc05d0e82017469e92ab02f206346368d41156a430c812931f03aa34ea0bcc1792556350402e81e702560afc8618ef506160bfc18280a921b2420c8568d350f6600ec3da8f9108860efa97fc5d90c3105e602e8d3d255605e40c68c6d266634ec55a90c303aa4092958c71b0c31075608a81af034e00a424f81cd021d06365fc86ed036a430c97f81e082f34ccc69d92ab00ba2ad40c790c302f231b41098115265208dc075849f005207340c6843d04ad05e602e8bf9218600bc0ea818f00e234f402e812b03ce0afc9a18d2702f21cac69b80f91efa05ec07482f9060e246c84192b121b14d0e10c84f3047105e65fc86ed0e6e27ec920805d03ce08441218101079205e2999cd3d25563504526931f8e522fe4376873713fa1f1c91752aba55634f2987c4e10b5d4ac63bb925d1f21292e4fd89fd24de1f1c9778565103a15e469b8d3501f225ec3088a4b02e634e42eb81010c314aae02e81e72186123c68e8d11145a34ec44692b91426349c4af83db217128b66888bf90dda1ca40cc8737145a477a954c8fd13e123de3c18582856f0adc958442f8dea1cea02ecbf9085e3504379826104de31b469e81b500ba19f44ff8a2111ee49ae88881e491ef2fe42178d4122222fe42178d4104de34f402e867d04c231b403ac0751a2119f64e3872b11ce34dc33e8d3e80eb06d4379812b15662ac44fd89fd13fe490493789cd14420784017819111ce34fc34186710cfa34d469c8d3700ea162c2ec872b1456042447b891b01c217e2496c8ef1259338645986a480bb2fe42178d4100ba44445fc826118da06d41378d3d085e3504670932280bb2fe42178d4100ba444623c8d1080bb4aac935826f1a7a2fe42178d4122224c3c43a8ebf17f2098463681b50e6609bc2178d410de604ac0f382bf156a27ec4ff8a0314420784017931710760f548bd83bf12ee243c02e88952551017645c89eb00ba168c0425317a63e34f2888cbf904c231b40da826f1a7a10bc6a086f3222228844ff930f99c2271a888d1b11a224cd40f086b508424a1488852ab97f2098463681b504de34f42178d410de6116497f81e52556078297fcbf9036a24dc510924113fe271c388849f048a4be627c817ea55749ac1378d3d085e35040c7849f19c24c3c43a8bf900e24aac22c826f1a7a10bc6a086f303ce2ad439b89ff14064c1c4738d3f25f24bfc35886cd25514bfe69a856525fe1ec445c93118d8216b2987c26f1a7a10bc6a089910d9a4c3c670c72b1a6e202c670530f97f20984636826f1a7a10bc6a086f30e6e27ec9209342a5ff0f54405928f06214be615881e6a5c7086426752cb9052236a955c26f1a7a10bc6a08ab50dee264424f88a911ce34fc954d31911b549c62ec8616a4d72fe41378d3d085e35043798d3b0e521cdc4fe87c7243a48be352922990f6344290eca4d1a75478e36b88caa3bf079c5fc8459091e4c5a525c5890b1634e408e9214948715d42bc489b83be21a622892ee8d471a8c2d8481d8aca159c2bc8d3490371b243acc5ff0e4d15e63ef85ce885f2fe4130826f18da34f40da86ed149605ac78d8d3b085e477a2b6c88d0b6d15a65fc8d370e56271c4ff8a210dda3c940f38bf90fbe15e42bd82a3062e116499a92b8885f2fe43768d3b0e52271c4fd89fd13fe1f1c51080791a6e15a42178ce91a6910be93792410d262fe40da8733115a04ac0f382bf15662ac42ce86830cd61c0c3ef85d11a7e34e42c485d9145627ac30b80590212290c97786a503c215ac2b68869085d15a669d8bf90aca294203ccbf90e52271c4ff8a2113fa1f1c4fd926f24821a4c37681b50e6622b45598ab10cee199433e8d351a7234fc03a80790b1628ac4f58109149a4bbc35281e10ad221a421786170e362204122442f903a206c3ac889b13e210bc47e820d2615292e5258f1b23c5178630881a70bc200a28fdc5dd1a71478e5fc826f1a7a1bb41308c6d036a34ec8efc729138e27fc510933b03bd292e1378d3d04c231b478d8a4a9e4b344437c81e717f2223497e92b903c206bc22c845f0b0634743ea8f219146232a78dc88d1e0b4ae4738c22f11ad292e5fc86ed1a761ca44e389fb13fa490493787c7149634d45278d3719d3159c528d33b25dd293e5fc8a4b1a6a01c40da81e701f2293497785650b4225ec69c8a2b02020f240ba4a4da6762fe2525c07117f206d409581e7057e2acc558859d0e061f7c99885d30b9e34e42c4856514564bbc084810b148700bc0c9808514122432520c5910b9528ee3158d3894731e1c3c488c50dae172a0e4c1c9005128c62f9861724de272a515c7312665289634a92e287d31ca41f44a2381924872482c6f112092876382930e8f6f1b8c3db47498e661d2250dc26919b50d263ca83489423116c8f14a0f874249aa505c72f14610a4e3be82928d5709ec3554a0585a248a2123c733048d0a9e13d82a687d709fc1f543e784fe0f9a155c27b05550aa613d82a8864b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac50589ff14424c1c4fe87c70cae2fe403e86ed0ace292c2d985af0d42350436188b503c9293e405825a9497079c3ed85e084b734f402e8b69012e34d432b8bf900fa1bb469f825b1a6e1cac50589fd13fe1f1c9838a2119d234ec3d98a438df24ae4446818f0b6e077c2b289cf8d8616ba49ec04101fe0074057425b9a7e34f412d87b391ce350212dc25b0c033c6c69d425b9a7e34f402e8b69012e34d432b8bf900fa09dc10986ed0e52282c4ff930711ce350412d86c90c021ec42d8858b23f61c9a300cd3d012e34d402e8b690cae34fc4738d410bc31ecc688425b812e34d402e8b691a7a1ca45058a07125627fc9838bf900fa195c002827704261bb455a85e104b618043d885b10b12162c90a8d388c0301745b4809717f234d403e8d3d0cae1ca449e425b820201840a080af01ae010c11e88d524c9025e02e827704262fe469e86ed16d2079c04b86010fba273c69b86510e561cdc4fd89ff24de28845258d3b0d2a1bdc688825b149e290c45486dc949f2fe46a08d1108f21bb43978d1d093e06e444b888f1d7e2d544f54a4b9a7a273c69b872b17f21bb402e8b690ca21cdc4fe87c7012e350499d922e946707345194a43839a0fbc0808a338a3a09724e7c80b0c0124fe02e8f1f16d1180604b931684b71b64300825a8c4f482c31385e8812f017469e8b6903ce1f7c04b8d111e3634ec3d9865125251ece5fc86ed0e5228b439b834d13fa1f1c3a940978e06079c3ef8bf91a7a1bb402e8b691a7e196c04b8d370e561cdc4fd89fd24de27343d9893d8bc2073e44f88cc812f34f402e8b690cb6079c3ef8bf90dda2ad404b8d3b0e5228b439b89fd0f8e073a447c1b908be07923d9c05d16d2079c03885790ba615942c485911a7217642fa812d0c310fbe2c4859107dd19f60dc846d03c9028e5fc80a31a2117860f38bf908b2123c99540a3801e1f3c3d9840903b9025e37c857514860abc0518097045a1782332c58b0c310fbe97f8d3887ab011c2c0425b836607340f2845f1a39073e381889f119621d499d86a480bb0174319825b07aa1d020e4c1cf03910f56137825a856f1bfc39d425b80ba34f41f78d370c9234d431981e701520adc3ee86371a720f5412d8d4117f21bb42e7856526621bdc69d8d370e561cbc332867d24f2189c432467d93fa1f1c528466582ea01342b4c78925d50fbe40582b7a62e096e69e805d03ce0adc69f87db101634dc32486371a6a096c69c42b78caa190c69a8d3901521c0c3ef933084b702a438193308437159c97785f303af273c4f241799dca349a087c2a5062101760878d4117f2444402e40758e5a159c98992ee80bb01745fc817900ea1a0469a86f1021e086c33d8d370d0a34fc3378d391a821ed40eb934103c1075e2c5893d243616b42b381d684374cec0ebcd3b023b1bd439f411581e608fa087c07500f31bfc4b4407582f201745fc8d3d00f219f44fd926f00ea06cc36181b9036a347463685211152096c080811d1a72075c472407597f201e469e86ed02f219f44ff8a2100ea44440f0407580f205e402e81e717f22ad403a8071011e026c0aa810f1a7a1bb433e89ff144249aa03acbf92682063c0bc805d156a293469d807518da04541099329046e053c0759338838f071c0144075831e2fe469e817900f219f44fd924100ba079c55a80752686349c108824504860f2427c8501020234740b888a9056203ac07982b70392115a03acd3d03ce01740bc8bf900f219f44fd924124de199469b872b08b201d4991410f836606d4636810f0436095203ccd3d1a82293c03c41d79032187203ccbf902f2075c4ff8a210dda017403c807102aa28cc0ef41d7938e1ca45258d3a80f315a45fc86ed02f2017455a80791a7606bc0d38d11149627fc51091df266a117c68e893f18da075c0da81de83af2ad402e81af034e2fe468886ed02f2292c4ff8a21266a117c68e893f18da079c4fd926f24821be40eb866507de223479285b687df1be433587df07de34e444786ad0546174418b858902ce3382332c6770cca03e469a8d390b16338249fc115039a24fa670ca2b02020f240b84a4b8df2271c3958d37103b223430485b680f32fe437681e70e5228b439b89fd13fe1f1c51086a525de21d42b2881d1a6a159c69b934103be03e40bc805d03ce0f2403c8171023631b22b4c17900ba079c55a8569011e026c0b092328ad3292c2b4805d1dc22fe4376817903ce1ca439b89fd0f8e1a9497788750aca207469a85671a6e4cdc109807918d9207638187df23c617422b4cbf90dda079c516848f23be34ec68e89370372490440e856881ab03540144a4f9a82063c5268a4ba57234ea2b4c6f90d6205e402e9337046e059c2b44a33836606d49098c6c903b082c10c82131a4e31b42808244888734d40c6c6fd0e8505e602e874117f205e40c691111a810636221805d204a063469d81790256079c15f8bf9156206bc688845f1a3a228c40e888f0d5a0a8c869908307fa103c149803f2172432c4ab92590466247484e92e91ef9207637c845921b616dc46584170f060a8c841444397f205e488881e700ba2fe40bc81d9031e3bd4054809b011e063469d8ab51a821be490486b113224cdc0eac78d0b05063669e8bf90dda06340ea81790e521cdc4fe87c719c1075669e8d4103aa110a3d9c00f07fa) (ReplayFast.packedGroup 6 0x110e69d8d3f012e030490c8d410ea634d43da8bf900ba2da403e8443139234dc99d84e293932fe4516821318da06d41058d3f012e030490c8d410ea634d43da805d16d201f422189c90d9a1d0433188df1a7213e42c582450b62486c4a44a2d9a7e025c06092191a821d4c69a87b517f201745b4807d088629342718d3713921b2436687410cc6236c69c87271032162c2eb85b125e2185a271c5670e5a138c97749c9812e1cfa3a9c0970145030669f8d3d0182077c3d945e1864608dc2bd8f2483bf1a540f392b9111a1be40d785b703be08a446b41df913e231444189c8818334f469f8d3b0f662fe402e8b6903be1c0c69a807d1a7a34fc22187290e6e27fc510930713fa1f1c52686a501821ec42f041df9a7a01745b48bf91a7e110c394873713fe288498389fd0f8e290c69a807d11ce35043a98a2d149a1a940ef80c103721ec47908d1c948734fc69e8a43262d292e43a86a49487110c0f387df0bc128ce0268582888718cc04b805d16d2196c32c84431a7927660da810703be096e510825a9383030c07f481d8cf219b469b8d390ace162c98786a0831b19fc0c641798b16041c12d93070b6103062d985b10d3e2aa2051c6fd0e7d025e5fc81791a6a1bc402e8b6900fa030404b86330146350440e8d3d0cda099469c8c6d1a22162c08381b508f24c2412d481d82f234d4060805d16d22074505898b8e564a4a40ec0a31a82017439a82770426207469d8bf902f234d43788b6900fa030404b8633156a27fc9838a210cfa347451982511a2211e40ee81e5031e1b0c2d785650d621ad4366931911c520765fc81791a6a1bc402e8b6900fa030404b8633103a34f433c866d04ca34dc69c8c6d0ace162c08381b50b5e4c1c12d481d82f234d40608a512525028e0bc80c1156a028c69d898b13b1028e06080970c66292c69e867901461cb469b46b38aca063c35846018d860792051c0c103ce1f6c3498bf902f234d437880970c6601745b487390cda09940518d3918da2254398858b020e06d452141798182025c319805d17f219fc33486751a7a09dc69c8d370dda084c2ec872b0e6e27ec4ff8f2b24de28843008d410d6634ec688847902f2063c0f086c30372186468e8101146505e637b8ab513224c6497b88e11a3a13e428d81b902f11ace3008d410182025c33f8d3d17f21bb431986751a6e1cac39b89fd0f8e293491746018182025c33f8f051a7912d602380ae8183207413280c11a761a545fc86011a821bcc4e08d37012e207439c8d3f0c6601745b48c6d036a43646938d11042211e425a8d390cce34d403e86b3126e490412285011a3a2ace41c8ab19152236a25ac1b50de617640838243128e25245018a211e8a078430d8619031e1b044c88875107a22e2060c81d04ca270469b872d17f218046a086f3012e207469f863300ba2da45aa8c6d012e27048fd86d300ba4364693821117f206d439988951a6e1cb434986011a821bcc3198b6903ce0afc5598ab10bb2041c1218945128e252438f8a21145e24547a2858d0b1e186c40c88a911c2347427c846d0cfa10ec21b81e100ee0aac0c184b512ba282406d80c0a3f7207413289c11a6e1cb45fc86011a821bcc04b881d1a7e18cc02e8b6918da06d48fd8b559a72199c69a807d0ace1ed49148b54a3f734dc8efc5d921a7041c8884601903a099430049c98fbe1f542c1448197f21b9c510848123be4c5435240a383ce2fe486988cd0372028a300c60118da270469b881d0e5a47ec69a8567113e272286cc21909e643624e4cbf900ba2da403e86e718da06d404b87390c66434c3d885b316aa272443a89091192116435951fb938234dc3968bf9036a025c40e873903ce1f7c44f90d29383025c40e8d3f0c6601745b48bf90ce6198c69a8d3900fa1bc42c5920b1a821ed42d889c1248249bc8fd826518d9482e40e8265012e20743398d350cc634e42c58bf90de201745b4807d0e7218cc63681b5020e096c51081df25fa34428fdc1b51457041c51551e38a36237a888c8df11b613e440c82490c3602de7a2894880cf019c05b50d397f24cf44664f1b833211aa40ecd3f012e017469e82770426434c346868f0bba3c6c6a08907012e444440e8d3aa2232fe437680970c661ca4516873713fa1f1c3a988c90da61c9a86cc8d70e4e1e1c3f98816a1a734f469f8f050f653c6e4738d3c9e0b025c31981e70fbe3c6c1a68a2d1e0a34ea78dc0970c6622342f08d3a99c3183407f489b8f8e48a435047538ea6344204bc0971e3610bc69d8ce11a6e1cb47a58d350ace01745fc8b6900fa0adc6a086f304ca31b40da921d113541be22881dc9e3734fc5fc8097056e3504379805d16d2338469b8653085e1cec69d86fd0e5a34d403e87b50ace2d542d988b31e362722792c0c501fd33865fc809704ca31b40da82b71a821bcc02e8b6907621cec69a86cd19c201f446f84f90492251c510867d0a3e3472363c6c7243616c278fc101020e4a9a78dc9090d6533860808ce09d7f010c0574ce980821842670c1071a72177441c862c96ab16cc527c4e10d41290e48a825b928e275c51540a3891e347204bc05d16d22fe469e82770dda084c04b8d3500fa195c12d8a4f1a6e1cac50589ff260e28845288d3b0146290c49e8d410cfa34745198061015e010c023823d11aa1ad2528c05d16d2)) (q (ReplayFast.packedGroup 6 0x2fa4248895f0ffa201c3b7889d10e5003e3ea80971a7a24ec69a8d3b0e521b8402e93431a4e202c69b86490ace003c3ed8d4124521a844ef89e51e5649bc90d8a4111b6238436686db115213e41008d111a3a01c44e78ee4801f34ec69a880b1a6e159c32487290dc2140c00786a113ca486c10e8d410f761edc2d68b690b16343c69c421d956a14b402e870712f1003e69d84e310ea1ff42818d35101634dc32493431a4e017455a8707043a2fa46888d1d07b61a8c5b4807f100e1dbc44e8873118a0fc442e801f003202c40074a47809a1602351cd1110ea01743838be9043a1ff469d8d351a6e159c9a18ab5100e0a742bf876f113a21cc46283f110ba006410a86a30842448a3edc70709321f6c36d8202927734ec04b8d351a7a1f544058d370ace1ca437086490e6e27f43e386a110ea27fc98389fb2482017455a825f04ce284c6368b691a4e084449d850309c61c1c24c8a0c9277159c02e87b700fe35042d991d90f6224ec68e4a438f1a1612520c819105234e451dc58b24e11f6e38387db09322332515c119005120260d4897b1012161250ec7890b0925e644f8978940f162c51547d59a7a34fc3ea87b293170f7439b47d5812e017455a87d49143126444dc0a503fd1f5644f88db0e0e077c956849926011d1e44f88da8c0b029410344778faa1dba221c89f07df20e446d435390ea284a050c79125d5025e04b8d3d1a761ca4370805d06a60284053809516d20fbc2218d4108ee063c688887b0d4a1f1c4fe880b1a6e194439b4477956a48245b4805d046e4d0c4058d3701fe194406184771a4e1ca43708c6d04221cdc94889fa888701740508095014e18140fb84428c0b1f6402e893b156a1c1490482372686202c07f802307e2494a23bc1c124250fbe55a805d0142025490480ab0a06029c5b480710e521b8412f81f303f631b42218d41101634dc328873713f6281c920926f12560fbc23b86691a721764083861902821b0c06b8243047a08442798d2688ef181411e8d1110f611dc46a91b08c0b2da406b80ff02820324061898a88872ad43ec834d0e8e221c44588a119c90d4e69d87290dc201741a987dd0886063c688880b1a6e181444d863314761c1424c87470db6081a44dc05d06a61f7469d8443101606a42e7880725d5181602e87050e521b8412f826718da2da4328873713f627f493787c707de2074977444380ba1c143028201143a1b640e08b690ba631b433a84431a6d181602e87050e521b8455a825f04ce31b45b484431a6e19d478f85d30b2234e432287370c0a1f467a28a0086a7017469d87290dc2140c405889b031e06a4688829b0fa218cc1a98a3b9a8221ec4e4c9c90d490d4e319805d031e1c1439486e1156a1f641a985d10aca4bbc4e4c7c713fa1cda4e2c6c30c310d4e0d486d70da216542c9929f0b0e48241a983cc8fa3063c69b805d0e0a34ec39486e1138a350423b887b0d4a277c3e3926f147e27243d887d111724bac44a86c10b9a164446d8d39103228b631b9270939334dc02e87050ba6173c2c8831f1a7218dc7a6912905ba47424e2c7d90ba6173c36b831f253d226e69d889b101634dc02e87050402070463689c50d06110c5b449c58e0a080436c85d30fb24a1a44dc05d0e0a34ec39486e1156a097c1338c6d16d2202c69b86510e6e27f43e38443031e07d43528d1110ea21ec5068d408887194437087290e6e27ec93789fd139a490422186691a72176408386190d86090c10582111a4e13cc97a823c8887194437087290e6e27ec93783ef13fa017438285cd0886159444d8d409317041c51d444380ba1c1439486e10fb2110c2e987370b224c6a1f7c59125820fba40ec5650ba1110e02e87050fb2174c2e786d70aca4cb204bcd3f1a7a34ec04b87b28223140410889d2812f34f404b805d0e0a044204bc05d012e110c63687538a462712221cd3f16d2196c39486e10e6e27ec9208442822f070c08b46058b9e174c2bb85890da216549048edf0c31044655a811088872da478f844289031c6c1214443901e13e41238249042206f469385171a39079e2c8868a812f34fc3d9805d0e0a2ad404b8111913e044446d81df906a1eb2088c89f118a236c3bf80c18fe2205a04bc05d156a19dc088405d812e01745b48bf9088603040ef92191e96350469a873f0e8201f437a86330cf234ec69b872d245220720efc443018201745b48bf91a7a12040ef86f71a6a195c3028d3d00ba2da424081df0dee34d432b8bf900fa1b3422180c1012e2ad434a88db10523194429801d002e02bc77a41df89022fe469e84430182079c0ef86058416084c636898b0ea5079e02e8b6903ce18cc32b86510c8a34d469b8d390fba17862ba8a4083bf2fe402e8b690bc234d403e81df1a82120468884791a7a110c06080970c0a063c0ee8a2113fe262c4e346058d2a1c9c3588237009a181479245e1888603045fc81df1a821204688847900ba34f404b85e1031e202c69b872b0e6e27fc51081e10372291a2f0c695055e17820efc1df090124fe44f88c4890334f42408d3a8ea706d439b89fb2482337c27c8244890301745b484430182120432b893f1a691206526872908861cdc4fe89ff0f8e1a9424084e3a4523502240c4430182079c3ed84808887025c5fc86ed0de634f490c8d408183030422180970239) (q (ReplayFast.packedGroup 6 0x152c39583d104b21bac2498a710a0e302c088924113f61cdc4738c1907a64c22087c2592662152c249810f1822202c980410f84b24cc42a588e7147e043c6cb8ad109ea235c4088801111247543b78439906a236a087c80b0a120f4c998854b147e09641e888970dd6116456585071ada270c2808111031e251c501810f0f621f4c45c843910ea494a087c10f251e1edc35a4509947e1bdc4c3880b159613ae21c853d09131edc46b443991be238441291d487a3122412c93310a96239c6b2850f19bd0abe13d827f08710966998854b092a124c60d84891ace28fc22c8259055e13ac0c785e109f214f42a2930b248227ec47d83d10a12369a1e8c5e10a8a0964998854b092a124c60d845909120abc27c930b147e359c275818f0a7a49044fd83d111f71bb439b872b1b3203e411f45e1a64e0962284c6550c9e363c98f8d9889d71bb456b89c312a635d427c88e1106220d467342af84b212541088d7509d614249604259a662152c24a849318361bb4244824104b22b4c56a8d67147e1a7422c8b870bc2281c157922d0e22083c1068737264627fc03b8073144223ec0f0893303410abe37b86ed128e490451089fb03c2271c0c7872b055e3662916c9d3048613e40839338940f306c3768241245a4c8c0f28711126e281c92084f913a5178631986510cb6195c3228d991b4e363c6ce87dd0dee1782998c2712661281e5c38c8d1836363c91686f103ca24dc920926f140e4ce699a8d9c8e2725247a289470e661c4a2d9c6f30f6a01f40f289e70b651c4e083858b122a1c4c30c533590722382999c6f303c14cc608e8a3ea65b086411d454b89ea143c1e385550a1e2b3c66f88df0a96229445391eea6570fcc43888de99cf339c5fb532789ea4b02497c92f03414c862f28028a63f1bdc157531d93721fcc2f4531b8dee174a98bc7630fc14c56024804d0d6104560d78114a6271dfc18851b1a4124c9a1e8c633092a0f446c7863d0c9236746cc88290bba18a436b88da87a318cc1e8849515ae02a47c387dd236221946ce87f10f1218dc8ea8d9911be183c2a2817aa36319a48d8530f8f8227e44ac53098c6618dc3248c13181e20a43ee8864a603239c60c52fd8ade26dc48f41198b32046431552f5809608fa087c1b9144228bc0f2843b00e2043a974c7771f224b3646e82aaa5830f444c252ab8ed2224a7c3c0a91f0d47e607b91f89e9f012c7a752a981e64c72953c3db19454a4e02e856ea5230fcc43788d6a50f14040de8ee5042226341dd824aa4f3084c11c498584da1552273c6a5130a139a935c91114314996312868aa4b3176430d4f219dca3ec40884b69837206d463d425983723c820e5c8df114a2da446b41c78396071a08dc11b04b1494e29e88d6a4674c1c45885ac8d8f1cc42c586c6a4571b9491586a4a45f235c29e88dea45319ec3a0521d80e21732772c1bd1dc948563cc92a8a4171da440b514d842a17a439350e3842a0fc27d8c3bb131934e669c824a938b1cb42b389c49dcb14047724953837a254c4e949d98b162762212c6a5130a10927cfcfc10676453248dd25d12353e1e3ee86830b9d3e169458ce399c63e1c7c29145068a3e7a7c3c33306820cfc7d24f8586720cec7db4ce399c643e47c3833d21c5338e6718f85068643a2671c337066a3e32636c33306823ec23b2c765112528fe24a8c6c8d6f13d42aa45a38e52338a2cfc6930b3e277c4f487c713d6242451f81e30b4622e2353c1b512a64c2a2d0c05125d5086e39685d90435167e34986b70d4e16840f18937121227ac524859e8b4316842d489eb147a22e24ecc07d13b147ee0de81b917cd171e39686a48b73171c2dc86dca3b3476431544e789b6139a8ecc3910c5147463c7889283af1cb42fc81d70d493d3e3c58f4ea36320a44324f4f86ce0a8a7a6c56725dd3c860da8c989e3f01240d8498593662612782d29b12e93bd67a78ed702723f8a76fc67701f205d2191c57b035e0c8a1eec3dd1a39344638187d90b95152e2a2854b1a22237c46b88010f0e47526a0c017015d34fe9668073002534f6312868c9a77218439d4d39816e187269bcf2b126d34d68e983f5047a008c00c80fe98db2fa43c388930eda31b2693cbe90f0e086428488e111be1fc436992b323a9167e2cf88b89a3b1ca439b4d118a8a152c79788e08a0f141c600498b93160442294c50f0a51339636d825c98db143c60047cd8f9a1f5c3b74c0197d22fe63c38a9d91be2a744704be989ea235a5b4c78711252d563c38ab58fe21dba4f8c9f1137a15ba240c1070902186a554c7df11990cb619684d094a3041c12147018e0230043768d548e031b9c3708c0280bb26fc4ac400f801e0174380873f00ba09ac007482f906620bc3b74a4d8f12160a520c89708c222e2404c8db11be206427c88090c3928362cd86dc8ccb041c33249c58d42075c2fd493b802a04a22fac72d0bea075c350480993b6253412347db938a090a3ead241048d08764fd8736801f0174007821d0df62ad40d589910f6f4c643d9c4e311b5087602e800f03560872351c5910c5108760078d3f1a7a4ae43d9409783860802007c00f0faa025c10e8d3c89c7201c990421d9a761ca40c786e1043a1a943e389fd0e6e34d402e86570c7a19245b48d39101234da10ec05d1a2234ec55a887510f6284c6a08707141a) (ReplayFast.packedGroup 6 0x6c2b1869709ee1c9c1518abb04560ea41e99140a69b2b3c27c8b190036158c34b8027150206c40cc84f70e4e0a8c1098a970e92150e80e840b202914fe2908adc8a1b203c013848b897a0fda1e1c76f159e122c3b79349164e113c1e184ed8a7e203a1e1c02707ee4d24593880f0a860f0c2868adc87872ba41ed83c31576136c8c7845d078e2a8a245c76f26922c9c00d802700424d2c24a848b092e0fd41508aa3057a2b745408acf0abe006c013856d163206c40cc903b07b613b4574503ba09640bc160903aa69713d42ab534991d2239c57b93478a1e043a3e5caf10ace2bd22f2c1130bca18aa356c6ad0b091c7628c88de8973223450944b789721c7425b44778f9611da5b8c64716e14d1600a801d01fd27de026878913ed4d06304928e940b09ec502533d80c602b299dc8ed1c114ce63c2804b053d13262648958a66f2374153533384224c2a998c045053d4cb64fa8a14a653255c4888082a64f1d8c40b532390be0f5a2e4c0630f520af2058c5c901614c7e0318061072d4c3e655856719494c2607b823a81c304b40705301825a016404152f391ba48b2960c77b10da21fa95ac05b23694a9e02d82aca5131fbc19252538eee20fc3ca930f052148be41f87950f8148b602f91b58f3a0aaa8b3c0c30251454602f879b05553416322865b1a0944064fd8d1d8dc2347287dc9f912c9416e03081289e0b3c141da4fc1806e0a3a21ac707119910ce21a86c508653ee63ca8777261e3ece01b8f909e0b3c141924fa180be1e6c1dc92b505553e264df89129adb35b482a841b220935b620284032061339e279932c98031b6c46d838d11bd27164e28e390c7a3942226c189089a0fd2538c64f14e12fde31c863f1c6d29c632186551c65271631b86491c810556314863102aa1a3a2b6c6f90ad917162e28783008e16120c6c26b03191b6636c85bb0401155637189c4835b1dfc3c388c481331bec04c81ad0401045e0d586fb0d6226443c69329046e4cdc0758583014e045c10044a190da4bca1ecc7f50f160d4440b41cb82ba05ac308410f9802157c27a88df0d9a203c08781cb079f06ac358410f89ea203c0e5810f1802158c46f86d30e4e157c3b5876109ea1b34470880f24421ac41ec822110aa154c40b83cf0941043e60088df0ec2238440a810f1a4e1552087c8151802006c3b082a3102a29c427a880b1802237c013810f114a48845fb8ac71a4e0fe25fbcc01157a30044078ac311be1b342e188e715752b562ce87e095a7440c1a28fc095972b2c88d8fd30682460a565cacb1f7e0cfc7ca4acb868a0d0c8804ac7958e2b2c8a883451f412b2e19c833b1f892b1e8729107067a3e22562cac522320cec7e84ac5867a0ce47c94a07a2ba3eac1a290ec93930b1c16590f88ff3214418c45558ff215541974953804247523e9c78b04b20a7a35bc8470f81155601291d48a971b844e44431886212cc254915e886346d4256916687bb1b841ee410f89ea237c36986cd11c2203c0e5810f1802158c2af87270d620dc41ecc4f504421552087c4f5101e072c21883d911be1b4c3669221099a30042b1855f0e4e1ac411081ab0aa61554250810f079e2abc1ed8aac88630cc46938ad311be238427a86cd101e072c10786b7140e29c45638acb12a643a460088df11c213d456383311a4e1b3440781cb041e1adc5038a711596254c5698ce310161f4c9108431158a152c1fe873f0a9e4552218d15908620ddc8954ad391c21fc4197802518012b2e25484ad15960cfc1a28fb906e23e9a565cf8f21d60d0c1b890fa958f238446f84f51a4e1b3440781cb041e281c40587d315a6239c5638acb0e7e2b5256bc6630e752b565748c0095a72bac6004acb91be1b4c11087270ac63002563c8df0d9a1ac42af8c0094e313d440781cb11be1b4c366860f1372089c3584a078fe20cc44158816930f3dc419c8f6e92a70cc42598fcd06761adc88a47d3901e48843e98ae118011f4e693880f0fa60f6c5768c00925f012c14d48fb947e12823e9c80f15ae300238bc10f09411ade3f8878b0bc30964151455d86660cdc8828f4f1f85152e56e88e715bd144617d829a8a1332349538c98824b084477285010249141e4738d7089d713ac283910b083240ba283c417082a416a275d19520aa108488243d387a63e241998fb287a70cec19b90f487a33e848a0834121c9096600d91d4824b26244ca84b6821f043c998854b147e12540928c8d1512239c645880709d50496998854b092a096456b88e715a2144409242af8c36098e386873684b3144451f88df0d9a23843f891d5041f22443c485b6824b0f4c13186b6824304940908028841b086411e410fa662152c12c810f11ce142451f83d104b24cc42a582bf0fa6141c1068bf7245e2b1c271420da662152c284872b07a206f412c88970dd61cbc51f869d08b217844e3932313f627fc9208f2b14420abc9999289005e4c2c1248717041e083402c89150342157449645e1947e224444488752662152c28486950c6618dc2f0894725124c2c10587270ac61eda2f0c25907a2225c998854b0dd6116450188b90f621782283cad10a0e35ca3e9c72b037a225c375869d08b2270c2808111128e49045108a2f13f6079421d84370e6e00bc02d83df0ca21924042892f121917861e9886510522b343aa4509a662)))) (q (q (ReplayFast.packedGroup 6 0x4f0e392823c8f6f1edc50953c191fa258a9dfc4e3178947f633591fca77b147c66f53bb91ae22248f753b99e8a27926b6cd6d221a463c204905ca76f082415e53b58ec21d9c3f040ef81de161a9d9c50f12054ec65f7807f1671028602980a0a75f16042bf928f008e1e0c18b53ad90a6236a9d5c7890afd4d2e138934a8fc70f9418c47638eba1d8c3f153a9809e0a829d3c78717ed4e960c383f683ab1bd44c881d526b94e8e11387268bf7496c39345f78bee1c342fd538fa71e1cfa47bc5bf11ed4e863c891d6a73f0864268539d8c461c9a9cdc06101594e660da8a5094571e1c3c486b48227044c5155389a3ea4cca907d20f27114d9e08f862c824f049c01445c7833221ec2e346698cd24d9a9cbc8290f654e5631b8e2483cf17440f385cea727041c40453918c421a2a9c7c6cd11bd4e363c485a08bcb16442f2538b8c5a18c42c8868ea7134a3c35a4bb78c922eda9b5c6fb26d54e1e1088daca5d716549754a258dee2892905c75f24154e1610c80f709de08ea9c1c47308fa303a278c6fd0cce13c29c0d1ff26f54dfe50783a70a054df62ec8107048602dc30c43af875e0ea4281537b8a3243649bcc6d311bd4b6639692d8834f069c0d78028851713f40da933323ea0a2a1cdc82b0a3e0e6a78fc2391e3e08ea8ffc519043247fa077c21701de08ea9bbc5610d2e1b728a6c0230d36453207ac695018903b607680f500514dd618c877f264d4dce1bb837311c94dc61e786fb03aa4daa385c6cd0db622a4385536f838601ba9b6c6d30d320fdc22a53058b2a01ba503c0a7260a281a975c5d30b9a1e0c9754bc59056236a527c7050402080c055849c8b5b194c32786391789022e349872d0e3d022652785ac80030224000808a81330f3c9b5809903a948160919204812b070c04a8200a6d706ac4c853698e7e1b3447a4c658e4e158c63252ab8eba4aaa9b3c82d23f94d9627b88d6a6c722a445283f480eb066403a5359823e20e43174f4d8e5a3d32929c2d724a5045e13381169f430b2c7d0412587b6049203ac6e300e928e63bf8a38a16f1bcc9ac4bf78fea42da4e2ca7113891e363218bf689431004250454b8e52152a36cc6cb0db119f6379867c8d5b1e3435647f98f3e1fe2288c0450a214d8637f92ac852709e4149535f83321bb439486a513be4904985535d8dea1ac2990c26b19b51666317862d0b324c829adc21304be08e2313c63d0b16185a067c727019e189a3f5c26f0fd528c62ec8a30a6b3225c23688b8a6af1a5c2b08707113e1b72984c4f72611046e130821302354d560548686a6a31bb43738b18a69f157c1e7876d0ec22fa44cf8892a60b1d9c3b087e7158a1f8a8f2c0a50fc9418606b823e8b6f1be42db503b8dea16da81cc55f0ac21d9c3b086fd0d02172c2e680a90fc5405e33b83e89fcb13ac83083fd2071344617d829e958b1a0c1f44a078abe158438285d091372b14503472f8e0a157c2b087dd23c914fe34b856103d722a40f5445d8c660f0c405845d0c6e192457f445d961218f457e43cf8df60f3a226c5630d2e084c39343e98abe158405387050b990f762b1856113c50f0e2af85611a210d4e17e9338850708440f641cb86a623b43b793490395091638386970ac2228c0f5c1c50db9072e9a3855f0ac61a5c2b08afb113e203c2b6874709f22bd40e587070dba06cc22681c118022a340f582670e4e2974105865b03db0f7412241eb8d2e227c2b087070dba070454681c515b2203c564801b03d6063c9a18ae307b60dec1c8883915e607b452e88a115420a848fc800f074a0a0c87a41ed820e3f920f5c697113e158438386dd03822a340d9855f0ada2bd439486e1101e13e42b183c303da07ac956872710ea082c11386a513be0dec1c88839248205c4579824b020e29721e1c697113e158438386dd15920f0c00d901f202e12640f88aa105423b84162901487871a5c44f85610e0e1b740e28ad90abe15b457a87290dc2116422e92ad03fe2a8443a889b01561a9452e8aef0f8e27f450541cb8abe15b457a880f09f22b24397801b004e29dc0d8819903960f0c56c851725ee0fdc5718a8d1342084480e840107d10f0e0cc84f908be158c34b934315c61c9c4d082131519072e2af856d15ea29dc0cc86e1101e158c2b0851f15b206e422f81e1144227fc68e86330caa196c3278aef14ba2bc438181cb0b990d4e3b793490abe2c9c1e18acf20762bdc44f880f0ada2c6429f8a8108e20d4a29fc4f90ac61a5c2b087070dba093c0e28a9715ba116c133872714ce082c10c83b313a62ba492084d726090d4e27c8af7150214fc9a78ae90a362a5c1a98748a69f1b9c0cc81e1144226ac49b924109ae13a429d8a9707660984533453f836a06e429f8a96a0771dbc1e18acf26922c9c00d8027004209a4540934f15d20fdc9108add07b6117c9a98b1903624d440cc84950a9e0a8455182bd20754d4e2af856ca6a32a04567801b004e2c640d8819920a94d3e3b7934d8ac61a5c28650b78696205a286c2190e4d0f0e3b79349164e0f0c44f880f0a1a42da8a0c1d10db942de27c855f0ada2c6457b85630d2e158456788d70e4e21d4918821904262ba454b84d70e922a0438386dd038a2b741ed90b68a1b1434279855f0ada1d1c407889f15ee1a5c2b08ae9159e4d3438386dd038a2b741ed837b070e) (q (ReplayFast.packedGroup 6 0x27ec1318d1d129a23b4a308097101639a2a30c80b1c954cee13483ef09f2140427e817f1b79337ea2f826927aa0fbc6f08dfd0c8a041c66f92b113f6347470180971bda282c1318711048d337e27c8cdf2675517e0958735048251769a3827691f723ec24f4a398e0628e27a6c6e31e9934d69188d348b3f1bc42cf45b38cb216ca10dc63f04351c4e3208712a36304548d844c18c6a1302a2dc89f25954ece44f93b2a8b318242e842638dd2195c0838262a8af196c3228dfa91df040c4775455975a23b45ea54539c4e23b473251018c8a513c880545183564ae24a6ce2b012e385230dc107129a186aa15c8df09f2041c322942b0d7a1ae4888871b1a71098e2c58262a89f191495853d584324acc408880127a950a622f9428906f20dc31848e58a322392a26c82b0e8d512e976836896b72d6c03e8d02a89312f422b4bc99cca196c5e454479eb604e480054458d361a641fa541d8a2e3592a0bd41d282e384aa0ec655283911a603d846903c94ac69379241020e092412386c32561510e954926ca7af063c9eb544188e611f460854018cd65002a1fc7050a7d179633585e4a87b044456c53d781ee4f5a959c697256550ee1d38142a87307cc18a5437a4121c9aa18d4311742196c70954359d820ce475854338ec21db444954318cae19545d553d784324f5a4ddc933137550be1d983a71a45509e32d86451b8d4dbe159936ea83f1f742e541278c1a181c31441238246049aa0dc9b7142d27f6083848189021b0c30e46618bba198435143ef91ce23ac4fe934715f20fbc9e5ca130f0e11ae28c8a9c87df27f447588e7268e11ac5d586eb1bbe08441f78e1d0e5619443ed87371c4a27ec9208ab328350fbe4fe846b11ce23ac9a38bab07de389432293ca87df2be4408880123aa0fba9e5c6eb020e50ac454941ea72f1c9c96cc6950d32224a131c94924823d144fd82630c3127f695088eb25b24d1c4fe8ae3272e37624fed34725b24f2c47586eb13fa1cac328873713f649040888bc511522b6427149fd901627f49658e16a5b34f2c3758645020e50ac36992d9021e202c27c9427041650baa13c6d30d9a041c32287db048e49044fd8d1d09c6158c2af8b0b0e4e088435852d991d64b64a13542b91b6237c40c84f9055e091c388871b0e6e1f4430d542795c64efa96cd3cb020e191437582110fb64b6445488db11be206427c82af048d1f6e322872b0e6e27ec920926f0fb54f2e950934708d623ac5c98b7b1e424ef45c445d58baa1dba4f1c7110e6d1f6e2ec86b3820e1f6a2ebc5d722210abe4a492411e8a27ec15745df8ce2278a235d2fb04da099c47588e70d664f2c6208af91c3a36ec07c846b1c521a546c08f211bbe086439388110bbe4f568ea871c88d7239c4758dbb08da06d439493d514264f6443a818f08d54f5647588e71b764f366ef8f211b014f2ea1887b704da4bec35992d991d650ac4058db31e42375a4fec80b15e2138a359d2fb04da23ac47385eb25b21a543598af91b7636047908ddf043213cc50990d90e4e222444880f710064f648ea91d311b6134c41793cc8d674b643db92fb04da099c47586eb1a1e27f49ea86eb11d609b497d92d91a1e2f1445388a50d9a201c9e586b293fb1cac6bd8d691ac218dc4c546b38e561ff4a1385d90c6e1cdc4fe89ff139a28842f986b325454b6697d826d04ce23ac47394311c5231046dd81b508da4b62a18c8ad178a1b4c452942d044a50be393856309c550b646b880711254f0e9e18610a857202c6bc54298332168a96cd2d91b01509e579876ea84b383ca11c1b5284311e496c54178caa505aa0fcdbb1b024a1c6ef541d8c8638329cac64f27291d563dc8754a83736ec0888dde9b634bec6d8541990162be2a0bc63d1c49505640c8ab0a8270f9491149d188ce11f4610447589e6086423a89d08d5b0144356541190f61d22a07c0f902e150364d28964a817013c14d5409837a13fc1245407867e494aa02c2c92569500e1d783a11a0d50062c89358a7ff162c31a85aea7fb078c4f392d2929b276c4a68242a7f74fec32a863d1bf54fee6f286431bd54fe63fa84c4a7ef06d48fb8242a7eb018401453f380620a529f8ca1d0c21291e3058a468cdb19b4123537f941e4dfc1d78b5ea7df1df414b53b9818a17a251dc567277215d631a8a3a812f15d41e7408d822e1bec0d583cf042e08542be8029011a025a9f6c47d0d4d4fae07e823a8fab1f544d353e988ce11cc23e8c08a7cf13fc6d653e5879e4dc40d5804703fd4ee69dc93dea7c7159c9ef53e19b7611846c053df8dca1cb435053dd905620e4731533f91564cfa9e8c1070bb24f429edc3311e494f5e277823c812b1c1413381ab064602541e7855f27ad4f6610c84f304794f5e90481169ce31bd473889908f6f4d343db53d5984e3c8460e53cd81a617a24e8c6af279a4dea2fcc65301be27442fc53d1849202dc9e853d389a21fee3fd85e891df041447753d18c761862332c64d0bb219929e7c6d311b54f361379384a52b158494a41478c9a051a4e8c143125627429e5c47908da35829e4c9230289490e491814283ab1bd498a81d4921b246448645f98ca6037c2fc466da486050a1e5c8290cda491439d439b85620f2c1cd46bf8e661764083863b26fa090c35f93c78e3e2512144ca0500b60a229e2c9110109) (ReplayFast.packedGroup 6 0x235c6e384f728562e3ca088c23292f11c4a4ac1990d4d5046383945f118a06b424c88170fca029c76f5387a68e36ec9908c2308e24e1a5e6d3471b7635949908c2326d2325c23888df09f22f346e693878e92066437388750d4e284c9c34bcd9aca4da464b88df09f22f3446d8adf0dea39c41078889117d2f369908c23268e36ec90c811d1ba650446e647f78fee17a223dc1b508f62f32138c2710239524ea488dd2a6e3023404a9370a9234d1c4758dbaa403177490085910c2205242e6478f8f1e4ea24fec77513f900263ce87ef00111d3e1b0835d1f251aae9689281248e1d3c3555169860e1f9287dc25f24251efe15590fb0f7d3c5e8b485a91e2d448e2d491229da700cc769548fa126429c19c90768a37146c40740d1a4b61fd4068832ea91b13fc27e8daea8e732042b38c86840708041828202a837322c65083db192d4dfe1d38a68874b4dfc00783a519fe0eac5ab43a587460e945d553f39ee604b477553e789fa4f9a9cec213151a48229a5c0cb042604a2970d07721260cec7b952cb8ef64fca882c253273934e643a8748979f01f41454bcd80f61b9c8fb9332971722dc5c54bcb8f3e1fc40e54bbd883a44125d9c40722152e9e5d38401082e441a5d3d10d0816463a5ccc2fd25052e2e45991c49707162c32081071a712dbe42b874683fb00bc3b985a90d3e15c4a0d87c283df07f40f786dc93db07dc4f6406b85f201aa4f6c043060a054c9cd46c78b161bcc36389ed116e242466c4b4d84260994a394b3984de1d0a532c7d125c1286e50d87d124422e9a50dcb390fa22e9c5328a1b179529965a68bcf14ca239c9df8bcc969b1f442a98ba696732e649658b4d171614041088b3917061f445d38a6517662f2c98586ed24823c844fd8bcf16de2fa45de852d0e562f34327873697672ce45c58b830fa22e9c3a282710e7e1d045e788fb01461b347728bb31e5613d446d88d7269628f442d8875179a1ed485b52cb8fa2268c5d34bc389c6215446d4a2b945e47aa3e8d48d14562f2c53288eb11da2f3c5e6889f11b64b2c296880b10322f0c94f8bbd0c6e2ecc37485750fa21cdaa46ca2b17961cac5b78bbc945728ac5e78b6f14ca337e3a382b719be227c37f81df1062235c27b81ad102d28ae4748a2b1799522e28c880ea9132fe446b548799be0adaa39c73f0d921b343679473242507a629081e8a7631bfc9d6c2650e7d337e44f93ac83d3073466f418583d206140d8412589b604925b7cb6f25c34d1c5d34b6fa5c220ac5e68a6527622f3c0ef889f101e205450988d711ea13e428f8b6f173213545c18b4d17160ea410889d2a7634b8441588e917994da61329368a5c32994400881128e928ae53293be927f1bfc49f49d388b61d344e949f18ab627c24c8ca2b0d6a264430786f71465311e3bc92e096b7311c5ad808100f62eca623d3b1188d52163c18584a9070cc440b52e18d3e0e64970888488931b3c2248006a9031024206908880d70d6414e4007800e0af403586dca5e74bcc14a532386be4c8a8cdc421083610248cd547fa8fe00ec01f9062a8ff40cc01e9116a8fb1dec210803b052951ee3bb8294830310ac0c0547985860a52004c2ab00120c92a3bc82928eb475446d427584ea336a66cc6f119b1490e083894d248541be8378f4c81331bec04a8267011a0262a39c0cf11b506760c1819ca8e351ac0f3868e838709a40e1546f8b261742a36c025003603faa35c7030dfe1a3a2f1c5e30c6142be95d82a10f0a17421f3cda3250e3812170d0af05c106069688181254e1d441f34f899f1215baa34c86f07e5092e10881bd0a02092aa33c26f02390236133808ca8cb0164016812d0109518e3ba8a05286f15bc4db895ca3530c140fd80aca32b41f4199909899cb033c672510ba352442c8cd840f232946a6a1b911f07fa46a2a1bc3fb0806444a141c1bd0505070e0ff820703521b540e194368aa713d413484970a1e154aa30c63303d9517e38388c8a8af011499dc78505414c2602f82aa85c341dc83d82e1210940c6818840d222542be85782d705a64312857d0af05b64292682d089202a1a7c840420984122832496c52527d2476a130c21304c24c220cfc92d033d1ace93792410d651c5e38b849e855f1914a2782af133f27ec4cf4cdf84ca47724fec5a90add278e1a8927a91c704aca188e110cb238b2440c8191475091e10884fd048d025e9ea809711c62204322865b13c627f410884fd101e202c6cd84d70a3e196c3228d9b162a1d1c383812b1b8e250c22d81df24824ab446b89a7093213dc29d8a0f1a09280622d853a93fb202ca2b49e384d2202c712488191c6025c44089e313fa347447694511016397a4fec9fd13c6220404b88e30e0e27ec50092411452044427481b326ae203c405851f0e8e206444f8dc703be0ecc98649e393fa22044718269012e337c4fd8d1d13c5337e92081111b6a2f2628f880e93fb4f5444088e304d23764476880b1bf522060838097113e220495889fb133e0abc40c88da9103220404b49e3a8a238824cfc249048e1af44f1494da4de49044fe48e3812e1cd4120812b133e09da157c949055e3d1435c861c8903041c920926f256213e447188190901025e09583ef012e19144058bc8812f517c13483ef012e202ca29409799be0844a2f826907de041c99d92b1048e))) (q (ReplayFast.packedGroup 6 0x235484488b100e2285c83d834d110a40540ff81d91b25285e45887730a920f5c15f82ed20e61e6c02d82ab0f7e259441e89f9210e1f0c3f885a9102e1e2484048858662482c84288d5211222c4747907b069a13d486c83d7274a0c4c83c83730562100483f8d671b0613ec6ba45b786623a3c42f877f2046205c3f892bd045241ec46a9089116601c480a81ff03b22212264c0131ef600b40388035066241d4264901911aa42842db909f10be1dfc8118817212e07fc3f881d9116622163a38d928b6f1dec21082dd116251ec4aa895925be27e4442887f0d3a1a7c3a8909b241a16749d544c980263dec46a803500263dec83a90a10ef63e0434e85b72046425c20b82d91166221426492ca8b6f42840099075213e22c42db9097069a105c354cb8701be36622dbc331006a004c7bd90752142427c45882dd1f021dec2a485b721361e2435480510b0616747f08a15142e4b444a892cb081642540c3901b26d6129424f82ed084e422c3cd92a6a0372314451889d07e916de7c090a10aca16dc80d4f81802641d4850877b066200d47bd802d00e23e042a4938d2136406c4569023213e0b742d48fe1142e26dc4fe85ef213a2184a35873f28e1408e2a483072645406e01a83312036427c42f830726e9406e0098f7b006a152483a877b066200b416e88b10b523f8450b8951136e4b2c4fe840b0bde425484e84f3274a21849054fe18f861f143cd883b21160bb41eb4f81a1420cc401a80131ef641d484b841705b222cc965895512ae256496f891113f23e0484f8fe10b3a16a49d5909a9fc34834a32879b1fc20dd48454f819d22217c3bf920b102e4af4960909509864e927bdcf7b20ea0d1484c4f7b867a0cec83e4013866249f48308013006a0cc43c5806b11aa2e641a64ebf8f8649ac0434e3ba75208fa009c331006a3afc0098e3b01ae3d7e93e823e9c77028484d8f7b213e1e2c03891d700d6235480c81ff212e428434f81d9116a317a009c331006a3dec3c58ebf014201c419e8f5f0026432486b90d523ae01ac81181ff2182076445a8d9280270cc401a8ebf24fa0cf41988f7b0f16028403880132052408403581ff203e22cc81385a91f0221842e790250bde38ea7c0c81709ea1fc47becab123b53dee42f82fd26e9364e62a80df1679004e19e878b005a0cc400990d100d6431c0ec8b9924c6437415f82e50b52424402d8087121601ce9688a048027156c05e827d005a01c406b869f14ca037c49a823f137e01ac0ff8c4f00e6004c0c88d929d7f3afc7afc331257e035c46a823e9d7f483c6e6c33124f9264684f833d219900d61988991006a37346e9878b146a475c02980451d7e0cdc80c909b1dd204e446a90a10d3e483c5324ebf932200d46e68ebf11aa3e0a75fc991006a374c51a80451d8e014c7bd83310f16475c7af869f24c60afc75f8a65074e0eac09f8f7d1f0238a46cf8a3f08323dda7c0c85310ba3e047bf87951fbf22c40fe4ebf90ea1e2c8eb920e9ba7374c7b883331edd374e1a0833720e9373663283431a0b0cdc84c4c659ef20cd47b84a35866249ea01ac99121263dcc19d9077067a429c198878b23ae08dc10a8219203600d493188d505460afc90790b3002a014c02290ab1dd61a7c3bc8a65146a037c9f9813b214624d47f190ad07e226d49a5862505624b4485892b5211926461988f4f1b9a489c8ca82330456467c6e992bd102e13cc06288d501fe31943938991003201040268ebf1a0a42cc83b877b1b8e428c9de83f09a0b0ccc6828ee714ca04cc09f8fdf0c46420a8cad48f066a46528cfd19f244f3a4c1998e8ea33f0cc41198dd30f123afc3c387710ebe13cc06280ff00320fdc8cf83332166371c851519fa112371c83c4ebfa1020ccc8554dd3a0360ccc80a49bb9376068a6e7c59d015d37367a7909320ea0cc419f90990466406474884f5018a235407f90a113220134210909b0d3e29941d38d7c9b8f1a7c01e8a35830621b42068a3499db33b429d4dbf89fa34fe108949695531c0c451848f155101de03b8d3e9b773afc0578041046d069e0d392b8971f2e3c7a64dad913e4ab43a38887119a1fc423b41ab83561bec1024d6989fa119c3a681109acb162c320861c99f313d46b44c97913e489a04ec23f23f203e4905409181220274a214c238d2a4ae42b68051110629325c7c9df24de15d21d1c3a325a91c760ef8746841f1c7444f8dd3268e36ec10793211b8d083e38e86cd041e325c9d6871d268e36ec44f8dc71ba5083e9a38dbb0e3a227c6e9820f1b8d2b7e29d83811281083e38e889f268e2b7c6b2849f041e2e3c2799488971f4d1c6dd8c231b9e2e3c38e889f1ba611f46d693e71282135c920919f134e13dca17853a841f4d1c38e889f093e3594366873b1b76308c6e78b8f1ba611f437986d315be13e49c38dcd041e4754a288dad0422250414584d727da4904038807d00f6063c4d38dbf19f24d7429d85bf073e50bc099831509ee0e2c802545184324af26e7c71d0d9a51444b48dcea8a31c7444f94929b8f23ac6e74bcd80fa336429c81448e3b1c7447a8c968e3b2f346e793471b761c746e68dc71846237c27c8d6508e2524c25c92b91b5a063c4d04dc7a8a2524a38ec71d179a373c6b294911ba61b849a38dbb15be36b49f3821111be236c40c81df07220dec41c8831106a) (q (ReplayFast.packedGroup 6 0x31ba363c8e9069e4c843638713020e31dc5eb92fb178a4a8403e8c69112a31ac633867d037234dc8f5471396e62cfc9508b6316ce4bec7908b648d8f162c37788e9069e4c843638b73165a2cfc9508b6316ce36fc4a08a1b12921bd47a288cc8d8f1bbc47492fb0d8e083c63b88970f5a5022363d2fb0c821bbc398834f264209c43898bd718d24a8423e807d112e06e45e28c6b18ce1b1c45283db07e63af2389c6410b160d3c9908a0f12923d1433286190e362024366889519e21c4c0da8bfc941f502450792a11a3523361a7873b19e218cc97f8b6a8f5b06f438941df97d20d3c990880f09f209c49b0888d10ea003c0ef87ad15722aac3a48a6e8f5b0d3c37f8271113e23343a383e50f5a4d820efc34f0dfe4eb4138874726c22a1c0ef4209a5ce0822044c6e30ace18d42c5808897d31d141a74bcb9426134c437942c933f041c131944f133d28ae136855693fb3cac8f5497d87ee114a1a7c34f086b4d1c007434f886a0d3c47588ed1abe203c44f8abd04e21c7428f820f28be3014232897c886b20ac1a788eb0e8e28ac46d434f869e10d447c8d5c8e0348cc4eb4435869e268c00788e92606356a1a7c34f1aba345421a92fb1acd0d3e55d874703be0d3a302c03313f90d3e44f843504e20d3ca2f87011806348c5f4800e84e709cc302443598ea300c693800f04e2284c95087871ab623a46ae889f0e8e221c5e5843498eb349c00792a11ab623a46ae880f0a3613e463a84b91426355469c8d1499db008401381d126ed2fd62328b7199da3362507c94102222fd23eac69b0d2a1c8c78f42718faa3464a2693210e0e12443a3880f113e1d4c41c8519106a0dec1c888311aae2314a08877f018234bc45f86990f720fc44af8215137208dc1388d5b18ee025c5b942718faa203c27c8d19092e003c1388503289a1d1c1bd883126420e4441a8d57113e504450788d709aa1164383853b135a28a441c881911da4c345b88d4e9a5f1db46974d579116221c1e68d2f83962af2696c2110d4d348e68a8d2f18ea36fc6aa4d1984e21f5440793471a31348602181b09a33147c24d4aaf833241ba37cc6f90ada223495c88c50f064a7c0d79324929b223446b47d5a68e4bec138849c8a8b151408747d18faa14ea228c107129a4f220f1c45103c50eee03d821127ed09c613883bb02fd09c63e893210776203c1384aad8dce36fa51fc3db240d09c63e8849f04e223ea3e8c3bb0fa2003c4078a3f1aba23a446f8d5b1576138a51fc3bb11be203c3e8800f11da23ac6af8a2b9586138a3e8c3bb021d125603e906e891f06645c744778e561cda1ddc459147e1254247849914561bfc15b92190fa22ab41dd8a6f08ed2ab637f82b724322aac23b47d18dfe0adc90c8aad08ef1d1c44f871d106211da1ddc6ff056e486400784f90776148c3a38519113e20ac4188d190fa22abc0ef84768fa3135c1088dbf13a61a9c0c792b91aae01e41d987d09a331d1c418889f0dfe0adc90c8a870e3a11de46b88c5044a11dc66f8c738d321d621ddc1b90d761bc437385230e8e146441588311a3247ac4c683bb02222a1c6378c730e3a289268cc747106220ac5578d2d1a52077c5124a2b947e12540078499091e13e422c8d191a2a348460181b91a46148c28c8c751a5e084499986a7128e1aec5154d23831e066495c8d549a33003c476897d8e8e14644158c051a62348c68b897d0dda270c6df818f2572355a51fca3f1a32143c00788e911d6356c55d93be9acf348463a8f211a5d346668c8d670a1e003a6b3cd5d11da147c29185191abe349463c8d33178a06f4688c89519b713a47d891ea947f28fc66d800e947f28fc2a2811c99b71494990923892fb148c63b496b80b216a4042926b0f890fae25e83f2802309f4194896b12fa493c00883ea988f1fc442a8816942f16fc8b448f78c1623da4fac783146526ee0ec802f010d01ce3ca87c100e62852442c42707e91efe01e8c46873300f41cc475186624a120c0c18303011aa649a803d0d3e26ea2a4c2f11ce9129618388c1094913b61bd88da853b1dec2d482dd259625544ac92df13f221fc3a887c2850b217c14241ff8f361efa009c03500260a747bd81ff06763ba446a90a109da0c142a49023213e22c444286a9094a10840fb9018910b0a740ff833b006a0cc40098ee909da0c147bd854907ae21543a344ed853a07fc19d80351ef6004c77488d52142425c45984170d520d3418484ed26450a76009803506621e2c3de8ee9067a3bc48eb806b1dc23bbc14e82fd24f6014c77989f51df2106444249f5866200d43c587bd00263ba419e88d51de122167778ef7116e3b8477c834d0d3e483c6d0429d86620a723dec0451a2107fe00980351ef63b9c83a81ff210a0c2427a932283ff1ec40ff908310c2235484488b10f7a028c34584f506620f5c18280ab20f60d3441c8f7c8f7b0cc4430920b1d1e035c34792190e7e336c36686cf016a13d486c830505de41ec8ed8455274a48c411b41ff83fe16742d290810993011c52641ff91aa13d484488b1108e1ec419881ff07ae0c141a68bd501be39720ffd089108e215484387ef0f2a1ef450a89f50691004e01a80131ef6132419d81fe8f7b1dcc45887bc8b6f1b5c46241ff8b6e421446a9089116207fc4309083027621543a38a6b178507fe19885b7210a) (ReplayFast.packedGroup 6 0x6ce22781b30e5e2bbc2c586450ac61a5c2268727151a082c08382631012092c4548ad88367093c2af856114ee06cc038807d15de1f742e886cd1789093e39581c590162bc20d9ca77089e191404b8afb138e27ec4ff8a210cfa2b64454844f09024bdc5464097913e093c0e281b3012e113c407874709f2206424b8af7150248843ff8add152e33b40dc82110e062e0c5814497849e025c22787471032227c9a3942b092d123e1089398849f4d1c12743c394de13ac200840b2061093e0d980970ed61db43b3876114ba151404b824f15de071453b844f0abe2bc42b6874715ea2b2440c848e849f025c0d9876b0eda1d9c3b083c3049d11764fd847683d7442c0f58bbd174d07ae8858413174d07162a981c508ba06cc04b844f14ba07ac24bc44d151907ae57b86450abe08440de850103da0f3c57a41c58e0e025c34b8561038a07ac56c41c5a76606cc253876b0eda1d9c3b0850b0c3a125c3b68027038a228c4be450b8ed61db43b387610a1618760e5820e88bb06cc04b844f269e1dac3b687670ec2117457b863d0abe15b457a87290ed61db43b387610396506457887cb0bb218744e585f28c3b49bc53185748a8b072ca0c445d95de2b14127c1cb15f106ce990809703661d149d88a8c8367025c22781b3056e18cc3a28a77049e01e452e424f836a17641088a630c3507060da86be8367084404b844f049e041c0e08a7d0e8a29dc57c81b50c8e29444a48f4512520ec40d9424f83821bfc3a2867514b907063a28af083672bbc2c5807d0c3a210c0a24097889e025c0e0854509fa084412786ff133e117453982b7114628dc31981b312d229540838a7f14f229ea53fc5d9222129e61d88a791706298e40c8746933f07041279321084e1bfc44f8cec8ceb19ec39d445da642093e22e876d0ed61d9c3b0944d03962c920e0c45d012e07041278a808a8b117454b8097264229b222ec44d08ba23b4a268a9888bb19d427e821111da11742a281ed03664d5a22ec44f0c6618f4322845d160a0fa45344545913e2f142a24675812e1134536821109fa157c33a856d14fe07b440781bd0a3e29ca33ac44f0c86117454141c183824d5a04bc44d012d15162af856d1639093e44f824f0a89025e5448941248227ec10884fd036a113c2af876b0eda1d9c3b08a95039615b49a88a6308ee157c2b68097161a19d458540978abe15b42b18097133e202c07c8b1d28c218424cfc55f0ada29a4532867588ba07b204bc44f004a00840958645020e267c04b81291a3a3fb45808675163911de31b8476952b1bfc0e9889f101e147c6764a8983a6157c00d85630d2e009c407856d113e2a543938a89036211c426b819915561bfc90c854519da0894223905c9557227c3b5876d0ece1d840e58bc51531298e53186e7152736fc5674a87836a041c5e64a7d8dfe33c21e1c6830785298e2af856d1631093e407824f243128de4518544889f28dc53e844f15e6157c5318b130dda23ac58b934d089a203c2b68ae715262b3427c8d3f1621298e51b8a7d089e2bcc5438b1711d22c549a6844d0d5e3d2c5738a9314c62f3c57f4a87946e009c01086ff113e4ddc54393ad15ce074444f86ff26ee486451b8a7d089e2bcc2af801b0ac61a5c407856d0e4e2b340c284471622089423884d703324172543c51723c633b251bca87089e2bcc47588ed162e513458a444f9a4e2b345738a37089e2c5c79089a315252a1e9908b1294df13ac7f283ff0812444a227c44f146f488456d45458dfe4dda181c30328ad113e22787451625113e013876d084e0fd456693531622006c2278ae707b628dc53e81b10332117c80e854520a928de2278ae726a62c443ff9357152606cc108850103da117458a864f0caa196c5848aff202e298a0e6c1cd26ed283e3b687610ed61d9c0e542b185620f5a4c8c4791e3509c60da8270919b1b4c11292bc9177105c96547ad8ee616a41cc471393223dfa0f1c6e303c63d32377c12f1d8d1b1e7da8f8b06663e8a30cc58b0ace17649ff92f10c3111a603e84688237148c08d46b98ace22ea2c7c1c121f505e603e86ef036a05e445b825a88d311c4557443b88e206649514437820219b221ac6f1146d0d3e4f589df27c5096e08386410b1606d412d8cd885c31bf42e142718de201f40bc41df886a0d3c0ef8271086e25a43f586af04de1b349c7922911b60dec41a838d24460304170878b061d0b86138850324c60b8221bc34f26d2077c3638b7518f210dc3898d48886f077c3d68d53020e0d3c9908c07036a2afc56083b11e9635346af85d90c760ecc88886d3112a22a486c8d25291a34cc232940925624f441088947126e1ae42c7866d0c3628bc23480dd01b610ec21b91b507be4f023d6c34f03be1c4c9018d488e27077c1a79321180e06d43898d331282251c5108cd908ca4bec692471383be2b0c9e546c7869e4c8447486c70e261eb455e8c0516e631dc03e828b279634c23d6c8e90d8e1c4c1a7932107962db45ff8c71254201f41458d2a8e270d3c3898f4b0796350a389c34f1a8e480c6a846c791d20d3c36387ad0e2623346a383b116e623a46a585d9069e4c8460281b50c76444436988a921b2083c69892871a2d23361a793211e962adc5fd92a10de6344c6948dbf250e351468f811d1ce24c645584713820e1c4a3d6cc771e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de41cc435386b60d4a1aac35527f1034e06987fa87bb0f74013445d8de24ff222bc3ab0bf1086e371821a889f39c408e43df8daa4db21d6d2a127010d3e37692a285770c3c0fd831084eb0aec22b4273a07e0cec7b2424f8a620eda122c1d9010d08763be92930525073602689f70c1e4c6c52641c58c6e2f1a0e0cf691eda10047b3407b8dca1a4c398858b069d01de32089d8804f4d3403d8077004e113c9a38ae3038a2ba44748aeb1e961abc0e041c5804e4d1c57188eb00ed07069908ae514b619040bc8a7480f7113403d41b384ca14520c6c897037227aa040c49304e501ee013808080ef06cc0138081269a01ec03b818d004e1d14571407b831a01dc013844f03824d3403d93bd15d501ee1228a750dfe01ec4b48a5a80f7228c083864707661204491814500f601f454f8aa915c907060c681b300ee1bfc44f932119d906ce03b93b1031b009c0c6934d15d1063603b818d0e6a1dac3b687670ec2072c013948b15d50636a268076812f1ba42ba926f08b902069a68a8a80ef009c9a68aec804f4d1c03b818d004e0874040844f038a025c09581c1048206cca1f81cc8367041c2af85610dfa028c13588e9150622a414581b500e21734319867314fe2c3204bc077031a009c10e8081012e06ca0e2c18d004e02040e088e9041e3c8456841c180ee063410e81c11532071459241c1810223a401341b391d229a481c8b24831b020401388eb031a009c10e8081038206cc540824f0abe1a0c4548931152e0a2c038896d0b9d093e10e81c10366063497b81cd843a073437b8b1901022a0401386f315262a5a0e6c0811502299c013847d089e009401088a9039a4ddc54b8277025213f40838fe7088e3faa0e0c18d287e08720c6c027043a02042278077038206343978ac515ba2a8c53383ad0ea62a5c6b484d9101a2aea0e0c1b315ba2a044e881c114ce1a0c2af8561089a2a5c5e2828b0d9a48720e0c4fb089a203454b8abb0422041c26c83a70fa106ce3f5855f0036158401086fd049e19fc0d94077804e23ac0404027812e0204013844f043a2c9c13a84eb163e2c9c39486e10e0a283c5948ac514d6191439b89fb248214fc2268ae102222a6a013c097004e4c8454240278102025c10e8f4b207229ac2278b290c8e0ecc37e84eb163e294c25385590ed61db401380250ec200841d893ad161e2a6c09485d90e5a092c27e8211020e06d40e0847b0d661634336911111a2234c55388171246272c06d88a90be605141e083f915c215ac03b83df1ff913ae2758b270a162a1437b876b0eda1d9c3b08f4b20722ca48f08a6b09ae11c41d993ad1536187627e85538422151608387d089d713ac285c55f079d13ae39a8275950a1bb4251880b161e11dc22689fb153649044a0421d84ea025c10e80810947283c59488eb164911fe2328cd884eb0874040809704ea2c1c4748b0484eb020410e827504de025c3b0873f28ce48a436688db018250cc9b24275a6d24c8404b844f04ea2a144748a8284eb09d44a0894712922884494847f14d623a4534447f8c822a1a13aca9b11d22a6210ec081012e113c00d85630d2e0094010821d04ea1abc99080af09d6202c40680ff03be1c9c105850b08fe11f425186350a8a295c03e83a701be3b2c4308ed48a8b18d423e86f10ac61a5c393820b0b16129c2af84fd04964fb40c7935d1436525452c450b94aa29b453d8641074e13f408380df0cd913ae9d686cd122d128e530825b152111fe2c58b0f14d62a6c31a824a877720340ef4275843a09d43578a5e84eb0874040844f10162d344068afd151e077c131c63b048713f4108810701be0e9c336421d889a020404b844f043a02044758a97277a2b747908ace843b2c9c54d8b070dd208444058b0f08ee27ec92093bd12862b82040c44d0101071637e93ac836702b42e64081951a08440408a5d012e2bec227876b0eda1d9c3b081b315ee072c3758af90fb607120d9c09715f606cc550808114ba113c08382630de611fc1dd408183662a8404b8afb00361d9c3b08021043a2bdc13a8a7708fe1fac57787e701661eec0408f3125f6128a10ec09715f61cd40d9844f09d62bec9818a8d043a2bbc2c586eb10162bc423b89fb248249bc0888a2d282a2b6210ed303151a2a8457d8a070d0629dc1f7847f10162bc431b90c3277a128a0d9c09715f6113c2af81b314ba090c53b827515ee1bac2858f8715de18f44058af10e5608744058af10abe3e1c577858b248249bc516881915622b6498181111519142e04b8afb036629741218a7704ea13ae9a48af8848706cc52e8097089e090c57c84eb0d5e2bda275c55f15f23e1c5778afb0de618f4a0c8af10e561134546873713f649049de943c848706cc52e80970abe1dac3b687670ec220ec12181cb20724ed4577826f28ce48a43e590d4892f4d7495f903a848720ec0d98a5d012e2bec3da8aef20724d220d9c09715f6113c0d98af9092e4c8453b85630d2e1c9c1058647003600849ce8107036a05e41218aef128e25241d880a314063d1457882250bb2496446b9111107a21d445490b715b1125e0d98af9012e4d2457d4263a64229da127c55f0ac2098a0d9c1b3049e2bda131c6fd0cfe507a125c2110495093e227801b0ac61a5c0108f4b10161c9c5778af10416162c3209321273a29dc125c1b526f9) (ReplayFast.packedGroup 6 0x182e2f5860b043a3aba3d4c0b11d5216fc757835b01de3ada3ccc38f1d691e5e2ce8796849f00c416a877b12a225d44a792d101720cc4a02824f1d460e2c75647979d4a0f7c32f82911d69197e01882d50ef6253c96880b11d52501475182f50f4a19763bf885d0fc90f7e364873a836f04fc16a80310eee212c2d5848b0f821f1432e80850002197c3ca87990f2e1bcc2ec81b7122a275c30f43b59cde02c475483b50f520f7c15f830705da3acc751805b00621dec4ab891101721b4c364873b06c239f448b87fb0109245e34a859d0b523abc30493aa8f531b242a7873e87bf39bc1ef87a88ef702e419880b11d523e443bd87771d6e03bc75948bb86fa0dd475a92b51d451ea605c86b70f5222ec47bc3611cf922ee36987fb92fa237a3d4c69716ae2d7c4748b610e3a1d1c49f82918f3e0a4235bc6d3058a1ab69b98ea287bf1b241ef45818d2a1602341c6950a9b1a6c298c1f71a41124e2498e90817302e436988db09530dec46f44878b5214c21efc73f02de1cea1dac6c91a750b4e2a78e9081df1a6434a87811182224a074c1fb1d2102e675281df068202e473e40e78d3e3a3205cc3df1d560cfc0ef40b181d23a8c0738eab09523a94299833f05a602e4077895112ea02c41da42ef9d6a0a4634c86970efe2ad2058cea501623a1c7558533071e0edc147c8431d6902c6095812f026604dc73e8e6f1d62010403182f7016103be2548ea505a6039c755833f01de245c14740b9922e3a440748ea30a9a39bc03184a91d4a0b4c07780e71d560cfc75987770522255c48e86970d2a1a6c243804705de17042b489f700523ac42f58e7d017204f407244878a9a39bc2548ea501ce3aac19f8eb305023abc243836903bd121e0748ea300c612a475282d301de039c755833f0eee0a444aa8993008205741168e8d0d06167405781d3090d1a0e2548ea505a603bc0738eab067e1ddc1488957137a03a475186990d2e501c1ad8eb51d6e1ea45aa454d9d6612a475282d301ce3aac19f845905021a5403883170a0615342c08368895303a475184a906ee3ad214ec8b50539149e0b78e90895320649e744539d5a149c22c86d30daa3a9c22984a9085236a2059c0410da21b2405980ad02c2172a2c0c59d0b5216ac7578a471d61153601880ef05a60a3c4ab891101d23a8c929848b1d6a0e3c743448b80b204cc04242ef808e1a5450e40e781de03a475184590d2e1a5434d86d30d92267c746803b091639bc0318e9105de3a94169854d1d6651ec4ab891d11aa3adc46588b51b421a7c7578231008e39f401483410172039c2f585688a9b1a5417b85c519e63abc34f851591aa3ada243c8b70a72121a177c48b1cde03bc0748ea305de05a42a685151d660b6c46a8eb308b21b4c3648eb7119622d467b451585de4c8a245c99f1d1a03bc0748ea308b21a6434b86950daa1b2403882d903b208145f58c1511aa3adca3e869f12ae3abc488848b0f4a0bc43c18ea50a2a1dbc73e8139068200045f9859d100a4eba28ac695009a521447b859d1d6204fc000448b9d6e116436986c91d66232c45a8c1a87bf08c474840ef881e10544e88eaa81d31164152937901d2103c1fe88bb07be3aac25e8ea681d34de416186951242255c48880e90efa1dec3bb8eaf1d6e3acc4fb85c51cfa39bc01b805b12fa0214041859d03b21ab474640e9a6f203a41bc892101de10ac75393790d32109c34d83f9097a3aac25389551336122a26fc15d1d2103a6490937901de10ac7538699084e1a6c1fc84bd1d56129c4aa899b01d2122e7528533067e137a074c2c3124203a4757803f1d0e4bcc75a837b26f103be490894f25a24de416182a9054e1e7402f8eb507223a1a049c0430d2e1a5434d81b119de34340f9809301dd0f5634c869b091503a64ac89f912ae244448e937905861a544988e7d006e14541ea8eab068a1a0c737805b12fa02142ce85810bd603a2341c6950b8a3acc3cd86831d621fec2ce86b68ff71c8434a896c8d071a542e086090b010f564988e7d0d2a1a0c3fd8e6f0b8218241ea47fba6f2016c4be87fb13a33a344cfc22f1d2125f6096897c8a2b4de4161804700a239bc746805b03b21fec28a897d82723a1c1bc8ea48d0724c473e803705863ac4341804700a239bc746805b02761fea341ceb11cfa25644fc895712221c8434a86831d661e6c35b859d12db4fc42c046838d2a1714a428e6f0b3a016c34149318d2a27da490c92105861a543be877b1d5e3adc4fb8e7d1f820d1446a8eaa924351e448bc03b006e3a3473e822d1d2122ee1fe94451d4d208602086970d36030c9fa47ff8d122ec475847fb858a00c420a81d9265251e23f3d40d10411f7630a922d12c6248408647db8cae196c71c47cb8d2a1c9a3ddc6e323d91cde70794211aed1cbe39786530c9e2ed2397cbaf0cb638da395c47108e6318a375c46919a11b1e4748cbc83d707ac5d3910a83d72ecc0f546bf8fde4ad494e83248d0704ec04246758d8e19d487b833721cd19d61a0833b228518de6e992e08bf320bc3a345f3a566157c110935c8ab301f47a3453f8b5215c2224c6db089114c60199462843b00fc10e4515805a4c02285c7791b8d0226396808880ef1bc403b44eb81264dba249c16923510abe08382ae87bf1a6c1ef447b85b222ea1f5c43d07d50e660388ed286b7)) (q (ReplayFast.packedGroup 6 0x3a5c20284071d1a1e3c75b403b80163a5c1ae800b1d2e011c962803b1cde002c74b8047257e3a3401782bf05ca0be417e8ea31d523acc02d879b00d23abc2d4824512164b44156842708564abc753406980164a1474b40478076002c74b86d30d923adc0238069057e0b9417c82fd1d463aa475988cb0ee622d49d08eb30f3639bc02d86d10d923abc2e880330b521f0c50a8a1925a22444156808708be363a034c00b28163a5a023c00b1d2e1c8c0238ea905f201a47598785267201ac11e40699d1a002c74b80471d520be49308eaf0d3e00ec73786d10daa1b243d885a90ba201a4100854f015a24bc73e40ad8d2a351439080d7015a38d4308816f10c20f5a056c0df04ce2992034c6d10d9200ec3d885d11cde3abc2d487210d2a2d6c748816302de39f475886110bde38d2023c03b1cde3a34017800b1d2e1a5436a86c908b207641028047057e0b9417e8ea31d66016c3cd8773116a07f4757928d0b3a3afa023c03b1cde07640058e970d2a1b4c9308eaf0d3e2fbc16686ac8077002c74b851100160d7474b400b8d2a1a6c0588ea900d2002c2988e8c80173a440238e8700760394759800b015a3a8c163879b00be4b343bd40b3a5a20aaa056c6d326e5002e0588ea900d207ec0238e8700163adc01d80e51d6602e41408ea5015a0b5c020815d0ef6253c96891511d460bcc99e404780163adc03480b90502011c74880b3104202b2059c0b11d5201a40fd8281017203a403080e51d660cc418280b50166167473e837d06ea3ad475182c7107a3ee2023c0b11d5201a40058eb700c200ec34a80471486167424980e51d661ddc75282d70ef625640d089f90f323a8a074c153029202b646a8368801701a400580ad02a23a4206ac0470ad102b600580b9066200ec0728eb30eee108414b8957137a01a405680d51d5e0d6c2d28eb102d63a4206ac06901721c8c39086970d36011c0d08ea300c603b406a40ad80160874034400b81720cc401d80e51d661ddc2108297129e4b4403480b11d52002c75780ad1d46068418280e8834303947598069008e25644fc86951d4a1e242c2859d0b8206844258eb081d30394759879b058e03a49848e8681d301a402380b1049e3aa2056c069008e02c475482f300c603a405641a18eee0b1c3cd87c0801702e4198803b01ca3acc3bb8421052e255c4de89551266253c968806901623aa434c869b0d3e0d6c2ce828f057e0bcc75181a10016060c4f088851d4d039603480b9066202c4754869506161714757803f0efa039412e8e8d01de3adc34f8421052e255c4de88ff06b61674147c0b503a6068a12ec0690d2a02c42a68ea8849f03a49cd40e580d2093c34a85c51d5e3a4414080b11d5202e403486831d1a39f4095803f066205ac0b481511d620da474385ef11aa02ec75b80e524d224d2127c4df00d108760b48e90836f167405a4069851e0f7c10e8eb11cde0974743813500b21b44390862b036e3a940588ea9049e0c1c03480310ef62d645ae89570c7a4f121efc0b9036e0f1475242d38efe152212ece6f036e3a941ba8ea3058a00c412e421d836e3a947378031043a0dd475182c504bb1dec4a792d1117508760db8ea501623aa41698e6f1d0e016412781b71d4a218c0588ea9060e01a401880b906621c8436883df051e3a443bd89571222149c757821d0b3a1a34318879f0cb9087601887230e421b4436a8087043a074c2f582770d1609741bd86308a4f218c39086d10b7e1e0c50b868d0f3e18c21efc1b70a4e3a92147ce6f036e1adc752424f9cde3acc12785ab122e3ac2127ceb31cde00c416e877b12b227e43bb824f1d620a3c1ef8eb4849f093c73781b71d4a02e409d88f6851f3acc127812b1cde00c416e877b12ae24440db8ea500d202c475487230daa0a3c7438059010e3a440e9854f04ee0dec12e428f836e3a9442d8eb3049e04ac03486d10d92189493294590d19093e737803105ba1dec4ab8911123a06dc752806901720cc41478eb10c163ad4127885b1cde16742c08e7d0cbe17ac07280bb1d0e056c69e465f8b3a149c347460b9cde00c40db8ea50eee0b743bd8957122225644fc828f1d62245c1efc795077f20f43e0428f8b56093e042805900b63a1c1ba8ea2836f39bc01880b906620b543bd895112ea093c758813f036e3ad442283b8836f39bc1278eb1027e00c416a877b12a225d44ac89f912ae277448880b9066239b434882911d66212c2d581b70f8a23ac1df424f9cde093c48b828f05223aca147ce6f049e245c759859d0cbe3ad2127ce6f00620b543bd89571222122c743828f1cfa04e4042805b1d460e3c75a8843049d0a3e73782d500621dec4ab891109163a1c034814f07be3acc305828f049e215c932424f9cde093c75a428f90764994147460b81720cc430543df85aa00c43bd89571222122c743895913f2253c9688777245e3ad41c783b5940a3a8a034ce6f076a0f7c0348eb3122e1e5a3ccc38f245e3ad23cbce6f076a01a475987771d4a00c416a877b12b227e44ab891109163a1c42487c10f361e543cc8ea280d33a9401882d50ef6255c488894f25a202c4754879709163a1c3d48eb5280a3a8c17a87a500d22ac415e47a985aa00c43bd89571222122c74383df137a02e419888570c4a0e3c751805b010a04ac09c8e911cfa08b474687a90ffe) (q (ReplayFast.packedGroup 6 0x19040bc43b58a0633041da8b4d1ca90ed628d850319822c2c47588ed1cb2395c44f87470a5a4bdca2d8825104e235c8a683b48a37140c660851b169a39649508e5511ce395a281c5031caa182c2818e5511d6513472c45038bf6395c2818e590dfe180444f86af056e29945b788f10c511806281874b1cb1140e2fd8e570a064c8462745fb8bf623a472c45fb80f229942fd92fb1b8517ee3008c4f0bf6396428188e91cad17ee3008c4f08ca13fc3128e570c5217ec72a4629989e0f2c726825b1c6a19fc15b4625961623b466f8e548c034c8472a88eb1cb21804305c8ed1cad180627f85fb8e8e516c40c82af1c99140e950847d036a37c44a08947144223ac72a8f4b1c6a2f1466c86cd12d229921b4cce306d2140a2e2c04525d916de2db85c5067e0d047eb45c595a6461a2dbd11f22060d0c7cc45af8a62461c1999162883f40b420f91028b031d54a3a454f884245da1e9ce8b1d361034750432b81e6029c382832b012a4baa1e8c3d307a11536403880b0ada287c028929f14990ed61f883b48a933c7419c8f0e8a671dcc45880e88a630ce419f841b207d149e019896a87bf158c1ef4515a2963efc19e91828a2345fc7dd833d228d141619b834322bd137e7899161280a44aa268cecf1faa50147cd44c5897e131419c833f2125131683b833520e912fe83e90990666429a249c5610ac618a40134461818e0cba22ac6cb0b6d114e39687ba8897112c8869155066645e2225c44b22860cfc873444b86720cd487b44459112235a1efc56107be009a202cf4f080a49ea218c419211110160228170876b23541da43df8ce218aa1dac87312950d96022927a86c70cdc82590530802413218bc3172086455c206914e862f0c5c82483ff22a50c5e20c840120810bce7cc833721e50bbe8d6905f0842443a16fc39f027e04cca2342cd906a229c47242ada48a1cfa14cc11d264206c214bc46119d50976296825c851f12fc26285fa85131f5c8f342698da6339212ec703113e46ba127c6f1260e288430085ae848b091409b813f1dad091677581351fc5038e48c80e2843b0cec19e8e9c840f1d6c99341ff910e21ca0fec02d0511070e3f8879f03430f3446b41818e0617320b5c0271539054e7998f1309663c8a056c0ad1e1503be22f806a81db4cb440f40e980be07fa056c0ad2271039e3d3859a81cb10c48cc40b9809e4cea05ac36919c6077a059c78b262502c678e82d1230502b616e90e0812702941e4831681031c1c95b406b87b6463a034c8430a72083c620846d1c61011e165915080771fbc944883f0f2a25bc4d2881e801700ec005878b1d2d00ee0058e97008e00ec02292c28077002c74b804700d23aa401d8301012500ee0058e97008e0d94759800b1d2e011c36886c9250a174446a927d1d6e3a34737800b1d2e01a475492851d5e16a401d8ea505c61a5434f87ad1a0626d417392d1076901a60058e97008e01a41b2928480d339bc0348eb300163a5c023845901023a340ec86c90daa08143688eaf0ba216a460784190a2901a6737800b1d2e011c22c80811d1a01a473e806b05d6011c0058e9701270d9494140818d2a1a6c36a86c9009e06c4117820680d73a8c02d802d00763a9409c82df08b2011c0ec8083121601ac75383ff030101ae34c869b0da61b541fb944907e901a60058e970f0a011c02583630545011e755803b1d4a002c74b87230d321a5434d86d50d92011c26884d307ea109c225843d0a0a3a8c754853300d239f4035818f0126013c0d88e6f25da081c133813901620c541358a65082602045d48eaf0a96169c05640938e461a5434d8045036207cc11d406b8e4601a411e404780d2011c34c869b07ee3aac0058e970e461a54059804f036208ec13481f508a63aa2023c6990d360fdc0058e970e46011c2138069016a3aa42228ea300d6013c11e406b9cfa00ec752800b1d2e4bb404982ff1d6639bc09c802d00d502d673e8ea71d56002c74b86d30daa11641fd8455016239bc02282e925d9011e02380691cf9024e180933a80d3002c7a78e96808f1a6434d83f71d4e3aac0058e97008e39bc02292ed05d20bfc7518ea908560fec0058e970076035c02292ed057e3a9475583430e46024c11e404781ae1a6434d83f71d4e3aac01d800b1d2e01a4751804701620b9c05a804f2896502a05ac0d701671c8c11e40b180763a9409c807101ae3aac0058e970e463aa4299823d0e421a5c34a869b0daa1b2402781b1040e070c1338b7a808f002c74b83fb008e0b9c7544069805a00ec75281391d560d0c34c869b07ee3a9c0058e970d2a01a42158ea90162101420380471d1a3adc02781b109324742058c03b1d4a0b24038800b1d2e1a5436886c9016202cc050928d0c12174a059ceb30f3600ec75282c900b63abc2d480850166242a058c00b1d2e1a543c28081060203bc9d48eaf19e6039c75b406980763a94164800b1d2e01ac75980b519de01a405840b580163a5c1fd804701630c0475440ad80763a9409c802d00d63acc164805b010a242c96882ad280a1e4c177408180163a5c34c86970d2a02849469285257620143e6406b80763a94164805b00163a5c34a89e112c62444042859d0b524a34757406980763a940058e970d2a1a6c36a86c90a660fec6868b771ac20a6404081b11812076474640478016) (ReplayFast.packedGroup 6 0x2eac5ea88eb17a103ee46d86d70d9a4f3c1e080f501f61834345868f04b224842e840fba79e0f0446d86cd0dae229c31780f514b6172c07d85e9818a25f43f986070bd103ee1e080f511b61b6c36693cf11ae1e1c52f85eb100203ec4dc8953044e080c05790cf211e41f48658ef11236432252fcbb12195296e18485cd244503d64fb860f009a03d407f4a539d3a3ae4199800a872b143c1ca49c9a2363f4c19d915e8adb44548ac833b1f990da67bd8f78859f4d1c1b482cf0e8e1472167c2cf06d20b043a387e286d30b3c4e4836914a615b43d94a539016291e3fe880d100e51b4a3a49c9859e0b0442e84930f650b06160912d1392460a1f1c81307c50b3e1678a2d86f22382167c805059e274e528851d94a6147447488ed1a11147668388eb1a150b3e167851d14ad0b3e1ce82cf0a3b20144c042cf859e02b451681fb04ee147424d48238c26208a4c0ca510fc50b5616a90f91e3a0b748c145279e3a3ffc8bc917f230622dc29342d793020b5c78e42cb8596291a478c9d311e10b5e16b9180939f273c85342cb85963f44096900a859704ec09a8f56816302c416582c91e7100b602d802c94b3072c5524a57815a05a45164a5399fe33f44738d0094a31d1c1bd880e8faf1db42b186b70a051cbe32c872e84b30f04a3685910fae2a7441c8379240a236c2f1825901fd28fe0fb8238946f28dc51f42db9716476a167c2db059e4694161911a948f3cdc76781311db5290e51b91b9147f16ac79a4a378b4a169c79c4a33942e28cc098900d058e3fc2519cf8d058e3f4a516d07d211e0b1c8664a1d9436441c1ff903294370ff420a9056859f0b6c16782c7221902b60568a1b058e0b447804a1ba2363ce4162913885b744e487082db2261285e7cd81311fe5285689b8f0b026a3fca508c3871539242e1c1912d139203a2355c6ab121523c64788fb685af04d47ff41ef83de127a160c2d705820b2c88d42d7a1c20b5c89c4a0f81ee077a506d0cd211e3e847f441c7838e484a503d3b912f906160c286dc9303260479b81371db5273e4e78fe8940704740eac22d03a927f68708ff1223614cc88f49eb8dca17d24f0c7970d962b5a4eec26f2451276e9bf8af890e706f4439402d805a0212070c0e1200909b61368e3a93b302842df842e93a7274c767812f1db5274e09981391ead274609c8f3a92e708540d842e385c60b2489c43b784a209da004cf131e763c2c1db897712e64b3c9408008939f04cc77840078f4a230c00342d585aa3c04171911a85ab0b5c16a8f38933f167434440fd81fa077a281c5610a05160e2ce8582891716a42454981827e04cc80547e78f3a1f9c95a497d84461c9a0cec1d90339246e3be803f058a016c2d3943723691d5e02c8135021900de01b891b1f6500de01b875692eb0e340b547ada8fa01743d6490d90a60302245c0330eea122c935922e917b22f43edc6510fb507160e28bc081c300b4070890d09151ef63c5835d0f7925be355894f052522f645e864f176d22f65e08655175d212e3c48a32800f22f400340e181760382237c84b08dd1d2e9c192248ce31d2c232867092db1b9c21d496b866203fa4b4c041273524fe19883d68f1b1e3471f864b1c9d24c63258bbe925f2f7c3268bdc8ef7331c3bd8cd0925732a49018ca492430104792491d97be2f8c2b38bdc923308449e34917a61e329a21ac07d0de24c1c5108434922b3f24886833b22a909d6455827491ff35e42b38d7691ef44747ea833b22c110d64e7843491e33c740968ffe91cb1fbc40fc05b0f3a0aaca06881e91970cc4199833720fa4a947bc48c183ea50e2380ca3b0e0215d23e6c80323de1f34a3748bf91d22e7245dc8e917c920a64748c32904f23a46b946d591d230622ccc4930b3114fe3ba853e88931b5422441ff913a07fa412c827104a20a4013876e910b1d1c412882728b6009c1e648738a0228fa039c2d100e5218e37394948e17227c385418d8de60632125c63b0495215e335920084e3190413846ef9dea4fcc09986ee909711cc23e8bd8908b22b4292849f27d242f241fc8391bf51e0e2918a9c875f0ebc3c183a11abd208640c861e900b2f0c43083dc8fff15842b185028ff713fc4e947d989fa1f122bcc0a90af102de05b8574869f11c41a747c5a61611c43a6467188e2358a2b6c0270ce2124a2a6c56d0abe4ae444687fd0a991f063dc86b68f7718ac01346198c6605d22dcc6e30c6a1862237cc8d08e22f9a231c46f0b710e061c084628f5346fc88c82c7226d1e9e2f186888f3351cc64147978cc63c323c1c3af1a151dee2b38cbc88c70e8423146bd8d7a2382248c7890b9d0f8e46d880323a906fe24880270e0e227c3ec88c107c6325c34c83f1003e06fc5064755a17a14e4853474b982e116c61046bd9052009a2dcc3a10a7508262dc820886bf0d7c0ef46b79072009c45f446388c614ea356c3c103bd10961ed8a11084a260435e86bb13f91a469fd8e0527f637a49fd863f1bf11a0e31e8c488cbf1c0c462465da4ea0502314c6890e7518969c5868a8c1720540ef41458cb21bc403e8107028a09c22d8c1070b1619044044145907a19642c58d6513ae276c983892b0b6221240a24601814e47922fdc139214914b64768e008a0718c401343b5876a330428193471c310ed61da89a31c31146e132874082f3)))) (q (q (ReplayFast.packedGroup 6 0xe1c4788365016900b612c802d11ce5152016cba911d22f4a000c557001220e40138835000200b446f8503114a02d41c4816b23de1dfc3c381df09460b8a016c839004e20d43f88391070e23640bb8175016a0294047809b01521e2c2cd876f0d3211149368709030900060048839000202d41c3816b10224d5405940018aae002441c8027106a4d1c3f8878b0a061adc8ea8391070e147c34c8001018219dc93d84052826005402283150b3607ba000c12b057e0cc440a86870b3a02a4070831506a2127c0e980012272457c7e98f39201a1aac016400190920ee44bb92cf121e000402340e1815205c42ce8331057e0c0413380e1125a476c2db88e727c116de61f846d1b7103868bc8f2901c23f222abc0091072009c41a87f1034112fe529860712fa12fa2a3c89f0cbd14ce05a838901d1140e3c5816a831306241f844eb818228e449e40479db6011c78544dfa37e3cdc2d491b68947128c4268847230513460138687143e197a251d181109246fa1e6ca710f19027e04f88c5110e29641e6442b9e260cec78043c79f363f4c76784871f9d0ef62f5860f0c1a46dc79b83c714290ede8af833b223504be160878b007503a6074812f094500ee160803b0543011415042e39596338c16082e30b6e0ef4458877312163ffa1cbc3371fa10d4601d912d1f6e460c0fe8f1c85c70b041cb8aca84a715842b187ba81d30edc7ab4009a68e4f3c00480e906a2238428c80d081d3002447083850856094c00484d1057e1ffc3fa88db07c6229445391d503be47c43bf878705c603a456544d18856094c3a387e305821472074c0e9116216da215c42b0011128e7ff8131230110ae3d988e10ac60e14281425380120db447040e9959602c43b887870b6e094c1de912d01d23ffa1dec34113f90b8e2a087f505c50ede7db81371fa10e5e12985b6872b04dc7f442e3902e0b3e3c38a1282ab0d443c58f4f13c6475c00b8154853f00746a042539f3614cc7ab42518a1a079e31180d282ab4f64945412f827a04bc80541518476339c8f9414b818e4642076ce9d1d720d0474140b1859e094204fc89d14b2287a034c36701863382004c747001100ee05881e722590026034809f0012011401d80ed04a60bfc2ab81510ffe0f8c93d40ed80d200240228155061a49ea01dc09f072a00ec0348009008a055404f878b072e4c7c47088db1562229445382e3061a077c14f82bf05fe03b416789db029503b68969145230a460c8bc87ef107a03b4107918708564abc8b9430d91b6229c452878b10060f8c185c1cb09462be2171c367018603fc306849323e1094e03485c5001109468c2883d230500ee004830300d1002601d8009013e0b8c16781e700d20e5c7a7825111b601a43c5811f004e0f8c8ea825303bd00ee04f83950012027c17182cf03ce05540348f4f04b209441de81391e2600ec79c42e3a25a45148c28f1d230602c441e88e4859f210c42491c283cf02c4171400982aa027c034800903ce0c2c3f141e780d2027c0aa8009076e079c09583970a3a0c041f2830d09d6053c3358159004e1d541f181df059e210c8b083371fa90ede15f87e283cf00240958155013e44b48c28f1d03ce3edc3f182bf256a258c488802d0b3a488c3d088da83cf002404f806925ba0afc0f388412302053c1cb40098012027c1ca400989a201a41db8301057e055404f878b11b60f9445284df0012210c0e591611faa469c1de87ed017a0cdc29c8f048013096412881391e263ca419b8539001113ae46d86d70d9a124c2e683e32509137e8969145230a3c740f3879d256a1fbc42081cb12ca460440089a510461a2a268c06906ce012c0aa809f072e030c46d80f501fe1b3436b860d0b9a504a1dec9d11fa90ede0aa87e285c70b8c785430b860228aa01dc0bd066e00ea167c3bd12ee4b3c268833709bd094e19b87ed2256458440f8f1284a33f547cd8fa511ca3b3a0f3ca47225903b6896918523061e74076806c82ab01a43c587fd101a178446d414ba41249b411d88c1076d027e034809f06ba0f24931409f80d220140a5809f05fa05540f3854711c1079e034835d02963d7a0aac7bd06ba1e2c47088db06f21b3436b88a5114e1ffca3a91f10bc64a1427581e717620b2c8df91c1107a09620a5cf4f00d1027e94b8069813e02d40348397029602d407b84bf03bd049e8a692a880d31d1c04f8395279e027c05a83970186238446d86d700d2200440889b9024e254c129812880d3248446d86d71562238404f80b5072e030c1678069061e0c4498f825102520c2c39281550156127a185c311061e127c15d8a3e84a3094c128823903ee127a034c92111b6229c55888e1013e0e5c167922314be0c2c05583b7217a433c03490a694bf248404f80b5072e4f3c16782bf14be1a2c311897d219e423c84c90a71de2210c4724a5f91b6229c91188a50dae1b3424985cd23de03d2523d145230a239478e49219016027c52380b4908321044269184813f0b3c1e48a2d013d0f1e24391be813f294404f421d8016087474141ab8c1a03ee11a84ea813f0e7416783c103be0f1c402852311b61b5c45280fb013e0da413b88d70f0e06ac27585ff0c1218c48f3868c89d7205c3f9862483571e1c36d8309060e06ac449409f91ee1ffc44d884104b20b2c1b4827709d607cc04f926c84b3) (q (ReplayFast.packedGroup 6 0x13dc0ef83a706ca0e0c0da8319041e05fc27c8b7108e211f46d3438389ee077c1d384f309aa3284175837fa5f6083a1b2cd8d197637ac1a8c2110fb10d2626a84ef0a2e077c10783a709fe280218cc1b509fe2fd2187c30f19750c466528e151c1a383c6bb81b510f6264423c81990e224a8c8fa9398861f36347228aad1bd50c3628d93ad0426206a0eec6f1118a23243d8845925a6279c0ee42f788ba241436288b885d711940dc84fb16e10ba625a8ce880cb019490b42e78e1a1a92171c6e71ced0b6e132873d04260b6c0108dba85b7084c6dd829f002a01840e342cba5260a520e1c1c3198d0b066bc84791c3d0aee15d8b30857b194c32c8e0a85670acc62042bb96f611e45d642b5996211e463f42b39c6211e46c0429ba90242ec210907884db1d7498b425384a60de47778f77025a3f9a129ceef0bf63dda11acbad14ca21ec5bd4203912e263a0e1cccd0ef64cba0d5c6472561068637985c682ef225c0dc91e882d736646c786651b3904be09b813d1d89049e09d8f5481f72eb470a864d1c3d03de07b8f5d0276404a07bc135025a3f6a074c0e91f5604d47a940e9825a04ec7fd40938c9e2e8a031c16f0d19002652184de80030004004838b071e2382004c00101260022023c7ef0691002607480fb00124b74093934700c6011c16a406381ee1472004c009024e4d1c09788f101f6011e07b800100c61e2c9988047061904be07b802c81f7000407d82e9056a002409780b5008205ac3ff93cf11b60f8c45291f11e4905ae11a8046825f0e0c1bf88e081f703ec07bc82b01ed03ee0938009268e00b416b88f10c1a1a2c41c87ff07c603ea093c74700020e3440740e9824e03a207ac1c517a103a607480010f4a0c6407a874681d303a4093c85101ef1ffc3d940e981d2000417b82f1001203dc3ff8747005a23c416b83e3035503de00080f58efe011a074c00105ea0bc4287855081631834347400980120004049c37701e900260588093001102c64158009801202c496e806380024d1c60080e9279e2ac43a388db0a3a1f8c36682d500c64eda074d34700020e34023880f11be1dfc28e88a90b920b52058c0b10ffe1ecc058800101d203d61b988e081d303a4058800900022384558837f016a1d1c186829b11b600543d582bc81d30004074837f130903a600480b50f1609b2058c0b106ee0002058c001070602d43c5804680130f24004409f9ff20cec7f8400d88563b3a004c00d0012024e1ef87b2807700cc29f400d9056002601d93cf0ffe000446d88e107c61eac45291f105660dfc00682e7016a08d440b87f3001100369a380010076236c3d587ff114a47c41f181df0dae1b3455888e10e8e4f3c09582b306fe003440b87f30bc6024c00480b481270afc00082eb05d24a1405885d10a4e03843438f37236e402c8df848b238100363c5877f0f0e0032023c83912e900ee00087f1056620e41c1838d004e05ac2818811024e02d2006c09305b6112a004c09b25510006004882b00024d1c00692dd0aae1f8c28e82c1015a0d840af83d6801b00049a38009001a011c01d83d713a620e44c08a5106fa2054345802d14661ea201dc009268e0004006804700761f8c52b851c808f1fc41ae87d3095100ee528800d80024d1c0978009001a08d4004800101ee03d4023809f01d2128c01d8b5e813f000400487f10d1651ac419803b013d011e00487f10f3e011c004800101ee061407ac001268e04bc004800d001203d412981c3094605dc3c588130f0e0b8c0ef417781ea0024000817502ba05da07ac001268e03d4097c7e3025e147207ac001001203d407bc811102a498c0ae80b481eb00247978009000203d43f8881301ed05de15080b481ef20e435b888709a103d63f8879f118e19ac01381a0801b20e41c883890a0602d2000c00900020df4004800101ee0aec1b087f1001a0c240af804101ea0dec46f86cd0db61b4c36b85cb11ae3c943c386071372254c4be8227040602ba006c009268e000407b82bb06c20dc43f882cb01ea20e441a8a5106f600b446f86cd0dae22a452d85d311ae1e1c00680c1099a0ef4348817701c90b2e1e480008577059c306818484b310548d14177908e173c51b8e131c9623ac72440f780024d1c0048839106a29441e4837d06e20dec1e0802d11be140c0ef88a9114a15b407b889b0596285c18289150a5e10b4a138db881ef009c8f8868a800303dc000881503be00247a78811097e057641c8027142103de07b800900023d3c41c815d062205dc1c880c300c2237c82d934b04d105de000831102960c3c0bb84a3268e00241a8839304b200b20a5c357029509662918259057609da1a8c8f9093213ac13b83312196429c7f4813714190576004883901ee1fc49a380011e9e05dc3bf896706620d5c0ae83910186237c36d86d312a604a450391dc82bb0afc1c9852302ba1f7c01682d7015609dc12cd0cb072a429a0aec9f5176244dc8db9119201625bc8ae40f7801200047a78177107203dc25183110152057407090ca81ef002407b800083df38c49e68cae82ef0004306800902ee061641c868a82ef0024000860d1e9e058418880f781ee259a070c9c51c92396c31a8e6281370854393404784a60682000d347001220e42ab8001005a011c345853301d20e442814047907220440b588150722) (ReplayFast.packedGroup 6 0x23a464541cf969a0ed417382f7075201e421a418d89e6003c5a686af0796299417b94870dce1a4c0c681cf04af0b6c1c741cf970e2e045be8b790b16073c97d8b76831b1a4c5a98b4b168e2d0443d81a10e62162c51d89df031a20645588b4282d701dc27b81df09e6003c5a684d50fd61bf47a58a650e76095c1d483d7113e05aa1ebca6504ae0bac4748b8706a22e7a175c8e916a501de27b81df09e6003c26a83df00ee07a637f889f056e05ae3a381ad121901de1d38b4d264201dc21a80df02d606d40f4817f05d638044748e0283d313f44a08949248224a44d381470e9614ea0bfc8271ae905ae237842b089605fc2294077874e0f2c03b80df03d206d40b5847106a20bac6f3825b1bed0bae23494211bd905ae17584fd128225249208f45134e05ac23e853a85d735d46b781791ad507a61e5807708de0f5c0bf8cb7193e4ef41758c9482ff11a465e9421034206e44f48c91136207a40bf43d7991a321c6428c810f321bcc396807d098101de09583b508ba0f5c1a881991bc601dc6f743d787ae366222ecc9d19660bac97d8c9287bf13dc00786fd1e960f7c228c89f0e8e06b4060443b8dce1e8a1efc6fd0e7618cc0518231045e480c7a584f703be0e9c279800f169a4c8426a843501be10ec1ef88e908ba11c41a884510332380a22ecd9d048635d21efc1df01be0e9c1ef872b06a211440cc8e0087bf35cc27e83de887713dc0ef84d5001e4c845a684f3074e3d2c21a80df014608c4117846f0876112c228819908a723a4668445183ba3da2225c8e9191910ee66b8ccf191650840dc837e886b0ed4173843508760d444748df4887723a46cc443591d2331a215ccbb199e11a464543df9b360c6468b407b915e01ea1ebcd8519062dfc60881791b2106760ce8b7a87831d6c3b243bd89fa2b7a1dcc5670dc6162c38042e38ace1cb417140b7816e2502144c78905110e5628c93348727095c59d438f968e2ab45ca438b91aa23221c1cd811c520664620419d981a31fc6bb83111af500be017819c86cb249449487c7135a0d9218cc1072562248c18c436588a63d3420c853a8633037ca1d42db8de20b6a127c24f128d0c4603e858b020e092c2dc8dda85ef2e5c5a48aad16fd0b9e6cb8cc5155a37ca10dc21b1c4d0b8e2c58a3085b71cb40cc856710d210ea15dc6fd1e964eb47148d81284632ba15ac6c319b1094e21a8927028f01f40a341e989f214ea007d321001d073e39981bd112e48ec088400f93ba13d40f4800f039e2cc41d884f317262dec15d825314ca066415a8bab28260ec45d08bad0f6a0aec5bd82db168a3c8497d8b8885b7099497b849f21890ad61d88ba10de219e4678851b0d9a2d1469684f91205073e0f4800f039e2cf4474880b1675073e007830d09e6094c53281cf04a6299427988e91016095e5ce8b85155a2d420e7cb9f16a62ab45c3400f8762003c0e78c3704ae0adc37f86330cc64eb461d8bdb020e162c44f84f3184e08444044257801e073c621936917b60d2461d810709e6309c606928725f630720e7c1cf03d31bfc44f81ad0e8e486411282b718e61ada0e7c1cf0762003c0f484f30766135418688e9189630d462d8be7042213f408385b10fa222a449641dda5f6127a0e7c00f076213cc0f481cf09ee077c1d381e909e6003c26a830d101631645f28c331832041c10884fd0e561f420edcc4518521d2c2a941cf94fa4ec444f8c4918b230cc5f282110b61003e0e781db061a13cc27b800f075607a412982db00fa196415a86ff101e1d1c27c881903ba11440da8256856b196403e82b5028a389c6ec8d7b1e424bec6da42b58de232c465482b518fe32ac3da887b03320bda16dc3b1194a37546bb8e0d1c1e06d424781070c8e1b9c0cc894512920c443e38a290dfe227c3a3911110321c34525930c84e3147c54e42579af63764710938905c5077644f807d004e32a463f8cab03321c740ee41e98cc6177456b87410d92089439341db839e13541d981e904ae0adc3198663004e076c279880f09f209c40da8b7108b21c749b04271901e13e43a38819113e1bfc1d984d504e211c429d89ad14522354986427198fa0bac97d8c7a83b71bfc39f822f056e198c31983b30762135444f84f30e8e203c95c881909f209c40ed8de51b0e2ab471e41db836a203c27c87471032227c1d981070902114488889a713be289c38d870d0a764c343e281d903b621d43528d8884e332d46408cb708e21b9c0cc853b134e26a44d589ad24de1f1c5108a2903c24c34361887505ce185a12bc1e9039e135412b88e9069213cc1298271028a39846fe8aad1b3909c61d98ca305d64bec64c425783d2073c1d888e9197a13cc6f68d8f04a62ab47234253885e047437a8225045e1f2c2fe86b083d34eb4367821304ca095c12a82db039e0ecc0f4807d06f23baa0f4d3ad0d9e084c132825709f2095408086ff0a3618cc16d83b3076213543a5853b135a24a40a180d703d2127c12941cf87620c3440583191c2632bc1a48e2504b605e413884591c621ec437f81ce869320e44f0431990160c341d88319056e1bfc90c889f0cc608bc1c181b507160d946cd847119b224dc5109241135625041a48dfa87170adc319889f1b1a390424089a706924ae4187438387620e0c65d436584b623cc138431990160c341d884d509e6))) (q (ReplayFast.packedGroup 6 0x4d3400d876103be0a8c1c041cb84ee00d2010c3510042072c586934d102a2bac0ef824f061613d400084db15a1093e9a68aeb0abe009c4bd8a6906a22ca433183b126424d1c28d8b0515062be45e78a9883971d9c3b687610ed6072c0138561268e093c41c8796849f0d4458788e915e100861a880270ed61db43b38761056a072c90187e1243e4c840109347073500863b3876d0ec21dac0e5802724064c8400d8021243e02bc9a6800f06a2157c4748b0714d62bb45428b1f0c96159c03e844d1e6a2a6c29a824f12810e6e00d8021015e0d442af8afb15ea2bbc53b8a5d0f6a159c2ac42b58736009c5928b1d24062c142b387610ece0d443f08b290dca009c2af801b0042487c9908a69015e2a0c326807d1e8e22c445b93df13ca27a490d8909056a1ae21cdc3510e6a0e3e9a3830a870716947a14381804a21847c24369801e08ea1b2c53700010d462218026865713dc0ef4311a1ea440c206902c86171dac3b687670ec20c2a187d0991196429a17bc747113e08cc07c88d7035a221406042f584ce04549b842f38a324a6213fc27b04fe10ca13ac51304ea0fb2175c6470c82384a173c0131edd090e121901e85c7102c83d42db882a440a168cf7b130e0da2160c19904222684209935e829f053c45e8bb512622f420ebcd6d03ae10441fd902e829f1f6c0a78e490c9a396a15dc73312324cca138c5930b2e1a22131c6e70d49095e2fc8d9a84a71d843eb4243882e405211ac02707ba44143ff419d8e0e221444f945b255a067446240938cb6024a10dc6451c49080e10186430d05080e62c8655188901ee26c807a83fb18d41dc400785ea001a0f7c331280505fe07c817e83d318d417141db88da080a070c3cd01c1053e095872e80d3053c034409b8d36026a0ebc40f1435073e4ec928e829305244b441c38c1e212a0dfc00f11ad06763e481be831b135c212417f87d20caa0bbc4dd08c505ae16881fc828731b417940fb913e1c0c3ef88c4816f235440387fd0b0101ee27e838112b501de1388ab3004d01d60f7820e801f13d405b807709ee077c279800f00f601d437f845080eb2d349908075187230345ed8c43188230f443d80fb166209bc3f5921f055a30dc4408c3a81f74c8406f86530aaa30dc9018143187501d65a680fb02d605fc0da818d033a01d45d68e2b1c2a38c490f8199043501d60da818d033a1ccc23c81c300ea09bc90f8741271e0ab431984f91032073c7108e0f1bb615d44eb92fb145e05dc6db41cf88f21bcc0da8733033221ec0d089e52436073c2b387b52622167a0e7c72d1baa139c6d8407588f22e8453282350c961ed4396819900ea1b0491541c388f24c845d58e290706384c90f887b0b3e38944578088833b2dec6bb8d7d1b0209bc90f864b055a35ec40c82e2831b1fac5bd8a6528422eb20bfcb4518fe32bc6588cab0fd6487c43d8ca519521ed4044416b969a35e45d18ca71c3e0ed416087eb0e6606d40cc887b1c16167c44b92fb1b6503ee5a6812b02d6037c0bf818d033a360c7158e1501f638c40cc85670756094a0cec1b501be06741d581c308f2509466c9273028d070e3298d771afa23fc2aa88b30b65067671494211b01063637e92030e7618cc0c68e27028638c20c6c6fd0e7618cc90181b50576050c6bd94211c41050e1d580df020e17640a1845712461c44359417f81be31fc6578cb11956194c379819910f6075c2aa85d9125505ae6bc8ca71c3e0ed41608dd70de606641088f210d4e4be46d9407b80ee13dc0ef84f3001e2d3499086af07963d2ca43807b187230345988c43186e30ec61e80df0dca19342b381c280f705ac5d08ba3174a2d145328235175a06d403d808882d705ac0ce80df02fe063471383111c2906360da8479284a508412d8e2082ff05ac6548ca5196232ac48b863b0de2070a0b5cca71c3e382c0bc8e1680ef01dc05bc8d5089d01de27b800f00ee02dc0b581e9264206340bf826f0fd6487c3a082ad0c6620640e788e918be312c1718c5a839f318c6248c5d077231620bfcb3b11d22cf20b5d3210d5e0f2c7a58a65166629545978b35166e521c59e887b147620643d940b780ee13dc00780b703d213dc0ef83a709e6003c5a6932109aa05ac0bf8211039e1fec1bf88e925f630920e7c6d51835063662a88e918a505fe4148c3482d722ec5f340b780ee13dc0ef84f3001e2d3499084d507963d2ca4383a7016e037c0b5817f031a19340e78c57048630ba0e7c64d01be0e9c3718567039e13f4108831906ca19b43fd83a30202307c1cd8bec839f30d461681c390f617d20c6cc2909fa076a0bfcc1304c6302a0b5cbe717c22f8c497891d17b221ec4f540b798aa30445ef8c4d185611cc30e407789ee003c03b816b03d2135400784f309ee077c0c681cf169a070c0bf825704de487c156881905b602dc1d488e906a2380a05bc30f1c0202dc72f42db836a508455682db1bd9095e12b8a6482ff073c5a6817f128225247a282e704de487c156881905d623a46c785751b390bae18785751b350b9e5c283a907ad070e0c6800f169a070c66888e9199d070e0078b4d09ee077c0c684d509e6073c17381990dce4c8423782eb04de487c3a0938f055a18cc27c8819038626a449c89d50a7607841d486c324e2332a0e1c72d139a1f1c0d081c285d70bac5a842e7991a) (q (ReplayFast.packedGroup 6 0x47ac36d870b131202640c787c71e9a399a085ce2d02f2116c26a81bd074e042a084ce2d02f2116c26a81bd0212042e24484f31c090426716839f074e07bc5e880a504ce047ca07403d841e06f471684ff007a2f441d38107049249044d3808d02f10256716800109b2122a046c4dd140100f610780951c5a396c0bc845b09ba02347338693037a1ccc59081cb000239ac27988970dca21ec70291eb07b604944398989131a0c7438788d113061f1c48086a1031a108c2c6858b007a1df44f840958c26083c0de87331c5a2c8459185eb039639ac233889708e6381426c800102f20f9c8f5812510e60404084810b13122634795831d0e1e1c5446887c7147a025473386e510f61a943508901148206540cd856b242902561338117013202549f2822b03e21a1c0b9448f89ba05e2245c4731c09122627e874d09d111ce509846b8f0e0fea231ce6703ca39aa22ed18d20a2108487f44578016115c19a83331d39115e75c83391d310bd6a0582f488a740b434f90fc889b3d2c226444f889e0d0c19a8ec8889f113c76544518fd20ec49ba444f867a3c3a226c3b1102d0bd696e823e854b0a9487290f30802439a164c33b0591006e00d82f484eb006c13a444b80364eea091c01b0245048600d8120816f006c05b443580361eca0e3c01b038d10c600d87cc8857006c3c143e380360f8a12ec01b04b9109600d8a9c883f006c4a5441380361be2208c01b0911101600d8dac8227006c0894091803602420d3c01b034d0fee00d846a87db006ca3b4099803602621f4c01b25510f7e00d85d4811b006c04643dd80364efa0e4c01b0391045e00d811687af006c8d843cf80361c721e6c01b09c50ee600d882e8747006c2c3439b803647521c7c01b24d90e0600d920886cb006c8f8436380361dba014c01b00510d4641e8f3886330cd477d430b883e43e217bd4171c22388c31f8e2c8487090c17b841508610bde863842120f5090e121902885c350c44718ba8838b0c5c0e282b485930b247e5840b1f850b261fe84171f8d071620c840d03890ad61b181c0854b0a948ab83fd22a50a9620b840b229d0a3e81583371ec1098687883451f5d095e2d4816a84a73a7c39341c58aba45c207ac253038a03d431d86451cb503d607a82538b5a094c3218647177d094e2d68bbb0cb6393a0e2ce63038a1944728414382863e7c88141fd84c2077a0f2d2b9129a08a40f241db88e2135c1de41d783ae28720bcc1db1b46095c6c0828f191607f45c282531b4e4c842e182e118321b346c681790a52366a12bc28f1916094c12b428f83b64da46d141fd84a607f46d3425383b6368c12980791709094e0ed8da30dfe4c843a293ad183236046458253036a0a3c6c686f100fa146428f8d73041e250423291f6851f076c6d186ff275a322c9908c19036a0adc319889f24060ec46cd91df1b2d095e00d81db1b464c8460c81b504a613e46d381fd170a095c03e8d8d0dfa480c1d8873b1b36365c3198107063217640ef911111b20f8a12bc1db1b464c8460c828b0a3235ca0fec1db1b4609bc3f5922928ce487c1568d8d1b2e367c6cd881903f9094e00d81db1b462fe40df4245801e099493c41cb84ce072a0f2c695129a223461192bd09ee28920edc01b268e360439a824518321bb44758da7101e1d1c47c8a510e3a522c27c851f0722322c0ed88d71ae64ccc1078b6904ee08c411789472482119495c8a2113f6367c0f28d1d00e21862127d1ff03bd091600d93471b021d4c64582451ae623ac6d38707113e1c745e488c911ae083c24c84f719ea01ec0ef4245848a349c6c04245848a094c60c4245849e367c1228b851426507443a846504ae4f5c2d14257a7aa23ac6d38a13111603043a34253848a2e1447582670396369a122cd2704a609146cf42539b02093e47584b91b4d09166c0824f00363604a0e84ff14264404443888b04ad076e14786ed0e6a06d40e981db08b2094c6b984fd128226844a3818f144207940388245049f23ac6d3424584a635cc27e821104824ae46cf81ed0e8e203c1278391048a2e12129cce709e6284c28b87d50e2e1e1c2868747110e288a0edc25303b50a3e0e98da3001e48646d3847d051e1c5c422853721490a3e28f938e83b735cc27e81db051e119410785390a3e42a2147d2191b461bb46b98941128e288427e8211036a09040e989a1214a07940c792b91b3e07b409f824f0725076e4a08947145e13f46d3847d051642fc85280710a3e083c0ed82a5059233d418a88eb2826028c6d142538a2e083c23290a509e60d92127c01b191601e46d1948b1ae6203c3a381cb0e3a110c1c3839118324d946cd86ed1282077c20292410c6e27ec07c84771b2d08d610b8d5883971c1c5e481cb044a339c9c282f6844b1d1c44f895f03fe06b435b41cb80361d1c407889f0e0e4d0c45091f9033a294438e8391106a23140d68601118e3b7c4b340ff868a43ba013c8e91b3900969ae80270239006e012801b0be60472013c2210f9500961a8838f0036009c2af85630eda1a5c2b0876110164d1c2ef88250d7a1ffc1c2823506f20f3c40681cb03bd0086109826506d1006e010880d03be1d843b6882511c2009c34b85630e4e343c405876b04a6006c1478379044a00d200dc021004e343c405801b004a203407f8021101a0084013882d0926) (ReplayFast.packedGroup 6 0xea401e4095814e023410884fd00d6003c26a8707012a02a45c6944d007a0ecc268844308b215146e240a98396029a04ac095014f029c00784ea814f003c03592fb1ba1023600784f3011a01ac97d8daa811b23b4035837f11d613cc035944d277a36ba035c06b065501ee13380a702fe05ca035c4f3011a01ac0d5811908b606f427f84d5113e1d1c5e28819107207940e580a907b60844244811100f60ea44a28947129203ec4ca8a21145e3d1437689c3155a223c0c884b7097609fc8f58433032e397c58d805b06361c64360889911fa187c4b19308815301ac04681cb113e2f140f28747107220640d5811908b613fc29686e10e5223b407d8dfb12da218c0cc89371272288438d926f0f8e26ac4ff862725de05dc68e8deb0aca33ec3198578811b0f7404684d5035623ac08c84ff0e221c3c3fd8943075225144ca84f309063822046c19d09aa06ac4758119037a13fc2928277011a13cc0548101281225144a38949248226545178f45134e28041d494531c120f6c10884bb23d61c6444a86c11042236a054c1ab11da01ac26a81ab11d6046422d81bd1cca38242448111073e0ebc4a39241015228bc4fd8edf23d6397435d847684ef23ac29286e911da514c279863d131638220cec1ab11d604640de883911da236c1ca889519b63822046c1ab11d623b4725406b89aa06ac475811908b606f427f8393091202343fd89a7135e1c44920897f2812040403588ed289e282c279819d113e1d1c5e2883e833b38246f686691bf901ae03581ab02320e4c0de84d508b6122447588ed09e62e7c0ce8b9c80d706ac27f8119072602344d39241281226bc4bf89ab144213543fd871108b6109c120834f11da09dc03586ed138e04d444742778a4a003c13b944d0a4a127c40290a4869f06ac27f8119072602344d58a21037a135422d848911d60e8425c834f12da063c53292b90f6e2e7a25cd44d16790e860d58119072613540de845b091223b42798b9c872706ac4758241074e0ea41d083dd17aa522c0f2839314c90e861d483a7074206ac47584b917aa2d7c383849909a112e61d381ab11d606f408c944d25422f146888b9e835713cc0d584e10232116c0de800f09aa202c01e83a9098106ae270811908b606f427f8427001e135427983dd007a0ea41e787470886079441a881106ca1f0434c83f112be062c4dc8237011a12244d389ab1bf237fc51081ab12da12e45cd44e1801e13841d484e689c313cc270800f09c6381c275c8e909cf0f7401e44e38232116c0de84d50911138621384f30232003ca2683cf0e8e2944221883129060d74249878b07e6151c34380e122ea43fc205918c898312244748e068973099c6184119801e0464260845909c212e460b870709a30f3c95644c1898213ac0bc44c18232003c27084d1191213d46bf84d509c613cc6b88489037a2f246b144b98232003c2688c8909ea35fc26a81d309ce12e4275817909c60ef426044eba89a1382273cbc909c1138e007811909ea35fc1d4832a89c3046400784f51afe36941ee88e902f1134608c800f09ea35fc981817911f2134226fc8d5118913464748da4898313cc6b8411989e613d426081191b06239c0f6c3dd02f1046626084f509c2303426f84d1042206740bc81e51afa046440784f903da06f45e48d60823313d42608643023235ea270c89f09ea137c2688211098206d45e48d610a022f1422181791af6190c0f681e51af9046627a84c10c661954327865b1aee35e45bd87030bba215c2f2809b023215dc01444d191f2134226fccf909830f7426044d1801e322427a8c7f11da23ac0bc8c8d0e8e0974405945b1032320464180971909133616f9447025a3ef2260c8ed02f112fe8768f93066e43fa25cc00f0ce235fa07dc06b17ca4da401e806b17ca268c62088f911d6318a035c06b268e3102035d2fb041e05e4292845b01f600f400781bf0f0e12e424f83fb18664a4426b806a897303ec01e8203879e06fa07dd2fb041e23ac63181e518ba203c3a384ff037a146441c83cf1866235c108832b03da01ec10180fb17e112d626e84db1bbd0cc6198937a85eb0cc417a444d86621132228c33108a11186198846089530cc47af444b86623e120efc44b03bd128e19889c0892f0cc49a2415186620542249c33112cd123e198890c886310c40ef43af86620eba1f1c3e303bd081e198820689170cc424b4467a7d6077a068c33101a10e9619883a488c70cc494542b186620ac2211c33128150a16198828481830cc406043e78662311a1e2c74f03bd0d9e1988b9886c30cc492f435d8662482a1acc331257d0d5e1988d3486970cc449e432f8662436218ec33124b50bbe198924c85470cc492a42979006077a124c36703bd07c61ae81de83df0cc415141a186b2077a0cdc36103bd04961ab81de823f0d2c0ef4117878a077a089c331065d042e40981de8213044c2cc40998342138435c403da68e00f471684731c0a135c0bc403d80020cac97d803c812b2354040403d9c5a00f42478000807b00f466987531c5a083c2798e0509f60cc40bc845b007a334c47c85231cd6127c14b895f28d2492c177403d841e00f4630809509e605e47168e051e422ab4231403d812a00f4731820f037a38b40bc81091cb6042c5e88267039639ac44b84f328024f747028e4911b6))))) (q (q (q (ReplayFast.packedGroup 6 0x464368010806f0a3401b829a839709fc09d8eed1dce102c77c41978396065c01e41af84ce06ba14dce8108163a120f5c2310535075e0f5811883830f440e0417983ae05e21e8c3d11f8e0ffc7e543d1883210347e14273884209ca1a0c341066610847b142e382860b8c1e8840b081a0a3a209c2170bce1f2a203c3cf0eb205d21f7c39b02bb057446d43d78f0e10941cd84ec879f1d1c1c8880e85d7201449f428384c220f407f426ba2c60cec7eb425da556520a112c3d70ad908361068f011e12101c77f420d841a3c9c20e8f22841b100c2058f3c82ef4f4c393409785d6389432c8e0c80e3025c5d6807107ba00b2038cb89264201ac03883dd1755025e1018ba903c2299440784f90e8e2e2404b8bab29162e4c20488f910722d140bb828283cb1c1c3a3889f079e08942688835118a126414881ad133a1b640c487c0812f1d1c40c82031752202ca2d825d17462e9404b8ba083c3227c20981e4835f09ac5d64111802a06bc2714071801e06fc43a878703c2063c1228b4507de044451e8937139642dc33e87b1108e1ed40388ba124061bf41d88ba308b608345c98f2116f5116e06b822308b617dc368881c8223490408843ef801e08fc0518741023a035c3068ba10c6629942aa8ba283c306fc3c3887508da06e437981e1126e24249208a49216e1ed45d086fd275a2d14088c11107f62e4a135c25f04d62d141f78ba889df22b401644e3847e08e498a838089bf044c08b44cd89be133226ac519273d0e5626d84dd072912ee289923c887f10f421f839c88b74af44dc8a068863385c0838ca6883f382c31d8e0c868b3b3419e8f10866b116c48a43178f0e06fa11bcf551eae0cd47a941d783ae35b20d8c31701da0d0c1a28e9880d701ac59e934716620f7447480fa80d710249a38b31113e01ac47a8b2a833b018401440638d321b4436981f1252e0d9c172841f036249fc7a7878b046e1b4c007869501564a343908699033a4f3c1dc80630c2108de3918236883f21543d7841e836349fc3918f4f047902ae0d880ab0d2a182c05041b18ea202ae0d88045146a02aa0d8c6c90da21744369829111b502ae7a7872301560cac11e40ab8d321b44364804f01561744857878503de10c2055c69b0d2a013c0d88f4f0e4602ac0f98423065608ea22dc45b067a12ea22ec3391cf50f5e27190eb068a117218bc3d701d90ad69ec823d0e4603420e2c1c5062e0ad426a833722ee0ffc8be44d5838a13547e544eb845e18da273c4b7068a3fba271c56d067a1172270c4e106760cf481944e1a08a0d1481544df8a220cdc1a1915a89ab07140e083ff1f8d133628883351f5111de7d684771fa511762b68fa706723e3a1ebce7f067e39ea13fcf831ede102c7ba41eb83d609fa1cbd15d072e4602130c8f704c20cf419c8f96839b173c4fb81cd0b2a0f5a221cf0706723c6218cc137067e0c62220d12908ba0ccc8b7431986323bf20c4c8c30dba11040c4430f8446110c18744c381ea130222dc45b1f91062e0c583f8898342748658339210512a602792f480df1b2c367806e813f027c25b40ff939203fc19e84a88977439c7d1834522a912e63c380c0896f3d4c7a883391ead12a619c8f9489131fcc46b87872905120e43080b488ef0cd47df445b9f460ce47c540ff81fe3eb2011c023003225aa22ccf4f0951110e2218343067e0cd483a8f4f1ee1110e849833d06723dcc7a79076886b214c21a443393c6373400b842ba7b2118a213cf4f08ad10261e788d6806f0cec01b4401a68e1c2a017c3ff005d0fb601f93ee80d3012c03443af90de0d8a1adc88512f1063622d818c81a71cec36482b7085e202c28680d3001e08645e5431180fa11f432e42df848a0084024826510161cfc367921309460eea09bc5491df901962ee8064824f16942d58f1506723c0a001c12700060b7c09b8ed8825f049c0028137025e3b6202ec05d06b5049e188812687431fbc05f832885bf04bc16f8002825f0b7c09743959bc237741f78c9a872718843fb435586aa0c7439342e988b207ae0f583c3045e0e4c174839303d60f0c1179088872707ac1e1822f082e0ff485d42e9880241e2032c06505d202ba032c06100c90d7e1f6914c869f0e6c46d431ba12a102c8504137826e04c47654311826a1332093d447027e049a171c31105c6412c205905285c710242a7429b8536150c81442e18d92137a13fd0c705c642d213bc4c321c5086e10d91292212103481a421b84364674204907084d3420c85c840b21b5086e205842120b1024e0de809305c106f60de8ba90ca600f20dec6510c9e2eaa049c1bd039619840498e1c8397065c10d8baa837b00f470d8661032d05de007819700d605dc32d86431695065e0cb8e230c8e2ea20cbc65b0c862e920bbc1970c8e05da0c8c00f037a072c0c88639032d072e9ca86431c2d06f601e93951c3906ae00782f700d606ac01e8cbb0c7a332a0d5c00f0356065c31f8cb8835719543218cb4833b0d7c1f388da832f003c664806b1c4506460078cc300d6386a0bbc00f169e01ac5d4408d814e0232054c87109d9029e10980958a4623d421588e1102209a2046c06b001e023447688e919a90236035800f007a23ac66b406ba5f6023403588ed07ba083a046d2fb012a029c046806b0232003c61081db155a372c007832b0a9a) (q (ReplayFast.packedGroup 6 0x1a63fa92a108c100d614b8801003e01a43fa8035011a1c8c14b8801003e4f6c026804100ce4d1c3fe893f0122080c05887df28e10246007808d0e460a5c400801f27b6013411380670ffa024c05883230121024e007935d01234aac46b401f8fea0a5c034806702ce3d3c00f408da57a003c033808d02ce0a5c3fa8426811b003c034823900921fcc483806710020a5c3f887fd09461cfc3124069801e019c40093470fe60a5c3f887f50ffa1d740b282230046241c95e87cb13ee01a40488093011a1892049c00f02ca115c49f86d1033a17443ef92d911ad024600781650eba1a3c046c8d704064b62034c6d10fe201a405587a680cf1fcc033807b8e82088c522406f829a057c0374067801e20043f982970fe21fd43fe875d00f61a8c1b0808d0986003c3fe829710021fcc3f8807b0d461d741b0808d0fea13141e4800f0ffa0a5c40087f30fe201ec351875d06c202340498215044e02440e680f301d6019c3b192b90ad20602049c00f0ffa0a5c40087f30fe201ec351875d06c202340bf87d52579023600787f50446023407a816308ae4af2046c7f30fea094c95e800f286901ee7a7800f1002000400787f30eba1ff43fa829701361fc43b4808d00f6002c4be84c080f71d743b487fd0fe20a5c3f987f5013601ec046c081011a07549244081810203cc0a7408d8406224c0df408181c204240a7407b801e0ce412982230981019e04d9294808b08b400f403788321aa2016c00f2199006e0078e2f0036310c46b88750f0e000496c8d83014e32c4016839b006e237c71584f9058250a46f085171b7900b60168296806f0e6c21c83fe8037003c46b878725b2006c658821326b6163c12f823b0e4e06a406281a502424c7200dc00f11ae1e1c00092d91b06006c46d83e3073600b626d94511bc1006e0078e2f11ae1e1c40c87f10736237c27c801b006e06ba00dc00f11ae1e1c3f8839b11be13e440c8e2f003600b401bc2af1072514a00dc00f0f0e4b647188875046a006c7158893013a063c1d1854b0c66195470a807b0e0a019a00fc00f0989004e000800fa5f60cac46a800f146a006400980370f721d446e686b5008a1e2c35b88db0e8e491436d839b003e23ea01bd363052212f446f4013801e0cac6e688d5146a00647a7801304d204640e2936311be4bec177401f919a0802009c01f0792003c17c81a104d2046497d8f4f1b9a28d43c588d5003210941fd83f106f607043dc88db114e0e6c1b288cd0025007e00792c90341003e195808d086a4bec07380a9003e02e404684f30102024c46d88df057e23541348119093e025400785eb0c1a20442ff809b014a0a44393800b006e0f4a052c2770f81003e46d800f03090256052826706f60e341c88171016603e40604093801e229445488a706ca127c049868f04ce1002049c8a90db6293c46682890735023646a80e70172007c0548119012a1b5c45288a9114e0f341b2849f011a13cc1f9821b001e1d4c0c8883926b2024a04ac8db0152237c05b8839012902de40580b7087a12f4118409589e60254087801f011a039c46d88df11aa02e4134811906f60e440a1821b08820fcc1ea827706ba26e413984be8287003c17b807b032d043e07380a9091a0202073c0a90a7a043a05cc01f015209a408c800f046608a411784f309ea02540d281f70522235405b808105360f2401680b901ce0b9c747875881cf0464073833b04fd039e13481ad0231020605492fb0101025605484f503ba007e1348a510656007c11984ea803f02a4407853d06561d1c528889f04d2046427988d5031207ac0ff843d07aa21ac13b8081137249443ac801f0286039c04a82730a8e06ac25f41ff83d60cac46a8a51113e09a408c81ff05c60d9411589b907ca0b820f5c0a9101e0cac279818911aa2944134811906ba0fac0f541898e8e1fc4407945b101602dc8a6886a81cf1f7c073818884630fcc1f8875f0ed20d7a054c32b04d202a41478119046608c446a8242853709a431b428f823219d414d88d5051d0a6e13480a909d50a3e0a1829b04e6106414740a989e60a9446a811925f602a417442a591aa09a408c92fb05fe0f0c15282c9045e41ea17fc4f301510b2608c83c304660b22054d32b01520fca0cec04101860672040c49b01021272150c2ff054109a6134832a85234d8c43588de84d3235450983550da64f3c1c388de840b51046cc405580aa0e020f2c23f12e608ea0ebd037208e0ce483441cb90c210ba0d6c31b20e9057689187ce8103235404040b9839609a2040c38b25b613cc528832b03ae02e41c584f501021c1c08c936b03ca227c3a388c5035a030497282910f3e05741b281ff04ee06243ac8883137216ec0a183cf080e09cc09783a508a629920f2c0b903ae02040fa81e483af1c1c1ad40b999ba1c1c181838b0102517c1a6889d040a474c05c81d686070d34383808128be337444e822f040b04641028303078613cc1f9438b89321c1c44f838a87070e0c7a091c90b5247321c1c3831e7e16ac8e543838b4e0e0a19fd3a31d1e3a4c19f8e9487ff22244488362846f08dc7fb833d1ffd0f4623b85050a290d0e1e883ff06860cf484943ff9a0a429a1e8cc651ee50d0639184cb01a10b6e210904e85370a6c20c841720590a6e16d9052851b011451a41eb83d60b8a139c34104e5) (ReplayFast.packedGroup 6 0x32d40da88e91c82202c2088e331b0e508471e4079a68e07f471f8e0d00f20b7c1794079a68e07f471f8e0d00f21abc72182f391d239020fecd87268e38340fe8de50e6a135c009407580ea080c71f40758e6a01d20fec735010506f60dc847e83530b6c12c85a70881062e10c818a821345348a040cf84de11d204ac26f0129020e950800080eb5134000401b88a6020c213400180ea2044400839b11b6000422286b68003059403a801b02fe123446782f300ea006c0bf80cf04263d3c9a3816500ea182c246801b02fe0d64009823f072a000426c81a8800301d400d800102fd033e06780750c16123400d817f06b2220c3ac89b909e5033e03a8165003605fc24686950d32474200dc075102220041f74001a68e059403a860b1b9a004c22c823d0426006c1ca800103d901d60b28075019e00f447480130212369426b824f1c0d042603a80cf007a23a4009833109b2381a067c16500ea23ac4768013019e07b426b824f1c11033e19884d91c1101d69a3810902ca12343c3801325b213d44738e1d03da033c27b824f07c6377c03a92f7042607f410793e109d61c9c0de83db2722464a03ad3470212059427a88e7002607b427b824f25f601d227ad34709e904260538165021212343c380c1268e32b4717824f25f637746dc8f211afd04269a381651c5e00f49e79347091a1e1c084800107c5140e392823c819f4d1c246878709ee0a5c1cd88df07c64b6428085210426127c067858e8a03093c97d84fba68e01d227bd347066212d227ac1650035011610c823d008a284a007c3ab24850026007800889e7003c9e141d7801e075a141c00f0505120e0078482846f003c11b4343801e0d0a0f2c00f03c904460078110813f003c04f4261801e09821e8c00f07a102b600780ac841b003c10644e1801e138209bc00f026d0c6600783188363003c0d84335801e0cd21cbc00f072d039600780e4899b003c2664177801e05da0bcc00f02f109ae007826a856b003c15a44d5801e13521e3c00f078d03fe00780fe85af003c16b400d801e0032276c00f0e250bd600782f48913003c24444a9801e12a222cc00f08b1115e007845682a7003c0a94351801e0d4211ac00f04690bce00782f284eb003c13a444b801e112a275c00f2521077e00781de865b003c1964225801e089210ec00f04390ede00783b681db003c07642d5801e0b52273c00f11e10546007815089c7003c4e74445801e1112077c00f01dd136e0078f7a8823003c20844d3801e51fa268c00f2335132e007889a898b003c5634115801e04521abc00f06ad02d600780b48987003c91a438f801e0e3a260c00f1f3512fe00790e0897b003c74144b9801e3f4a25bc00f22711276007911a8937003c7eb4499801e44f2246c00f11ad11de007913288d7003c8de4467801e3f3a230c00f2011117600791a088b7003c79a4453801e456a220c00f22fd10f600791968873003c8644435801e46e2213c00f2269108600791b68833003c805440d801e46ea205c00f238110260078f3a880f003c8e34403801e470a200c00f1fa90ffe007900e87f7003c8d343f3801e433a1f8c00f22750fae007910687ab003c81943d3801e44721e7c00f21d10f0e0078f8c874b003c88b43a3801e41f21c6c00f1e010e2e007910c870f003c7b54381801e41121b2c00f20d50d86007906286bf003c810435b801e3f121aac00f209d0d3e0078eb8869b003c760433f801e46ca19ec00f1fb90cae0078ee28647003c791431b801e4192187c00f1ce508ee007823a847b003c11e423f801e08fa186c00f1d110c2e0078f328607003c79c42ff801e460a17bc00f23890bbe00791a485d3003c8c342e7801e3cf2171c00f223d0b8600790f885b7003c8c042d1801e44da164c00f1fa10b060078ece855f003c7bc42a5801e446214dc00f1e6d0a460079066851f003c7f94289801e44ba13fc00f211d09de007913084e7003c7854269801e40f2133c00f1de1097e00791a284b7003c7db4259801e3c72129c00f2005090e007900c8473003c7f84233801e401a118c00f1ead08be00784d28457003c7fc4229801e426210dc00f22550806007915e83ff003c8b141f7801e45520f5c00f1e2507760078eda839b003c80241c5801e3fa20e0c00f1f9106be0078f28835b012c51a41ab89b6004a0d4c1ed0a0e35d20d2c00f237e45b419c91268343003c25b809f067a003c273419d801e432a0cbc60d0323181c03d4189876203ec1598e251c26096c1868cae830b003c18585af0a620b6a005c00f0016087419e845c8303003c286939f0da247620bfc00f0c1605fc05a8457061e26e20bfc00f10020f5c46b4165801e10220a7c80107ad0006007800111ce377426d8d7e8287003c1684095812a0ab2090c00f0836096208cc00f0426119a087c777058e4b1a084c219257a0d3a07ad32101f503ce0ec808281d701342514083a56a258c48887ef00b6021c04186410cb21f9a073c6150ead02e62539266816f169c2f78f8928c902ce02f87dc815303ec23881ec814b003c2178000813b003c34280008137003c3578000812b48a40df8e790971024e23581be811b4b5c2658758808b003c1ac8045036202d423580d0808b1e1c022808d012300d4a41408d801e0d64303822d067d01a687f840322e9011603483590089))) (q (ReplayFast.packedGroup 6 0xb6a000c001016a079c06593410196003c000813d07a2096c07685a903a9032e0f38159019504f60f380cb027a05663408012827b079c00080cb027a05641a1413d83ce05c409e8739002504f6065800103ce217405a878b04a209b409e4251800202d49648001016a0c0420241e7800202d43a880cb0002079c0bb800e83cf0e5c0d480ed0b4e0756160833703d503b6233833708a5027610387e48003032c3fa8001013a075400481750f120334a4184630c06143405580ec83ab02743fa80cb002619ec0bdc3172905027600080cb013a05d41c4886482ef1fac009413da90604e633d80128003032c000817b026f09bc009400181961dfc3fa885d290619ec00040cb80d604f42738137027205dc2ff80cb0fea03340ea40cb80d6139c09b813902ee04f42ff80130cc602d41a18727019609340948015146905de03581370272139c09e8177016a1fd406681e703ab1434089417780d604dc0bb8139869e04e425e41778f1601ac0bb81d500261d440df848b043f080c12e41d5826e04f442e83d1002619fc007928f04b616a409c846682ef01ac3c584e70fea03341ec8113070a004c1e58177043e24ec0f7413789ce04f412c830f05820cdc0f587f5019a044c12885ff0a1904ce00481d5026618341878035065e520c2a0878b026d07561d3812b001204cc009845b10160f2c33f82df092e003c8b384e303ba075421885310ace041c288413387560eec009813305e60ec4007807d01e90bce095849709464c8402480fb048a01f48b3824ba406003a099c3bb002604cc1d583a70012138c186846104861ce42d4800f076213c42e885270a0e1624990826501f61044125832f05e50eee09983a702560024405849700260f2c33f932105be003c501916700fa14742308567090500b6133802d0b5210e212dc25907760bfa09fc2010b52114a09ec13d027e0b6c09d825a827f04fc09c82c8827b096414d813d058112a67a5801288473d24009438180263d2c14c880b03964eaa14cc85f10c2002211dc2430b5211820fec385016907960f2823b070207f20b8c171084507960f28369047e010c10a829883cb079405a84d9095205c226cc0b500d61bbc254c3890559108e377806a83cb08fc3c793a909524c843c8903b03c90e0610c8217047e108c2254229845208b41c042c78f360b1c97444b583ba0a3c1628238803f283c00f9482877716a422040678f12183c5078067290506ae204840d0b52100a077c273084e16a425b40098b9e00240074083896a07b2038d21107d901ae0778071291601aa038c8ad00e2020c077c0ef02ca01c2077c16500d603bc277883b077606ac0f640ef81de059403540ef81de1482038c07106610ef62c8800e87531bf400740ef87ba22fa038d36907ba01ac28f851900e203bc5a8820f173a3c840f640ef91d201aa049cf49001d01ae035851f066214ea035cb910126093c5cf8b910a764c840358523037e2e1c24f946901dd024e29d932100d6148c23283dd0a660ea40498b9f09b20ef49b48b528127024c29dc53d0a760eec5ea453d802614ec5ea852309b24a845cf453b97a623b42914539900a2fda29bc38906fa02d228ec51d00fa1202299c20317a906269a38188896b4d1c25a4431a68e10c2277d34709dd01c69a3807085674d1c1594531a68e245a158d347056112969a384a485d74d1c175449fa68e127a297d3471c2d14b69a38d788a534d1c6534527a68e3872292d3471c35148e9a38bac8a434d1c5c9451da68e2e8a28ad3471c4d14469a38e208a1f4d1c6bd4507a68e3892282d3471bb113de9a38ca889eb4d1c6da44eba68e376a241d347187912069a38c3888ff4d1c6f04475a68e36a222cd3471bad10de9a38c26883f4d1c6584411a68e32ba1f7d347191d0f6e9a38caa879b4d1c64d4395a68e31fa1a4d34717b50cce9a38e3086334d1c71442f3a68e377a09bc13706320e3419981ea81571a54055928c857b120c2654027804e07b211bc5cf001d025e39e800e80f30ec4007c3dd00f2003c65d9369046d003e03c809707ba37ac007823704064c8472580fb1282251c51792fb041e3b940f64097801e024c1794079869201e49b4800f057a003c04b82030d8d03be26b80ee857b23b403c4097a5f6003c04b834900f2080c4748dc0812f003c476800f09fe025c03c9321040623a46258bb928ce06fc72388750e92363a04bc00f012e0d2403c9321040623a46254097801e0bcc00783b30406024c15e8096869323b400742bd91d2003a11bc2f3001d025e6f681db1b1d003e007807587ba0002007c203268e4da46529321186e003c705809700ea08dc5d0841f036a176408391110d9a0f343144237a68e4c8461b800f1c164da46528e15036a519c39b4097a68e0f2c709800f1c164da4652921f17420af40df8787075a20e42128dd511b60f8c27c82110dae037c1d58489086e18c2007c349268e4da46529321186e27745d0880b1c2606d403a8097020e080c70a86f30c160eac40888010736237c46d8481222213e440c8a270e36003c42788b70d4e063c15a837b072208da007c0d7001e03f2198c1bf0f0e1092179c07911d60004009808307761364a268dec80f301e40418de883fb0eec0004079a68e384400984d71b1501d603c80751c8501e69a381fd1c7e4c846228e0d00f2) (q (ReplayFast.packedGroup 6 0x16600080cb007204ac17582bf001a01640158467006e0f0c3be83990b3a038c3bf82f1060e1f7c26081c1010e15bc2b885eb0d3a0d74249840125e6105c449849a810f26d44de89bf25a2255c48982a7052a117c04340e3800200e409582eb057e003402c802b08ce00dc1e1877d073212e4077829501c626d44de89bf25a228644898a05010e13041bb82ed080207043ca84790f85038e000800d005600dc1cc80cb08ce0f0c01c812b05d612e4071849b0f0e03b40808605007617ac34e9483091e0392077c001001a00ac01b83990196119c1e1803902560bac25c80e309361e1c0768101129e255c96889bd140a181401d84c10bd61a741bb948301cb1fcc0c240e3857e1df40718295129e4b4450284c105da0a740e040e3857e105c0e082ed098245444ae8965136e27e401d887b021d00e6000806b007201ac04ec02b01960004004806d8792043201cc16f055d00de0158001053200ac000803700da0454004403780020e7c1408037068e25c44d9800d0072130402d827b0056119c019855b0f160bac15f82fd05f212e40e083c7140a16a43cd87750bd625744b18965290626dc48889f90fda00ec04389bb0f8627bc396887704c501b601b800d0056119c04e84b90b52056400740378002003401c80e306ce00da023c7030e76004a01bc02b0002002407f80ef006e056c11d40378056000403582eb00fe01f406c80df05f2011c21a806d04860bbc100837d06f206ac3f792b512ba4a6c19484a701ca37341518291006e0bda023c02b000216a450280e708c22594229837d134a011c0d540ff81fe0bac17c82eb057e01ac06f80d9026e109c14784b704ee1dd41be836f06f218141f8821b08ee26d44de87950fde4a0450c83290f86129c25988b505120a8c24c413785d60afc02d813704860bbc1be8403256a258c48889bb1b9a0a4209bc05b05d60afc03580df140a121c4b1845d122226ec6e6836081ff04ac0ad84610486095c14740e3801a00e40158001025a01ac07f8137001205bc071827f025a05ac27640e3800201ac01580e3001104de006812d00d604dc04ec0010f160bf40ac8139013904de000811585fa043600982b708a103fe00083c910f9039e035812d06de1182071c16f005901b6035812d06de090a01cc0390001017e2d392fd01cd00e617292c8801b00e4036800d005600041b3817680730b0403681eb017a0034015845b000201ac17580df057e0bf417282f9060609cc0d7879b007207741be837908120c2c3f7842d0552257494d89b70652129c071815280730004036800d05d60bf418182e504e61e6c015845b0eea0be40d782bf058201ac06f81eb017a09f42ad8039248e017c4ae896124ee26dc50489930ae603fc204837b061610b4086832302a612840c182e706b20caa086c69d0056116c6e6832b126a064c0ca82e7090a22b446740ff936e4a6c13e802b08b6156c3f783a113de129c1f0832301c73734151832b126a0b9a036c02b08b60b0401c830f00020dbc3fa81dd00da0a141b8836b081209cc071806b05d604c415f82fd060e0a6c1c681af0efa4bcc20b841507fa0b9c195808d0645038e000836f03ba01b43fa836b04e6017c1b88409050a17ac16080bb0056116c01c812b01fe0a6c30a810d01c6247a07fc115000101b6000802b001204dc15f830300021fd41b5837104e610243cd80ff12ca27e41a8806d07ae0b9a0bbc115001104de175811582de099a07fc36f22a20772052c29b01da106204dc19d026a0712015c0010f12026c065802b026e062405294830ea200342098177002a15ec08a81a7001e05bc13680fe82ef05dc52640ff899616ac07f40a58c1202940154189831200040d0800101962944035813701361e243a8817f001a027c1f3820701da0a0c2df923e83430df451641898002032c09b802b01361e240c4857d03de05fa0c4c4d514a21a543c4839f07ce0d74a418ab1257a083c0c5820b04261d440f684fb098a1feca0d41378f1200041b68424826704dc0b9402b81361e24015928d0b0a15fc00b8051085605fa094c21b06761302079c3d5079e03cc25f402b8196026c3c480010b3a108c30485bf29062fdc2b480a101fe1fcc10e800d002a005c015872702660f0c0c4806b05d604b415f81a107460dd412684bf0252281402d866712c6517448881d3010d0626000816f074504cea4187f300022fdc10e87270b3a04cc0bb800117ee03fc006877729061fcc2478261030a0dd4260828300e50616312813d843e1232099c00d0676004c0bb84f100d604b49a5822a81db04d409682c881970e04000409b93ee183c3c480010122072c00940018002026c3078789012212a40e1409b80260004065809b062e03aa04dc09b019503ae07c801e819703b4004877f00d60004099801326420adc3a0873b04461b2437e92bd001e488ca4180cb01d61e7c4f083a7031104ce03582d70002004c061880b07960b7c24b812881db01ac000813d035204cc12d8441001e03b400081a905fe0b8412c82d50c1a00d4a41878705d206144b580490f5a0d520c2c0010c1a00d4a41878705d206a417f806b018e030c271822d11620d540c287be835318343bf885d012104f67a7800081db19fc00940eb80d6032c16b800105b606a412c865701d601f440580fb264200f2065c3ab0cb2) (ReplayFast.packedGroup 6 0x50a01bc09501c100ce137814280630f2401788050f16520c3f983e7003618cc9b380e104de0bd2017c9dd00e900aea4182850921008e3c3848c803701d43198f488027199c0074011843208ba006c383046d002610c832d1426133c3c383c1075d001e6e684f28003001c000802b001a0d4c004878b01961834048400d800200341b8801110b21dfc06040118002001c0068371005600240b3885b0c1a03043c38839037e1a2a006c001000e00ac0088009001a032c30693a709190046003800d018e00ac000802f05d60afc18382f10022116c1c68409035e09cc01f877d06de07749798415082e0ff419582e7064601243c0805725ae089c0e482748023000401782eb05e20c1c15f800d000e00ac42f836f035201ac04d822d0fea1dfca4185eb002604d411c801107fd004e2698421054a0b44205841906361df409092f28023118448d828e801b001c0158001001a032c0088409081a004c00d816307e5006e3bf877d00620bac04882bf060e0bc42f5860d07f60fc4205805b0b4e021c2b740138056004420684090196003400380010012100c0d581670c1a0b74007809100721e1c0eb8033080d0046065800d000e00ac000801308b607ac3be87ef0036002418181670c1a1e54175802306ba02443c382e7006e0bb4158837306ea06bc185923d03ba0fe405f832302a610a400840378026001c000802b001a006c00480cb0c1a02443c382e702ce0bac15f835d08b600fc3be8273062600dc0ee92f3041a10fc1ab4037800e008c000802b08b60de4251923d00920cac28583f70645006e06580070efe05fc048401381960034003802b0002004c0048037013a1dfc01882eb057e0c1c17880910bd6027c00d841508420b443be805b236a2374a3c401b8062027c20a81d9003600c43be85a7059500de0158013000e00dc04e803b008e169c211800e808f0d3420c831b018601244b58607274500ee0358101026a026c116831a805f1dfc06580eb000d004e065800d000e00ac00081670c1a06a4011835d01221e1c0098435005e00de1b0822d087100be23582eb057e51f44a7895525a224cc502842705da0ac422e83f5005e10f2009c02b000e003400081670c1a06a417582bf019602443c380370fde1dc41ae80230062004c01d803305ee1e54023947b12b227e41df404789a20fdc25d83568077001c00080cb0c1a02443c381670b3a06fc0584013800e06a40158013001e16a4148822d0059004e003800101961834048878702ce00e41b28007000206a4065816700720a443ca855b0c1a02443b882eb057e00c413c8013067a0dd41348a0512ba25444db89ef052a21e401d40138056001c065800102ce00e430680910f0e06a41af82910026480c37e8265107a22c42e88455246d00e63068023092e08b40248029094603240518624806f114c09f81ff045200ce02e947c801b0f4c01583a5071a001c00080cb001a002424e81670c1a1e541758091057e1e1c17183a3045a3f7c1ea400d801a06a4152400d8efe00cc0068239029a0dd417582bf060e0e8c1c5822d01e5003609a80eb00d5001e015800d006e032c01c8059000e08e409680bb00be01b400484cb0efe011c25f80c104c202cc15f810c808f00dc0158007074a003402f806d0996169c00780090002011c92b406d800e00dc02f8039001a016411c812d00d601b4000405f8072003402c8037000e08e4096807300d5001e065802b0002001c02f808d010a0434004409f84be11741fd891b04ed023600083c900bf023402f80070fea016401c800d005600dc1cc800100d60bac073813b025a0dac1b683710efa0294147830d039a08cc1ff8313064e0a144ae85ff12a20a541fe87270682094a046c00700b200e4006802b0002023403582eb01ce04b406f830705da0a3c2438242811b001c039c00100e602160b787f502a101ce02c813280bf001c3fa80590072003401580370732000415f82c5050e0bac1b58371015a12d421383f1050a02ec2f5813900be0b42003c039067601640658037001a000404f800b025a01ac03982bf05ba0b6416283b703ee04a41bb82d30f4a495c8fe8449000e1c0c451801304121cea039c039001a016401b809f025a01ac19d802b08a61df41cc8001016e132c036c16f09b5016601c800d005600dc1cc800106de0dd429b837904c2089402c815b00d60bac06f82bf00da0cec0948453090e4ad43be83b712ba0c1c4a8833508f60a54135841507fa138404284c480db0afc06c90df07320e941e784bf0ab61fbc02d879d256a257494d8a09065205f425384b307d601b44f7886707ed01b63bc926705c5016601b800106de00e4065800d00560024265813b00da01aa01cc001007208c41ba8001007208c40158467006e0f0c3be800d0982016425c85a906fa100441e807280b3003401b83c309820b1402d8001007208c41b7802b08ce1df41cc853708021e74155895d12c62544488829506f201641758307038211ec20a83fd09360e1c1ad8085a47a4b5a02cc12b02b602142d382c8807300ac233803707861df4065800d073200040808039025603b417582bf00b2003c2d484b90efe0b4c18384c103820234979840106e203060bf80c0811b1dfc25e8417082a0ff424d838706b64b5c43780570a2602341ce87f10f3e0d8a046c08d17ed)))) (q (q (ReplayFast.packedGroup 6 0x1bd4088806300a208f4392803b0a6e214c03d8041002d010e0268042801700dc00540878406021a017c1f9014a00bc25580e8810f0f9456a40318a2e0002017c031005d020e02583a880230044256800080f31d0403a405f80c601d200dc0630035000603a82030002018403a805f26d2328a02fc00125f6523403a805f1aea01e40df803911b621d441a8749002e380a03cc33100e9000697d847507ba017c0dc847f00ea00041d4873f00f24eb439d806308b20f343198013066200ec28288d923bd000600087b5037e00dc01d887508b220e441a8505002e0224275408180c61d0203ec06d047d006e1d4801a80c30f74030405f803e017a030c8e90001017e0228075086e080c4748c3480931c8c11e404587ba0002021c0fd0b0500e646c803a8053010c02f802880670ef4317401d8dbe1bc400dc0390e85000603a80f50002021c00e821304ca091401093ad0a364ec408e818f01ae1b3c1d4863304aa01f408081410622249473487c71e9a183472e400180ea0004293801d048a063c99080fb04ca07b4043803300fa4ec408e833300360c6402286c303c500ce1d4873e80030074010824500924c841328033010e04640788083038e00040308081012d00ce043801d006606cc03a408780ba0072019c01d11f2007401b852700ea099499093ad048a047407d80330752063c24a8318810b0ef431540818256373a03dc12b133d01ce09581b680df04aca2e406b822e01aa036ca0f00d501a6337806a80cf05b4035406582c201aa031c26f00d5017e047806a80bb046c03540458c9a011202cc06905b5015e102852c80ab0f5c029c007052d012e2ce857e801f16d400740478b7a003a022c6f10131007600e8165000e1402020c597106d007600e807508e64bec10784ff037e21d40038203264203ec01d883503da077c3a48e011e4239a200ec075000e182c6628041199e1cb400e40418076001c41a81de803b104400e8ca1264203ec1bf81bf10ea07b40cc818c803b059466b81ed00ea00746678517041e001c990860b01f6331401ec1b92841007628b800704321a5408587cb00ea4c843058331019e1bd401d842f03be1114a2888d907720e4c138801d021100ee00383e28073003c340806a806f001c30540358ce6003a018c0311da204c476e4031826a04ec7ac402fa0223f640968f40801702840f0800a802f001c0ef400b81424a3c37b800b000e007c24f80ab03be22ac99f844711bd002e00581cf00e9002e24680a1000e077c029801700160c7c95d8315057209241c7401b81520aca001c00302ea01aa00bc00703e1002e26485c101aa00262178074800f01d40188007005e00243fa8113002e007499080af00461132004c00b0012006c05a4033841e03ec232846d066500be00580090089002e0038031001615040a5860710221fd410c82cd07bd002e003800b051a05fa00fd32100e9006e1468006801700c4003804112d6002400584570189002e0038041006225ac005807526423d2c14f400780ea001c1ee848d0f0e006a003c0750012001c05a87f507ba05ec0048007016a06c40688009000e007c2ff81b10a19007e0048007016a00c4035812f019a0114225400b8f160242003c1ad086601d40058203000d002e03a8a3500a6122c3c583dd0279001e00481ad00ea000422783dd10020ec40078007001613342d4941307a1001e03a83b1085e4a34003401b832e0242005c7890c12520a004c0750066007c0178009003600d40bf82bd0912002c101932106ba4bec393818b0442127c0bc4033803e00bc004801b099600d40bf82bd091200cc10182eb00160cc4393837906f60dcc11088db05061b6c18494130b7e4c1402a4035803e002401781428067007c004802f006500c604a8074805f12340a78075091a20143c582030ea2122c12e402b8c1215a2004c02b06da0c7440284890bfe01d4101842f001100ae03a8203003e12343fa82b50f0e05441109396803f007c306801f0c0e01ec03a401f803e14e41678540803f006c017802b100a057c07c8035050a007c033878b006d00ae03a802b005e0642015c075264200bc018802b1e920d2a015c035050a00bc00d803703863d2c0154037800206942e7800f1e2e0ce40ae403180c6012c9ed402f80ea218430683170121006e0178031006e202c00d800f00d61964319932100721774032800100760604041403b86e20dbc31640398036003c017806b0cb200c401b880b264203ec03e8633056e1904732850708fa00e41b68330807300c401782eb0036003c0bf82fd05f20bec0008f31068a16943078f2c806f00c400d800f005e01ac32c8657101600f2018c0750c660adc00d800f005e01ac320864d26421d0413280310796034c626852f197e394c5e78dee80634c8431982b70036003c017806b0c9a19642938e5d01f6331403e828b075a37ca017c01b0c662014017803106de1fd401b8039046a05cc1b884df06d60db49a192e3030e0fa4040806f167100e601b8001005e201400d800f04de00e401e81ed0c92137429340398c96195429284dd1b2900de01887f502be05a40a840318062006c00780370efe1e2401c815f02d2050a01cc001007200ec2d39125067245aa01dc443000100e60938000806f00c40178805003618cca4183e701d61fcc01b862d02ae) (q (ReplayFast.packedGroup 5 0x904808912122ca472489f8105007e25bc16382c3239a46ac3fc81fb00dd00f6019862d00e607cc281400d803a003c043837902020274399800d09fa084412391c91d860cfc33689450be217b438f84b1023e4592006c00f003a021c1bc800d08420a9419f84ff007a0a6c1ba82d1058a016c99b8292807b0074007808700f20de401e84c2801b003c00e808706f200342728999132e4974940804107da14ac8e44041801e021c1e2800f010e036c190811f21d90036007801d010e01e4295800c807b27b40fd830502920052006c3792242103c20e841b2356473c83689ed03ea12940064035806a0164038401d80ea080c00e88390075009600785d9036a434a00ec07526d2001c03a801d271e1cfc3a082ad06f60ea41c8803700da010200ec07500c6007400780530046011c97d932100760e6c0258819002e0e54222841f07de0d2401e83da803b011c97d84f50a2a13dc790850e802f003c2ec80870422186c3619392801f01d4007800700da018c19882ad0e8200a4035839102e1003e0538075007620e400e8331007623640df887509f2007c041800f0126024403b81b5014a025c958911113be1c3421d8094801f007400f8083012201dc0da800700ea1bd439d80170086229c0078025014a175c04b401d80ea0074028805c803b026c00e808d00c2015c047401d803a013202bd21900f6018a020c02902e1007603d801d00ea001c020401d80ea13f403d81d300c60074003921900fa063c696847100ad00a6031806500ce0da411f81e5042e0854014407d80c601f2020c06d00c6010203dc07500a3080c028936900c2023a028c09d000e01840248203264202240ed807a809b026c00f809904060184044404580a2011201bc045006e013202bc03700ad029601b84308147051402240a1806e453204fc037063d02761d98044813723b40224099806e314204bc0370a5d025601b852c812700dc1da4091806e14a2047c037198d023601b8cc2811300dc62a40878ca60112041c037090101ee01b8d9880ef01d402286590c66024a037c2b700dd014641d8086809b20ec03d4001a47a0002024c24f0001011e23980008083339c0004039894e142201ac4c7000100ae037807880431afc05f80bd1eb500667fa812d1f3900569ec8000801300dc0078009001e01d43c480830e75004e37a86fb00dd003e3c4801f008201d401a800f008e01240098021009a00ac00a8019084a01dc0e880390db901363c4844500971adc01d4013808201d401a8049002627dc2f4811c80931e2434a89f70d2a16840244041808201d2021c017106600ea020c00b0f121824021804b0b06) (ReplayFast.packedGroup 4 0x1e439d806100261bac646400b803a0adc0308be68013146c03a40018002001602f80788007018400e4001803a003c0008087013a1ccc00381f10492055400582db1d76462c7de91490ab6036c06e85f10bda09f400190510a06005427e82110962001438f82bb020204144a2808509d2159c0dd819e800b00743998211048e12c49e340038002000c027800703e2055400281870245001600e800f010e02748a482db002245d2001c01d001e021c00381f1013a0b6c3c5824900060a8429a917a80030004003800880030074007808700f20274399800105b6462c87f80070ab61df413c803f000a452405a80d7045a414420d83ed129e25544ab92811266266c4de84e509fa0844258866d020623bc19281bb0bb613a44a28949011624a42b8814703450016007801d010e027416d80050a564622002c01d001e021c003809d21fe0b6c01a801d001e02740438007024a3ef42f685f10fea43fc01f82790efa156c75d82db0e66084426b81fd07da40044a7895511de4b7c0dd84e9128a1c7c25788d111a645d44f980610f2621fc8c68787075d00060078087000e003408f819b007a0014074800106f60dcc01980f7003201fc0104001801e021c0178000807b007403c80070d5a047c0cd803d06f60ddc02084fd00010106007808700f2))) (q (ReplayFast.packedGroup 3 0xc051801d00764bec41c8dc8802701d40df803b10de02e4011805307720282006c0a7003e0034001807504062f9a006c075000e4c8400182030046014c01d839b10320034023801700c601f4040811d031e01a462f801318b5005e40c80171072316a006d3210006080c01d881900a6008c1cd82410036092c03b8c5b001a041c888801723f600c4612401d837a0072013c027003900860ed801c801f07a4007401988de007200ac01d08d2003a009cb8f001d00464a0801c801b1764007400b813a0072004c4fd0039001629a801c80030004002801f0012092c0154001803e001400080090056003c00e82b70016) (q (ReplayFast.packedGroup 2 0x6c0058075003e011c0028003040606fc97d80550032004c24f803922e10016003804900ea0034002801b00160084006807500a6008c1018005003601dc125802707360092002c00700ea003437881bf004601140238009002201f40318081031e027c0148d2d000a00b2008c00d00ea00444a38a210406) (ReplayFast.packedGroup 1 0x538075001a00140018203000e0024000804300d2334400a8c8c801301d400380050006080c01d8819199a003c668811d085e00dc031400780ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38701 : (runProg 6 (evenMask 217) (s38701,get4 s38701 0) p38701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h87 h90 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R u118 Z2768 118) 126),Z7112,(R u1 Z3 1)⟩,⟨Z613,Z3761,Z613,Z613⟩,⟨Z1311,Z4960,Z1311,Z1311⟩,⟨Z1973,Z5739,Z1973,Z1973⟩⟩,⟨⟨Z161,Z2970,(R Z7300 u16 16),Z161⟩,⟨Z883,Z4104,Z883,Z883⟩,⟨Z1434,(R Z5238 u90 90),Z1434,Z1434⟩,⟨Z2093,Z6058,Z2093,Z2093⟩⟩,⟨⟨Z300,Z3327,Z7429,Z300⟩,⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1584,Z5379,Z1584,Z1584⟩,⟨(R u107 Z2275 107),Z6784,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u1 Z411 1),Z3563,Z7654,(R u1 Z411 1)⟩,⟨(R u87 Z1186 87),(R Z4831 u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1779,(R Z5613 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z6929 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2810 u23 23),(R Z7179 u16 16),(R u65 Z27 65)⟩,⟨(R u78 Z698 78),Z3822,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1327,Z4997,Z1327,Z1327⟩,⟨Z2025,Z5768,Z2025,Z2025⟩⟩,⟨⟨Z182,(R u107 Z3033 107),(R Z7330 u16 16),Z182⟩,⟨(R (R Z933 u81 81) u90 90),Z4276,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1463 u90 90),Z5264,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2176,Z6342,Z2176,Z2176⟩⟩,⟨⟨Z341,Z3388,Z7462,Z341⟩,⟨(R Z1063 u23 23),Z4693,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u127 Z1617 127),Z5449,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z484 u14 14),Z3609,Z7734,(R Z484 u14 14)⟩,⟨Z1212,Z4859,Z1212,Z1212⟩,⟨Z1841,(R Z5640 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z6960,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z2848 64),Z7216,(R u65 Z62 65)⟩,⟨Z724,Z3860,Z724,Z724⟩,⟨Z1389,Z5017,Z1389,Z1389⟩,⟨Z2056,Z5798,Z2056,Z2056⟩⟩,⟨⟨Z218,Z3093,(R Z7355 u16 16),Z218⟩,⟨Z990,Z4359,Z990,Z990⟩,⟨Z1497,Z5286,Z1497,Z1497⟩,⟨(R u43 Z2222 43),Z6578,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z375 u16 16),Z3439,Z7567,(R Z375 u16 16)⟩,⟨Z1107,(R Z4771 u90 90),Z1107,Z1107⟩,⟨Z1654,Z5470,Z1654,Z1654⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),Z6857,(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z3652,Z7784,(R u107 Z545 107)⟩,⟨(R u87 Z1228 87),Z4879,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1876,Z5677,Z1876,Z1876⟩,⟨Z2651,Z6980,Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2882 118),Z7255,(R u65 Z115 65)⟩,⟨(R u78 Z805 78),Z4020,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1417,Z5047,Z1417,Z1417⟩,⟨Z2076,Z5840,Z2076,Z2076⟩⟩,⟨⟨(R Z268 u14 14),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7402,(R Z268 u14 14)⟩,⟨Z1007,Z4504,Z1007,Z1007⟩,⟨(R Z1541 u62 62),Z5318,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2243 43),(R Z6748 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z392,Z3503,Z7602,Z392⟩,⟨(R u118 Z1137 118),Z4796,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5588 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6902,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3708,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1273,Z4930,Z1273,Z1273⟩,⟨(R u109 Z1925 109),Z5714,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,(R Z7055 u16 16),Z2675,Z2675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z2772 118),Z7138,(R u1 Z8 1)⟩,⟨Z617,Z3765,Z617,Z617⟩,⟨Z1315,(R Z4979 u90 90),Z1315,Z1315⟩,⟨(R u118 Z1981 118),Z5747,(R u118 Z1981 118),(R u118 Z1981 118)⟩⟩,⟨⟨Z166,(R u126 Z2978 126),(R Z7305 u16 16),Z166⟩,⟨Z898,(R Z4204 u90 90),Z898,Z898⟩,⟨Z1444,(R Z5242 u90 90),Z1444,Z1444⟩,⟨Z2098,Z6134,Z2098,Z2098⟩⟩,⟨⟨Z315,Z3339,Z7438,Z315⟩,⟨Z1034,Z4624,Z1034,Z1034⟩,⟨(R u127 Z1602 127),Z5409,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2294,Z6791,Z2294,Z2294⟩⟩,⟨⟨(R u65 Z446 65),Z3574,Z7661,(R u65 Z446 65)⟩,⟨(R u87 Z1190 87),Z4839,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1784,(R Z5619 u90 90),Z1784,Z1784⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6935,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z2821 127),(R Z7186 u16 16),(R (R u65 Z34 65) u81 81)⟩,⟨(R u78 Z703 78),Z3829,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1361,Z5003,Z1361,Z1361⟩,⟨(R Z2043 u111 111),Z5775,(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z186,(R u127 (R u107 Z3044 107) 127),(R Z7335 u16 16),Z186⟩,⟨(R Z958 u23 23),(R Z4319 u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1467,Z5270,Z1467,Z1467⟩,⟨Z2196,Z6410,Z2196,Z2196⟩⟩,⟨⟨Z348,Z3395,Z7477,Z348⟩,⟨(R Z1068 u23 23),Z4712,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1627,Z5455,Z1627,Z1627⟩,⟨(R u45 Z2330 45),Z6839,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u78 Z496 78),Z3615,Z7739,(R u78 Z496 78)⟩,⟨Z1216,Z4863,Z1216,Z1216⟩,⟨Z1853,Z5653,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z2858 64),Z7225,(R u65 Z66 65)⟩,⟨(R Z749 u16 16),Z3864,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1394,Z5025,Z1394,Z1394⟩,⟨Z2060,Z5807,Z2060,Z2060⟩⟩,⟨⟨(R u65 Z227 65),(R Z3101 u128 128),(R Z7363 u16 16),(R u65 Z227 65)⟩,⟨Z995,(R Z4432 u90 90),Z995,Z995⟩,⟨Z1506,Z5293,Z1506,Z1506⟩,⟨(R u107 Z2226 107),Z6718,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z380,Z3464,Z7572,Z380⟩,⟨Z1124,Z4776,Z1124,Z1124⟩,⟨Z1662,Z5478,Z1662,Z1662⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3660,Z7797,(R u107 Z554 107)⟩,⟨(R u87 Z1233 87),Z4886,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1882,Z5690,Z1882,Z1882⟩,⟨Z2659,Z6992,Z2659,Z2659⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2895 49),Z7262,(R u65 Z126 65)⟩,⟨(R u78 Z815 78),Z4036,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1421,Z5210,Z1421,Z1421⟩,⟨Z2081,Z5857,Z2081,Z2081⟩⟩,⟨⟨(R Z273 u14 14),(R u64 Z3282 64),Z7414,(R Z273 u14 14)⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨Z1547,Z5322,Z1547,Z1547⟩,⟨(R u43 Z2247 43),(R Z6766 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z396,Z3519,Z7612,Z396⟩,⟨Z1142,Z4803,Z1142,Z1142⟩,⟨Z1745,(R Z5598 u90 90),Z1745,Z1745⟩,⟨(R u113 Z2515 113),Z6907,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z592,Z3715,Z592,Z592⟩,⟨Z1279,Z4937,Z1279,Z1279⟩,⟨Z1939,Z5720,Z1939,Z1939⟩,⟨Z2679,(R Z7059 u16 16),Z2679,Z2679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R u118 Z2777 118) 126),Z7146,(R u1 Z16 1)⟩,⟨(R u45 Z634 45),Z3773,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1319,(R Z4983 u90 90),Z1319,Z1319⟩,⟨(R Z1991 u110 110),Z5756,(R Z1991 u110 110),(R Z1991 u110 110)⟩⟩,⟨⟨Z174,(R u126 Z2989 126),(R Z7318 u16 16),Z174⟩,⟨Z905,Z4224,Z905,Z905⟩,⟨Z1449,Z5249,Z1449,Z1449⟩,⟨Z2102,(R Z6242 u16 16),Z2102,Z2102⟩⟩,⟨⟨(R u87 Z329 87),Z3357,Z7447,(R u87 Z329 87)⟩,⟨Z1038,Z4652,Z1038,Z1038⟩,⟨(R u127 Z1608 127),(R Z5433 u90 90),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 Z2301 45),Z6808,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z462,Z3582,Z7689,Z462⟩,⟨(R u87 Z1194 87),Z4846,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z1815 107),(R Z5625 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6939,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u87 Z2828 87) 127),Z7192,(R u1 Z38 1)⟩,⟨(R u78 Z711 78),Z3845,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1371,Z5007,Z1371,Z1371⟩,⟨(R Z2048 u111 111),Z5783,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z190,(R u64 Z3063 64),(R Z7340 u16 16),Z190⟩,⟨(R u87 Z967 87),Z4329,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1475,Z5274,Z1475,Z1475⟩,⟨(R Z2203 u110 110),Z6426,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z357,Z3415,Z7522,Z357⟩,⟨Z1095,Z4741,Z1095,Z1095⟩,⟨(R u64 Z1634 64),Z5460,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6843,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z509 u90 90),Z3619,Z7757,(R Z509 u90 90)⟩,⟨Z1220,Z4869,Z1220,Z1220⟩,⟨Z1862,Z5663,Z1862,Z1862⟩,⟨Z2628,Z6969,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 Z2867 118),Z7232,(R u65 Z70 65)⟩,⟨Z758,Z3881,Z758,Z758⟩,⟨Z1401,Z5031,Z1401,Z1401⟩,⟨Z2064,Z5819,Z2064,Z2064⟩⟩,⟨⟨(R u65 Z237 65),(R u45 Z3124 45),(R Z7368 u16 16),(R u65 Z237 65)⟩,⟨Z999,(R Z4456 u90 90),Z999,Z999⟩,⟨(R Z1516 u125 125),Z5300,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u107 Z2232 107),Z6723,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z384,Z3489,Z7579,Z384⟩,⟨(R u118 Z1128 118),Z4780,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1673 u128 128),Z5490,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2496 49),Z6886,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z559,Z3679,Z7835,Z559⟩,⟨Z1244,Z4894,Z1244,Z1244⟩,⟨Z1887,Z5699,Z1887,Z1887⟩,⟨Z2666,Z7003,Z2666,Z2666⟩⟩⟩,⟨⟨⟨Z141,(R u113 Z2934 113),Z7281,Z141⟩,⟨(R u78 Z819 78),(R Z4072 u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1425,Z5215,Z1425,Z1425⟩,⟨Z2085,Z5982,Z2085,Z2085⟩⟩,⟨⟨(R u78 Z282 78),Z3318,Z7420,(R u78 Z282 78)⟩,⟨Z1022,Z4560,Z1022,Z1022⟩,⟨(R u126 Z1554 126),(R Z5342 u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u43 Z2251 43),(R Z6770 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z400,Z3533,Z7633,Z400⟩,⟨(R u87 Z1178 87),Z4808,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1755,(R Z5603 u90 90),Z1755,Z1755⟩,⟨Z2522,(R Z6919 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,⟨(R (R Z1301 u81 81) u90 90),Z4948,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1961,Z5726,Z1961,Z1961⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7073,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R Z7175 u16 16),(R u65 Z21 65)⟩,⟨(R u109 (R u78 Z654 78) 109),Z3799,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1323,(R Z4987 u90 90),Z1323,Z1323⟩,⟨Z2018,Z5762,Z2018,Z2018⟩⟩,⟨⟨Z178,(R u43 Z3019 43),(R Z7323 u16 16),Z178⟩,⟨Z921,Z4240,Z921,Z921⟩,⟨Z1459,Z5255,Z1459,Z1459⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6302,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z333,Z3373,Z7455,Z333⟩,⟨Z1042,Z4676,Z1042,Z1042⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z5440 u90 90),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u45 Z2309 45),Z6813,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z475,Z3601,Z7700,Z475⟩,⟨(R u87 Z1198 87),Z4853,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z1828 107),(R Z5629 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z6944,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u87 Z2833 87) 127),Z7200,(R u1 Z42 1)⟩,⟨(R (R u78 Z720 78) u110 110),Z3854,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1384,Z5013,Z1384,Z1384⟩,⟨Z2052,Z5792,Z2052,Z2052⟩⟩,⟨⟨Z194,Z3076,(R Z7347 u16 16),Z194⟩,⟨Z972,Z4348,Z972,Z972⟩,⟨Z1488,Z5280,Z1488,Z1488⟩,⟨(R u43 Z2212 43),Z6458,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z365,Z3433,Z7534,Z365⟩,⟨Z1100,Z4745,Z1100,Z1100⟩,⟨(R u64 Z1643 64),Z5466,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,Z6851,Z2479,Z2479⟩⟩,⟨⟨(R u43 Z522 43),Z3635,Z7777,(R u43 Z522 43)⟩,⟨(R Z1224 u23 23),Z4873,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z1869,Z5667,Z1869,Z1869⟩,⟨Z2647,Z6974,Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2873,Z7242,(R u1 Z89 1)⟩,⟨(R Z774 u111 111),(R Z4000 u90 90),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1413,Z5038,Z1413,Z1413⟩,⟨Z2068,Z5825,Z2068,Z2068⟩⟩,⟨⟨Z250,(R u127 Z3255 127),(R Z7383 u16 16),Z250⟩,⟨Z1003,Z4476,Z1003,Z1003⟩,⟨Z1521,(R Z5314 u90 90),Z1521,Z1521⟩,⟨(R u107 Z2239 107),Z6736,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z388,Z3496,Z7597,Z388⟩,⟨Z1132,Z4792,Z1132,Z1132⟩,⟨Z1678,Z5496,Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6893,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z579,Z3684,Z579,Z579⟩,⟨Z1254,(R Z4924 u90 90),Z1254,Z1254⟩,⟨(R u45 Z1892 45),Z5710,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z7010,Z2671,Z2671⟩⟩⟩,⟨⟨⟨Z156,Z2956,(R Z7296 u16 16),Z156⟩,⟨(R u49 (R u1 Z840 1) 49),Z4088,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1429,Z5219,Z1429,Z1429⟩,⟨Z2089,Z6007,Z2089,Z2089⟩⟩,⟨⟨(R u78 Z288 78),Z3322,Z7425,(R u78 Z288 78)⟩,⟨Z1026,Z4576,Z1026,Z1026⟩,⟨Z1572,Z5359,Z1572,Z1572⟩,⟨(R u107 Z2271 107),(R Z6777 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z404,Z3553,Z7643,Z404⟩,⟨(R u87 Z1182 87),(R Z4827 u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1771,(R Z5609 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z6923 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,⟨(R Z1306 u81 81),Z4956,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z1967 u54 54),Z5733,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R u118 Z2769 118) 126),Z7119,(R u1 Z4 1)⟩,⟨Z614,Z3762,Z614,Z614⟩,⟨Z1312,Z4961,Z1312,Z1312⟩,⟨(R u118 Z1975 118),Z5740,(R u118 Z1975 118),(R u118 Z1975 118)⟩⟩,⟨⟨Z162,(R Z2971 u62 62),(R Z7301 u16 16),Z162⟩,⟨Z894,Z4108,Z894,Z894⟩,⟨Z1435,(R Z5239 u90 90),Z1435,Z1435⟩,⟨Z2094,Z6066,Z2094,Z2094⟩⟩,⟨⟨Z302,Z3328,Z7432,Z302⟩,⟨Z1031,Z4604,Z1031,Z1031⟩,⟨(R (R Z1594 u23 23) u63 63),Z5384,(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u107 Z2276 107),Z6786,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u1 Z414 1),Z3564,Z7655,(R u1 Z414 1)⟩,⟨(R u87 Z1187 87),(R Z4832 u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1780,(R Z5614 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z6930 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2813 u23 23) u63 63),(R Z7181 u16 16),(R u65 Z28 65)⟩,⟨(R u78 Z699 78),Z3823,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1329,Z4998,Z1329,Z1329⟩,⟨Z2026,Z5769,Z2026,Z2026⟩⟩,⟨⟨Z183,(R u107 Z3035 107),(R Z7332 u16 16),Z183⟩,⟨(R (R Z934 u81 81) u90 90),Z4296,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨Z2177,Z6350,Z2177,Z2177⟩⟩,⟨⟨(R u87 Z342 87),Z3392,Z7468,(R u87 Z342 87)⟩,⟨(R Z1064 u23 23),Z4695,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5450,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u109 Z2324 109),Z6830,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z485 u14 14),Z3610,Z7735,(R Z485 u14 14)⟩,⟨Z1213,Z4860,Z1213,Z1213⟩,⟨Z1847,(R Z5643 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6961,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z2849 64),Z7217,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),Z3861,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1390,Z5018,Z1390,Z1390⟩,⟨Z2057,Z5799,Z2057,Z2057⟩⟩,⟨⟨(R u65 Z221 65),Z3098,(R Z7356 u16 16),(R u65 Z221 65)⟩,⟨Z991,Z4360,Z991,Z991⟩,⟨Z1498,Z5287,Z1498,Z1498⟩,⟨(R u43 Z2223 43),Z6605,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R Z377 u16 16),Z3460,Z7568,(R Z377 u16 16)⟩,⟨Z1109,Z4772,Z1109,Z1109⟩,⟨Z1656,Z5474,Z1656,Z1656⟩,⟨(R (R Z2486 u111 111) u128 128),Z6858,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z3653,Z7788,(R u107 Z547 107)⟩,⟨(R u87 Z1229 87),Z4883,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1877,Z5681,Z1877,Z1877⟩,⟨Z2652,Z6982,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2885,Z7258,(R u65 Z117 65)⟩,⟨(R u78 Z806 78),Z4024,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1418,Z5051,Z1418,Z1418⟩,⟨Z2077,Z5843,Z2077,Z2077⟩⟩,⟨⟨(R Z269 u14 14),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7411,(R Z269 u14 14)⟩,⟨Z1008,Z4516,Z1008,Z1008⟩,⟨(R (R Z1543 u14 14) u62 62),Z5319,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2244 43),Z6755,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z393,Z3505,Z7603,Z393⟩,⟨Z1138,(R Z4800 u90 90),Z1138,Z1138⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5593 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z589,Z3710,Z589,Z589⟩,⟨Z1275,Z4931,Z1275,Z1275⟩,⟨(R u109 Z1930 109),Z5717,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,(R Z7056 u16 16),Z2676,Z2676⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 (R u118 Z2774 118) 126),Z7139,(R u1 Z9 1)⟩,⟨Z618,Z3767,Z618,Z618⟩,⟨Z1316,(R Z4980 u90 90),Z1316,Z1316⟩,⟨Z1982,Z5753,Z1982,Z1982⟩⟩,⟨⟨Z167,(R u126 Z2983 126),(R Z7307 u16 16),Z167⟩,⟨Z899,Z4212,Z899,Z899⟩,⟨Z1446,(R Z5243 u90 90),Z1446,Z1446⟩,⟨Z2099,Z6174,Z2099,Z2099⟩⟩,⟨⟨Z318,Z3351,Z7442,Z318⟩,⟨Z1035,Z4628,Z1035,Z1035⟩,⟨(R u87 Z1603 87),Z5412,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2297 45),Z6797,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3575,Z7667,(R u65 Z449 65)⟩,⟨(R u87 Z1191 87),Z4843,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z1789 43),(R Z5620 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6936,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u87 Z2822 87) 127),Z7189,Z35⟩,⟨(R u78 Z705 78),Z3830,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1362,Z5004,Z1362,Z1362⟩,⟨(R Z2044 u111 111),Z5776,(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z187,(R u107 Z3045 107),(R Z7336 u16 16),Z187⟩,⟨(R Z959 u23 23),(R Z4320 u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1468,Z5271,Z1468,Z1468⟩,⟨Z2197,Z6414,Z2197,Z2197⟩⟩,⟨⟨Z353,Z3399,Z7492,Z353⟩,⟨(R u87 Z1070 87),Z4734,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u64 Z1629 64),Z5457,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2331 45),Z6840,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u78 Z498 78),Z3616,Z7742,(R u78 Z498 78)⟩,⟨Z1217,Z4864,Z1217,Z1217⟩,⟨Z1856,Z5658,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6965,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2859,Z7227,(R u65 Z67 65)⟩,⟨Z750,Z3866,Z750,Z750⟩,⟨Z1397,Z5026,Z1397,Z1397⟩,⟨Z2061,Z5811,Z2061,Z2061⟩⟩,⟨⟨(R u65 Z231 65),Z3102,(R Z7364 u16 16),(R u65 Z231 65)⟩,⟨Z996,(R Z4440 u90 90),Z996,Z996⟩,⟨Z1509,Z5294,Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z6719,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z381,Z3465,Z7573,Z381⟩,⟨(R u118 Z1125 118),Z4777,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1663,Z5484,Z1663,Z1663⟩,⟨(R u49 Z2493 49),Z6871,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3671,Z7798,(R u107 Z556 107)⟩,⟨(R u87 Z1234 87),Z4889,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1884,Z5693,Z1884,Z1884⟩,⟨Z2663,Z6999,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2898 49),Z7263,(R u65 Z128 65)⟩,⟨(R u78 Z816 78),Z4040,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1422,Z5211,Z1422,Z1422⟩,⟨Z2082,Z5863,Z2082,Z2082⟩⟩,⟨⟨(R u78 Z275 78),(R u64 Z3283 64),Z7415,(R u78 Z275 78)⟩,⟨Z1019,Z4540,Z1019,Z1019⟩,⟨(R u78 Z1548 78),Z5323,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2248 43),(R Z6767 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z397,Z3521,Z7613,Z397⟩,⟨(R u87 Z1175 87),Z4805,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1748,(R Z5599 u90 90),Z1748,Z1748⟩,⟨(R u113 Z2516 113),Z6908,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z593,Z3716,Z593,Z593⟩,⟨Z1280,(R Z4939 u90 90),Z1280,Z1280⟩,⟨Z1943,Z5721,Z1943,Z1943⟩,⟨Z2680,(R Z7060 u16 16),Z2680,Z2680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u118 Z2778 118) 126),Z7160,(R u1 Z18 1)⟩,⟨(R u109 (R u78 Z648 78) 109),Z3774,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1320,(R Z4984 u90 90),Z1320,Z1320⟩,⟨Z1996,Z5757,Z1996,Z1996⟩⟩,⟨⟨Z175,(R Z2996 u90 90),(R Z7320 u16 16),Z175⟩,⟨Z906,Z4228,Z906,Z906⟩,⟨Z1456,Z5250,Z1456,Z1456⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z330,Z3359,Z7451,Z330⟩,⟨Z1039,Z4656,Z1039,Z1039⟩,⟨(R u87 Z1609 87),(R Z5434 u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z463,Z3585,Z7691,Z463⟩,⟨(R u87 Z1195 87),Z4849,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z1818 107),(R Z5626 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6940,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z2830 127),Z7193,(R u1 Z39 1)⟩,⟨(R u78 Z714 78),Z3847,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1381,Z5008,Z1381,Z1381⟩,⟨Z2049,Z5789,Z2049,Z2049⟩⟩,⟨⟨Z191,(R u64 Z3065 64),(R Z7341 u16 16),Z191⟩,⟨(R u87 Z968 87),Z4331,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1477,Z5277,Z1477,Z1477⟩,⟨(R Z2204 u110 110),Z6430,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z359,Z3417,Z7531,Z359⟩,⟨Z1096,Z4742,Z1096,Z1096⟩,⟨Z1636,Z5461,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6848,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z512,Z3620,Z7770,Z512⟩,⟨Z1221,Z4870,Z1221,Z1221⟩,⟨Z1863,Z5664,Z1863,Z1863⟩,⟨Z2642,Z6971,Z2642,Z2642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u118 Z2869 118),Z7236,(R u65 Z71 65)⟩,⟨Z764,Z3962,Z764,Z764⟩,⟨Z1409,Z5032,Z1409,Z1409⟩,⟨Z2065,Z5820,Z2065,Z2065⟩⟩,⟨⟨(R u65 Z239 65),(R u45 Z3125 45),(R Z7377 u16 16),(R u65 Z239 65)⟩,⟨Z1000,(R Z4457 u90 90),Z1000,Z1000⟩,⟨(R Z1517 u125 125),Z5303,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u107 Z2233 107),Z6724,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z385,Z3491,Z7586,Z385⟩,⟨Z1129,Z4781,Z1129,Z1129⟩,⟨(R Z1674 u128 128),Z5491,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2497 49),Z6888,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z565,Z3680,Z565,Z565⟩,⟨Z1245,Z4895,Z1245,Z1245⟩,⟨Z1888,Z5702,Z1888,Z1888⟩,⟨Z2667,Z7004,Z2667,Z2667⟩⟩⟩,⟨⟨⟨Z146,(R Z2942 u125 125),(R Z7293 u16 16),Z146⟩,⟨Z820,Z4076,Z820,Z820⟩,⟨Z1426,Z5216,Z1426,Z1426⟩,⟨Z2086,Z5994,Z2086,Z2086⟩⟩,⟨⟨(R u78 Z284 78),Z3319,Z7421,(R u78 Z284 78)⟩,⟨Z1023,Z4564,Z1023,Z1023⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5346 u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u43 Z2252 43),(R Z6772 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z401,Z3545,Z7634,Z401⟩,⟨(R u87 Z1179 87),Z4809,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1756,(R Z5604 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z6920 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z602,Z3724,Z602,Z602⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z4953 u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R Z1964 u54 54),Z5728,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7086,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R Z7176 u16 16),(R u65 Z23 65)⟩,⟨(R u109 Z657 109),Z3800,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1324,(R Z4988 u90 90),Z1324,Z1324⟩,⟨Z2020,Z5763,Z2020,Z2020⟩⟩,⟨⟨Z179,(R Z3021 u63 63),(R Z7325 u16 16),Z179⟩,⟨(R (R Z930 u81 81) u90 90),Z4244,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1460 u90 90),Z5258,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6306,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3375,Z7456,(R u87 Z334 87)⟩,⟨Z1050,Z4679,Z1050,Z1050⟩,⟨(R u127 Z1614 127),Z5443,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2310 45),Z6819,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z479,Z3602,Z7703,Z479⟩,⟨(R u87 Z1199 87),Z4854,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1833,(R Z5634 u90 90),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6950,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2840,Z7204,(R u1 Z43 1)⟩,⟨(R (R u78 Z721 78) u110 110),Z3855,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1385,Z5014,Z1385,Z1385⟩,⟨Z2053,Z5793,Z2053,Z2053⟩⟩,⟨⟨(R u1 Z195 1),Z3080,(R Z7351 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z980 87),Z4352,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1489,Z5281,Z1489,Z1489⟩,⟨(R u43 Z2213 43),Z6469,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z366,Z3434,Z7536,Z366⟩,⟨Z1101,Z4747,Z1101,Z1101⟩,⟨(R Z1646 u16 16),Z5467,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z6853,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z3637,Z7779,(R u43 Z525 43)⟩,⟨(R Z1225 u23 23),Z4876,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z1873,Z5668,Z1873,Z1873⟩,⟨Z2648,Z6975,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2876,Z7246,(R u1 Z91 1)⟩,⟨(R Z775 u111 111),Z4008,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1414,Z5039,Z1414,Z1414⟩,⟨Z2069,Z5828,Z2069,Z2069⟩⟩,⟨⟨Z251,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7386 u16 16),Z251⟩,⟨Z1004,Z4488,Z1004,Z1004⟩,⟨Z1524,Z5315,Z1524,Z1524⟩,⟨(R u107 Z2240 107),Z6739,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z389,Z3498,Z7598,Z389⟩,⟨Z1133,Z4793,Z1133,Z1133⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5499,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6895,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z585,Z3688,Z585,Z585⟩,⟨Z1255,Z4927,Z1255,Z1255⟩,⟨(R u45 Z1898 45),Z5711,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2672,Z7024,Z2672,Z2672⟩⟩⟩,⟨⟨⟨Z158,Z2962,(R Z7297 u16 16),Z158⟩,⟨(R u49 (R u1 Z846 1) 49),Z4092,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,(R Z5235 u90 90),Z1430,Z1430⟩,⟨Z2090,Z6042,Z2090,Z2090⟩⟩,⟨⟨(R u78 Z291 78),Z3323,Z7426,(R u78 Z291 78)⟩,⟨Z1027,Z4580,Z1027,Z1027⟩,⟨Z1573,Z5369,Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z6780,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z405,Z3555,Z7646,Z405⟩,⟨(R u87 Z1183 87),(R Z4828 u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1772,(R Z5610 u90 90),Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6925 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z608,Z3758,Z608,Z608⟩,⟨Z1308,Z4957,Z1308,Z1308⟩,⟨(R Z1969 u54 54),Z5734,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u113 Z2726 113),Z7101,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u118 Z2770 118),Z7128,(R u1 Z5 1)⟩,⟨Z615,Z3763,Z615,Z615⟩,⟨Z1313,Z4962,Z1313,Z1313⟩,⟨Z1976,Z5743,Z1976,Z1976⟩⟩,⟨⟨Z164,(R Z2972 u62 62),(R Z7302 u16 16),Z164⟩,⟨Z895,Z4112,Z895,Z895⟩,⟨Z1437,(R Z5240 u90 90),Z1437,Z1437⟩,⟨Z2095,Z6094,Z2095,Z2095⟩⟩,⟨⟨Z305,Z3335,Z7434,Z305⟩,⟨Z1032,Z4608,Z1032,Z1032⟩,⟨Z1599,Z5399,Z1599,Z1599⟩,⟨(R u107 Z2277 107),Z6787,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z434 65),Z3569,Z7657,(R u65 Z434 65)⟩,⟨(R u87 Z1188 87),(R Z4834 u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1781,(R Z5617 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6933,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z2815 127),(R Z7182 u16 16),(R u65 Z30 65)⟩,⟨(R u78 Z700 78),Z3825,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1330,Z4999,Z1330,Z1330⟩,⟨Z2032,Z5770,Z2032,Z2032⟩⟩,⟨⟨Z184,(R u127 (R u107 Z3037 107) 127),(R Z7333 u16 16),Z184⟩,⟨Z936,Z4300,Z936,Z936⟩,⟨(R Z1465 u90 90),Z5268,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2178,Z6402,Z2178,Z2178⟩⟩,⟨⟨Z344,Z3393,Z7469,Z344⟩,⟨(R Z1065 u23 23),Z4696,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1625,Z5451,Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6833,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 Z486 78),Z3613,Z7736,(R u78 Z486 78)⟩,⟨Z1214,Z4861,Z1214,Z1214⟩,⟨Z1849,(R Z5644 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6962,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2850,Z7218,(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z3862,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1391,Z5022,Z1391,Z1391⟩,⟨Z2058,Z5803,Z2058,Z2058⟩⟩,⟨⟨(R u65 Z225 65),(R Z3099 u128 128),(R Z7357 u16 16),(R u65 Z225 65)⟩,⟨Z992,(R Z4424 u90 90),Z992,Z992⟩,⟨Z1500,Z5288,Z1500,Z1500⟩,⟨(R u43 Z2224 43),Z6713,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z378 u16 16),Z3462,Z7569,(R Z378 u16 16)⟩,⟨Z1112,Z4774,Z1112,Z1112⟩,⟨Z1657,Z5475,Z1657,Z1657⟩,⟨(R u49 Z2490 49),Z6863,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3654,Z7789,(R u107 Z548 107)⟩,⟨(R u87 Z1230 87),Z4884,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1879,Z5688,Z1879,Z1879⟩,⟨Z2653,Z6983,Z2653,Z2653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2891 u128 128),Z7259,(R u65 Z118 65)⟩,⟨(R u78 Z807 78),Z4028,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1419,Z5193,Z1419,Z1419⟩,⟨Z2079,Z5847,Z2079,Z2079⟩⟩,⟨⟨Z270,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7412,Z270⟩,⟨Z1016,Z4520,Z1016,Z1016⟩,⟨(R (R Z1544 u14 14) u62 62),Z5320,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u43 Z2245 43),Z6758,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z394,Z3506,Z7606,Z394⟩,⟨(R u118 Z1139 118),Z4801,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1731,(R Z5594 u90 90),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6905,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3712,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1276,Z4933,Z1276,Z1276⟩,⟨(R u109 Z1931 109),Z5718,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R Z7057 u16 16),Z2677,Z2677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R u118 Z2775 118) 126),Z7140,(R u1 Z12 1)⟩,⟨(R u45 Z631 45),Z3769,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1317,(R Z4981 u90 90),Z1317,Z1317⟩,⟨(R u118 Z1985 118),Z5754,(R u118 Z1985 118),(R u118 Z1985 118)⟩⟩,⟨⟨Z172,(R u126 Z2984 126),(R Z7308 u16 16),Z172⟩,⟨Z901,Z4216,Z901,Z901⟩,⟨Z1447,(R Z5244 u90 90),Z1447,Z1447⟩,⟨Z2100,Z6182,Z2100,Z2100⟩⟩,⟨⟨(R Z323 u23 23),Z3352,Z7444,(R Z323 u23 23)⟩,⟨Z1036,Z4636,Z1036,Z1036⟩,⟨(R u127 Z1605 127),(R Z5431 u90 90),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2299 45),Z6800,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z455,Z3578,Z7676,Z455⟩,⟨(R u87 Z1192 87),Z4844,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z1801 43),(R Z5621 u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),Z6937,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u87 Z2823 87),Z7190,(R u1 Z36 1)⟩,⟨(R u78 Z708 78),Z3842,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1365,Z5005,Z1365,Z1365⟩,⟨(R Z2046 u111 111),Z5779,(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨Z188,Z3052,(R Z7337 u16 16),Z188⟩,⟨Z960,Z4324,Z960,Z960⟩,⟨Z1471,Z5272,Z1471,Z1471⟩,⟨Z2201,Z6418,Z2201,Z2201⟩⟩,⟨⟨Z354,Z3412,Z7503,Z354⟩,⟨(R u87 Z1083 87),Z4736,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1630,Z5458,Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6841,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z500,Z3617,Z7746,Z500⟩,⟨Z1218,Z4865,Z1218,Z1218⟩,⟨Z1858,Z5659,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6966,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z2860 64),Z7228,(R u65 Z68 65)⟩,⟨Z752,Z3868,Z752,Z752⟩,⟨Z1398,Z5029,Z1398,Z1398⟩,⟨Z2062,Z5817,Z2062,Z2062⟩⟩,⟨⟨(R u65 Z232 65),(R Z3103 u128 128),(R Z7365 u16 16),(R u65 Z232 65)⟩,⟨Z997,(R Z4444 u90 90),Z997,Z997⟩,⟨(R Z1514 u125 125),Z5295,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u107 Z2229 107),Z6721,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z382,Z3467,Z7576,Z382⟩,⟨Z1126,Z4778,Z1126,Z1126⟩,⟨Z1665,Z5485,Z1665,Z1665⟩,⟨(R u49 Z2494 49),Z6872,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3672,Z7803,(R u107 Z557 107)⟩,⟨(R u87 Z1236 87),Z4890,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1885,Z5694,Z1885,Z1885⟩,⟨Z2664,Z7001,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2902 49),Z7266,(R u65 Z130 65)⟩,⟨(R u78 Z817 78),Z4056,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1423,Z5212,Z1423,Z1423⟩,⟨Z2083,Z5903,Z2083,Z2083⟩⟩,⟨⟨Z276,(R u64 Z3284 64),Z7417,Z276⟩,⟨Z1020,Z4544,Z1020,Z1020⟩,⟨(R u126 Z1549 126),Z5324,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2249 43),(R Z6768 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z398,Z3522,Z7618,Z398⟩,⟨(R u87 Z1176 87),Z4806,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1749,(R Z5600 u90 90),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6915,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z594,Z3719,Z594,Z594⟩,⟨Z1293,Z4945,Z1293,Z1293⟩,⟨Z1950,Z5722,Z1950,Z1950⟩,⟨Z2681,(R Z7062 u16 16),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R u118 Z2780 118) 126),(R Z7173 u16 16),(R u65 Z19 65)⟩,⟨(R u109 (R u78 Z651 78) 109),Z3793,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1321,(R Z4985 u90 90),Z1321,Z1321⟩,⟨Z2006,Z5758,Z2006,Z2006⟩⟩,⟨⟨Z176,Z2999,(R Z7321 u16 16),Z176⟩,⟨Z907,Z4232,Z907,Z907⟩,⟨Z1457,Z5252,Z1457,Z1457⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6258 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z331,Z3363,Z7453,Z331⟩,⟨Z1040,Z4660,Z1040,Z1040⟩,⟨Z1610,(R Z5438 u90 90),Z1610,Z1610⟩,⟨(R u45 Z2307 45),Z6811,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z469,Z3591,Z7695,Z469⟩,⟨(R u87 Z1196 87),Z4850,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z1819 107),(R Z5627 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6941,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u87 Z2831 87) 127),Z7196,(R u1 Z40 1)⟩,⟨(R u78 Z718 78),Z3848,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1382,Z5009,Z1382,Z1382⟩,⟨Z2050,Z5790,Z2050,Z2050⟩⟩,⟨⟨Z192,Z3067,(R Z7343 u16 16),Z192⟩,⟨(R u87 Z969 87),Z4332,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1484,Z5278,Z1484,Z1484⟩,⟨(R Z2206 u110 110),Z6438,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z360,Z3418,Z7532,Z360⟩,⟨Z1097,Z4743,Z1097,Z1097⟩,⟨(R u64 Z1638 64),Z5464,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2435,Z6849,Z2435,Z2435⟩⟩,⟨⟨(R u43 Z519 43),Z3632,Z7771,(R u43 Z519 43)⟩,⟨(R Z1222 u23 23),Z4871,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1864,Z5665,Z1864,Z1864⟩,⟨Z2645,Z6972,Z2645,Z2645⟩⟩⟩,⟨⟨⟨Z87,(R u118 Z2870 118),Z7238,Z87⟩,⟨(R Z772 u111 111),Z3976,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1410,Z5033,Z1410,Z1410⟩,⟨Z2066,Z5823,Z2066,Z2066⟩⟩,⟨⟨Z244,(R u126 (R u118 Z3202 118) 126),(R Z7378 u16 16),Z244⟩,⟨Z1001,(R Z4459 u90 90),Z1001,Z1001⟩,⟨Z1519,Z5304,Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z6725,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z386,Z3493,Z7588,Z386⟩,⟨(R u118 Z1130 118),Z4784,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1675 u128 128),Z5494,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2499 49),Z6889,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z567,Z3682,Z567,Z567⟩,⟨Z1246,Z4898,Z1246,Z1246⟩,⟨Z1889,Z5708,Z1889,Z1889⟩,⟨Z2669,Z7006,Z2669,Z2669⟩⟩⟩,⟨⟨⟨Z150,Z2946,(R Z7294 u16 16),Z150⟩,⟨Z821,Z4080,Z821,Z821⟩,⟨Z1427,Z5217,Z1427,Z1427⟩,⟨Z2087,Z6005,Z2087,Z2087⟩⟩,⟨⟨Z285,Z3320,Z7423,Z285⟩,⟨Z1024,Z4568,Z1024,Z1024⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5348 u90 90),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2269 107),(R Z6773 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z402,Z3546,Z7637,Z402⟩,⟨(R u87 Z1180 87),Z4810,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1768,(R Z5605 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z6921 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z603,Z3735,Z603,Z603⟩,⟨(R (R Z1304 u81 81) u90 90),Z4954,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1965,Z5729,Z1965,Z1965⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7089,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2793,(R Z7177 u16 16),(R u65 Z24 65)⟩,⟨(R u109 Z659 109),Z3818,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1325,Z4992,Z1325,Z1325⟩,⟨Z2021,Z5764,Z2021,Z2021⟩⟩,⟨⟨Z180,(R u107 Z3028 107),(R Z7326 u16 16),Z180⟩,⟨(R (R Z931 u81 81) u90 90),Z4256,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1461 u90 90),Z5260,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2155,Z6314,Z2155,Z2155⟩⟩,⟨⟨Z335,Z3378,Z7458,Z335⟩,⟨Z1051,Z4680,Z1051,Z1051⟩,⟨(R u87 Z1615 87),Z5444,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2311 45),Z6820,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z480 u14 14),Z3606,Z7721,(R Z480 u14 14)⟩,⟨(R u87 Z1200 87),Z4855,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1837,(R Z5635 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6953,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z2845 64),Z7206,(R u1 Z44 1)⟩,⟨(R (R u78 Z722 78) u110 110),Z3858,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1387,Z5015,Z1387,Z1387⟩,⟨Z2054,Z5796,Z2054,Z2054⟩⟩,⟨⟨(R u1 Z200 1),Z3087,(R Z7353 u16 16),(R u1 Z200 1)⟩,⟨(R Z986 u81 81),Z4356,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1493,Z5282,Z1493,Z1493⟩,⟨(R u43 Z2214 43),Z6493,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z369,Z3436,Z7537,Z369⟩,⟨Z1103,Z4748,Z1103,Z1103⟩,⟨Z1652,Z5468,Z1652,Z1652⟩,⟨(R (R Z2483 u110 110) u111 111),Z6854,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨(R u43 Z531 43),Z3639,Z7780,(R u43 Z531 43)⟩,⟨(R Z1226 u23 23),Z4877,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z1874,Z5669,Z1874,Z1874⟩,⟨Z2649,Z6976,Z2649,Z2649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u118 Z2878 118),Z7248,(R u1 Z92 1)⟩,⟨(R Z776 u111 111),Z4012,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1415,Z5043,Z1415,Z1415⟩,⟨Z2074,Z5832,Z2074,Z2074⟩⟩,⟨⟨Z260,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7390 u16 16),Z260⟩,⟨Z1005,Z4496,Z1005,Z1005⟩,⟨Z1530,Z5316,Z1530,Z1530⟩,⟨(R (R u107 Z2241 107) u111 111),Z6740,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z390,Z3500,Z7599,Z390⟩,⟨(R u118 Z1134 118),Z4794,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5500,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6898,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3694,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1260,Z4928,Z1260,Z1260⟩,⟨(R u109 Z1918 109),Z5712,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z7044,Z2673,Z2673⟩⟩⟩,⟨⟨⟨Z159,(R Z2967 u62 62),(R Z7298 u16 16),Z159⟩,⟨(R u49 (R u1 Z849 1) 49),Z4096,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1432,(R Z5236 u90 90),Z1432,Z1432⟩,⟨Z2091,Z6050,Z2091,Z2091⟩⟩,⟨⟨(R u78 Z293 78),Z3325,Z7427,(R u78 Z293 78)⟩,⟨Z1028,Z4592,Z1028,Z1028⟩,⟨Z1575,Z5377,Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z6781,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z406,Z3557,Z7650,Z406⟩,⟨(R u87 Z1184 87),(R Z4829 u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1775,(R Z5611 u90 90),Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R Z6926 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,⟨Z1309,Z4958,Z1309,Z1309⟩,⟨Z1970,Z5735,Z1970,Z1970⟩,⟨(R u126 (R u118 Z2762 118) 126),Z7107,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R u118 Z2771 118) 126),Z7137,(R u1 Z7 1)⟩,⟨Z616,Z3764,Z616,Z616⟩,⟨Z1314,Z4963,Z1314,Z1314⟩,⟨(R u118 Z1979 118),Z5744,(R u118 Z1979 118),(R u118 Z1979 118)⟩⟩,⟨⟨Z165,(R u126 Z2973 126),(R Z7304 u16 16),Z165⟩,⟨Z896,Z4196,Z896,Z896⟩,⟨Z1439,(R Z5241 u90 90),Z1439,Z1439⟩,⟨Z2096,Z6118,Z2096,Z2096⟩⟩,⟨⟨Z309,Z3337,Z7435,Z309⟩,⟨Z1033,Z4612,Z1033,Z1033⟩,⟨(R u87 Z1600 87),Z5408,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2278 107),Z6788,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u65 Z440 65),Z3572,Z7658,(R u65 Z440 65)⟩,⟨(R u87 Z1189 87),(R Z4835 u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1782,(R Z5618 u90 90),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6934,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z2818 127),(R Z7183 u16 16),(R u65 Z32 65)⟩,⟨(R u78 Z702 78),Z3826,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨Z2038,Z5771,Z2038,Z2038⟩⟩,⟨⟨Z185,(R u127 (R u107 Z3042 107) 127),(R Z7334 u16 16),Z185⟩,⟨(R Z957 u23 23),Z4304,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨Z2179,Z6406,Z2179,Z2179⟩⟩,⟨⟨(R u87 Z345 87),Z3394,Z7474,(R u87 Z345 87)⟩,⟨Z1067,Z4700,Z1067,Z1067⟩,⟨Z1626,Z5454,Z1626,Z1626⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z6837,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u78 Z492 78),Z3614,Z7738,(R u78 Z492 78)⟩,⟨Z1215,Z4862,Z1215,Z1215⟩,⟨Z1850,(R Z5647 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6963,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z2857 64),Z7224,(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z3863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1392,Z5023,Z1392,Z1392⟩,⟨Z2059,Z5804,Z2059,Z2059⟩⟩,⟨⟨(R u65 Z226 65),(R Z3100 u128 128),(R Z7360 u16 16),(R u65 Z226 65)⟩,⟨Z993,(R Z4428 u90 90),Z993,Z993⟩,⟨Z1503,Z5289,Z1503,Z1503⟩,⟨(R u43 Z2225 43),(R Z6715 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z379 u16 16),Z3463,Z7571,(R Z379 u16 16)⟩,⟨(R Z1121 u54 54),Z4775,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1659,Z5477,Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z6864,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3656,Z7794,(R u107 Z551 107)⟩,⟨(R u87 Z1232 87),Z4885,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1880,Z5689,Z1880,Z1880⟩,⟨Z2654,Z6990,Z2654,Z2654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2893,Z7260,(R u65 Z125 65)⟩,⟨(R u78 Z814 78),Z4032,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1420,(R Z5209 u90 90),Z1420,Z1420⟩,⟨Z2080,Z5853,Z2080,Z2080⟩⟩,⟨⟨(R Z272 u14 14),(R u64 Z3281 64),Z7413,(R Z272 u14 14)⟩,⟨Z1017,Z4528,Z1017,Z1017⟩,⟨(R (R Z1545 u14 14) u62 62),Z5321,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u43 Z2246 43),(R Z6764 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z395,Z3517,Z7607,Z395⟩,⟨(R u118 Z1140 118),Z4802,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1742,(R Z5595 u90 90),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6906,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3713,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1278,Z4934,Z1278,Z1278⟩,⟨(R u109 Z1936 109),Z5719,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2678,(R Z7058 u16 16),Z2678,Z2678⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u118 Z2776 118),Z7142,(R u1 Z14 1)⟩,⟨(R u45 Z633 45),Z3771,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1318,(R Z4982 u90 90),Z1318,Z1318⟩,⟨(R u118 Z1988 118),Z5755,(R u118 Z1988 118),(R u118 Z1988 118)⟩⟩,⟨⟨Z173,Z2986,(R Z7311 u16 16),Z173⟩,⟨Z904,Z4220,Z904,Z904⟩,⟨Z1448,Z5248,Z1448,Z1448⟩,⟨Z2101,(R Z6234 u16 16),Z2101,Z2101⟩⟩,⟨⟨Z328,Z3353,Z7445,Z328⟩,⟨Z1037,Z4640,Z1037,Z1037⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5432 u90 90),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 Z2300 45),Z6806,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z459,Z3581,Z7688,Z459⟩,⟨(R u87 Z1193 87),Z4845,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z1802 43),(R Z5622 u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z6938,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z2827 127),Z7191,(R u1 Z37 1)⟩,⟨(R u78 Z709 78),Z3843,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1367,Z5006,Z1367,Z1367⟩,⟨(R Z2047 u111 111),Z5780,(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨Z189,(R u64 Z3057 64),(R Z7338 u16 16),Z189⟩,⟨(R Z962 u23 23),Z4328,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1473,Z5273,Z1473,Z1473⟩,⟨(R Z2202 u110 110),Z6422,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z356,Z3413,Z7513,Z356⟩,⟨(R Z1093 u81 81),(R Z4738 u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u64 Z1632 64),Z5459,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6842,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u78 Z503 78),Z3618,Z7754,(R u78 Z503 78)⟩,⟨Z1219,Z4868,Z1219,Z1219⟩,⟨Z1859,Z5660,Z1859,Z1859⟩,⟨Z2626,Z6968,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2863 u54 54),Z7229,(R u65 Z69 65)⟩,⟨Z756,Z3875,Z756,Z756⟩,⟨Z1400,Z5030,Z1400,Z1400⟩,⟨Z2063,Z5818,Z2063,Z2063⟩⟩,⟨⟨(R u65 Z233 65),(R Z3104 u128 128),(R Z7367 u16 16),(R u65 Z233 65)⟩,⟨Z998,(R Z4452 u90 90),Z998,Z998⟩,⟨(R Z1515 u125 125),Z5299,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u107 Z2230 107),Z6722,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z383,Z3488,Z7578,Z383⟩,⟨Z1127,Z4779,Z1127,Z1127⟩,⟨Z1668,Z5489,Z1668,Z1668⟩,⟨(R u49 Z2495 49),(R Z6885 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3675,Z7806,(R u107 Z558 107)⟩,⟨Z1238,Z4891,Z1238,Z1238⟩,⟨Z1886,Z5698,Z1886,Z1886⟩,⟨Z2665,Z7002,Z2665,Z2665⟩⟩⟩,⟨⟨⟨Z139,(R u113 Z2928 113),Z7272,Z139⟩,⟨(R u78 Z818 78),Z4064,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1424,Z5213,Z1424,Z1424⟩,⟨Z2084,Z5978,Z2084,Z2084⟩⟩,⟨⟨(R u78 Z281 78),Z3317,Z7418,(R u78 Z281 78)⟩,⟨Z1021,Z4556,Z1021,Z1021⟩,⟨(R u78 Z1553 78),(R Z5340 u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2250 43),(R Z6769 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z399,Z3525,Z7621,Z399⟩,⟨(R u87 Z1177 87),Z4807,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1754,(R Z5601 u90 90),Z1754,Z1754⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6917 u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z597,Z3721,Z597,Z597⟩,⟨Z1296,Z4946,Z1296,Z1296⟩,⟨Z1956,Z5725,Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z7069,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z2783 118),(R Z7174 u16 16),(R u65 Z20 65)⟩,⟨(R u109 (R u78 Z653 78) 109),Z3794,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1322,(R Z4986 u90 90),Z1322,Z1322⟩,⟨Z2017,Z5761,Z2017,Z2017⟩⟩,⟨⟨Z177,(R u43 Z3009 43),(R Z7322 u16 16),Z177⟩,⟨Z908,Z4236,Z908,Z908⟩,⟨Z1458,Z5254,Z1458,Z1458⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6298,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3372,Z7454,(R u87 Z332 87)⟩,⟨Z1041,Z4664,Z1041,Z1041⟩,⟨(R u127 Z1611 127),(R Z5439 u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2308 45),Z6812,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z473,Z3598,Z7698,Z473⟩,⟨(R u87 Z1197 87),Z4851,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z1827 107),(R Z5628 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),Z6943,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u87 Z2832 87),Z7199,(R u1 Z41 1)⟩,⟨(R (R u78 Z719 78) u110 110),Z3849,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1383,Z5012,Z1383,Z1383⟩,⟨Z2051,Z5791,Z2051,Z2051⟩⟩,⟨⟨Z193,(R u64 Z3070 64),(R Z7344 u16 16),Z193⟩,⟨Z970,Z4336,Z970,Z970⟩,⟨Z1487,Z5279,Z1487,Z1487⟩,⟨(R u43 Z2211 43),Z6442,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z363,Z3432,Z7533,Z363⟩,⟨Z1098,Z4744,Z1098,Z1098⟩,⟨(R u64 Z1640 64),Z5465,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2457 u16 16),Z6850,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u43 Z521 43),Z3633,Z7776,(R u43 Z521 43)⟩,⟨(R Z1223 u23 23),Z4872,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1866,Z5666,Z1866,Z1866⟩,⟨Z2646,Z6973,Z2646,Z2646⟩⟩⟩,⟨⟨⟨Z88,Z2872,Z7239,Z88⟩,⟨(R Z773 u111 111),Z3984,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1411,Z5036,Z1411,Z1411⟩,⟨Z2067,Z5824,Z2067,Z2067⟩⟩,⟨⟨Z247,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R Z7381 u16 16),Z247⟩,⟨Z1002,(R Z4460 u90 90),Z1002,Z1002⟩,⟨Z1520,Z5307,Z1520,Z1520⟩,⟨(R u107 Z2238 107),(R Z6732 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z387,Z3495,Z7595,Z387⟩,⟨(R u118 Z1131 118),Z4789,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1677 u128 128),Z5495,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2500 49),Z6892,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z573,Z3683,Z573,Z573⟩,⟨Z1253,Z4922,Z1253,Z1253⟩,⟨Z1890,Z5709,Z1890,Z1890⟩,⟨Z2670,Z7007,Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z152,Z2949,(R Z7295 u16 16),Z152⟩,⟨Z828,Z4084,Z828,Z828⟩,⟨Z1428,Z5218,Z1428,Z1428⟩,⟨Z2088,Z6006,Z2088,Z2088⟩⟩,⟨⟨(R u78 Z287 78),Z3321,Z7424,(R u78 Z287 78)⟩,⟨Z1025,Z4572,Z1025,Z1025⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5349 u90 90),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2270 107),(R Z6774 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z403,Z3547,Z7641,Z403⟩,⟨(R u87 Z1181 87),(R Z4826 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1770,(R Z5608 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z6922 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z605,Z3741,Z605,Z605⟩,⟨(R (R Z1305 u81 81) u90 90),Z4955,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R Z1966 u54 54),Z5732,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2719 113),Z7095,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2809 u23 23) u63 63),(R Z7178 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z660 109),Z3820,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1326,Z4995,Z1326,Z1326⟩,⟨Z2022,Z5765,Z2022,Z2022⟩⟩,⟨⟨Z181,(R u127 (R u107 Z3031 107) 127),(R Z7327 u16 16),Z181⟩,⟨(R Z932 u81 81),Z4272,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1462 u90 90),Z5262,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2175,Z6326,Z2175,Z2175⟩⟩,⟨⟨(R u87 Z336 87),Z3384,Z7459,(R u87 Z336 87)⟩,⟨Z1062,Z4684,Z1062,Z1062⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5445,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 Z2312 45),Z6823,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z481 u14 14),Z3608,Z7733,(R Z481 u14 14)⟩,⟨Z1201,Z4856,Z1201,Z1201⟩,⟨Z1840,(R Z5639 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6959,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2847,Z7215,(R u1 Z45 1)⟩,⟨(R (R u78 Z723 78) u110 110),Z3859,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1388,Z5016,Z1388,Z1388⟩,⟨Z2055,Z5797,Z2055,Z2055⟩⟩,⟨⟨(R u1 Z206 1),Z3092,(R Z7354 u16 16),(R u1 Z206 1)⟩,⟨Z989,Z4357,Z989,Z989⟩,⟨Z1494,Z5285,Z1494,Z1494⟩,⟨(R u43 Z2216 43),Z6545,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z372,Z3437,Z7540,Z372⟩,⟨Z1106,Z4769,Z1106,Z1106⟩,⟨Z1653,Z5469,Z1653,Z1653⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z6856,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z3641,Z7782,(R u107 Z542 107)⟩,⟨Z1227,Z4878,Z1227,Z1227⟩,⟨Z1875,Z5676,Z1875,Z1875⟩,⟨Z2650,Z6977,Z2650,Z2650⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 Z2879 118),Z7249,(R u1 Z100 1)⟩,⟨(R u78 Z804 78),Z4016,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1416,Z5044,Z1416,Z1416⟩,⟨Z2075,Z5839,Z2075,Z2075⟩⟩,⟨⟨Z263,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7398,Z263⟩,⟨Z1006,Z4500,Z1006,Z1006⟩,⟨(R Z1540 u14 14),Z5317,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2242,Z6742,Z2242,Z2242⟩⟩,⟨⟨Z391,Z3501,Z7600,Z391⟩,⟨(R u118 Z1136 118),Z4795,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5503,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6901 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3707,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1266,Z4929,Z1266,Z1266⟩,⟨(R u109 Z1924 109),Z5713,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z7053 u16 16),Z2674,Z2674⟩⟩⟩,⟨⟨⟨Z160,(R Z2968 u62 62),(R Z7299 u16 16),Z160⟩,⟨(R u49 (R u1 Z850 1) 49),Z4100,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1433,(R Z5237 u90 90),Z1433,Z1433⟩,⟨Z2092,Z6054,Z2092,Z2092⟩⟩,⟨⟨Z296,Z3326,Z7428,Z296⟩,⟨Z1029,Z4596,Z1029,Z1029⟩,⟨Z1578,Z5378,Z1578,Z1578⟩,⟨(R u107 Z2274 107),Z6782,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R u1 Z408 1),Z3559,Z7653,(R u1 Z408 1)⟩,⟨(R u87 Z1185 87),(R Z4830 u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1778,(R Z5612 u90 90),Z1778,Z1778⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6927 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z612,Z3760,Z612,Z612⟩,⟨Z1310,Z4959,Z1310,Z1310⟩,⟨(R u118 Z1972 118),Z5738,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2764 118),Z7109,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38701 ok38701)
