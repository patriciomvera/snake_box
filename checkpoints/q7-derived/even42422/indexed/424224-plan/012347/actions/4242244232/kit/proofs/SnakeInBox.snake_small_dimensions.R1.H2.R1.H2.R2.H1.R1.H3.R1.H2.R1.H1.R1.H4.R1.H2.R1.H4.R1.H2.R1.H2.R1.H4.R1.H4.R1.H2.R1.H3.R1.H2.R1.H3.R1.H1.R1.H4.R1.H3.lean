import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s35905 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207143) (lf 6625951826855956) (lf 3589)) (node (lf 14642600485) (lf 23097004048) (lf 14642600485) (lf 14642600485)) (node (lf 31327621831) (lf 17482160576552) (lf 31327621831) (lf 31327621831)) (node (lf 64868007) (lf 15348101308424) (lf 64868007) (lf 64868007))) (node (node (lf 4757210232804084740) (lf 217441) (lf 6697971986495524) (lf 4757210232804084740)) (node (lf 15179469329) (lf 28486707216) (lf 15179469329) (lf 15179469329)) (node (lf 28105873039) (lf 8458840945240108) (lf 28105873039) (lf 28105873039)) (node (lf 12886153900117070) (lf 14526160865322) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 76309) (lf 34134096920) (lf 8315767530480688) (lf 76309)) (node (lf 33199842983) (lf 26868748312) (lf 33199842983) (lf 33199842983)) (node (lf 60951) (lf 13768348176438) (lf 60951) (lf 60951)) (node (lf 16271059509) (lf 6625950216243208) (lf 16271059509) (lf 16271059509))) (node (node (lf 5263725831013024772) (lf 17067437518906) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 21869721580574) (lf 24997032990) (lf 21869721580574) (lf 21869721580574)) (node (lf 48719) (lf 8739907365280840) (lf 48719) (lf 48719)) (node (lf 130687) (lf 8596275604768780) (lf 130687) (lf 130687)))) (node (node (node (lf 83591) (lf 214325) (lf 6626913899537428) (lf 83591)) (node (lf 31859235499) (lf 16515789248528) (lf 31859235499) (lf 31859235499)) (node (lf 8177645701662856) (lf 17488066179112) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8742248285587656) (lf 15348102357004) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 40704651) (lf 209261) (lf 6626778876502054) (lf 40704651)) (node (lf 5516420680164066322) (lf 25181208) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15192072783) (lf 14180660309044) (lf 15192072783) (lf 15192072783)) (node (lf 123505) (lf 16247773255728) (lf 123505) (lf 123505))) (node (node (lf 9855475836790792) (lf 27431573544) (lf 8317829114798128) (lf 9855475836790792)) (node (lf 16255308313) (lf 28486707224) (lf 16255308313) (lf 16255308313)) (node (lf 8670640303869078) (lf 16517131452470) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65400563) (lf 7330462296989704) (lf 65400563) (lf 65400563))) (node (node (lf 60649127) (lf 14596229081166) (lf 60649127) (lf 60649127)) (node (lf 97969) (lf 34124382238) (lf 97969) (lf 97969)) (node (lf 118501) (lf 14595934693452) (lf 118501) (lf 118501)) (node (lf 32830049) (lf 6626775386841100) (lf 32830049) (lf 32830049)))) (node (node (node (lf 18106885) (lf 209815) (lf 6626091413294116) (lf 18106885)) (node (lf 8316454338906252) (lf 24452819984) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 14649952781) (lf 12530055408684) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 14522669618212) (lf 62772907) (lf 62772907))) (node (node (lf 53828237) (lf 201607) (lf 6274935689863210) (lf 53828237)) (node (lf 7126927893) (lf 12530044393496) (lf 7126927893) (lf 7126927893)) (node (lf 32401366729) (lf 17481623703604) (lf 32401366729) (lf 32401366729)) (node (lf 15194169905) (lf 15972898492476) (lf 15194169905) (lf 15194169905))) (node (node (lf 49624725) (lf 17068647837740) (lf 8317829383233586) (lf 49624725)) (node (lf 25416263323) (lf 32241635358) (lf 25416263323) (lf 25416263323)) (node (lf 47643) (lf 14043762956346) (lf 47643) (lf 47643)) (node (lf 31773241) (lf 8316449356544008) (lf 31773241) (lf 31773241))) (node (node (lf 7661177353) (lf 51181664) (lf 7661177353) (lf 7661177353)) (node (lf 30789702341) (lf 17065547159592) (lf 30789702341) (lf 30789702341)) (node (lf 117349) (lf 8951426721556558) (lf 117349) (lf 117349)) (node (lf 206093) (lf 8597649994313740) (lf 206093) (lf 206093)))) (node (node (node (lf 18632199) (lf 221519) (lf 6697147352768548) (lf 18632199)) (node (lf 62750379) (lf 26876088336) (lf 62750379) (lf 62750379)) (node (lf 31867640461) (lf 7472853885685804) (lf 31867640461) (lf 31867640461)) (node (lf 32408717997) (lf 16247770109988) (lf 32408717997) (lf 32408717997))) (node (node (lf 6581131785) (lf 51181584) (lf 8597654020845610) (lf 6581131785)) (node (lf 7664854567) (lf 32532504) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 28486707252) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 124531) (lf 8172413332232200) (lf 124531) (lf 124531))) (node (node (lf 10069198377856014) (lf 14182432414774) (lf 8316593774820412) (lf 10069198377856014)) (node (lf 16793237045) (lf 26862446622) (lf 16793237045) (lf 16793237045)) (node (lf 108187) (lf 24997052474) (lf 108187) (lf 108187)) (node (lf 33356411) (lf 5991532539160588) (lf 33356411) (lf 33356411))) (node (node (lf 61699755) (lf 25178128) (lf 61699755) (lf 61699755)) (node (lf 60661447) (lf 24989692968) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 17070916956244) (lf 62245573) (lf 62245573)) (node (lf 210207) (lf 6626775655276558) (lf 210207) (lf 210207))))) (node (node (node (node (lf 5639) (lf 203051) (lf 6204151675507732) (lf 5639)) (node (lf 8199096845) (lf 32241635344) (lf 8199096845) (lf 8199096845)) (node (lf 28104297097) (lf 17482429013032) (lf 28104297097) (lf 28104297097)) (node (lf 6489413298765219912) (lf 13074975980552) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 4758337233298133508) (lf 197987) (lf 8316453114640420) (lf 4758337233298133508)) (node (lf 20905766180880) (lf 32555024) (lf 20905766180880) (lf 20905766180880)) (node (lf 7825252091006094) (lf 16515789275180) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819943) (lf 16383600024618) (lf 34288819943) (lf 34288819943))) (node (node (lf 9716666118187524) (lf 51167262) (lf 8597654826151984) (lf 9716666118187524)) (node (lf 8668024526163094) (lf 17481623703576) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111303) (lf 8458292531599414) (lf 111303) (lf 111303)) (node (lf 33484564181) (lf 8596275067897864) (lf 33484564181) (lf 33484564181))) (node (node (lf 23128786052) (lf 17480968371258) (lf 23128786052) (lf 23128786052)) (node (lf 97975) (lf 16520084232222) (lf 97975) (lf 97975)) (node (lf 130783) (lf 14595405162568) (lf 130783) (lf 130783)) (node (lf 17557085609182) (lf 8174200575511564) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 99979) (lf 219447) (lf 8316176089247764) (lf 99979)) (node (lf 31856089765) (lf 24979728400) (lf 31856089765) (lf 31856089765)) (node (lf 54368971) (lf 13766999697452) (lf 54368971) (lf 54368971)) (node (lf 17074703682760) (lf 14522663851022) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 44906123) (lf 204143) (lf 6627328632320038) (lf 44906123)) (node (lf 12806297306258) (lf 34124348440) (lf 12806297306258) (lf 12806297306258)) (node (lf 15187876425) (lf 17479207775284) (lf 15187876425) (lf 15187876425)) (node (lf 15195757105) (lf 14525090789432) (lf 15195757105) (lf 15195757105))) (node (node (lf 9857679021582344) (lf 33337176104) (lf 8601228238968880) (lf 9857679021582344)) (node (lf 65368759) (lf 32555032) (lf 65368759) (lf 65368759)) (node (lf 23374361) (lf 8742241411588150) (lf 23374361) (lf 23374361)) (node (lf 66973427) (lf 7330599735944200) (lf 66973427) (lf 66973427))) (node (node (lf 7661178405) (lf 17070121873486) (lf 7661178405) (lf 7661178405)) (node (lf 94897) (lf 33318563870) (lf 94897) (lf 94897)) (node (lf 117411) (lf 16520084242508) (lf 117411) (lf 117411)) (node (lf 199555) (lf 8174887770284044) (lf 199555) (lf 199555)))) (node (node (node (lf 51712645) (lf 202053) (lf 6204153822991396) (lf 51712645)) (node (lf 46487183) (lf 14593515615248) (lf 46487183) (lf 46487183)) (node (lf 31864494795) (lf 8949360573836332) (lf 31864494795) (lf 31864494795)) (node (lf 121453) (lf 14523743364132) (lf 121453) (lf 121453))) (node (node (lf 4165213703) (lf 210303) (lf 6908254392180778) (lf 4165213703)) (node (lf 8202250773) (lf 14591636559896) (lf 8202250773) (lf 8202250773)) (node (lf 16520780028104) (lf 16520084232244) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409246385) (lf 16247776401468) (lf 32409246385) (lf 32409246385))) (node (node (lf 113301) (lf 17480964701228) (lf 6909080904955960) (lf 113301)) (node (lf 25684698795) (lf 23099103262) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 8950874281383994) (lf 63003) (lf 63003)) (node (lf 33485083321) (lf 8316586795498504) (lf 33485083321) (lf 33485083321))) (node (node (lf 14107828777) (lf 17487010528368) (lf 14107828777) (lf 14107828777)) (node (lf 30791801541) (lf 26862446632) (lf 30791801541) (lf 30791801541)) (node (lf 27576869) (lf 8742244632813646) (lf 27576869) (lf 27576869)) (node (lf 211217) (lf 8175712404011020) (lf 211217) (lf 211217)))) (node (node (node (lf 52236935) (lf 217429) (lf 8597103459721252) (lf 52236935)) (node (lf 62738063) (lf 16520084232208) (lf 62738063) (lf 62738063)) (node (lf 8318658068976780) (lf 13767013339180) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16524545476780) (lf 15348109172774) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 9575649051678728) (lf 23128201240) (lf 8175716430542890) (lf 9575649051678728)) (node (lf 15988452903) (lf 17066889341976) (lf 15988452903) (lf 15988452903)) (node (lf 32939281045) (lf 34124382260) (lf 32939281045) (lf 32939281045)) (node (lf 64875251) (lf 7328125834763272) (lf 64875251) (lf 64875251))) (node (node (lf 22051) (lf 16518894641206) (lf 8317006091683900) (lf 22051)) (node (lf 11126790997698604) (lf 25192478) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 8811378329097370) (lf 8953348182564922) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66975467) (lf 6624851241478156) (lf 66975467) (lf 66975467))) (node (node (lf 6588487205) (lf 34124345360) (lf 6588487205) (lf 6588487205)) (node (lf 102985) (lf 17479744648232) (lf 102985) (lf 102985)) (node (lf 60132005) (lf 32244818016) (lf 60132005) (lf 60132005)) (node (lf 218399) (lf 8316175283941390) (lf 218399) (lf 218399))))) (node (node (node (node (lf 4650039322884967428) (lf 198961) (lf 8315214016566292) (lf 4650039322884967428)) (node (lf 23801976485) (lf 23099103248) (lf 23801976485) (lf 23801976485)) (node (lf 29180138121) (lf 32241664040) (lf 29180138121) (lf 29180138121)) (node (lf 6489413298764681256) (lf 15352396292104) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 26879528068) (lf 201065) (lf 8177090014781476) (lf 26879528068)) (node (lf 63267501) (lf 17486992433168) (lf 63267501) (lf 63267501)) (node (lf 107089) (lf 8742240069410860) (lf 107089) (lf 107089)) (node (lf 66970351) (lf 12942905735216) (lf 66970351) (lf 66970351))) (node (node (lf 77335) (lf 51181598) (lf 8175717235849264) (lf 77335)) (node (lf 7664855577) (lf 27412961304) (lf 7664855577) (lf 7664855577)) (node (lf 126675) (lf 14180665039926) (lf 126675) (lf 126675)) (node (lf 33350345940) (lf 8174200038640648) (lf 33350345940) (lf 33350345940))) (node (node (lf 15691169481860) (lf 17481633430600) (lf 15691169481860) (lf 15691169481860)) (node (lf 34275686071) (lf 16520352668702) (lf 34275686071) (lf 34275686071)) (node (lf 54885) (lf 8742243827507272) (lf 54885) (lf 54885)) (node (lf 8989227831901374) (lf 6626363069977612) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 3412485) (lf 212283) (lf 7331288541329428) (lf 3412485)) (node (lf 25412586125) (lf 28476205072) (lf 25412586125) (lf 25412586125)) (node (lf 54367883) (lf 16515789252652) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 14521860114452) (lf 28628523) (lf 28628523))) (node (node (lf 9434636550935556) (lf 212339) (lf 6697972254930982) (lf 9434636550935556)) (node (lf 8527424342803602) (lf 24979722264) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187876369) (lf 24989692980) (lf 15187876369) (lf 15187876369)) (node (lf 29679153) (lf 15972897443896) (lf 29679153) (lf 29679153))) (node (node (lf 79499) (lf 14041878648867) (lf 8597655094587442) (lf 79499)) (node (lf 8471737899) (lf 17486992433176) (lf 8471737899) (lf 8471737899)) (node (lf 31765065) (lf 8953897401511990) (lf 31765065) (lf 31765065)) (node (lf 8953906156129462) (lf 7331012052807688) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 6587436553) (lf 17482447125582) (lf 6587436553) (lf 6587436553)) (node (lf 102083) (lf 12530044393512) (lf 102083) (lf 102083)) (node (lf 118435) (lf 16520087396428) (lf 118435) (lf 118435)) (node (lf 207763) (lf 6626912825795596) (lf 207763) (lf 207763)))) (node (node (node (lf 43330181) (lf 214345) (lf 6696735035905060) (lf 43330181)) (node (lf 62743207) (lf 24997032976) (lf 62743207) (lf 62743207)) (node (lf 31863445133) (lf 7471891813004332) (lf 31863445133) (lf 31863445133)) (node (lf 16805829165) (lf 12941295122468) (lf 16805829165) (lf 16805829165))) (node (node (lf 54337159) (lf 221567) (lf 8597104265027626) (lf 54337159)) (node (lf 15718443541) (lf 23117977624) (lf 15718443541) (lf 15718443541)) (node (lf 43603) (lf 27674057780) (lf 43603) (lf 43603)) (node (lf 32408720049) (lf 16798746208360) (lf 32408720049) (lf 32408720049))) (node (node (lf 49621645) (lf 27691621428) (lf 8386824543696952) (lf 49621645)) (node (lf 33737762475) (lf 14179318126622) (lf 33737762475) (lf 33737762475)) (node (lf 113355) (lf 14181209250874) (lf 113355) (lf 113355)) (node (lf 33481405113) (lf 8388192490790920) (lf 33481405113) (lf 33481405113))) (node (node (lf 10488934528992266) (lf 17488084270200) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 8036082504795268) (lf 32241641512) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30722629) (lf 8953900622737486) (lf 30722629) (lf 30722629)) (node (lf 202005) (lf 8600948529221644) (lf 202005) (lf 202005)))) (node (node (node (lf 43855495) (lf 221527) (lf 8597240898675748) (lf 43855495)) (node (lf 16378902432910) (lf 27674057744) (lf 16378902432910) (lf 16378902432910)) (node (lf 10892383815) (lf 14041891248172) (lf 10892383815) (lf 10892383815)) (node (lf 16524543891628) (lf 15972892725286) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 75283) (lf 26894700568) (lf 8316591358901290) (lf 75283)) (node (lf 5588619561984085014) (lf 14593515615256) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8599858840176788) (lf 33318563892) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64874163) (lf 6695219449309192) (lf 64874163) (lf 64874163))) (node (node (lf 87715) (lf 17479217511478) (lf 8317830725410876) (lf 87715)) (node (lf 49641133) (lf 34124359710) (lf 49641133) (lf 49641133)) (node (lf 32817757) (lf 7262026287585352) (lf 32817757) (lf 32817757)) (node (lf 17488499299514) (lf 6203738284902412) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 8199099941) (lf 24441797648) (lf 8199099941) (lf 8199099941)) (node (lf 10890807817) (lf 17069305270312) (lf 10890807817) (lf 10890807817)) (node (lf 27577895) (lf 34124396640) (lf 27577895) (lf 27577895)) (node (lf 202021) (lf 8316450161850382) (lf 202021) (lf 202021))))) (node (node (node (node (lf 83589) (lf 197939) (lf 6626776460582932) (lf 83589)) (node (lf 25412589221) (lf 14041878648848) (lf 25412589221) (lf 25412589221)) (node (lf 7614145052117128) (lf 17074673999912) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510501) (lf 15346491738124) (lf 33483510501) (lf 33483510501))) (node (node (lf 3938827) (lf 199021) (lf 8601226628356132) (lf 3938827)) (node (lf 7933291059) (lf 10501144) (lf 7933291059) (lf 7933291059)) (node (lf 10892384785) (lf 8953896059334700) (lf 10892384785) (lf 10892384785)) (node (lf 66969319) (lf 15349990849584) (lf 66969319) (lf 66969319))) (node (node (lf 48049811) (lf 26217568296) (lf 8316592164207664) (lf 48049811)) (node (lf 16255315481) (lf 27681397784) (lf 16255315481) (lf 16255315481)) (node (lf 114327) (lf 8951011183467574) (lf 114327) (lf 114327)) (node (lf 126583) (lf 7330049980126216) (lf 126583) (lf 126583))) (node (node (lf 10351220159693830) (lf 17069853438028) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 50166449) (lf 17483234322462) (lf 50166449) (lf 50166449)) (node (lf 54887) (lf 8953899817431112) (lf 54887) (lf 54887)) (node (lf 33354353) (lf 8315212942824460) (lf 33354353) (lf 33354353)))) (node (node (node (lf 9705989) (lf 197951) (lf 8601224480872468) (lf 9705989)) (node (lf 6626779844921484) (lf 32532496) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14651005509) (lf 6556823253969964) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 14525081352212) (lf 62248651) (lf 62248651))) (node (node (lf 45423243) (lf 203659) (lf 8316453383075878) (lf 45423243)) (node (lf 15718443571) (lf 32241635352) (lf 15718443571) (lf 15718443571)) (node (lf 15192072721) (lf 17479744648244) (lf 15192072721) (lf 15192072721)) (node (lf 29678161) (lf 14526165583932) (lf 29678161) (lf 29678161))) (node (node (lf 79509) (lf 26217594924) (lf 8597929972496434) (lf 79509)) (node (lf 5660817894048289818) (lf 23097004062) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65385173) (lf 8739493169369146) (lf 65385173) (lf 65385173)) (node (lf 31779433) (lf 6697968228399112) (lf 31779433) (lf 31779433))) (node (node (lf 14103629321) (lf 32255041632) (lf 14103629321) (lf 14103629321)) (node (lf 5840188786643076100) (lf 14179318126632) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 17482160601164) (lf 124611) (lf 124611)) (node (lf 206089) (lf 6908800121466892) (lf 206089) (lf 206089)))) (node (node (node (lf 69127) (lf 221517) (lf 8596691142857764) (lf 69127)) (node (lf 50157223) (lf 14595394670608) (lf 50157223) (lf 50157223)) (node (lf 29717011085) (lf 12804940657708) (lf 29717011085) (lf 29717011085)) (node (lf 6561611424266754092) (lf 15349987703844) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 10876100109) (lf 51167248) (lf 6627329169190954) (lf 10876100109)) (node (lf 15717386773) (lf 26862446616) (lf 15717386773) (lf 15717386773)) (node (lf 108179) (lf 17482429013044) (lf 108179) (lf 108179)) (node (lf 8495820645179568) (lf 6202088480577544) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 15143558260876) (lf 33328787508) (lf 8390123078604856) (lf 15143558260876)) (node (lf 8809175004828826) (lf 17065547159582) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128735) (lf 14593526114362) (lf 128735) (lf 128735)) (node (lf 8777846451450040) (lf 6624438924614668) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 10492234942923786) (lf 26862432272) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 20746823) (lf 24452820008) (lf 20746823) (lf 20746823)) (node (lf 64344805) (lf 17483234328660) (lf 64344805) (lf 64344805)) (node (lf 213273) (lf 6625951021549582) (lf 213273) (lf 213273)))) (node (node (node (lf 5509489161) (lf 207763) (lf 7331015810904100) (lf 5509489161)) (node (lf 90673) (lf 17482429013008) (lf 90673) (lf 90673)) (node (lf 6020121941324106766) (lf 8458428628376620) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597710796861000782) (lf 14524550246442) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 47000211) (lf 32263430168) (lf 8601227433662506) (lf 47000211)) (node (lf 33200369331) (lf 24997032984) (lf 33200369331) (lf 33200369331)) (node (lf 45591) (lf 8457055581008950) (lf 45591) (lf 45591)) (node (lf 16807945781) (lf 5992631513925640) (lf 16807945781) (lf 16807945781))) (node (node (lf 13569905189) (lf 25007276090) (lf 8389848737566780) (lf 13569905189)) (node (lf 17062196791) (lf 17479207775262) (lf 17062196791) (lf 17062196791)) (node (lf 58043085) (lf 8739769926326344) (lf 58043085) (lf 58043085)) (node (lf 32823869) (lf 6696319497816076) (lf 32823869) (lf 32823869))) (node (node (lf 14645746219) (lf 28476193808) (lf 14645746219) (lf 14645746219)) (node (lf 5911824443228325896) (lf 27405621288) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64869095) (lf 17488066181240) (lf 64869095) (lf 64869095)) (node (lf 197927) (lf 5992633124538388) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 5637) (lf 208167) (lf 8314801699702804) (lf 5637)) (node (lf 8200149517) (lf 27400359952) (lf 8200149517) (lf 8200149517)) (node (lf 28104298121) (lf 16520352668712) (lf 28104298121) (lf 28104298121)) (node (lf 60657319) (lf 15349175054344) (lf 60657319) (lf 60657319))) (node (node (lf 4758337232222555140) (lf 218465) (lf 6909078220601380) (lf 4758337232222555140)) (node (lf 20897309151248) (lf 17483234322448) (lf 20897309151248) (lf 20897309151248)) (node (lf 32132931215) (lf 8740315924047916) (lf 32132931215) (lf 32132931215)) (node (lf 34288819947) (lf 14527771484202) (lf 34288819947) (lf 34288819947))) (node (node (lf 11422413333) (lf 34142485528) (lf 8597242509288496) (lf 11422413333)) (node (lf 6697699689188502) (lf 16519547359256) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6165082517612825622) (lf 13768355516470) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16807930421) (lf 7329637663262728) (lf 16807930421) (lf 16807930421))) (node (node (lf 5263726380768838660) (lf 17068651507770) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50165431) (lf 17479744648222) (lf 50165431) (lf 50165431)) (node (lf 65119) (lf 14183088299080) (lf 65119) (lf 65119)) (node (lf 33349183) (lf 6203875723856908) (lf 33349183) (lf 33349183)))) (node (node (node (lf 99975) (lf 210231) (lf 8315763772384276) (lf 99975)) (node (lf 31855040141) (lf 17065547159568) (lf 31855040141) (lf 31855040141)) (node (lf 104011) (lf 34124396584) (lf 104011) (lf 104011)) (node (lf 17074703682788) (lf 15349176102924) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 44898955) (lf 197999) (lf 6697147621204006) (lf 44898955)) (node (lf 5516420955041973266) (lf 32241630232) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040393745) (lf 24452820020) (lf 13040393745) (lf 13040393745)) (node (lf 15195757161) (lf 14524552343602) (lf 15195757161) (lf 15195757161))) (node (node (lf 9857674860046344) (lf 27700010024) (lf 8319478382252080) (lf 9857674860046344)) (node (lf 10981448363298840) (lf 17483234322456) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 111193) (lf 17066889363510) (lf 111193) (lf 111193)) (node (lf 66974455) (lf 8174887233413128) (lf 66974455) (lf 66974455))) (node (node (lf 60640903) (lf 27700019278) (lf 60640903) (lf 60640903)) (node (lf 49640113) (lf 17074673999902) (lf 49640113) (lf 49640113)) (node (lf 120549) (lf 8740320219015244) (lf 120549) (lf 120549)) (node (lf 32825953) (lf 6697144131543052) (lf 32825953) (lf 32825953)))) (node (node (node (lf 37032581) (lf 222127) (lf 7329778860313636) (lf 37032581)) (node (lf 8316454742345868) (lf 16517131430928) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 5984586550283113540) (lf 8456779360922668) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65918635) (lf 15347303339044) (lf 65918635) (lf 65918635))) (node (node (lf 14041895736452) (lf 212349) (lf 6486041923969066) (lf 14041895736452)) (node (lf 15717393957) (lf 12804923349016) (lf 15717393957) (lf 15717393957)) (node (lf 32401365705) (lf 14183613110324) (lf 32401365705) (lf 32401365705)) (node (lf 29663793) (lf 16243057796668) (lf 29663793) (lf 29663793))) (node (node (lf 49624717) (lf 23128242220) (lf 8600953629495346) (lf 49624717)) (node (lf 33738290867) (lf 33317474334) (lf 33738290867) (lf 33738290867)) (node (lf 42571) (lf 8458293068470330) (lf 42571) (lf 42571)) (node (lf 6777679273082794040) (lf 8386818101245960) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14107824677) (lf 34142485600) (lf 14107824677) (lf 14107824677)) (node (lf 27567426181) (lf 23117977640) (lf 27567426181) (lf 27567426181)) (node (lf 28627557) (lf 16520352677966) (lf 28627557) (lf 28627557)) (node (lf 208141) (lf 6697968765270028) (lf 208141) (lf 208141)))) (node (node (node (lf 37556871) (lf 203089) (lf 7330466055086116) (lf 37556871)) (node (lf 62740111) (lf 17481623703568) (lf 62740111) (lf 62740111)) (node (lf 8318658068976836) (lf 13767005999148) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408705709) (lf 16795915315236) (lf 32408705709) (lf 32408705709))) (node (node (lf 10876099081) (lf 34134096912) (lf 6697972791801898) (lf 10876099081)) (node (lf 8470687271) (lf 34124359704) (lf 8470687271) (lf 8470687271)) (node (lf 32940337861) (lf 32241664052) (lf 32940337861) (lf 32940337861)) (node (lf 32303731) (lf 6202225919532040) (lf 32303731) (lf 32303731))) (node (node (lf 5155429569463331854) (lf 24470405174) (lf 8598068753628220) (lf 5155429569463331854)) (node (lf 16793237037) (lf 27400366110) (lf 16793237037) (lf 16793237037)) (node (lf 128715) (lf 17479744667706) (lf 128715) (lf 128715)) (node (lf 32831035) (lf 6202638773266444) (lf 32831035) (lf 32831035))) (node (node (lf 61691531) (lf 32241627152) (lf 61691531) (lf 61691531)) (node (lf 54365831) (lf 16517668303912) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 8953901428043860) (lf 62245541) (lf 62245541)) (node (lf 213279) (lf 7330463102296078) (lf 213279) (lf 213279))))) (node (node (node (node (lf 9735) (lf 204075) (lf 6274520420209684) (lf 9735)) (node (lf 14645746213) (lf 33317474320) (lf 14645746213) (lf 14645746213)) (node (lf 31329718981) (lf 28479367208) (lf 31329718981) (lf 31329718981)) (node (lf 6489413298765219880) (lf 14311926571016) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 35982468) (lf 200035) (lf 8386821859342372) (lf 35982468)) (node (lf 20905766178832) (lf 34124382224) (lf 20905766178832) (lf 20905766178832)) (node (lf 8389164252632206) (lf 17065547186220) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409243343) (lf 16795916888106) (lf 32409243343) (lf 32409243343))) (node (node (lf 55913107) (lf 32263430174) (lf 6697973597108272) (lf 55913107)) (node (lf 8668436978551958) (lf 14595931543576) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 8739767510407222) (lf 126681) (lf 126681)) (node (lf 33484557013) (lf 6203875186985992) (lf 33484557013) (lf 33484557013))) (node (node (lf 30646815394) (lf 26894712904) (lf 30646815394) (lf 30646815394)) (node (lf 66944695) (lf 27412961310) (lf 66944695) (lf 66944695)) (node (lf 25475665) (lf 8951425916250184) (lf 25475665) (lf 25475665)) (node (lf 17557085600958) (lf 6204150601765900) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 99987) (lf 220471) (lf 8597651068055572) (lf 99987)) (node (lf 25413638797) (lf 26862446608) (lf 25413638797) (lf 25413638797)) (node (lf 61709003) (lf 14041878652972) (lf 61709003) (lf 61709003)) (node (lf 17074703681736) (lf 15348102881294) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 53302923) (lf 205711) (lf 8175441015762982) (lf 53302923)) (node (lf 16655125669538) (lf 23097004056) (lf 16655125669538) (lf 16655125669538)) (node (lf 10891858449) (lf 13768878748724) (lf 10891858449) (lf 10891858449)) (node (lf 29679209) (lf 15349992946744) (lf 29679209) (lf 29679209))) (node (node (lf 79387) (lf 42793000) (lf 6627330242932786) (lf 79387)) (node (lf 65106614) (lf 34124382232) (lf 65106614) (lf 65106614)) (node (lf 25473609) (lf 16517134606390) (lf 25473609) (lf 25473609)) (node (lf 64874167) (lf 8597237140579336) (lf 64874167) (lf 64874167))) (node (node (lf 5513169417) (lf 17070130262094) (lf 5513169417) (lf 5513169417)) (node (lf 25550745776) (lf 17488066179102) (lf 25550745776) (lf 25550745776)) (node (lf 120551) (lf 27412971596) (lf 120551) (lf 120551)) (node (lf 199939) (lf 8315625259687948) (lf 199939) (lf 199939)))) (node (node (node (lf 39131781) (lf 204101) (lf 6274522567693348) (lf 39131781)) (node (lf 62743211) (lf 24989692944) (lf 62743211) (lf 62743211)) (node (lf 28105348749) (lf 7049679344792620) (lf 28105348749) (lf 28105348749)) (node (lf 16806894157) (lf 15348377084964) (lf 16806894157) (lf 16806894157))) (node (node (lf 10611335695) (lf 211867) (lf 7330466860392490) (lf 10611335695)) (node (lf 15719494197) (lf 23110637592) (lf 15719494197) (lf 15719494197)) (node (lf 32267148492) (lf 17069842143284) (lf 32267148492) (lf 32267148492)) (node (lf 32409244369) (lf 16385215355964) (lf 32409244369) (lf 32409244369))) (node (node (lf 96909) (lf 24470383668) (lf 7331293373167672) (lf 96909)) (node (lf 25684694683) (lf 12530044393502) (lf 25684694683) (lf 25684694683)) (node (lf 6237280849675981850) (lf 14181201910842) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33484559065) (lf 7331836686534664) (lf 33484559065) (lf 33484559065))) (node (node (lf 14105727497) (lf 33328789624) (lf 14105727497) (lf 14105727497)) (node (lf 28642216581) (lf 27400366120) (lf 28642216581) (lf 28642216581)) (node (lf 30726757) (lf 16520355831886) (lf 30726757) (lf 30726757)) (node (lf 215313) (lf 8316449893414924) (lf 215313) (lf 215313)))) (node (node (node (lf 39657095) (lf 210263) (lf 6486178557617188) (lf 39657095)) (node (lf 62750351) (lf 17069842143248) (lf 62750351) (lf 62750351)) (node (lf 8318657665534092) (lf 8950597524426796) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8460567284127916) (lf 15349182918694) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 9575653213215756) (lf 26217568280) (lf 8316453919946794) (lf 9575653213215756)) (node (lf 5586648824694721558) (lf 24460160024) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600134121530564) (lf 17074673999924) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65923827) (lf 6273006981097480) (lf 65923827) (lf 65923827))) (node (node (lf 26147) (lf 17068650459190) (lf 8387374836385852) (lf 26147)) (node (lf 21732013664300) (lf 32241641502) (lf 21732013664300) (lf 21732013664300)) (node (lf 113245) (lf 17067427295290) (lf 113245) (lf 113245)) (node (lf 66975419) (lf 8313701114325004) (lf 66975419) (lf 66975419))) (node (node (lf 8200149547) (lf 10501136) (lf 8200149547) (lf 8200149547)) (node (lf 14112034373) (lf 14595394670632) (lf 14112034373) (lf 14112034373)) (node (lf 8601235784829092) (lf 17486992433248) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 220447) (lf 6909075267811342) (lf 220447) (lf 220447))))) (node (node (node (node (lf 69253) (lf 201009) (lf 8596688995374100) (lf 69253)) (node (lf 25413638827) (lf 12530044393488) (lf 25413638827) (lf 25413638827)) (node (lf 31327621769) (lf 33317503016) (lf 31327621769) (lf 31327621769)) (node (lf 33483510503) (lf 15972884860936) (lf 33483510503) (lf 33483510503))) (node (node (lf 52499078) (lf 202089) (lf 8317827504185380) (lf 52499078)) (node (lf 123569) (lf 33318563856) (lf 123569) (lf 123569)) (node (lf 10892384841) (lf 16515792429100) (lf 10892384841) (lf 10892384841)) (node (lf 63299279) (lf 14525088692272) (lf 63299279) (lf 63299279))) (node (node (lf 8139287) (lf 34134096926) (lf 8316454725253168) (lf 8139287)) (node (lf 16255315509) (lf 17482160576536) (lf 16255315509) (lf 16255315509)) (node (lf 108183) (lf 8458429970553910) (lf 108183) (lf 108183)) (node (lf 17075377129684) (lf 8314937528044552) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 85543) (lf 14595952257100) (lf 85543) (lf 85543)) (node (lf 66944699) (lf 28479367198) (lf 66944699) (lf 66944699)) (node (lf 58981) (lf 16519550525512) (lf 58981) (lf 58981)) (node (lf 33356409) (lf 6696731814679564) (lf 33356409) (lf 33356409)))) (node (node (node (lf 5509637) (lf 198973) (lf 8175713477752852) (lf 5509637)) (node (lf 31859235493) (lf 25192464) (lf 31859235493) (lf 31859235493)) (node (lf 8247326714725514) (lf 17065547163692) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 15346493835284) (lf 29152811) (lf 29152811))) (node (node (lf 4830535838627795972) (lf 202101) (lf 6909078489036838) (lf 4830535838627795972)) (node (lf 8202250803) (lf 27400359960) (lf 8202250803) (lf 8202250803)) (node (lf 15192072777) (lf 16517668303924) (lf 15192072777) (lf 15192072777)) (node (lf 15195742769) (lf 16247775352888) (lf 15195742769) (lf 15195742769))) (node (node (lf 95899) (lf 14041901471788) (lf 6697973865543730) (lf 95899)) (node (lf 8202774059) (lf 33318563864) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 17479207811126) (lf 23368217) (lf 23368217)) (node (lf 127609) (lf 8175436989231112) (lf 127609) (lf 127609))) (node (node (lf 14105727527) (lf 28505339988) (lf 14105727527) (lf 14105727527)) (node (lf 104131) (lf 12804923349032) (lf 104131) (lf 104131)) (node (lf 124651) (lf 8953350598484044) (lf 124651) (lf 124651)) (node (lf 209815) (lf 8315762698642444) (lf 209815) (lf 209815)))) (node (node (node (lf 51718789) (lf 211277) (lf 7330053738222628) (lf 51718789)) (node (lf 50160271) (lf 17479744648208) (lf 50160271) (lf 50160271)) (node (lf 31864494789) (lf 12804933317676) (lf 31864494789) (lf 31864494789)) (node (lf 6561611630829422668) (lf 14525085546532) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 27686409350) (lf 51138576) (lf 6486179362923562) (lf 27686409350)) (node (lf 8201194005) (lf 17477865592856) (lf 8201194005) (lf 8201194005)) (node (lf 109267) (lf 16520352668724) (lf 109267) (lf 109267)) (node (lf 32408707761) (lf 16799286225004) (lf 32408707761) (lf 32408707761))) (node (node (lf 58010253) (lf 27700010036) (lf 8597930777802808) (lf 58010253)) (node (lf 6697975103968410) (lf 14591636559902) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128733) (lf 8951011720338490) (lf 128733) (lf 128733)) (node (lf 17144231350488) (lf 8599298724896776) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 10492234943190562) (lf 34134097020) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 8036632260609156) (lf 33317480488) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722597) (lf 17482429036622) (lf 30722597) (lf 30722597)) (node (lf 205077) (lf 8601223407130636) (lf 205077) (lf 205077)))) (node (node (node (lf 52252295) (lf 210267) (lf 6627328363884580) (lf 52252295)) (node (lf 16380783056014) (lf 16520352668688) (lf 16380783056014) (lf 16380783056014)) (node (lf 14919441935) (lf 8950872402335788) (lf 14919441935) (lf 14919441935)) (node (lf 122479) (lf 14523476500522) (lf 122479) (lf 122479))) (node (node (lf 6040083) (lf 27700010008) (lf 8317003675764778) (lf 6040083)) (node (lf 25684176563) (lf 24989692952) (lf 25684176563) (lf 25684176563)) (node (lf 8600133718083732) (lf 17488066179124) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65922739) (lf 7328538151626760) (lf 65922739) (lf 65922739))) (node (node (lf 91811) (lf 17480967322678) (lf 8388199470112828) (lf 91811)) (node (lf 96941) (lf 24452819998) (lf 96941) (lf 96941)) (node (lf 24422989) (lf 7473132521691208) (lf 24422989) (lf 24422989)) (node (lf 32831085) (lf 6274107029604364) (lf 32831085) (lf 32831085))) (node (node (lf 6051088909) (lf 24979717136) (lf 6051088909) (lf 6051088909)) (node (lf 11964549641) (lf 26876088360) (lf 11964549641) (lf 11964549641)) (node (lf 29150759) (lf 17074675052656) (lf 29150759) (lf 29150759)) (node (lf 204069) (lf 8386818906552334) (lf 204069) (lf 204069))))) (node (node (node (node (lf 99973) (lf 199987) (lf 8315626333429780) (lf 99973)) (node (lf 23264578189) (lf 14179318126608) (lf 23264578189) (lf 23264578189)) (node (lf 8177095005538440) (lf 32244817960) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407669449) (lf 14522663326732) (lf 32407669449) (lf 32407669449))) (node (node (lf 11278859) (lf 200045) (lf 6485629070234662) (lf 11278859)) (node (lf 7932765715) (lf 23096998936) (lf 7932765715) (lf 7932765715)) (node (lf 13040393801) (lf 17477865633836) (lf 13040393801) (lf 13040393801)) (node (lf 62770895) (lf 15352406777904) (lf 62770895) (lf 62770895))) (node (node (lf 48049799) (lf 51144744) (lf 8598067143015472) (lf 48049799)) (node (lf 7664325145) (lf 17482429013016) (lf 7664325145) (lf 7664325145)) (node (lf 126663) (lf 14592981903414) (lf 126663) (lf 126663)) (node (lf 33354359) (lf 8315212405953544) (lf 33354359) (lf 33354359))) (node (node (lf 5299825683971458054) (lf 17069861826636) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 97981) (lf 32241664030) (lf 97981) (lf 97981)) (node (lf 58983) (lf 17481623730248) (lf 58983) (lf 58983)) (node (lf 33354337) (lf 8596687921632268) (lf 33354337) (lf 33354337)))) (node (node (node (lf 18094597) (lf 201023) (lf 5992772710976548) (lf 18094597)) (node (lf 8316454742348964) (lf 34124359696) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 10891856397) (lf 7049404466883628) (lf 10891856397) (lf 10891856397)) (node (lf 62248619) (lf 15349715073044) (lf 62248619) (lf 62248619))) (node (node (lf 53811851) (lf 215971) (lf 8386822127777830) (lf 53811851)) (node (lf 8201201189) (lf 33317474328) (lf 8201201189) (lf 8201201189)) (node (lf 6056784125626454032) (lf 14045636759604) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 29678129) (lf 14527776202812) (lf 29678129) (lf 29678129))) (node (node (lf 79501) (lf 16515802652716) (lf 7331430006815794) (lf 79501)) (node (lf 25685227187) (lf 13651998) (lf 25685227187) (lf 25685227187)) (node (lf 65385161) (lf 13768892387386) (lf 65385161) (lf 65385161)) (node (lf 31779385) (lf 6909074462504968) (lf 31779385) (lf 31779385))) (node (node (lf 7663276581) (lf 32263430240) (lf 7663276581) (lf 7663276581)) (node (lf 5840189336398889988) (lf 14591636559912) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 8458845508642894) (lf 124579) (lf 124579)) (node (lf 208137) (lf 8175437526102028) (lf 208137) (lf 208137)))) (node (node (node (lf 3936775) (lf 210255) (lf 6274934884556836) (lf 3936775)) (node (lf 44912271) (lf 26868748304) (lf 44912271) (lf 44912271)) (node (lf 31864494733) (lf 8949635451745324) (lf 31864494733) (lf 31864494733)) (node (lf 32408721101) (lf 15352403632164) (lf 32408721101) (lf 32408721101))) (node (node (lf 6581132809) (lf 32263430160) (lf 6908804147998762) (lf 6581132809)) (node (lf 5552520258781471764) (lf 25192472) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 109141) (lf 28479367220) (lf 109141) (lf 109141)) (node (lf 16593399685296) (lf 6483563459385352) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 10069194215795726) (lf 42793012) (lf 8601229312710712) (lf 10069194215795726)) (node (lf 8809037429298330) (lf 23117977630) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114331) (lf 8951424037201978) (lf 114331) (lf 114331)) (node (lf 17144228196536) (lf 7328126371634188) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 49109675) (lf 27400351760) (lf 49109675) (lf 49109675)) (node (lf 54366919) (lf 16517131430952) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 8742245438120020) (lf 61196997) (lf 61196997)) (node (lf 214297) (lf 6626088460504078) (lf 214297) (lf 214297)))) (node (node (node (lf 9804456457) (lf 211297) (lf 8175440747327524) (lf 9804456457)) (node (lf 6588486161) (lf 28479367184) (lf 6588486161) (lf 6588486161)) (node (lf 6020685853485732878) (lf 14179330202668) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12886153900119142) (lf 14525087119402) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 47001235) (lf 33337176088) (lf 6486180168229936) (lf 47001235)) (node (lf 24878337687) (lf 17479744648216) (lf 24878337687) (lf 24878337687)) (node (lf 42567) (lf 8738530559816758) (lf 42567) (lf 42567)) (node (lf 15733664309) (lf 6203737748031496) (lf 15733664309) (lf 15733664309))) (node (node (lf 13566757381) (lf 26221264954) (lf 8600954971672636) (lf 13566757381)) (node (lf 17062196767) (lf 24989692958) (lf 17062196767) (lf 17062196767)) (node (lf 113365) (lf 8950876160432200) (lf 113365) (lf 113365)) (node (lf 32815677) (lf 7329638200133644) (lf 32815677) (lf 32815677))) (node (node (lf 14641550861) (lf 25181200) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877872648) (lf 16520084232232) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61198023) (lf 15346490689544) (lf 61198023) (lf 61198023)) (node (lf 200999) (lf 6203739358644244) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 9733) (lf 197931) (lf 8596276678510612) (lf 9733)) (node (lf 14645748269) (lf 28476198928) (lf 14645748269) (lf 14645748269)) (node (lf 31325523593) (lf 17070110579752) (lf 31325523593) (lf 31325523593)) (node (lf 8671741968485542) (lf 14525078206472) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4758337233296296964) (lf 220075) (lf 7331290688813092) (lf 4758337233296296964)) (node (lf 20905766180904) (lf 32241664016) (lf 20905766180904) (lf 20905766180904)) (node (lf 32132402831) (lf 14591647066156) (lf 32132402831) (lf 32132402831)) (node (lf 32409245391) (lf 15971283161130) (lf 32409245391) (lf 32409245391))) (node (node (lf 4974933052512019460) (lf 26221245470) (lf 6627329974497328) (lf 4974933052512019460)) (node (lf 8668436978558118) (lf 17069305270296) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111315) (lf 7473130105772086) (lf 111315) (lf 111315)) (node (lf 6705727163172169780) (lf 8174062599686152) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 5263726381305709572) (lf 25007290426) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 97979) (lf 17481623703582) (lf 97979) (lf 97979)) (node (lf 48671) (lf 8951013599386696) (lf 48671) (lf 48671)) (node (lf 6885977045520137278) (lf 6485350702664716) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 75403) (lf 213303) (lf 8597238751192084) (lf 75403)) (node (lf 25413638821) (lf 23117977616) (lf 25413638821) (lf 25413638821)) (node (lf 20748875) (lf 12530044397612) (lf 20748875) (lf 20748875)) (node (lf 16524007557320) (lf 14525079255052) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 53287563) (lf 201071) (lf 7330466323521574) (lf 53287563)) (node (lf 25146779283) (lf 33317469208) (lf 25146779283) (lf 25146779283)) (node (lf 15187877393) (lf 16517131430964) (lf 15187877393) (lf 15187877393)) (node (lf 29679213) (lf 16247773780018) (lf 29679213) (lf 29679213))) (node (node (lf 9857679021583380) (lf 42778664) (lf 8389847126954032) (lf 9857679021583380)) (node (lf 10985778093516840) (lf 32241664024) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 25473621) (lf 24460181558) (lf 25473621) (lf 25473621)) (node (lf 65400551) (lf 8315624722817032) (lf 65400551) (lf 65400551))) (node (node (lf 15829951136902) (lf 16520366055502) (lf 15829951136902) (lf 15829951136902)) (node (lf 96953) (lf 32244817950) (lf 96953) (lf 96953)) (node (lf 124645) (lf 14595942033484) (lf 124645) (lf 124645)) (node (lf 31777377) (lf 6908250365648908) (lf 31777377) (lf 31777377)))) (node (node (node (lf 39129733) (lf 198981) (lf 8174203796737060) (lf 39129733)) (node (lf 46487207) (lf 24460160016) (lf 46487207) (lf 46487207)) (node (lf 5984586550283113484) (lf 8738254339730476) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 14523474927652) (lf 61707947) (lf 61707947))) (node (node (lf 73231) (lf 213919) (lf 6626779413372970) (lf 73231)) (node (lf 15717393941) (lf 13766999693336) (lf 15717393941) (lf 15717393941)) (node (lf 16520780028104) (lf 14595931543604) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409246441) (lf 16246165788732) (lf 32409246441) (lf 32409246441))) (node (node (lf 76429) (lf 26217609260) (lf 8601228507404338) (lf 76429)) (node (lf 25416259227) (lf 32526366) (lf 25416259227) (lf 25416259227)) (node (lf 42523) (lf 8739768047278138) (lf 42523) (lf 42523)) (node (lf 33485089513) (lf 8597924335351816) (lf 33485089513) (lf 33485089513))) (node (node (lf 14103628297) (lf 17074693664880) (lf 14103628297) (lf 14103628297)) (node (lf 30791799493) (lf 17477865592872) (lf 30791799493) (lf 30791799493)) (node (lf 30724709) (lf 27681407054) (lf 30724709) (lf 30724709)) (node (lf 197903) (lf 6909074999375884) (lf 197903) (lf 197903)))) (node (node (node (lf 39654023) (lf 211285) (lf 8174890991509540) (lf 39654023)) (node (lf 50155151) (lf 14183613110288) (lf 50155151) (lf 50155151)) (node (lf 7754883078391948) (lf 8458016311513132) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 31869737645) (lf 16797525927972) (lf 31869737645) (lf 31869737645))) (node (node (lf 10884489741) (lf 34142485520) (lf 6909079025907754) (lf 10884489741)) (node (lf 8470160935) (lf 24452819992) (lf 8470160935) (lf 8470160935)) (node (lf 32940337813) (lf 33317503028) (lf 32940337813) (lf 32940337813)) (node (lf 30729779) (lf 6624438387743752) (lf 30729779) (lf 30729779))) (node (node (lf 18979) (lf 26220216374) (lf 7331843665856572) (lf 18979)) (node (lf 16793233965) (lf 27669325854) (lf 16793233965) (lf 16793233965)) (node (lf 104091) (lf 8742241948459066) (lf 104091) (lf 104091)) (node (lf 33355323) (lf 6273007517968396) (lf 33355323) (lf 33355323))) (node (node (lf 8245948021818506) (lf 33317466128) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 60657287) (lf 17067426214952) (lf 60657287) (lf 60657287)) (node (lf 64342725) (lf 17483234342996) (lf 64342725) (lf 64342725)) (node (lf 215327) (lf 6626913094231054) (lf 215327) (lf 215327))))) (node (node (node (node (lf 9739) (lf 207147) (lf 6485626654315540) (lf 9739)) (node (lf 14641547789) (lf 32526352) (lf 14641547789) (lf 14641547789)) (node (lf 31325522569) (lf 28486707240) (lf 31325522569) (lf 31325522569)) (node (lf 6489131342348980264) (lf 14527762571272) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 26879528068) (lf 202083) (lf 8597928093448228) (lf 26879528068)) (node (lf 10703752284622864) (lf 17074673999888) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 8389164252630158) (lf 23118004268) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 63299303) (lf 15348380230704) (lf 63299303) (lf 63299303))) (node (node (lf 55913093) (lf 33337176094) (lf 6909079831214128) (lf 55913093)) (node (lf 94777) (lf 27405621272) (lf 94777) (lf 94777)) (node (lf 111255) (lf 14043233425462) (lf 111255) (lf 111255)) (node (lf 17075377129684) (lf 6626087655197704) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 15691169481860) (lf 26886338632) (lf 15691169481860) (lf 15691169481860)) (node (lf 130751) (lf 17482160576542) (lf 130751) (lf 130751)) (node (lf 12391577405141072) (lf 16519547371592) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 17557083503806) (lf 6274519346467852) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 6836920372497540) (lf 201017) (lf 6697969839011860) (lf 6836920372497540)) (node (lf 31859237549) (lf 27400366096) (lf 31859237549) (lf 31859237549)) (node (lf 53843595) (lf 14179318130732) (lf 53843595) (lf 53843595)) (node (lf 120427) (lf 14525079779342) (lf 120427) (lf 120427))) (node (node (lf 72205) (lf 209263) (lf 8316178505166886) (lf 72205)) (node (lf 16654588003474) (lf 13651992) (lf 16654588003474) (lf 16654588003474)) (node (lf 15192072781) (lf 14043757704244) (lf 15192072781) (lf 15192072781)) (node (lf 15195755057) (lf 15352408875064) (lf 15195755057) (lf 15195755057))) (node (node (lf 15482395) (lf 51181608) (lf 8175442626375730) (lf 15482395)) (node (lf 95803) (lf 17074673999896) (lf 95803) (lf 95803)) (node (lf 31769177) (lf 8953347645694006) (lf 31769177) (lf 31769177)) (node (lf 66973415) (lf 6627324605788168) (lf 66973415) (lf 66973415))) (node (node (lf 14103629349) (lf 27691645006) (lf 14103629349) (lf 14103629349)) (node (lf 35395) (lf 34124396574) (lf 35395) (lf 35395)) (node (lf 124647) (lf 17482160586828) (lf 124647) (lf 124647)) (node (lf 201607) (lf 8597100238495756) (lf 201607) (lf 201607)))) (node (node (node (lf 43326085) (lf 206149) (lf 6485628801799204) (lf 43326085)) (node (lf 50160295) (lf 16517668303888) (lf 50160295) (lf 50160295)) (node (lf 31863445189) (lf 7190416834196524) (lf 31863445189) (lf 31863445189)) (node (lf 16806894125) (lf 14524548673572) (lf 16806894125) (lf 16806894125))) (node (node (lf 9505142734590982) (lf 215423) (lf 8174891796815914) (lf 9505142734590982)) (node (lf 7664323093) (lf 16515789248536) (lf 7664323093) (lf 7664323093)) (node (lf 32267148488) (lf 27412961332) (lf 32267148488) (lf 32267148488)) (node (lf 32409244337) (lf 16795921606716) (lf 32409244337) (lf 32409244337))) (node (node (lf 113293) (lf 25007256628) (lf 8175718309591096) (lf 113293)) (node (lf 33738815147) (lf 12804923349022) (lf 33738815147) (lf 33738815147)) (node (lf 114397) (lf 8458430507424826) (lf 114397) (lf 114397)) (node (lf 33484559033) (lf 8177086256685064) (lf 33484559033) (lf 33484559033))) (node (node (lf 14107824649) (lf 33337178232) (lf 14107824649) (lf 14107824649)) (node (lf 8036632798268098) (lf 28476205096) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 28625477) (lf 8953350866919502) (lf 28625477) (lf 28625477)) (node (lf 216337) (lf 8386818638116876) (lf 216337) (lf 216337)))) (node (node (node (lf 43851399) (lf 213335) (lf 6626916047021092) (lf 43851399)) (node (lf 13080367549582) (lf 27412961296) (lf 13080367549582) (lf 13080367549582)) (node (lf 8318658068973708) (lf 14041883908140) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 16524545464492) (lf 14525086070822) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 9575653213215752) (lf 25007256600) (lf 8386822664648746) (lf 9575653213215752)) (node (lf 5588619561984091174) (lf 17479207775256) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 7755433910044820) (lf 32244817972) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64349875) (lf 6484113215203336) (lf 64349875) (lf 64349875))) (node (node (lf 84643) (lf 24470419510) (lf 8598481070491708) (lf 84643)) (node (lf 49641133) (lf 33317480478) (lf 49641133) (lf 49641133)) (node (lf 25475669) (lf 8953897938382906) (lf 25475669) (lf 25475669)) (node (lf 65922747) (lf 8595176093132812) (lf 65922747) (lf 65922747))) (node (node (lf 6588487181) (lf 23096998928) (lf 6588487181) (lf 6588487181)) (node (lf 9816541705) (lf 26868748328) (lf 9816541705) (lf 9816541705)) (node (lf 118375) (lf 33318563936) (lf 118375) (lf 118375)) (node (lf 198949) (lf 7331287736023054) (lf 198949) (lf 198949))))) (node (node (node (node (lf 71301) (lf 203057) (lf 6274932737073172) (lf 71301)) (node (lf 23801976461) (lf 12804923349008) (lf 23801976461) (lf 23801976461)) (node (lf 31329718921) (lf 32555048) (lf 31329718921) (lf 31329718921)) (node (lf 32407670473) (lf 15344344246284) (lf 32407670473) (lf 32407670473))) (node (node (lf 52499076) (lf 207209) (lf 8319476771639332) (lf 52499076)) (node (lf 63267501) (lf 17488066179088) (lf 63267501) (lf 63267501)) (node (lf 13040393805) (lf 8953346303516716) (lf 13040393805) (lf 13040393805)) (node (lf 66969323) (lf 12942908880944) (lf 66969323) (lf 66969323))) (node (node (lf 14430743) (lf 34142485534) (lf 8386823469955120) (lf 14430743)) (node (lf 7664849433) (lf 16520352668696) (lf 7664849433) (lf 7664849433)) (node (lf 114375) (lf 8739904949361718) (lf 114375) (lf 114375)) (node (lf 32946899156) (lf 6485625043702792) (lf 32946899156) (lf 32946899156))) (node (node (lf 10347921624810502) (lf 14595960645708) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 66944695) (lf 17070915889182) (lf 66944695) (lf 66944695)) (node (lf 51779) (lf 8953350061613128) (lf 51779) (lf 51779)) (node (lf 33356401) (lf 6907838048785420) (lf 33356401) (lf 33356401)))) (node (node (node (lf 9703941) (lf 203069) (lf 8316450967156756) (lf 9703941)) (node (lf 31855037069) (lf 32241641488) (lf 31855037069) (lf 31855037069)) (node (lf 105037) (lf 23117981740) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 14522665423892) (lf 62773995) (lf 62773995))) (node (node (lf 9434640309031940) (lf 205173) (lf 7331290957248550) (lf 9434640309031940)) (node (lf 7664330277) (lf 28476198936) (lf 7664330277) (lf 7664330277)) (node (lf 13040390673) (lf 17067426214964) (lf 13040390673) (lf 13040390673)) (node (lf 29678185) (lf 16795920558136) (lf 29678185) (lf 29678185))) (node (node (lf 49100435) (lf 14182429793324) (lf 7331292567861298) (lf 49100435)) (node (lf 8471209515) (lf 17488066179096) (lf 8471209515) (lf 8471209515)) (node (lf 31765017) (lf 13768885047354) (lf 31765017) (lf 31765017)) (node (lf 31780457) (lf 8316174478635016) (lf 31780457) (lf 31780457))) (node (node (lf 7661178377) (lf 17483244043348) (lf 7661178377) (lf 7661178377)) (node (lf 100933) (lf 13766999693352) (lf 100933) (lf 100933)) (node (lf 120515) (lf 17069843214412) (lf 120515) (lf 120515)) (node (lf 222127) (lf 8597237677450252) (lf 222127) (lf 222127)))) (node (node (node (lf 51726981) (lf 212301) (lf 8174478674646052) (lf 51726981)) (node (lf 62750385) (lf 14045636759568) (lf 62750385) (lf 62750385)) (node (lf 28105345677) (lf 8457054238831660) (lf 28105345677) (lf 28105345677)) (node (lf 6561611630829422636) (lf 12941298268196) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 2285640201) (lf 42756112) (lf 8315766725174314) (lf 2285640201)) (node (lf 15719492133) (lf 24441808920) (lf 15719492133) (lf 15719492133)) (node (lf 108227) (lf 17070110579764) (lf 108227) (lf 108227)) (node (lf 32407659185) (lf 5005819820644360) (lf 32407659185) (lf 32407659185))) (node (node (lf 58030741) (lf 42778676) (lf 8317005554812984) (lf 58030741)) (node (lf 8809175004832938) (lf 23110637598) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113307) (lf 14593518774330) (lf 113307) (lf 113307)) (node (lf 17144231350456) (lf 6202226456402956) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 10492233063875594) (lf 34142485628) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8036632797480068) (lf 32532520) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 26511909) (lf 16521157984340) (lf 26511909) (lf 26511909)) (node (lf 206101) (lf 6624851509913614) (lf 206101) (lf 206101)))) (node (node (node (lf 70153) (lf 212315) (lf 6697697108586532) (lf 70153)) (node (lf 16380783053966) (lf 17070110579728) (lf 16380783053966) (lf 16380783053966)) (node (lf 14918915655) (lf 7473266202549292) (lf 14918915655) (lf 14918915655)) (node (lf 17075330639) (lf 15348110221354) (lf 17075330639) (lf 17075330639))) (node (node (lf 7088659) (lf 51167256) (lf 8317828309491754) (lf 7088659)) (node (lf 24878343847) (lf 16517668303896) (lf 24878343847) (lf 24878343847)) (node (lf 45639) (lf 34124396596) (lf 45639) (lf 45639)) (node (lf 8813030826419378) (lf 8313700577454088) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 84517) (lf 14044994508858) (lf 8599305704218684) (lf 84517)) (node (lf 97855) (lf 16517131430942) (lf 97855) (lf 97855)) (node (lf 32815701) (lf 14045642004552) (lf 32815701) (lf 32815701)) (node (lf 32828013) (lf 6485213263710220) (lf 32828013) (lf 32828013))) (node (node (lf 14641550885) (lf 26862435344) (lf 14641550885) (lf 14641550885)) (node (lf 14112033289) (lf 17481623703592) (lf 14112033289) (lf 14112033289)) (node (lf 27037223) (lf 8953905186140272) (lf 27037223) (lf 27037223)) (node (lf 207141) (lf 8597925140658190) (lf 207141) (lf 207141))))) (node (node (node (node (lf 71303) (lf 202035) (lf 8597101312237588) (lf 71303)) (node (lf 31855040165) (lf 14591636559888) (lf 31855040165) (lf 31855040165)) (node (lf 8177644761352328) (lf 17486992433192) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481411273) (lf 15347297047564) (lf 33481411273) (lf 33481411273))) (node (node (lf 11279883) (lf 203117) (lf 6626366559638566) (lf 11279883)) (node (lf 5514450355327091730) (lf 26862435352) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15187877449) (lf 13768341875764) (lf 15187877449) (lf 15187877449)) (node (lf 66969295) (lf 15972895346736) (lf 66969295) (lf 66969295))) (node (node (lf 24467285126) (lf 25007256616) (lf 8317004481071152) (lf 24467285126)) (node (lf 16255314473) (lf 28479367192) (lf 16255314473) (lf 16255314473)) (node (lf 102039) (lf 8458842287417398) (lf 102039) (lf 102039)) (node (lf 31780407) (lf 6626774849970184) (lf 31780407) (lf 31780407))) (node (node (lf 10351222038742022) (lf 27431598156) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50164401) (lf 33317503006) (lf 50164401) (lf 50164401)) (node (lf 58987) (lf 14183617829964) (lf 58987) (lf 58987)) (node (lf 33350241) (lf 6274931663331340) (lf 33350241) (lf 33350241)))) (node (node (node (lf 9710085) (lf 203071) (lf 6203878945082404) (lf 9710085)) (node (lf 8315629705185420) (lf 12806265531408) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14651005453) (lf 7260510700989484) (lf 14651005453) (lf 14651005453)) (node (lf 65920747) (lf 15352399437844) (lf 65920747) (lf 65920747))) (node (node (lf 45423237) (lf 219513) (lf 8597928361883686) (lf 45423237)) (node (lf 8201201173) (lf 32526360) (lf 8201201173) (lf 8201201173)) (node (lf 28105874121) (lf 26868748340) (lf 28105874121) (lf 28105874121)) (node (lf 29676113) (lf 15352409923644) (lf 29676113) (lf 29676113))) (node (node (lf 96923) (lf 16518892019756) (lf 8175854943239218) (lf 96923)) (node (lf 25685227179) (lf 26862440478) (lf 25685227179) (lf 25685227179)) (node (lf 33342990536) (lf 8950599403475002) (lf 33342990536) (lf 33342990536)) (node (lf 16271069753) (lf 7331286930716680) (lf 16271069753) (lf 16271069753))) (node (node (lf 6587435529) (lf 33337176160) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336935760900) (lf 23110637608) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 100003) (lf 8740320487450702) (lf 100003) (lf 100003)) (node (lf 198925) (lf 8316175015505932) (lf 198925) (lf 198925)))) (node (node (node (lf 10228231) (lf 215375) (lf 6486041118662692) (lf 10228231)) (node (lf 62740135) (lf 16519547359248) (lf 62740135) (lf 62740135)) (node (lf 31867640517) (lf 7191378906877996) (lf 31867640517) (lf 31867640517)) (node (lf 32408721069) (lf 15972892200996) (lf 32408721069) (lf 32408721069))) (node (node (lf 10876100105) (lf 33337176080) (lf 8175441552633898) (lf 10876100105)) (node (lf 93751) (lf 32241641496) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 16521157978164) (lf 15725791765) (lf 15725791765)) (node (lf 16593398636720) (lf 6624300948789256) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 10069198377858070) (lf 51181620) (lf 6909218880781372) (lf 10069198377858070)) (node (lf 96829) (lf 17477865592862) (lf 96829) (lf 96829)) (node (lf 108235) (lf 16517668323386) (lf 108235) (lf 108235)) (node (lf 17143959761080) (lf 8313288797461516) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 61692587) (lf 27669311504) (lf 61692587) (lf 61692587)) (node (lf 60658375) (lf 24460160040) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 16521161138260) (lf 61196965) (lf 61196965)) (node (lf 218393) (lf 6485625849009166) (lf 218393) (lf 218393)))) (node (node (node (lf 9808650761) (lf 213345) (lf 8316178236731428) (lf 9808650761)) (node (lf 15179471401) (lf 16521157978128) (lf 15179471401) (lf 15179471401)) (node (lf 6020685853485730830) (lf 8951009841290284) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12885191691914318) (lf 15349720840234) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 47003283) (lf 42792984) (lf 6626917657633840) (lf 47003283)) (node (lf 33200369319) (lf 14183076237336) (lf 33200369319) (lf 33200369319)) (node (lf 60999) (lf 12806282834998) (lf 60999) (lf 60999)) (node (lf 16808995413) (lf 6274106492733448) (lf 16808995413) (lf 16808995413))) (node (node (lf 5262036981152760836) (lf 16517681700922) (lf 8390123615475772) (lf 5262036981152760836)) (node (lf 17062194719) (lf 16517668303902) (lf 17062194719) (lf 17062194719)) (node (lf 113357) (lf 7473269960645704) (lf 113357) (lf 113357)) (node (lf 16807942717) (lf 8174063136557068) (lf 16807942717) (lf 16807942717))) (node (node (lf 8200149541) (lf 32521232) (lf 8200149541) (lf 8200149541)) (node (lf 5912387943877871624) (lf 17069842143272) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61197991) (lf 14522662278152) (lf 61197991) (lf 61197991)) (node (lf 202023) (lf 6274108103346196) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 34309) (lf 199979) (lf 6626089265810452) (lf 34309)) (node (lf 14642600461) (lf 25186320) (lf 14642600461) (lf 14642600461)) (node (lf 31327621829) (lf 27681397800) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 15349711927304) (lf 119401) (lf 119401))) (node (node (lf 4758337233298133510) (lf 221537) (lf 8175715625236516) (lf 4758337233298133510)) (node (lf 10703752284622864) (lf 33317502992) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 8389164252632262) (lf 8951422158153772) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 63299307) (lf 16246161070122) (lf 63299307) (lf 63299307))) (node (node (lf 9716666117399556) (lf 27700010014) (lf 8316179847344176) (lf 9716666117399556)) (node (lf 8668436978558102) (lf 26876088344) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114393) (lf 14043226085430) (lf 114393) (lf 114393)) (node (lf 6705727369733253172) (lf 8314800089090056) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 30781295237) (lf 26221279290) (lf 30781295237) (lf 30781295237)) (node (lf 66944699) (lf 14595931543582) (lf 66944699) (lf 66944699)) (node (lf 114383) (lf 8458844703336520) (lf 114383) (lf 114383)) (node (lf 34291441343) (lf 6626088192068620) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 83595) (lf 214327) (lf 6627326216400916) (lf 83595)) (node (lf 23801973389) (lf 17477865592848) (lf 23801973389) (lf 23801973389)) (node (lf 28089931) (lf 12804923353132) (lf 28089931) (lf 28089931)) (node (lf 17073763371208) (lf 15349712975884) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 44899979) (lf 203119) (lf 8174891259944998) (lf 44899979)) (node (lf 32664022707) (lf 32521240) (lf 32664022707) (lf 32664022707)) (node (lf 13040392777) (lf 17066889342004) (lf 13040392777) (lf 13040392777)) (node (lf 15195757137) (lf 16795918985266) (lf 15195757137) (lf 15195757137))) (node (node (lf 9857679021583368) (lf 51167272) (lf 8390122004863024) (lf 9857679021583368)) (node (lf 10985778093510680) (lf 33317503000) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 23374409) (lf 17479207796790) (lf 23374409) (lf 23374409)) (node (lf 65400503) (lf 6626912288924680) (lf 65400503) (lf 65400503))) (node (node (lf 6587436581) (lf 16520374444110) (lf 6587436581) (lf 6587436581)) (node (lf 96945) (lf 17486992433182) (lf 96945) (lf 96945)) (node (lf 117443) (lf 8951426453121100) (lf 117443) (lf 117443)) (node (lf 197891) (lf 7330462833860620) (lf 197891) (lf 197891)))) (node (node (node (lf 43324037) (lf 200005) (lf 8314941286140964) (lf 43324037)) (node (lf 50160299) (lf 17479207775248) (lf 50160299) (lf 50160299)) (node (lf 5984586550283110412) (lf 12530062748716) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8812479994762410) (lf 15348108648484) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10607664651) (lf 215421) (lf 6697148158074922) (lf 10607664651)) (node (lf 8202250789) (lf 14179318126616) (lf 8202250789) (lf 8202250789)) (node (lf 28105611464) (lf 27405621300) (lf 28105611464) (lf 28105611464)) (node (lf 32409246417) (lf 16243057802812) (lf 32409246417) (lf 32409246417))) (node (node (lf 96917) (lf 17477875334188) (lf 6697974670850104) (lf 96917)) (node (lf 33738290859) (lf 34124353566) (lf 33738290859) (lf 33738290859)) (node (lf 38427) (lf 14043770296378) (lf 38427) (lf 38427)) (node (lf 33485089465) (lf 7331424369671176) (lf 33485089465) (lf 33485089465))) (node (node (lf 7663276553) (lf 32263436400) (lf 7663276553) (lf 7663276553)) (node (lf 28641168005) (lf 24979728424) (lf 28641168005) (lf 28641168005)) (node (lf 27576901) (lf 17482429022286) (lf 27576901) (lf 27576901)) (node (lf 206095) (lf 7331287467587596) (lf 206095) (lf 206095)))) (node (node (node (lf 43848327) (lf 212309) (lf 8315628480913444) (lf 43848327)) (node (lf 62750375) (lf 27405621264) (lf 62750375) (lf 62750375)) (node (lf 8317833031813260) (lf 8739491290320940) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16524545476812) (lf 14522670142502) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10884489737) (lf 51138584) (lf 7331291494119466) (lf 10884489737)) (node (lf 8470154775) (lf 16517131430936) (lf 8470154775) (lf 8470154775)) (node (lf 32941386389) (lf 32555060) (lf 32941386389) (lf 32941386389)) (node (lf 6669628066400871474) (lf 6694807132445704) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 20003) (lf 16517144830006) (lf 8176268602279996) (lf 20003)) (node (lf 21723557161004) (lf 28476205086) (lf 21723557161004) (lf 21723557161004)) (node (lf 128667) (lf 16517671477306) (lf 128667) (lf 128667)) (node (lf 66975475) (lf 6484113752074252) (lf 66975475) (lf 66975475))) (node (node (lf 88621) (lf 32518160) (lf 88621) (lf 88621)) (node (lf 8106588688450694) (lf 24997033000) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342693) (lf 17074673999968) (lf 64342693) (lf 64342693)) (node (lf 217375) (lf 6627325411094542) (lf 217375) (lf 217375))))) (node (node (node (node (lf 34323) (lf 208171) (lf 6626364143719444) (lf 34323)) (node (lf 14645746189) (lf 34124353552) (lf 14645746189) (lf 14645746189)) (node (lf 31329723081) (lf 17483234322472) (lf 31329723081) (lf 31329723081)) (node (lf 6489413298765205544) (lf 14311929716744) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 26879528068) (lf 199017) (lf 8316590553594916) (lf 26879528068)) (node (lf 90797) (lf 32244817936) (lf 90797) (lf 90797)) (node (lf 8389164117101710) (lf 17477865619500) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819919) (lf 15349185540144) (lf 34288819919) (lf 34288819919))) (node (node (lf 28493292676) (lf 42792990) (lf 7331292299425840) (lf 28493292676)) (node (lf 7664855593) (lf 16520084232216) (lf 7664855593) (lf 7664855593)) (node (lf 108231) (lf 8950873744513078) (lf 108231) (lf 108231)) (node (lf 33350345956) (lf 7329775102217224) (lf 33350345956) (lf 33350345956))) (node (node (lf 30644978820) (lf 26894727240) (lf 30644978820) (lf 30644978820)) (node (lf 50165431) (lf 27674057758) (lf 50165431) (lf 50165431)) (node (lf 52837) (lf 26876100680) (lf 52837) (lf 52837)) (node (lf 17556546632894) (lf 6485625580573708) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 68101) (lf 205113) (lf 6909076073117716) (lf 68101)) (node (lf 31856089741) (lf 27669325840) (lf 31856089741) (lf 31856089741)) (node (lf 61710027) (lf 23110641708) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 15349713500174) (lf 29153899) (lf 29153899))) (node (node (lf 10346570253) (lf 218023) (lf 8597653483974694) (lf 10346570253)) (node (lf 16655124874386) (lf 24441802776) (lf 16655124874386) (lf 16655124874386)) (node (lf 13040392721) (lf 14181197182004) (lf 13040392721) (lf 13040392721)) (node (lf 29679185) (lf 15971286831160) (lf 29679185) (lf 29679185))) (node (node (lf 79507) (lf 34134096936) (lf 8316180115779634) (lf 79507)) (node (lf 8471737907) (lf 32244817944) (lf 8471737907) (lf 8471737907)) (node (lf 25473561) (lf 17066890424374) (lf 25473561) (lf 25473561)) (node (lf 66973367) (lf 6697693350490120) (lf 66973367) (lf 66973367))) (node (node (lf 7663276583) (lf 27700033614) (lf 7663276583) (lf 7663276583)) (node (lf 101059) (lf 23099103272) (lf 101059) (lf 101059)) (node (lf 118467) (lf 8742244364378188) (lf 118467) (lf 118467)) (node (lf 203659) (lf 6486175336391692) (lf 203659) (lf 203659)))) (node (node (node (lf 51714693) (lf 209221) (lf 6626366291203108) (lf 51714693)) (node (lf 46485135) (lf 17067426214928) (lf 46485135) (lf 46485135)) (node (lf 27567950477) (lf 7260785578898476) (lf 27567950477) (lf 27567950477)) (node (lf 15195216429) (lf 15349182394404) (lf 15195216429) (lf 15195216429))) (node (node (lf 54337163) (lf 219519) (lf 8315629286219818) (lf 54337163)) (node (lf 15718443557) (lf 17065547159576) (lf 15718443557) (lf 15718443557)) (node (lf 32267147464) (lf 17482160576564) (lf 32267147464) (lf 32267147464)) (node (lf 32408720081) (lf 16797532219452) (lf 32408720081) (lf 32408720081))) (node (node (lf 113341) (lf 26886311988) (lf 8316455798995000) (lf 113341)) (node (lf 25145726619) (lf 13766999693342) (lf 25145726619) (lf 25145726619)) (node (lf 113363) (lf 8739905486232634) (lf 113363) (lf 113363)) (node (lf 33484550841) (lf 8317823746088968) (lf 33484550841) (lf 33484550841))) (node (node (lf 87595) (lf 17488075881592) (lf 87595) (lf 87595)) (node (lf 7473132551373956) (lf 25192488) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625445) (lf 17070111649870) (lf 28625445) (lf 28625445)) (node (lf 220433) (lf 8597924872222732) (lf 220433) (lf 220433)))) (node (node (node (lf 52240007) (lf 214359) (lf 8315765919867940) (lf 52240007)) (node (lf 16380783056038) (lf 17482160576528) (lf 16380783056038) (lf 16380783056038)) (node (lf 106063) (lf 8458291189422124) (lf 106063) (lf 106063)) (node (lf 16317982808236) (lf 15349719791654) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9575653213214728) (lf 26221245464) (lf 8597928898754602) (lf 9575653213214728)) (node (lf 5588619561984091158) (lf 13768878748696) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8600134121530516) (lf 17486992433204) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65924851) (lf 6624850704607240) (lf 65924851) (lf 65924851))) (node (node (lf 85667) (lf 26220230710) (lf 8177093236006972) (lf 85667)) (node (lf 96955) (lf 32532510) (lf 96955) (lf 96955)) (node (lf 25475661) (lf 17479744682042) (lf 25475661) (lf 25475661)) (node (lf 65918651) (lf 5992632050796556) (lf 65918651) (lf 65918651))) (node (node (lf 14642600491) (lf 13646864) (lf 14642600491) (lf 14642600491)) (node (lf 14114132549) (lf 16519547359272) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 17488066179168) (lf 29151847) (lf 29151847)) (node (lf 199973) (lf 8175712672446478) (lf 199973) (lf 199973))))) (node (node (node (node (lf 75397) (lf 208177) (lf 6486038971179028) (lf 75397)) (node (lf 31856089771) (lf 13766999693328) (lf 31856089771) (lf 31856089771)) (node (lf 8177645701663940) (lf 34124382248) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481412297) (lf 14521858017292) (lf 33481412297) (lf 33481412297))) (node (node (lf 71179) (lf 209257) (lf 8600951750447140) (lf 71179)) (node (lf 91699) (lf 34124396560) (lf 91699) (lf 91699)) (node (lf 15187877453) (lf 17065548247084) (lf 15187877453) (lf 15187877453)) (node (lf 34288291535) (lf 15349722413104) (lf 34288291535) (lf 34288291535))) (node (node (lf 14433815) (lf 23128201256) (lf 8597929704060976) (lf 14433815)) (node (lf 16255315497) (lf 17070110579736) (lf 16255315497) (lf 16255315497)) (node (lf 126687) (lf 14180672379958) (lf 126687) (lf 126687)) (node (lf 33350338772) (lf 6626362533106696) (lf 33350338772) (lf 33350338772))) (node (node (lf 10351222039006754) (lf 27431583820) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50166457) (lf 28486707230) (lf 50166457) (lf 50166457)) (node (lf 51747) (lf 17069306343496) (lf 51747) (lf 51747)) (node (lf 33356385) (lf 7330050516997132) (lf 33356385) (lf 33356385)))) (node (node (node (lf 18092549) (lf 205117) (lf 8597925945964564) (lf 18092549)) (node (lf 31859235469) (lf 33317480464) (lf 31859235469) (lf 31859235469)) (node (lf 10354461197) (lf 17477865596972) (lf 10354461197) (lf 10354461197)) (node (lf 65919723) (lf 15349178200084) (lf 65919723) (lf 65919723))) (node (node (lf 9434640309819908) (lf 207221) (lf 8175715893671974) (lf 9434640309819908)) (node (lf 7664330261) (lf 25186328) (lf 7664330261) (lf 7664330261)) (node (lf 15187874321) (lf 24997033012) (lf 15187874321) (lf 15187874321)) (node (lf 15195230769) (lf 15349993995324) (lf 15195230769) (lf 15195230769))) (node (node (lf 49100427) (lf 23128227884) (lf 8316454993688626) (lf 49100427)) (node (lf 5660817894048293914) (lf 34124396568) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994505) (lf 8458018190561338) (lf 56994505) (lf 56994505)) (node (lf 31780409) (lf 8386543223336968) (lf 31780409) (lf 31780409))) (node (node (lf 14107824679) (lf 17483252431956) (lf 14107824679) (lf 14107824679)) (node (lf 11428729413) (lf 14041878648872) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 8953900354302028) (lf 120483) (lf 120483)) (node (lf 201993) (lf 6627325142659084) (lf 201993) (lf 201993)))) (node (node (node (lf 6907426824589445) (lf 216397) (lf 8315216164049956) (lf 6907426824589445)) (node (lf 62743183) (lf 14183076237328) (lf 62743183) (lf 62743183)) (node (lf 31867642573) (lf 8738529217639468) (lf 31867642573) (lf 31867642573)) (node (lf 6561189211801688108) (lf 15349719267364) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 6581132813) (lf 26221245456) (lf 8597241703982122) (lf 6581132813)) (node (lf 15719492117) (lf 24979728408) (lf 15719492117) (lf 15719492117)) (node (lf 124627) (lf 27681397812) (lf 124627) (lf 124627)) (node (lf 16593399697584) (lf 5850244757067784) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 58030733) (lf 51167284) (lf 8319479455993912) (lf 58030733)) (node (lf 8809175004832922) (lf 16515789248542) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114379) (lf 8458842824288314) (lf 114379) (lf 114379)) (node (lf 17144231342264) (lf 6483701435210764) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 5372024290913567754) (lf 23096995856) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101959) (lf 34124359720) (lf 101959) (lf 101959)) (node (lf 62247653) (lf 28486713428) (lf 62247653) (lf 62247653)) (node (lf 211225) (lf 6203738553337870) (lf 211225) (lf 211225)))) (node (node (node (lf 3359904263) (lf 221531) (lf 6908803342692388) (lf 3359904263)) (node (lf 16380781481102) (lf 27681397776) (lf 16380781481102) (lf 16380781481102)) (node (lf 6020685853485732934) (lf 14179322862636) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17074804303) (lf 14523744937002) (lf 17074804303) (lf 17074804303))) (node (node (lf 13380115) (lf 32255041560) (lf 8319477576945706) (lf 13380115)) (node (lf 24878343831) (lf 17067426214936) (lf 24878343831) (lf 24878343831)) (node (lf 61017) (lf 12806275494966) (lf 61017) (lf 61017)) (node (lf 125557) (lf 5851894024521736) (lf 125557) (lf 125557))) (node (node (lf 7125357093) (lf 14182433463354) (lf 8319479992864828) (lf 7125357093)) (node (lf 8471211551) (lf 24460160030) (lf 8471211551) (lf 8471211551)) (node (lf 32815693) (lf 8458294947518536) (lf 32815693) (lf 32815693)) (node (lf 32827965) (lf 6625950753114124) (lf 32827965) (lf 32827965))) (node (node (lf 8199099917) (lf 27400354832) (lf 8199099917) (lf 8199099917)) (node (lf 14114132489) (lf 14595931543592) (lf 14114132489) (lf 14114132489)) (node (lf 62771943) (lf 17486992439408) (lf 62771943) (lf 62771943)) (node (lf 208165) (lf 8388193296097294) (lf 208165) (lf 208165))))) (node (node (node (node (lf 75399) (lf 205107) (lf 6486176410133524) (lf 75399)) (node (lf 25412589197) (lf 23110637584) (lf 25412589197) (lf 25412589197)) (node (lf 8177645701663880) (lf 33318563880) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510473) (lf 14523468636172) (lf 33483510473) (lf 33483510473))) (node (node (lf 37558923) (lf 207213) (lf 8315216432485414) (lf 37558923)) (node (lf 5516420955310679586) (lf 27669314584) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 10892382737) (lf 14043220831284) (lf 10892382737) (lf 10892382737)) (node (lf 8953355324476622) (lf 16246162642992) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 7656974857) (lf 26894700584) (lf 8177091625394224) (lf 7656974857)) (node (lf 16255314457) (lf 17070915889176) (lf 16255314457) (lf 16255314457)) (node (lf 126615) (lf 14592989243446) (lf 126615) (lf 126615)) (node (lf 33353271) (lf 6697143594672136) (lf 33353271) (lf 33353271))) (node (node (lf 48057991) (lf 17482178690124) (lf 48057991) (lf 48057991)) (node (lf 97977) (lf 32555038) (lf 97977) (lf 97977)) (node (lf 6381115388755739682) (lf 8458432923343948) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 32830065) (lf 6486037897437196) (lf 32830065) (lf 32830065)))) (node (node (node (lf 18098693) (lf 205119) (lf 6485353923890212) (lf 18098693)) (node (lf 8316454742348940) (lf 14592978742288) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 12502469133) (lf 7471616935095340) (lf 12502469133) (lf 12502469133)) (node (lf 62772939) (lf 15346766466084) (lf 62772939) (lf 62772939))) (node (node (lf 53811845) (lf 199555) (lf 8177090283216934) (lf 53811845)) (node (lf 15719492147) (lf 34124353560) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 26876088372) (lf 32401366733) (lf 32401366733)) (node (lf 29676081) (lf 15971287879740) (lf 29676081) (lf 29676081))) (node (node (lf 40708749) (lf 17065558470700) (lf 8316592432643122) (lf 40708749)) (node (lf 25416263339) (lf 25186334) (lf 25416263339) (lf 25416263339)) (node (lf 47691) (lf 7473130642643002) (lf 47691) (lf 47691)) (node (lf 31773273) (lf 8175711867140104) (lf 31773273) (lf 31773273))) (node (node (lf 14105727525) (lf 42793056) (lf 14105727525) (lf 14105727525)) (node (lf 28642218693) (lf 16515789248552) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 14596210468942) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203021) (lf 8386543760207884) (lf 203021) (lf 203021)))) (node (node (node (lf 10231303) (lf 216399) (lf 6626778608066596) (lf 10231303)) (node (lf 50157199) (lf 17069305270288) (lf 50157199) (lf 50157199)) (node (lf 31863442061) (lf 7261747651579948) (lf 31863442061) (lf 31863442061)) (node (lf 32408718029) (lf 16246159497252) (lf 32408718029) (lf 32408718029))) (node (node (lf 10884489743) (lf 42792976) (lf 8316179042037802) (lf 10884489743)) (node (lf 8470687283) (lf 33317480472) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214411523140) (lf 17070915889204) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16593130201264) (lf 7327988395808776) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 10069198377858062) (lf 34134096948) (lf 8175856285416508) (lf 10069198377858062)) (node (lf 8202775085) (lf 24441808926) (lf 8202775085) (lf 8202775085)) (node (lf 128723) (lf 17067426234426) (lf 128723) (lf 128723)) (node (lf 128635) (lf 5780426305054732) (lf 128635) (lf 128635))) (node (node (lf 49108619) (lf 28476190736) (lf 49108619) (lf 49108619)) (node (lf 52792967) (lf 17479207775272) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 8953351672225876) (lf 64346853) (lf 64346853)) (node (lf 220441) (lf 6626363338413070) (lf 220441) (lf 220441)))) (node (node (node (lf 9808654857) (lf 215393) (lf 8597653215539236) (lf 9808654857)) (node (lf 15179471377) (lf 17070915889168) (lf 15179471377) (lf 15179471377)) (node (lf 32132931275) (lf 14591639726124) (lf 32132931275) (lf 32132931275)) (node (lf 12886153900119118) (lf 14525355555882) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 7400970914441363) (lf 51181592) (lf 6697286402335792) (lf 7400970914441363)) (node (lf 24608853655) (lf 14595394670616) (lf 24608853655) (lf 24608853655)) (node (lf 36375) (lf 8949636793922614) (lf 36375) (lf 36375)) (node (lf 16808995381) (lf 6485212726839304) (lf 16808995381) (lf 16808995381))) (node (node (lf 5263726381306497570) (lf 16518895689786) (lf 8601229849581628) (lf 5263726381306497570)) (node (lf 21869721580598) (lf 17067426214942) (lf 21869721580598) (lf 21869721580598)) (node (lf 49759) (lf 8458432386473032) (lf 49759) (lf 49759)) (node (lf 6849877879488034876) (lf 8314800625960972) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 6588484109) (lf 34124348432) (lf 6588484109) (lf 6588484109)) (node (lf 31325523653) (lf 27412961320) (lf 31325523653) (lf 31325523653)) (node (lf 62770855) (lf 14523467587592) (lf 62770855) (lf 62770855)) (node (lf 204071) (lf 6485214337452052) (lf 204071) (lf 204071)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26831d498de322f382da1199e7a498865a1999e528eb802e0c7526311a9dbe1199e7a78c82d28fd8f630b6a3da8e0865a49883ce6b8831e00ba3d27a98f628eb843a1199e5278c866679e63d30b69ae20c780a2779809a76f805e49883ce6379e968f685ae79e84321199e327a7a43604d88828ede3b60ea5ae349883ce8f6a3820b68bc62f39ae27a99e328f49dbe1189e7a1998596794a43a79863d349883ce2f19ae278c84227908bba7a69e9e35ba4362e098de7a5a3c301d8136220a3d232b52631089e420b683160c48bc60269e9e8f092618e1c2da8e163730b6a37190ec65a1989e8e17985561548dda07c9ea616b9de5905c1f28eb4f673d99141904d17e3fc63db0b49e320b6a3da6b88bc610e83158f6c2d679482d278c82da0f3a4160c45ae33d892626b89ea58e0c42279082da8e083ce0c583122f1809a7a7a3c31039dbd8e0d8de7a5842279082da8f08bc60c5831e119846a10e802e00d805e0289e7a76f9e32779813616b859215e9ea67989e52376855a16e85ea9049e1e402900e3d48f5a3fda38238783663a69e998f0d8de7a582da7a78f627a9a4364989ae278ca3da0c7805e0269dbe04d88828f063db3d89ea64989ae278ca4367a78b966379e961089e422ee9e9a35ba3da76f846279e8efa8c791323d4900a90463db04d88828dd83ad637c2da02aa3d950ccb961d68076220877a3818cb1498de9e1089e420b6a3a20c583127a58bba0269e9a76f88ce35b8882637943249884d236c64373d89ea67a7842279082da3178c627a89e326b8a3a20c49e960269dbe23384c622094316b8c2da10c9e7a15f85ae7949de602881f20c78b4a0ed855d3d8de9e10882da2f383160c7802e017809a02a80a276f9e962339de63e08f623189e3210c9e7a15e9e520eda3ad3e0e4367a74f637a78b9a220875a2f3842232b913a44f8f5e3d890923e0877a26d820605a813678c843279e859215e9e627949ae23a68dbe587643735d9e4190ccf5e3fe638b8e29e3190bcc620e9642b333a42731b8c722b464130f384229049e41908c2aa2b4641f142a41b3fc917e40864170269dbe00a842279082da101840e79e9e9e8f8c67e8f8641390383a676f8c6211a9e9d903c1360f683a18e0c32e2f68be68e08b7e7a8888231a9e9d902cff6901d182403640304d83b23168c663189ea27a78d9233463ff3c186fd8fec2661ab63f704d83ee1b383a28ea90650c8c2da0c863f30b683153dee3aa3de63ef1d780aa2f487a18facb6633463e71d780aa2f487a58f8cc760f263df3d88fa98ecc2da2ee83158ead17e4024423108a3a98dfcff646090352a8c2a279e48db0a29dbd233c8da2a888cd108c2da114844a11384227a79e7a76f9e328eca37e7a5a3db2f4831d8f5e33a0ac63d305a913e8f3d0f23e063cb29ba3c72bd89dd8f0c3ae8ede3b640263bf3dfa3bb45c90918dfc44e76f80761149e9e2208b9a1d6844a79e842278ca3b204d8c620b483ce0b6831e2d28bce7a98efa32c913244e8f523d7900a42483ae1de865a19989ba794a37e77963b73d4a3818ecc13631882d20f382da00b805e02a80a27a59de61d68b9a220816a3de8f7e3d48f5e40290920eb877a196866626e9e527a9a3af376855d8eac2da8e89e968e983160289de60269dbe017802e1d682da2d28b822ee8bc62f39e9a7a79ea622089ba1de908a4248f523d78ff24448f7e8ea9e3204d83f605a63ab12584921229ea27749e1e3178bde02f82ce2cf833a37285ba1569e518e9c2da0c463a30b680aa2f483198e7d13a8e6d1723f863972e7807a0c2639332281560f2638f07c8dda19f855d8e2c67e79e63872f38dda157802e0c8637f07c855d499c74679852637878c0e13c83666158be2498926600b805e0269dbe50ca38678c84c68df638704da3823d48ff2402832e0e885ba14c865a1549e518e0cf7a05a637f7a88d5a36e98dd8decf5e4468b3d8ddccae402917e44c6373154855600b8b4a0c8543376f9dd206b9431338c46e336ccda2d18ce18dbc2d202f83318dacb5633363673e4a3634658fc18d7d74654681966e45ae33768e2552bde0679e85a6779492752ba3628d7895224994e552bdae28d794ba24b94ad6b8dae26bb89326bf5ae3258894a6b8425f0b9825e099855d8d8c96e255893e6cf635f53294d224e94a9315ce72315635b02e8be20cc4c5735a8eea6f94c533158b4231463570d9834e78263332c3a3318d4c8161ff8a418d3e33e34f634b2908ad23778b7e3b48e618d1cede3b68b7d210cbe20cd48372108a1220d63431d789d22f287a98cfcc7e31e8ad18cec25e0988059308d18a4334c1f3088b1e3074863218891d8cdcb0e1ed885225e89118ccc7b6246632f3b58f198cac85223163273b58de6157632309386ab3f091963eb468b1a281520f246a71aa8ace1a9631f3188ca98c6c532177631708b82b98c4dea27a78d527904143050814a2b4630f02883218c2c2d219883a58c1c1f215663030b28301) (ReplayFast.packedGroup 6 0x129e420b982ca1558b4a3769ea616c83063f78fe246091724098f7e3d79e9e5e3926678c8c667a884d67a386ee59d52670799e0601e83ca11183ce76f816a142886a3508ccd3d7cc623179e321319ea13d6c1e678182ca16e85ea787834e0cb47ff04d81e678180727a382ca3f687fe0ea83a22c88c62196866219aa3027a79e7a794845a0b99e420df83760d39e9a7989e1e2fe85ea0d2881700f85511ffcfda0799e0601c9e8e0b29c1a70890123d7903a50c9e1e3d6830a0be8b262e08b9e2e98b922ea834e0d49e9e7a99e9a7a59e427988e9a368845a3148c4679e87fe2058b5a2d88bf21988a4217b9e52172853d17bc5ee07d85593d6d0123d7903a50c9e1e4038f5a3fd8fda0e781e678180720569e8e9149e9e11e84822e7a3020d49265914c1e678182ca9149ea62efa45e8c08b1e2e4832e7a685ca1719e527988dda918ce9a387645f2ef81e67819c1a708834e0d4835a7909e627a68da21168e9a79e94ae3118c5215d8b5a2d88bf62fc9e528c18e2617ba45729b8a41914c1e67818ba616aa30279e834e1169e4150cd08a3f6839e0799e0601c815a7a382de9149e9a2fea45679485fe918a3029179e9650c9e9e91b9ea616785aa16c9e6279e9de617a81f21b6855191bcbae7a581e67818dda91b8da27908e1e0dda4733a69e6191bcbae1d68c4a1f4877626d8e2950cc75a0799e0601c91324228c628dd888250c8d421dc9ea61f4a46b2ec8c49917c2de0799e06917847a120a46a7a98746798859a77981f21b8a3ad91acbb62fe82de0799e067069c2216785b27989de617a834a8c185220388de28d48c49917cbb62fe82de0799e067069c229179ea616785aa16c9e6279e9de617a845a0d2a30603680e237884e68d4a4673628c49917cbb6079a45e78164630799e062e08ba62ea9ea67a5a45f3768e1e38a8e9a2749e621669de517fcbfa0b781e678182ca7069c220c28b822e78ba62ea9e9e7a99e96376875e2df8cba3118c4a3a2a35217f80e20d264579149e9a2fe82de3f681e678180720b2866a915830a2c98b822e78ba62ea853e1519e9e7a99e9616e85be07b834a7989de60098e9a8d08cc631164579149e9a2fe908a0799e0615a85821619e627799ea63a68bb231387d29159e96916c9d238b64570799e0601c875a2ea877626d8e2d914cfda0799e0601c82ca2e4a3020c2837e0e19e427988746911644f0398349912c0a68d064470b781e67819e7a52b857616a9e527a985ea449cdda8c14ebb1b8847d3aaceaa2858eb909bd172449426b09b826a016644335f85098f7c2d23fc900a0cca30f00483a9707cd62142464b1428f321925c177a884d6774545b3199ea13d4d00a3d490661b34f4f3d38021459ceee1b450ef31d8cd1371cb2e02f9e8e37183313efcdda7a94fa32f18cd13e0ce2a7a94f630b3832e0cc85ca02f9e8e12f9dd1371cbe61309ea12cbc2ce171832e0ca8be602f9ea21319dd122ed17244e489b906851521fc29676f486f26d89ba7a586d71d7842322f87a90c6c75a2e889ba1de43170b6a30d084c8ba2268ad1079c2da07983ce0c581e61089e422f19e9e103840a76f831279e41e75169e7a3e09ea60c68b2e017809a76f80aa7a580a27798eee07941eb45f9031079cf627079c161b589ba2e8875a41a8f5e3e89092459820e08487761de8e0a07981ea299887e21b8dc62a590ee0938f6b3da8fbd45bce0a083a3de45b643f0b68bc60c74e0f382886a90f4b2f10882da0c78bba2f19e9a36f8b2d2e5c4ce7a34b2f3e09ea65169e7a7a78efa1089e4235b8f62676431b5168f827a9831a76f8b963838b222cb8ba27a5a3a210e9e3204d83aa4028f524199e7a7a98f623bb86d5383d45a79e8f827a98eee383643f26d89ba90ec7aa7a540df0378a41383cb962f182da383831d90dc75e1ea4e0f5169e7a3e09ea63d880aa0289e9677989ba1b5906a3d7916639d8e0d8e0c0e62904b97637945a79e8f827a99e9e8e0831a76f8f620b69e962e59de6028831d8fdcbee31263db2fb8c452e5c88201d875a3be8b9626e86d61dea3ba41a431b0b6809a0c6846a8e0831d8f4cf5e41a86d58f0ccaa1429ae244d63837a78f621089e422ee9e9a35b839236f97a10c6c42279082da0c68bba2f19e9a7a78d6e0e48dbe5df545b3e09ea63d8842279098de7a58ba25168bba2f19e9a7a78d6e0c49dbe233888261584328dd9e310c4c2da02684620c46377318a3c1516cf827a998de7a58ba21d682da0c5831e10c8462119805e0289e3276f9e9e77982d204d8c6222089ba0ea877a402917e4224f830b68bce3e0945a79e84320c5545b3e0926210e843651683b676f9e9e3d898de7a588ce2209959516cf82498843676f843a7a78bce3d8842279082da19698de0c79e96233802e220a3ae794865e7a384be77481ae5165ae34609025498cbce8fc4f832f382da0c58bce10882da4989ae278c92627a78c621088f820b484626379dbe7a581362208b9a8dd83a96b8c47e)) (q (ReplayFast.packedGroup 6 0x7a386620e89012402917245f8fe21ff82fe76f8b9e1179e9d078c5ee79881e6781845679e858e3ea9e1e078842678c83ce0b982ca0e19e9a2fe849a7a386620e89012402917245f8fe241987fe08386d276f80821179e967a7875e2ed8efa3ef8b7d115c42678c87321154fab1099e3217b9e621d08fa941bc0be0b2906e0cc8b1e2cc82fe92b83ad41bc2ca3fc8ff645f91823f6900e0bf8b220eb4fab0799e060d483ce0b29e8e171845679e858e92e917e3f68cb30bf8cb20be8b9e7a984227a744570f381e678182ca11684567a7a48e76f4f83455906d17fd4125038f4650643af04e83a9078c3ce1099e320eb9e1e0789dbe1179e9e11581e678182ca17b9e6279e8b9e16383520bf8fda45f8ff240285fe1d09e8d3d4cbe68f745ff171a3e10ebc5ee79881e678181e276f845679e858e1179e9e2e78c5a1099e320f382ca17f830a001849a7a386623d483ad17fc3ce3f6917e40285fe04e849e77445ff31681e678182ca0ea41e3316842678c83ce17b9e620799e060b2807204d81e27a7845a79e858e083a48a3f6420f0f385ee79881e678182ca0c282fa2e483527a685fe78741e3079815a1098c921209e062e780722d983ce17b9e620b982ca3e089b61b8855e07881f2779859a3ea820d3e0c1e61099e062e79e3204d80723168b6a2d98b460f385ee79882e60b28f82220a3d27a5802e0299de6166830a3f6917e40283ae196855d3e0c1e67818b9e01c8b662d182ca05a8f7e45c8fe20c2859e3e063d321a888290e442710a9dbe1099e7a0f3842e7a78ef20799e060b28b9e01c85ee7989e7a163830a8f48fe1930c1e6781848a1239e1e7a383522cb45ef1d485ed92fd17e3f6830592ecff2402a3e18c2c1e678183e20b2a30a0e89ea204e84ae77464b72cc833992cc2a277964af8ea8fd992ac2e63768559929c2e63798559426d0f2426638b0799e060f984128e264a32eb8ccd927e4123f6649b0b98b4a15664972d28b66337649322888c22b44fab3ea830a43c8fe9923cc6204d87fe922e3aa0ea64870a39de5920c89e2b4647f3c18cf591ee45e1d19e79917c1e67818412105a45e76f647710483e21059dbe78ca45f7a7814631d9169914c0be0ce63e319883a60e88b32004833945ac42a0f24e0b3518e09205c7be01647ab1d689ba1dd45ef79081e678185ee0d39e1e17a82e60df9e9a2fe834a03880e600f9c1a708855a3788a423a8865517bde420b987aa17a8816196916a78c85ee0d281e67818b5a2ff8bfa7a89e9a2e4a45117bc65a036a3e27748dda17b9ea545ade421ea88160799e0612e867e7a89e7a0fe8d6245a64530b981e678182ca0f48c660e9901245c8fe20c0807a8c19de58f8c5ea0b9803e15645ef0799e062e982ca0f4813a0e8901245c8fe217b82fe0c09e7a16c8f5d8c7c03e15848171ea85ea0b9a3e2205a31d8f8c7aa17a82e62d685552e5c13a2e5631f1ea85ea0b983498c2cc668c2516b17b906b3f79ae21424b970799e060fe82ca0ea926631986622e59ea11eade420799e060b287aa45f8fda17b9e7a52b916a41a830145ac1e67818ba67a98dda45a54af0b981e678183ce0ff83d21009dbe78c9e9e051a3e145ac1e67818b822e4a4627a651670799e0641ac07a3d7c0723d6dde60a89dbd17bc1e678182ca1ae83fa32c9ea617b9e9e2e782fe0c094ae017808207c9e96274821d17bc2e637685ee0799e060b29c1a7088bbe10882fa0c094ae2ea8b928c19e967a685f21d780a6274a3521e944232ef81e6781805e020807a01c9e967799dbe1d789d21084cb30b28ba616a82fd1eade1e7908cb21ea4e0f7a79ea28c48e0b3178ca932cd00a3fc81e678182ca16e8f5a0ca8b322f9801202f9ea27748e0a0ea8cb1382c1e678183d232cc4c678c47ab7879e420b981e678187aa154855a3769ea691781e67818ba619682ca21b9e3219f9e7a16a82fe3f8917241a916521bd00a3fc83a60e88b3200483311ead00a7879e420b981e678182ca012802e01581e207e81f607c9de601e8f5e91485562d28b663708de63788dda7a98ba616c83063f88fe645c915644e8fa645aa46e21b83ca32c9e7a1109e9e1ea8eea38247ab0799e062e99c1a70889b626e9e961e987aa8d4886a7a68d6e32b4cb30799e0616c8ba68c79e9e3be8e0e32c631f0799e0616c807a7069c2208389b626e9e9608487a921bc1e6781807a0b285b22e983063f991563e9900a3fc9e4278ca3de0e983aa2f9801204d813a7a8832a76f9dd291da31e11d886e083631f0799e0601e82ca16c8ba60c18fe245c913a11b9e9e35d8eea8c764771359e8e1bb969191bc1e678183ce0f483ca78c64530799e06914a45f0fe83d28e2645319681e67819de601e82ca0e99e3219f9e7a52b96760be4f5f0799e0607c9de601e900a3fc9e1e79082ca2c88b320cb833200480be7748f5e196926678c867e79e94ae0fe830659dcfe250cd17241a86cd499c2ca0f483a13d7cb2231681e678181f2779807a) (ReplayFast.packedGroup 6 0x7879ea202f85ca0ce8ffa45c907a8ff487f0789e520799e0615d82127a3865e0b2830a3f6917e3fc900a0e98faa78c9e1e12485ca9149dd11ffcda22ef84220849e8e0789e520799e060b2845a3348b6631d9e3219a845676f83e6900901245c8fe20c2856a91c8e1d115c45a3688bbe3348c6e3369c1a70884270a1a4910bdc33a00483b1084c1e678182f678c82120f483e2790873279e42f711581e6781848e12c9e420d39e1d084c4560799e060b2821245c90121ff9e420d39e1e13384ca109421311581e678182121269e1e0d4873a7984213084903a3f884560799e060b29e420dd834e0df9e627879e9a13384ca2fe9ea277483ae407908245082f67a78e0e3ba9ea63a68bb221bcdb631142f70789e520799e060b282f67a98586372830a002807a01c85467799dbe1998aa10bdc1e678182ca108830a1cba445084d03a11581e279481e678182ca2c982f20bd9de607b85461999e7a1cc9e420dd82110bdc1e67818ba67a98b9e7a78baa7a584560bd8b220b280a68d0886a22f9dbe04da3b5115c1e279481e678182ca1159e1e12684b213384ca7909e327a89dd20f48c660eb901240791724208fe24508f5e160858615a9de67a99e6219e8b822ea8b921b4de967a689d23a68e2d19ec1e279481e67818f5e1619ea61609de60b2830201780821089e967a7a3128d0886a32b45ef0b28fe23fe83020008329115c45619e9e79115c5ee78c81e279481e678185760f8845519ec1e279481e6781867a1158582921445717b9e320799e063d7906e3f69dd245f84d61159ea119ec5ee78c81e678183d21cc9e4117bc1e279481e678182e212384c27909ea22f98f623fc917e3f685ee0ff83fa1009dbe79e9e9e19e8b9517bc1e279481e67818f5e15d856a79e82131cb9e61078c1e678182ca17b9e620789e420dd82121b4887e3ef8fda45f8ff221b9e1e2cb9e8e3389e3212f8dc67744ce32cb9e8e21b9e1e08486d221f8fbe3f6917e17b9e620799e060789e420dd845641b9c152cbc86e78782121b4887e3ef8fda45f900a3fc85ee79881e678181e279083760b285c62cb832e0ca9e322cca30d21fc1e279081e678183fa52b9e7921bc5ee79881e279082121b481e678183760b982ca21f9e3212d84ba774886e76f8b967a7a3122e78402142846e0bf486f08486d217b9e620799e060789e420dd886d2e5cc7605184460f2487f17b9e620789e4208486d20799e060dd83d23ef8fda3f7917e460900a409850a1418ce21349dd22e581ae21f9e79338de423589ea121bc3fe06b8fbe141846f6b88fdd084c5ee79881e678181e2790865a0849e3219f9e7a16383fa59d8f51084c5ee79881e2790865a0799e060dd82ca0f49c1e0849e7a3d48fda45f900a21b83a2787813a1349dd1084c1e279081e678183d217b9e6219683760b29c1a70886861a082123ef8fda3f7917e460900a409a40e90b850a76f9e9e350a49233842130789e420799e060f485ee79883760b29c1a708859a1679de67a9916608483023f6917e402a40e90b83a676f9e9e316a49211ba38b2ef8cdd084c1e67819c1a7088211707c1e279081e678183d217b9e6219683760b29ea231983a640391824099c1d3efc5ee79881e678181e279083763d74f5317b9e620799e060789e420dd858e11741530548ad11ffc4aa51687fd078c74207847ff0799e060b284a60ea813a77441e31ff8f528e29dbe0799e067069c22099829679e84160f89e9e78c86a292487fe3d4a38a76f81e217b9e620799e060b2867e0519e7a061858e017809e7a58baa122a4c27878ff20d4a4bd3d4c5ee79881e67818f521638fbd3d4c1e25d787fe3d485ba1969e8e17b9e620799e060b28352787849e774848a1289e327a8813a8ff83a2449d07e45590153eac48a8c29e313d4c1e23ea85ee79882e60799e063d4975d3eac5ee79882e60799e067069c220d483867879e9a2fe834a149803e03980e21568b4a3788c4a3118a7629042132ea8b9e7a59e9e02982128d04f5f0799e060b2845e0be916679e4f53166859e77991267a947ff7a381e217b9e620b981e678182ca3ea83523d79e1e78c849e774813a1ff9e7a3d4866256183a218a900e12891827a8a31f41da3fd1ffc5ee79881e678183867a681e27069c221ff9e9e3688bae8f446030b98de2180a31e0d263d33348cda2d98c7231b8afa0978ad1419cde23ab4fab7a381e20b98faa78c8fbe3d486625d94fab0b98faa9178fbf1d39e793eac6d2078975d3d7c5ee79881e678183521229e1d3d4c1e691d9e0532ccda22eb8bfa31147ff0799e062e786d217b9e620b28352787849e77487fe1229e32318813a0ea901245c8fe20c2a3963d747ff0799e060fa848a78c46d317b9e620799e06166859e7799ea60b9a415115cc663d444277a89dd20ebcc660eb420f0b98551078cfaa787849e774842678c813a3ea9e1e17b9e620799e061159e7a16381e2126820d117c1e678182ca32c420f0f381e678182ca))) (q (q (ReplayFast.packedGroup 6 0x78785ca0d380be141a41a0ca43a311583a279845372f2a459116cbae31144570079e420789e520799e0615a8376141846e3d743a30789e520799e060e88582921a4450e8c0220079e420849e8e0789e520799e060b284567a884ba78c813a499901240391724608fe240e90260e89ea62e98dca0c2800a15144570b28d623c1851240a902245c917e3f8903a45184220c2800a1518b3a10fcb3633d44232c78b2233d43a30079e420799e0614185120d3837e3508d627879e9a7a88bfe0cece9a0bdcbb23114023084801e79081e678180220dd9e627a381e2794865e039c74a79e40230079e420849e8e0789e5219a9e3200884b677480e676f81ae0799e0601c83fe1979e7a0b282f60c08b9e7a7844250042f70079e420849e8e0789e5219a9e3200884b677480e676f81ae04c81e678180720ff84ba7a8865e79e8fde3f8918245c90263df850e0598d428c48d5a21a8c761109e9a2eb8cd5039c2127a381e2794866a78c802212e82e21979e7a196801e79081e67818b967a7a31210080e63f79182409850a79081e678182e22e59e9e10082f62d58b468c4843e0ce8db661840e70079e420799e060849e8e0789e5219a9e320b8865a2e59e9e100865e79e82f62d58b4600884ba0b280e60cea39692c433b79081e6781837e7a6837679881e279485867a98e9a21b40e70079e420799e060849e8e0789e5219a9e320b8865a2e59e9e1008b9e1979e7a0b2830201ea4b1008c2127a381e2794866a78c82e21979e7a196801e79081e678182ca78785ca0d3802277484c67a88be60cb8ff245f91323f680e676f8b960bd9e9e3168b9e1008679039c1e6781834e0789e520b283fe01c8b2e3d7830279885821618b822ea8b9277986d27a940230079e420799e06787834e0789e520849e8e172865e79e866a78c865a0b2818a02f84ea0ca8c823fc8ff645f91823f68f560398f5e14d82f676f807204c83022ca80210bdc2e2051843e0f240e70b881e678183fe91b814676f401f0849e8e0789e520799e060b283a27a985862e98dca007865a19a9e320b8849212284967749e1e7a880be1728be60ce8ff23fd917e4608fda40d8542002830a0c1835291e9e61007c1e279483a27a98dca0799e062e985860849e8e0b29c1a708842278c82f678782de128849e1169ea2774813a0ec901245c8fe240e911a14f854616e85be002801e798830a2cf83ea2f68bde7a7834a7a68cb203980e23a48ea229042f71089e320789e520e89ea637281e678185860849e8e0b285ca14f903e4558ffe405845677484ae7a88c662f982f5115c13a02fa4b60ec44230789e520e89ea637281e678185860849e8e0b2849212284967749e1e7a885ca02f8be614fa37e0ce43a30799e060e884222e08b9e2e49e9e7a68da211587ff10b90ed115c3a210882127a381e279481e67819e3219a87fe774849e7878456172901245c82f1115c2127a381e2794866a0799e060e884222e49e9a2e79e9e0b283a68c283e679e845676f42f32c98b1e0b28ffa40e832e0bc853d1ffc2127a381e27949e3219a87fe7a881e678183a21088b927a68b9e7a782ca062813a13b83b232c90124038e9a45c91827988ffa41d8f0621047ff0e884222c782127a381e279481e678182ca12584a212b9e327879dd219a85ca02f813a0cea40a0ec43a30849e8e0789e520799e060b28c5a2cc845a78785ca21f9ea212584ae1ff9e327749e9e19a80be04e8bbe364833a3fd918240383a2338c3ce334487f3168c663179e327a7842e2ef8526334445b12284a25169e31108c2127a381e279484222f6845a17285be7879e621289ea22f79e9a2ec8e9a1498c45116cbda0849e8e0789e520799e060b2845a7a8849612884ae78c9e1e774866a2f880be04e9e9a0ec8bb2366901245c8ffa0ca835291c8c45116c2127a381e279481e678182ca2f99e1e122849e78c9dd219a813a0ec900e460a31d108c4227a787fe1169ea11ffc2127a381e279481e678182ca12584a212b9e327879dd221f85ca02f901290c8339116c4227a782127a381e279481e678182ca1ff9182403887e78c84921229dd278780be172833a3fe917245384592cbc1e279481e6781856a0d48f5d21fc2ca19a83ea90b48430849e8e0789e5216fa4c278c866a1bf47ff1089e9e0849e8e452845b3c18d4a33d44230849e8e0789e520799e060b284222ef87fe7a6887e79e845a2109e3219a8b2e78784a21279ea2774813a0ec900e460914a3c18d5633d4b2f0849e8e0789e522ef87fe7a6842221f9e7a116884278c866a0799e060b285ca0d6832e3fc8ff645f91823f6900e0c1a4021608f59210c2127a381e279481e678182ca124848a1258c767749e1e7a88cd202f85ca0d68d422108aa33fe8f0645c914e33d487f0849e8e0789e520799e060b2857621f83e278c84921229dd278780be172835a210a49e0c147ff10882127a381e279481e678182ca1ff9e7a197887e0f89e32124848a1259dd2) (ReplayFast.packedGroup 6 0x2bf824e3ed845d5ddc08604557732fc8c4d5dbcb0e1ed8a415daddba7c383727e4576716885b283957634188fc55d7c80a290567718a822a210509332b88bb22e909159ccc0e3ad55572ee8c4952bcb0a08982b9516c80604954333d8824d428d17642854031ec87f5499ceb62fd8a4148cce463ab522f089824942dc0f209350872c286fa8c542f32c482f13fec7b63fe4f9f4218f9d094d19642d424309489f209051872c49185464d43a25198e93f8c9a63f843a726983a5461cd223c651672868a3e3ab51533928c263a951432c48e463c5511b78fa1460d5a0c1442c9828cc4a3b28e8a361835107149875543bc8522b4460b05f82b1181c60628f8609435c22621050cf2a98aaa1ab50bf269a3c9429c5de19b904a418d18a418507b268876e26f50770218185411d196411507334a9055221c8865e097863d0977941bc7b2416d1964358a05415ce523968b7d413c9a68f1503f45790bd40ec0f6093462738e86268c64b238d18b2140dc9ae2b44b231c786ae1ac854e2c850332fe8c49405ce4e3ab5013295896a2c6500f031811d3f5cce61394b3b4218fd5221d77a2218b3a5e2500b3f285de3f0d1764134fb743f8f6345d8fb53d5ce4a3908b7d2f6ca063eb919643548872f68b12391868e5d988865db8f563ab8a1229c8a7655597765de976a2b68afe402845e43d91963f09672500825a08982ba3d886ea3c7500b2c4892225989365df97722148ffb347890d275c22a1bb89d53d5c68e39186525d797625d98b1248b874a1cf8f1659c8ece3d59785371cdc63f049d72978afe096812a0ae48875de8ade3918b122f6922e48c871a2218f163c7976a34c8a7623b8c3a3a948ef3b48ece2df48873918b122f6871a3c58f1e2a98abe3398d2234e97865df977232589522c0884a1ec88ee42d919642988861da876e5dd8a7227549df2698af22774ff326989dd3f8c77e2754fd32eb8cd13efc9a62754fbb4429105154c1f2154412b1aa8249049c1260098129192cc321924fab2fb8bae9194f7f34a8d322df4bdb2f6978a3918b1248b92321a397663ea8f1e3c486ea1d0871637596725d897862c2825a8c58fc2465977a55590f62b88a5e3df8b1a5df892236e8bb21924fab59c8bda5e2868e5d98b0a5de955650082263d88fc246590f63df977e34797725e189462b8845d3dfcf465e14f630968b0a0ad819634e97713d7ceb63d6cbb238a4f5716e86ee15586c214ca2653d4cd063448b7d383c6221774dc746590f5210ca522688841335d10e17790864154cb33938c0729d8c3e3ad4bdb5de8b3b3cb97852cbd1964644b2b30f8dbd2c9c24e16482452c8c3c22df472304588390bcc7220bc48db0968ec62c2822e14c86ee19b90624628fc60ae487f1ed883d21bd18a4614843270824a1b4d0ce4628fb11a3ced6391867b2c4870e3c5464b3918b123098b7e3b48d063c445ef06581d9151c9a6385a33e2df453b4428fd114dca723ab445f2978b190c0c0820c0445729b8af627643a72bc877e27643a33018c0229042f33b58e5e3c542132e28e7230540e792a8dda0158b7d008c2de301a44d007cb662db81fa157400b0789e520799e060b29c1a708801e790802200283ce0f484020ff83fa78c9e9e76f9e7a0b88c762e5868a1a3a4920a89de601e858207b80e608483063f6917e40c8546372a38a7a942137089c1a0079e420799e0600284027a783d278c83fa79e83ce0b88c761a283fe76f8b961a3a4922e08cdd039c01e79081e6781800a1009e9e0df9e9a0f39c2270683d278c83fa79e82e231d868a0ff9dbe2e5868e924801b2eb8cdd002c0220079e420789e520799e060b282f203983a2787800a7a6837e3d78fda45f900a40c8212151801a07b926614d9de5084c0e60079e420799e060029e9a0df8f5e3f791824098fda45f900a0e89e1e00882ca2ce83a678c84ba7a88d5a142400b03981e678182ca117800a2e08bb60c280827a5400b039845e1159e620088212779853a002453778c84b677481ae236400b0789e520799e060b285ee151800a0c28baa2e99e967a98e9a14d45ef0789e523708dca9189ea514ec0e614e9e7a008943240e42130079e420bc80e61178f5e14083a278784567988bfa00882127a381e279481e678182ca01e81ee8e5830a7a78b1e2c88b262e985467a9903e3a691563119152362a47e7a8445f039853a79e802259d44570849e8e0079e4214e9e7a03980220789e520799e0616f8376115845d14fd10a3ee453b03980220079e420849e8e0789e520799e061d29e6216f83763d784573f68fde45f918241c905a409864a1bf40e70789e520799e0615a9e6215d80e50e8c01e79081e6781834e0789e520849e8e17280220b28f5e3f6917e3fc90320ca801614e42f3008801e79082127a381e279481e678182ca0e89dd20bc9e1e13484b67a89e3231983a640391824098d6214442f3172834e141902a45c82f217b43a30079e420849e8e0789e520799e060b283a2)) (q (ReplayFast.packedGroup 6 0x89861a22180f20938fae8d8a3de62ca37e613567759d8885922c2066176487921a4ae922959663f991a50f98c603d96aa089a4cf8df985d3d7c6523978f5e48c648b921a4ae93b8a1629ea48a3d18f3a2b695a26349936259868e2c696b651290f68d882529339871943cf2e8f795a61a3958561ed8d23cb98d561cc2268d0a50e61c987a09694ae1baa505943e3de627a50b1c6a50734e8f1d93be48692ba48a3d18f3a9238ada6349936259868e2c6a4ee5ad98b243d988e8d8a3dd940cbee23b51d71528059474d1d64748e461a395868f795821c5a4ff194a4fb3c58f1e48c8eb63b48ece93dcbee2ec8b7d93cc2068dd824603d98d193bc71639786523ad8eae3c58bb293acece38a64c3186a4c222164e31bb825a43da36277464879218a76938a4e76468f3e64564e39218a76923cf4a92364df5ac988a62b825a1bb94ad511d44a3d09445421cfae2a0a36242164db0268321935cbbe92ccc6a2df648792ba48692c991a4a1928a3d28f3a64b99363918eb630b8c3a23b871a3c564b33d18f3e3ca9272565926e50f99166478e461a396aa3ad98a60898c2e30e825a221a4b203c98821bb862a8c89dd1934c0f2190845d933c2261c58e5e0bc8f1e62c825a0ad819634e98f58f5c02a8f564cb3b586ad8f5cafa05da3d52a3c1962a388f5931c25a0ad425707482b605682560ac64c303c845e46282265a564bf0f086b192ec1960ad64b72be8ad192cc71623b8f158f1c25a8f164af92b959229798fd92bca522929595921e4863d28f3e64664879219916923cf4664b6487922861a19488869219675922d90a3d198fd921e48662395a2646822a03c8ada25c845d921cf462ba9882617959608a8e0608180f25de647f03c918959dd67650e647b4278fed91dc0f22b8918959dd3ae50f944a50994222b68206381967542bc7ce290488f26f90ae2234a973b18a9591ccc921da88d58f8e3e20ad646f2d68e1d919cdd638764638ed82b1917c7b6243645b3478f111e7c09e1e764532f287a5913c1960af64471e98bc223463431eca3418cac97e8ca643b3718b1990bce463c464171538de9903c852247640b2f4a435900c95e2c663ff2708c2243e8b198f8c9fe23c63df1bb825a7744a8f2a382b58f4c7b626563cb28d891d8f1c6f652b63b702787a18ebcde663a639708981960919ea73d89ea58e4c7b2065a3927a9577b5de89c18e4d0a21fd637f081977a8ddcaea0818e06270635b50c9ea58d5cac6235478b29b8e161e28fbd8d0c196455632f3b58f158c9cf163c486ea33982c223da31f40f8fcd8c5c20621063135d988391b4c6d2090630f21588c58c2c14206163072dfa1472178d0a2435e9b05d9e997a9cfca42e91557a8d0563c45e9f08a86220935e9b21688c97a5c22a18c824d7a3c7b223c5e63024879d794cbbe334515b08d9159434d0f68d882b542bd0ae4345e432f287a138bc8522434e2338b8b4a3885e338c0846e1465e1f2a388f1781ce5e3c557832ed87a15dec6d2091576728d8eb5465c7b620b518b18a9779460d17245fc12245dc08a02489d945cc23645ac0d229051631e48fbd457cbbe2f08ea628d882d456c23201645473848545455cb025e040e70b980e5451c3f68dd513716b97653fec9823fe50132bf90110c0cbaa0c04e0b2e18e0944bc2e245a51170d8a3553c2c3728d645430b2a3950afcb0a0af432b0b383290b5c2d615043330b383310cbc2ce0cb43ab0b483a90ecc2d20ec47731d687711ddc75a1dd477b1d687790bfc2ca0bf430b0b2830923ccb0223c49c326889c126fc9a226f42c72c282c50adcb0a0ad42c32c282c12c1cb063c248fb2c088f923dcb0223d43070b283050bec2ca0be4f6f45c8f6d439d182439508f460908d3f7d1823f75113460913542bd15e42b4f9b4578f99437d176437504345d9041373d18a37350e346290e142ad18a42a4a974658a95420d08245650f3420912d427d0824274f8f43c8f8d3dcd0f23dc507f455907d417d1564174fa74558fa52cfd17e2cf4f4f45f8f4d43ad17e4514f8b45f8f89373d1623734b3f4448b3d439d1162cf4a974398a95438d0ea2a54a074388a05437d0de28150db4368a05779cbe20cdc2ce0cd5dd308b82bb2c282b976fca5e2c6cafe2c65c23012855d3f8ca6e2bc8fe1154c2e615444572698455180cc02180431b01f83190ebc2d20eb5c1f0b9a3ad706cb128cb48632c38861705c2e68c9431f0b6831d1e6c75e1e647a71d787a537ac9ae37a468b0b8868907fc9b207f434b0b78349279c9a627949db26989d9278c9a627848671d988651e7c75e1e747a31d787a1244cb0e24447cf1d887cd0f2c2e20f249172c38915243cb0e243491b2c38919247cb0e2474f232c48f213c4cb123c44f1b2c48f196b8c1e6781455f0b9855d158c2e6158455b0b98559155c2e615558eb0b9a3053c5cb123c54f1f2c48f1d2e5c2e22e5578b0b8a3915e1c7ba29057830ad8a8e23c577f00f821d5dec22a117ca5e) (ReplayFast.packedGroup 6 0x2418995561d6523d2965d189c626561a3dd210c20621064f32b18f1941bc22a08996bd2c0cb0241b64e73488dad937c0ea20c462708b8625560c20656064cf14c86ee1b0a265561c53a41442c756182c5223cae61db888d189c6ee18948432ba884104ac22e04a9dd1630c7b263064c37d683e686859b737f8dfa66d64af92b9ade3cd9ac192bcf263d09ac5921e486930a4ae86284127c564c30f483fe0fe9f2192bc3e20f99f41921e48682f9ee20fba091921e4867b78406827648f0f484020fea1d5922c3e20faa225921c3da0f59eed901c3d20ff9f355dfc0265df634302899332f38321641c02a012821d435cada43558ff0608485638c22604a94ad633c98236e58cb03d845d630c0f68e558a320788022904bf32fd8bf229058972f1846a0c8588b68f972e1be9bc938dce3638e9a4d61fc15e7e5587b37698e9463d18e3bf55832ba958161dc3b61ac585b3808dfe59058539019025613c7b6260883d612c26693256b31e3821a1154cb31948cb15a9cdc693b56a329d8c3e20b558308a8e06560559f1aaa3dd566c54e38a55931c48755405c652405558f18c99153e8cc763e8558b923a4e5561e31e23e558318888413edc24a3eda4ed54dc97e36d54473d8824550ec71244154330918b26093942715b866d508c64242d53db4118fad4ebcd26467c97e2455193033977545ed8ea15682b2012802e061505b1d98ad13eccfb245e48eb46495a11f5c7d623a905a45ed91a6478f26645505b1f588ea3eccfb264d8f3664b4fb33d08f2e64c47d723aa4861f58f5f39787163d78e866444f5f39787163d78e866494f5f39787163d78e873488f1d1f5c7d656595a23d0959d1f5c7d65aa96b63d096b11f5e4ae2c282264f6919e63f943e646988263199162688aea18c8e3a03d8dfa0938fae3ec853e4168c2245e89be1f58e85467d3da089a4ae467990a50e9906630987e2b89421467c2262b6919e51191d24eb98d2623992e508c96a03d863211753af4eb896a3d098cd4f6c22692b93da63f991a62099162ba863237ea48a21053db4f6990a3d099054f6cb12467944647493da62c988e8f7a36243da4ee257894663898f62148ff94f6c22622180f24f6864218a98894f6c24e3d08fae8d8a4dd4ebe4ee43da3623d0a4dd474c70e3489c19467d9263d7cf4264848eb92ba48623a959256595a24eb959a54d8f5e464cf2e5694f5f2b68e461a395860968ec63d7a50e474958229d87165628f1e25a90123398d1e43d958e09487b206588f93d7cb122b68afe2688fc68d890e243d884693b9012251958a3fe958d23acf5e5098f5e4678226921a4ae3d788ea4f6919250c943d464c2262b694225a9919261296a240490f643e90fe8d88c223d8a3c693c984d612c22664d98d603da37e61b56a7194969d5a8cf2e63453db509919e08993da50c8ada508987a25a901293096a523acf5e92188ea1948e4e30199123938652301942123acf5e23a94275aa96b63cb96b923acf5e23a919f64298fe3cb990d23ac2262c28a763d7a4ae92189a24f696a2644991a620991e30f8aea3b08e3e1be984a50998a63018eaa8f1825a28d8dee3f18fca14e8c2243890de46789be2c1876a23a882e26098ed612d91a2ba822692b985226098ee06582c23f18c228dd985d5a8c22629da4862b6942230f984a24898525098c063aa8a3637b882e1da89be432a3625a8a3c68f79891614cc3e29d86de09998523018eaa2888a2e28d8e4a37b882e20f875e2f2809203aa4365de8afa08082b22278ad2616a345614cc3e29d873e1d48dba36f8c6a4578cde6148ea64548a36390882e20f875e1e18b7e616c042045585338a8dd637686ad612cada930a4ee5a9d0f68d896968f7969e5a8d8b63cb98b15a7c6de51056976238f2e6245443149942b1c28755508d92a3cb99254f6d43e464d44a3cb944d3d7e4ae9218e4646487163c78f5e4f68d225ab53db3918f1e4f68d2264053db0898e463c7868e4f69432508896a2519429508d42293b543364698c603da4cd508c2263c790f643e90fe8d88c223d8a4f2508825a0ad81966188d1e616542b6328d1e62f5423094a36262598aa8d08d1e62753db34894413d7ce461c58f163b38a763d7519392ba48646494225a996b64f696965a7822a03da37e5a454231a3942264298fe50e98c261f98a22b8942a8f75423089942250c988e61d80f68df984950cc2261a38e4650c96a28f78fc63f28c223d8a4f2617896a614543308994328f78fc63f2a3623088f6243da4f2617a4ef2b68b1961ccd1e24356a3625896a62956772b6901150cd89662c98a62ba901243da362094987150ae36243d9011509c22693ba511508c68e512942650aa3de3f18c228dd9421464ce4692b967646494325aa96ae2b68c06930873e2518f1e34796a1464ce4664298fe6408ae2301a4c21cf9192945cd1e3c754330899432944d88e612888603ca37d50cc2261a38e4693b8c0662aa3de2218fca03c862a50c64ef)))) (q (q (q (ReplayFast.packedGroup 6 0x4ab875e00d8e4e19493823ca93861c58f163c7860e2a98a1a3ab8e2a276828e1d5831e96566cb2dfa6be9b2937971dc2662b45c6f7199c761639c6d9b7ccd21b18c9a875659714784a249c924e18182ee4b2853296566cb1a393863ca93819afcf4a3cf938144bc4020fa841a882a1b27db814644b65fb97e8cce31b8f11465c98246558bf27487a550dcbee31e8b7d50bcb0e50b943663b893e6315437251896a62f542f2c3943e50d893650b5cfb9b2a6be73e83fa72166bf0f5a6bd9b2dd2e72383e273a66bb1c28b9599dcb1299da6de6108f4260b5d6f72e9d2d750c02600e818574ce6ba74c83fa1059d4174cdc8e1029cc11b5c09e2f086d572cdcb275b83fa74c5cb79b29cb59b9cd1a3438b7d9b8d4a61bb948d9b7cb129b6e67661166d76f39be69b4cf2e6fa66cf0b982e21ad5b8f2c38b1253c9b8e25a9b09323cc8e2df660f02fa60d3c2c2ce3c2669f0338115709dc269a766cb74d83fa75e66c794b8c159b0c2e20f28b6a01666bf0f49cad9aedd9274b840272b66b72eea4d99acdd1e1039d65713e6b27109c4e0fe9c319ace6b2723840672b66b30ff841274b66af09694ad9aacbba9a9c08e0c866a343a911d9a1cfea3dc810162ec88262e5d6323994e52adcab62ac987572edc0e0de9cad709dd62709837a72e5d630dfa68574ecbfe0d25c073cb95f56fddc066fd9c8e0e09c016fdc38e0dd9bf5701dd1e727837a7015cd7209811d734dcd67479cd20db9d39738d3aa3cd9381735dce273583667585ce30d7839273843472d78346016669f7239c020e29d399a6cbfa0d2669703380c61385c7f71f9d1e72383527345c7f9a59c7e0dd9cd59a5c35e0d39c9d451cb9a45166932fea68f03383499a2cc620ea66870e59bf59a0ceae311667f3178cad99edcae74b834e7375da772b8ef27305d9f7699d9e3ba9d91769cef23bb9da599de6763cb8f26609667760f8f3660a6673147875599bd8263cb984199ae49e436666702ea649998c0ba0cd665f31983a9996cb0e22d898d94ccb923568bde94c82fd995cd5a994cbde30650db02fa649373cdce436664f2fb8b0e2c48c6a3628d3d992cbe60cc66473cd9bd193bca4a93b66435a3967e3cb968998fd41e5038f2e506663b0cca637306a63343c900598bc0c6069662b01c82f9176c592166a119175c5da28085d5989ca7604863bf01d87728ef8161988c06a8c0661f8e78cad986c0728c06617204a3ed984c0be2f8a60f143a41a0cc660b2c78b3232b4f774278f7580fe60a80f85a6835660b15e85767ff66071ec893623c6603166856e82d65ff97f859a15ba0dd97fe0fa160a25d97ecc6a3334d1734587c224365f72bc885225f8cbe1e488c597cc81a2ed80921e9488f293888d97bcbae2ef8ea597ac9ea27f8b1a37182b9979cafa06082b1855df4282f841a889607b0248bb620687a1799c43a9615e0b799a0f6822836a7825e6779983520e09e21799de660d5a155785de160df83660e59ded785e07a0e2835a785607b81e9df57c1c4120d69f05978e0d21049f59866e19a874a10e0f4a221866e19a0f583fa82a619b83283e28665efb7bea10e7e483fe8885efb9789f520fe9ef9978c412101a0c9977c7d21dc65db976a10a0f99f8d976c3ee0f89ef57cbe1ce7cb841282965af976a5ae7c883ea7bb65af0fda5ad976df9684483e687565d797583ee104a0ad975df320f89efd974c35a0d9a0bd973cd8a11665cb863a0c20f8a215847e5ca973a11e102a101973c3fa100a2c1972e0c288c841688565c72f183218ffca4a8ff65c3077a5bf3e7910d5a9ca4a5a965bb195875596dd45213d978d96ce10a7e383fe88765af106a09d96ac09a8e965a765a86ee5b665a382ca1320f7a0d1967df0284c840e834607b0dca079825e09696783ea0f99f65967e0de0fd9ee5825e1aa825841a7c6659b966a59e88083d2837659f0f783ea82d659b86aa182100a095965c61e8356593964a59683885a27fe6597167859a8126593898a03e16ca0d58a1e5928a18e7689665933a08e72898658f9639ee60f49f39963c3e60f6a0b5962df1a86083fe82565872f1a3f123dc8f6960ca7e2c6657f3c68f1e39688ed95ec98e36f890636b657702889e595cc0a202a89d995bcaf63ef656b1ba8ce6706585795a8c9a325985595ad99a3279869679d9e63cb99e1959cd1a36e4a873f3903e3f28b0a06587b24378a8623c6563376a55f2ef8e1d956c20270465573cf99c5378c5563798de23c5584b1569849954ce1e2f289d92aacaa62aa86b1953cf266745c133488f1e3c68a163968aa62768ff22f288ed2f6dc122f6654b26689960e9ca6e0e965473cf99cd950c09602789d98ebc6b28eb86a5415d0563c75897026989594fc8ee41ccf1641c8f19632c96a632653b2608d1e36e65372d2855519eced619e6533306a52f43c8fed94acf363d0966d236c6c223665275d8866d948cf2e59a647b91e8771947c3fe106a035946d5d614c95f1944cf7244a650f) (ReplayFast.packedGroup 6 0x2f0a43562fc06a2e78305029c0a662f68a34209005790c9da7908ff1a27c0a28e9689b4449149a25cdc69ab68930fea531a23c362999688b062a335a21c2e60b886a5a20c0da0d25b772f08bbe3ef5b0f2d58cd16bedafa25989366dd5afb6c389426be687f31d8689a1ed8de23568773249e460fd840e8616873089a3220ad57635d88671a1bc0c6016686b089822e575476f54094c21db94d9911e446232479f22a879da19cb4e01641df25a81dda18c7922795177096a14d050c14221940af1e39176950a57202b685f2878ad1a16e5f223364575aca4569c953bb2b18aa691987924ee6857331818223468532b18aa63f8877e91993bb2ef88c54eccfe21df8e1e2ec882d24ec93a252896e57e493b4ec893a4ee684f581962a24f93c5a12c22621068470948a8da10ce0266b59b73488d3a6e150b342c99b6673631f065884a8c7443710da789a0fc3ce8c246e31b882b1a0ecbc21e650b366d8e026eb466f165857219b488b258815e42c8889a0acd26245631f0b0a31ea0a68371ac8c8b3228865a0ce3462b4682f8b288827e3682b24c88f1a05ca223c4442b882842a86c59bba0599ba67648171d8881542cc1d63e790b19cace5e1ca8e85222c9620578c9e22249f72c2884a06589329ca82b627d90e23f1635b1eca359310cbae31068232a9a821774c22604a9dd215e9009a09d09a1dd68232b382b1a07c09a9e1646f2d0a46d915d15a915681b8a985a683f603f80fa0e68958582813681766e8e026ee68130e88349a03cb4e2d78c458dacb428da4b632d48b62311680b1c68e8555ad56a03e93bd902c0aa9026807028831da00c82631467ff028a5c59fecb462d28ee19fdc1f215764632bd89e642fa79a91867f38bfa2520fea1319fbcc9e13fa7eb0579f55915c7be91567e75e28ad19f8cc760f267df0b682e211c67db1b98cd99f5e7d61bd86ee69367d76b186fa67b67d3628899d5e0c80e5e067cf0998ed61ac67cb31d8ccd9f1c0a208767c32858a1a18367bf3758ee19b8cb462d98e1d51ee6e21bd86fa51e67bb0318115781c71678167b751985025e74233181861608c855d9ecc33e18567af10aa78992ec22692e67ab15aa0459e9ce5e3c767a32838ad19e7cb125e281462b48ed20f2679b2ef8bc2279679756d86c257948632c288619e4d5f218995c19e3c3b68eb678b05181859e1cbce0c767831b099ed9dfcaf69cdd0be9cd5ea33479ea1567d59e60a677b3f28f6250867771f1891d567d59e50867732bd8ad19dbcb0e1eda4559dac3b613765532bda552413653b05384e97a8cffa94e8ac62178c367a867671c39c199d8d4a250897cd9d7da0603d94899c0c9829c0675b062a72d9d5c52a1d5675332e8b7d9d3d4a60659aa59d2cca205788892a5c9822a563d320ea3d220d6747033811d9d0c6a617a84dd9cfc91624787b626757df50480f65f759bb37e8dfe66e673b1b1a2c19cde3ee279542716494259ccc94e52e672f089820208f82559cac84a06582b68c788f19c9c21608680599c8cc9e3289acd89be0ce922a19d878e1f28bf83e284c47271c98ed661dc2661b89875199e26e878a27e199a2c189be26e875865e86a626f19a866289b671f1d889aa2904f23128849a3c8671b123848a18565a3968a71a10083d287c671b89483ea868623b7d689ba7b16193864840e0f6a1e5864e23a0fda1919c5cb462d58c4d9c4ded67af84027b146130b982de18462c728889ae15786118aee21a88b89ba80c605b816a2ba26ea2c59c3c83e20c8bb690d54e303180860474113258895a24b94e1043c10e00081112a5cd2691748630968a95067c19e218670b487922201667070ef83b60616703349a3313f5c18a3f565330dfa531984c366984484338188418dfca528df542329a9421457cbae45743470b783459bfc08a04563ff2b6a3fd176c5a2176648b0f4a4897a5ca6a7a558bf2f298bd973cbee97366fb023a3a57a6cafa7a66377294a3753fecb123fe43030b283018e3c2e68e349c30818a5e2b689c2432a6f78d894ad9bcce5a39488ee3d48f19915c9a691565db8a79f6e220a2918b6e2da8bf88827e764cb29ca56d822c6de099870e9325e230d29115775e592815856a80251177859dd6445a08a0de9e217cbe5da7cb66ef14795919bac0f211766cb0baa5ae105a5d51a5c6962b46597913a1be100a185913c3d20faa20d853c6f69135e477cf9f7a0f79f1d775de16791a0ca0d5a14d5a8c75e1d896a14aee5963ce8f462dfa6be4ae536729c8af6276531f29c89d94aecb7e9b293aa4e68b1226a80561d88e461a38a421578a7229d8036011811a015821e48891c24ae936647f931e08989722b6820603da3fe775857211766cb2df80560118a1a28f823a9b2939a19493aa2df875e015a32e3c58f1e9ba855e2a98606276828e12887559bad39a38a865248c66cb015804608e87164ea56a75a982b9965cb7e9b292f696592ca4ab93822369211965cb7e015a6ca15792f69af937a)) (q (ReplayFast.packedGroup 6 0x5996517251a3620949e1e3c1a515a4ae9263d18f3a59b69275978f2e5986923a488f463ce897293b9bc9a48e91e6ee96766c9691f2b88f2e4049b29a46e33612ba3e1a45c6b22b484921258a1e2476913a448f463ce9ba5a44db9a3cb9b95a43e90e3d18f3a54b690f5478f2e54866d3a438f469b4690f6f98f3a6fc6777214a775a42dba23cb9b9da41d52a3cb9525a40cae22b69bc1a3cc0f2a3c51d729c89dd456c17605f915a185860e0cf91d5a3fde5223568fb339a3e1a3dc0fe46268f318a824d900c2264438f9e43f8f6243da362900824da17c6525105e1f094a36206582c20af89fe787660708982c136ccd269818ac625f8e2e34587628d18cbe2318bb636c66072c3885225fa85e38b4b231c7a6062c868eb30da8e9a3bc09a10d68eb30a8b7d416c9aa4166843a109b7da39daa206594a1a38d1fa9319631a37d2029319635a36c8d6233885226661df8bfa1de0f7a22da35cbca23568d321489151b8c2661b850979d8a5e53e9cfa642549bf2b689bda33c9722519a25a32c18a06593ae68b519f062885246764c72698b0e214897e345a4c543bcb0e43b68c71e589d9a30c18a4eb68bf2c3885225f8d168ca8cbe32d9035a2ec25a8f782b6062819668c93af21493ada0ac85225e9e959e4c8b6228890d9d8cafa2b2827623566070d084e9960d08e448656b1258f19945c9462a36507065a4d32a389fe23e64039cb8245332cafa0608cca1218bd223563e3214897a91753bb096a3de573a4ba68948f33f3a36240f90f696088f138ccb0e345903529fc61a48b463f0e994c5189cf363d28f4229686265479bee597822618f9ace9d98ce646f8d3a6e5463f1898f4a3d0965e3cd9bee5478a5a0968a7e6e58e328d890f618f9b622a1cade900463f3d08f4a1898f366fb965e547825a29f9b9638c8fca3d882262968a866c980f618f4e338f7a6ae69586ea397a50518fc63e0934a87214897a34ea45d29fc2263d28f42296894606582b63f28fce8d88f6240f90f693b8b1a6ee8a7e2b7a6066d89b260e9820248b863f18f99d9189cf363d086268f8952e59b822638c9ba62a19b722b7895e4ee4a872c38f423cd93aa4e982662be885225f8d168519b3625a8a863d890fe93b9bca269a4c797da831851c97e2148d162c387b6851903632f87828ca50372dfa34640d4e3325182263d08f3638c8a824ee63e3474862546fc94606591be2c590f60ad9ea32a08b1946fc1968d882520b0a56a2a346273cd8f421898ade46f952e59b895e08993b946fcade29691be7a853b339787163c751bf2b7825a46f895e2c690f68d882528f793b2212a327065a3e146fcade46f91c28c9894e24a94c23fe94ed8c9cb1a43da3629caa3de5225ea352895f2257822693497cd4ecd3b2089a86a58c8e5e1c5a5154ecc2b60ae818a1baa72a68b8d1e3a18f1a28d8ac62474ffb3479ea23fe874293c46273cd8f42296862654b966e92b9b72089825a4ec8e326e9885225f9e966cd80f68c98fca8d6c2b6062a8298c9cf62093863e67a5e972be9e9538cc2263cd8f420658e320ad5e971df83a60a288c94eccf363d0966e089952e6f28ada4ec93bb93498454eccf363d0894625a9ba66cd8e6f2148a9538ccfca3d88a875089845189e72a18948e30ad8a8e2a0825243d9dbd189c8e23d08a866a39a1a18999992a1cf42399a45a2a1a8c668b4a873d08e66916a792a1a8a5a9d8819639b8a1628d8e3239493b24ee9a0667e8a8693153bb06593ba57c9a7603d87b27a99e954ecc9864ec53bb18995c2399863227582029544e6f3d0a86a399a45a9e4a7620658a5a4eea32668195d667e80f609682b6a1c8e6e2a1632739981964ee8f42296a8ba57c863269d80f68d653bb2bd877e0e989863f8828a23293ba211a325a2ec196296a3de23dcfce8d8903e43d88f6a2ccce61c68f1d9e4e8b29e4645b61c8a36916679329694ee6a8963225a825a6c183a668b86ee18c820204a645b9e4a459a2cc9469d8e8c252248e39ca88e168fc19638ec2b62c5cfce8d8903e43d88f5238cf42a1a88e25369a8e5889a1a8f78fca3d894225ff48e33d0a86a238948a5759a3e2b68b1693497b92c5c94625a9a2ea2c9a05238cf42a1aa7623afa8ca28d9872a2f8e3a3d08a5a2c588e2a2e68cb3d08e66a32a8be9e4c97e9e468bfa2f8632a3394a26ac8ada9ba97cda33c25a8f786ee5a98fca5408f625089819a32cebe38e8f422968e662488b16238a792a2ee8ba58c67932b18d1e3458ffa3c7874236d8dba32f8c4d238cb0a25194a2540825a8f789a23f18fca43788e243867633d0a86aa30a8ca28d9872a3189469d8a791a32cd223c468c766b86266a868c351c862652868bf57c86eea2d5873214897e61c676318c8a5a9d895026ac8196096a87203c98199d8e4ee43d90fe8d88f628f7a761a2ed4ee6a8a3de3f28f62508980da2dd5f24f3964258c825a25196a5a2cc8523fe50d708190d5a2bc54a07f68ab2fc8c459bce6f23c568a7) (ReplayFast.packedGroup 6 0x25c86361ab8bda56647c3a21889e18f99520998f3a4e398368d186361ab89da56647931b78706a21a90e29782260998afa61080f61e487c2a488d366f247c34ea80f625a86523938a5e08989a629c90163ad8e163848c0e8e4a9122c388522b494368d187c2611891e18da6ea06293691e4e90e61080f61b78706a218a5e08982662be8f3a471a9122c388521e4a9226ee8d3743f820651147934e3865239387062698a722b490163ad8eda385943660d812618d9e5e3c19e6d04ac89ea438a5e089863e654879204a9a666fb862225c8fb62f6ca5e08983a6a0a8202a44824a0658fae3d8a36243f8bda0ad412b29782263ce9a561888e3e1be89da6ee8206092812a3eb8a922cba5162c1a8faa4449db29782260e9a82a080a912092a5163eb4793189889e9b4a90e1b78a5e089863e65482662be984225a80f642193a64ea9a666fb86227a795a66328faea448a822b6a3622c38852a1c9bca52b818a2698a721ba8ad23b78eda1f189da0a2a3ae0ef83b69c9a8fe9dda4ca34d87924ae49db2be82b222a89d91f1c91200287c645f508703d8a5e0898f3a69586227a7908663258436c98f3a6cd4fb76f282063ed515b45696a30a383a52f6ca8276f489f18f82662be86261b7889ea1786262be826618f86de2278bda53cca7626196a230f870a149a88636e8dbe3468d0e32f8b7e8d18e4253bc6ae3768ea5456c26626183a65ac9e960858ac69b391592f6cafa099863e1b799522f68db31c28526a218db12f6c6de2f651c71ec8936297822603d819694595a68e588f23e4a72d2f6c70a510861a0498bda54b9b365699ba52f6ca5e08991c653c8e3e1be8bda53b80f66329e722a09dd12f6ca5e0898b0a1ec95a650680fe2f69e9d569ca5e08980f663281964da54f32978226522a8ca9d798ca4daca82a1c51c729782265309a065f99b0603ca5163eb9e9d227ca5e089a9066fc9396149944236c861aa4289469458fae43d922e093a4ee08080f66f083a66cb463f1898f46227863e4da91c518fc89e0bc863e3d19952189936a1a39bb65609a514dad1d2227c63e3cb8ae23d182662be8626227966259a96461b78a4a4f4936aa1795d94dad202481822e4da96122618c3e85196362518b1a43da3620948a8e4dbcce61498db94dac22e480915658d852636c489f18f8f2e3d19952089889e6ef88424c8c63660e489f18f8f2e65482662be86de4c882262b888424db936a54198ca6c5a1466e089469ba981d18fcf46189863e22791d2471c68e596489f18f8f2e2b88f4665482662be8626598966a4819202a3786de4f48946227828a0868216456a95e58495da08b9155456ca722618c3e1dfa959455c9460658a5640487b243d88f20949155227ca721b7920248189a60998afa0aca5e6475931e5698e1622a88be22786ca75e9b8ea0c463f2698f460998afa0898a5e18f8b123b58ad221486261a391d29d9951a6e48ce646f463f47182263cb8ae23d199520998afa18986de1c1a88618f828a456a90e6fa939229c8e4e40589d260e86369ba892225a9e9a2329b2a2aba455456c706a218f2e2b8a95ea4193a2610a4c618da6ea2519ba118fc6de3cb8f460998afa0aca5e605fa86218f9bea4e4915918fc3a61c1a88608989a626d8f2e4c894f229c8e4e19491d64c78eb6385875e22a88be2278c2618fa83153ccf2e2b8a9066cc984225aa6e94c8c61a51051c729782263cb8ae23d199521899c7a08091c6a439a5a188824a3d890fea479dbea0a89466e651c718999520899c7a085828a08086de2978f2e2b882662be9da629c94f22b1a97a0928f6243f9dbe24888ca7a5875e2748792454a34647190124c854f30808a5e089a6cea5e824a3d890fe76f94f21c286ad53cd8ea92a8b723f8a4c6a1494c624d94f1a14d0122519b09769c226a5d870a261a8523f8a4aa1ab5c7b1b789a626d8f2e2b88f460998afa0aca5e60e9817ea18a97629c91d64c78e161d788aa22f889e18f8ad271ea90e696a9726ca5c7ba5e9b8e8d182e6a21873e80f5b8f3098e4a3ad875236f463f769863e71e85a675e463f18f9b8da5ec62218d97bda5dcf2e2b8a9066cc9a62a5cc96a03d8622117696f1a39665a5acbce38a696711fa43e11c69631039eeda57ca721c1865239390161d58eb62748da236a88cda56c82e7a68815a55d3ce25a960da54c05600d821da53c1f29f1694b50280f65f569472ee8315a50cc2e3ad68ff274a8fda4fcbbe38a686364ca8620c85fc71d9875e235515b1b7870aa218652393915953adb9225c94e97addeb60709fc55f8d41603d97e118fc94624d863e541656b26c89ae156595309986de6548ed60bc868e1c386b295aa5b9a4ed51a3d19525654d9525718f2e57059531899952677e47667a8f4667764773ce8f2e67659531b782662be99e61c28526510a8861868db2a17a93a66c947667a97ae654894691d693b29782263cb947266b97aa94580f23eb824da4dcf3aa4ccf2e597692f59a8f2e))) (q (q (ReplayFast.packedGroup 6 0x3d1932263247876cd8f466ca427309c82621e196462b6862659a87c659b8796404961232c881757688da57147973b18ada29289a2189966a2be90f643ea3622188c2221ba3de21195da149871219487561ae82965718e0626fa4723bf4787297822609c82621f187861e58cb2a2ea36243d87f22518e6e32c9a326e988da66c479709c82621f1825a1898b0a6fc9bc6a408ec626887963f1a36243890f621187f225188151e5ce6e45f47872978786214897e1e58fc68d88c2243d87f225a9b366c5a37666047f393b8b1a2b89bc91e5c226096a3591e1ca5e1e1a3621fc90f62b8a85276f4787089825a50e82b63d8819643f9b0a59d9b8109cc2621f1862609c966a481920250b8a72584966e5718a5625a8ae2236901257690fe1948e4e40590a23ad8e123858c0e309957e2df80fa342940258d427309887c61898a5e09c8226261942ea0a939e45f86aa1df427308989a604a8afa18987861e5885225f8d1697d8d0a23c8fc63f2886e3d88a7e3b890ee09c8276475931e2348dee1d78c922df92be4e986c22b88ec63bf48f3096a8c20ad479729787968d890f61fc8ae2a148b191fcdb364219ba51e5c22609682b60659b0a6e999b225a80f62b8845e18d98111e1c2260969bf26cc8ae24559012a4290f6214897e8d8a35919bc6f60968196251a14e97a88f1098c7f23cb87c61bd8eca04a8262a4d8786590866e32c95d6a1aa3de38fa8b62cea3e24688ce62c1466f2b686f63b2825a583a95619b90125a9963243d8a028d88b2e2c18db20af47873cb826247e91fea4d87f21f186f604a942e29c960ea5595c219b9632214897e345a5f63428b7e3848e4247590163ab8552946873e89d466f295825a421a14d098c7c6098a3c63f28f623f1906229782263cb86f63b28f3a096a47650c80f260d42631f187f2098879629d8c3e1e1898630fa3c63f28f623f190622978f2e27e89466df866e66b49fb8d890f63cba4ee6df81964db8b151e5c7c61fc82628f1a36243d8fca3d88fc64188a5e0898f2e1bd8eca096879625a80f693b943267047978f18fca3d88fc64189b1265f866f29786f63b2825a08189c219b922d098e3c63f28f623cb812a2be89a650b89fa214897e345a5f64da8d0a29f8ee243b826209c82764c788d21d78796331a5c62df83ca4c6928625a9f2d29fca722978e1239091d63ab820229f4d0b25f8cb6342852636d49fb8f18fca3d88fc64188a5e0898f2e1bd8eca09689fa03d9086093824650999ad27ed42e3f28f6229782263cb90b665f49df29590851fccf2e1f186f63b2825a1898b0a9b4a92e4e58226297a3c63f18fca8d88f6243d87f26cb89861df9bc2a4089a293b90e22518846205ca96a42477f1df96b20e98a6e7a68202085881693782451fccb3a468a36243d8fca3d890a22978226189a6d23cb8afa25a80f6404824e091a90208089a6421a90a25fa5f61fc919609ea46643b47f327789e6284876a38b87f233989fa2c1519797d897e6788e1e164856e376a269421c96a06590851f1c12a18987c66b6919669e9ade29d95f63d19ad230f942e6ad944693b89461e19aa5511d0fa308a37665c519704a87c657d91966b48f466b7519703d896a297822604a86266b69ade2b8901245590fa6a98c22465959a6ad51972be936aa30a4011f1c12a3cb95f23cb8f3a04a9ace04a8f3a3cb87c6089962e5118cb230f8a763cb9ab267e86fa5d990f693b89466a887878cd919661387869ee57673cba36294582c2a229aa1511d42e6b347c729782263ce812a1f1976669b94466ab80f693b90fe3d8824608199655d9cf2e0899a766ac896a03d8ada4559aa225f93af04980091f1cf2e3ce812a6b38a5e0898f2e04a9a7665b80f61f190122a093ae3f28f6209386365f353af0ad818a4eba8e51f1c12a3cb962e69d80f625a8a7229782262be90f643f910e8d8a5163d88f9e6a8824e091885225f87c64daa75958bcf2e04a86266b555a725c896a6ca559b65ca3766b755933768e2953cc9722519a99511c97225a9a6d42dd7e618d90b550ec25a0898a5e0ad81966c29b8203d824608199b150dca125d9542f29c898630f877e0e9883620b80d29bf536b25f88522698afa0a3827a0a591d643b88d232da7bd471c65256451bf194943945fd17e6e8a3c658b519f57b915a0898a5e091517f065825a85382b60899669456da7203d95ed421c7b223c4fb733188d53aec9467874db3339919d34dc97e23249db0608cc61f0c3b61488eb918fdd667279d5a105942d04ac62618f812aa5b8a5e089812a18f86261a3a7665498ce646f8d3a6e7412b18f812a1f0889fa4d966d1f0c12a18f82662be862659b96661b787c2a179642a1a94f22b693ce583915636c96311f0c63e4f386de189966647f82662be915aa38a95658387b20658a5623ca85ea1a95d61be82c11e4c2068ff412b1b7889e18f99520998626a43a6d204a87063938652a21879229d90163ad8c3a30b87c24ea9bee611a346) (ReplayFast.packedGroup 4 0x1c68d3a3c68f1e3b38a169544787214825a089a6ae0ad86ea0628785211c25a08988461fec2b61fe81968d78f466e748478d890f62119b026e78ae240448478d890f629789464219dbe2b89b2d1fec25a8f782b6065a72a68a47c725c896a6c84257297826204a86266b58ae209587fa6a787c6251a4391fed3064c08ffa1fccf466b247c729782266a7819625182c22c686ea43d82522a38ce63c78e5e67da47e5f24257089826204a8afa1899a72456896a404915643d90fe4439a9e8d88f623e7885246782029169aca1f1825607686e613f98ad1f1c18a1c6878734e82738f28f1d098c26209c87865988f4659b479718da6e91e1ca5e089827209887c609687861e587fa0ad8fc68d88c2243d87f225c9bee6efa37667747fb06281968cda9111e5c226a0a99dea44819625182b62f6a36218d90f676f8ae2611478718982729b48a5e08982621f1812a2be878603d8796a4890fe3d882461fe9bca08199dd1fec2263d19bbe8df99dd1e5c78603d95a6297822629c99de1e58fca8d890a23d890f6091824e7a79dbe080861a2b8931e699876a39396721fe47976778a721e182268f7a6ae1ba8796699865239390163ad8e1238582320d08c491e5cae2)) (ReplayFast.packedGroup 3 0x95c22606582b60b08a821ba9dbe3c790f6339a845091ca5e0898262189825609682461dfa82a8cda45aa40818a0ad8fc68d88c2243d8b1a25c9be66eda376675477f091825609886261e1877e1f1894653a47c78d890f63f28f622979dbe2b8a9026e783a60658b160808ce648b99e21c686223c78e5e697477f189826209587868d890f63f28f623f18c220918a5e08989861f18b1a2519b9e4d4877e6dea37666a47c72978ae2a4093961df478709682261fe42470958a5e0898262189884691687c61e18fca8d88f6243d9dbe2b8a9026cb80f60918202))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27952979976),(6,16317984118956),(7,31590016667),(8,52260007),(41,32935873173),(43,7755433907660933),(55,4439367835568381575),(57,8636282449259699),(67,9293627408785417),(68,27678515789),(73,102537),(74,27563704863),(80,1182753896725525078054541),(84,4511425704497862283),(103,31998184587),(119,4903334301640431624),(120,14317711826952),(121,14315832778760),(122,199475),(127,12252775786643),(131,25012299410),(132,12674429190720552),(140,4440069733091471014),(144,19248976242696),(145,8739824798020113),(148,211791),(149,1352953208930542093611537),(151,63530651),(152,17482287169041),(154,6838640511356036),(155,203625),(156,8988397954235534),(173,19657937923086),(174,19662099985430),(175,19662099985422),(176,19662099983374),(177,520199608483262426000398),(181,10774259140945426),(188,66942647),(189,17075376607974),(190,10277415978813956),(191,10280715588489253),(192,20075359784997),(193,10280715587439108),(194,10280715588487684),(196,49629837),(197,30646815381),(198,22280833894933),(199,59853444),(200,30646815364),(202,20210784423430),(203,20217230544935),(204,20217226874374),(205,10351222039006726),(206,16868545252537),(209,15896651830404),(210,30917873286),(232,8142874722520726),(233,28642218644),(234,20492642702858),(235,20493313791503),(236,20492646372874),(242,16105367230090),(264,25168269336165),(265,4511953607518943885),(266,1737314688848327893034),(269,14041767811716),(271,12886154303037034),(277,28641167508),(278,17074704732902),(279,1750639122732821512),(283,156453),(333,17144231340728),(334,219935),(335,219929),(336,10281334063778325),(337,603204246493442935081223322),(340,25012299413),(341,32529542323),(342,32528492178),(343,32529540754),(344,16655125669522),(373,10911423485731878),(374,8597928077978133),(379,4902736579635454472),(383,62935056),(384,33200629415),(385,13081444705446),(386,7754674625652869),(388,16929735394966),(393,31769119),(399,1116539055965886787648056),(402,4602449191089046690),(409,4258096022131628091),(411,1173118888356141088273),(414,66972859),(418,16105769883291),(419,66974395),(421,2309849960702910756523),(425,13081982624938),(426,147225),(436,23440864323592),(437,31865277069),(440,15143429023884),(456,4186954117812391044),(457,66942637),(475,7473132532173328),(476,11406618723912196),(477,11406619797654020),(478,11406619798702596),(482,17141943347913),(484,4088064381053465),(485,896327230635194461201),(486,15696548434117),(487,14596633102989),(488,15695473642116),(489,15696547383940),(490,5840788570236004868),(496,16593118386828),(499,15833181032070),(501,55662636),(508,4476027878284247610),(511,16524543877803),(517,4582069452575358488),(525,15970888681608),(528,4403895196725782),(537,16108059989642),(543,8177645703238280),(545,45111336),(546,1043901079115808383502),(547,2093475991198667276),(550,20287290888208),(551,17486991901208),(558,187205),(563,16245767637132),(566,8597867883039),(568,692025925243704703637266958),(570,17477857990680),(571,8989294401258658),(573,2651710108230393830926),(574,11759150178274318),(579,16383207118022),(580,14321487285390),(581,16383207117966),(582,16383207115918),(583,16383071587470),(585,16520376848465),(590,14183085416984),(624,1071661547869930533913),(629,1749476389053805076),(630,32400307885),(631,10104591201091089),(632,16796599290004),(633,16797136160916),(637,1126911498020117294097),(641,7786378383466204182),(654,13700725567154),(673,24202298038801),(677,32400839881),(680,10387101273607231),(682,15212555105962),(685,15349994059437),(704,7444104398663094806),(705,13449173917031486),(709,5174009330772516366),(710,24202299093072),(712,576527182422131912787702926),(713,5047132006406958088),(714,8777501774025392),(715,211839),(718,221983),(719,7011619336587609122),(728,33349030563),(741,31858448013),(764,8213862748890262),(769,17144230548152),(775,12674635349135400),(776,213845),(784,8742248823246024),(788,33349030600),(789,17074673212009),(802,14183645927050),(803,605607921918219961953244322),(812,33483494071),(818,8071335862427821),(821,6363238697891816470),(822,32274487468),(824,16524545476653),(845,4349224855144073356),(881,181023),(883,295536211217073629822477334),(888,17549016788147),(890,17212950832818),(898,12815647582245420),(899,2861373215666866762262),(904,65137364),(908,298910405483810527054027113626),(909,17479206497888),(910,520356568290487494519822),(923,32400841417),(929,34290131646),(938,33484296376),(942,14537822081400337),(962,39487557129),(964,34291182830),(965,34291182782),(966,34291178686),(967,34290130110),(968,17557085577895),(979,7009925527627107332),(980,4602202831495201954),(981,8777913827689634),(982,32946901716),(983,8989081919873068),(984,215833),(985,208749),(986,221977),(987,203529),(988,207625),(989,166665),(990,153357),(991,8988677133927586),(992,204605),(994,199439),(995,207631),(998,217873),(999,221969),(1000,16524529194661),(1001,166677),(1002,32140284616),(1004,34156402732),(1005,4349224717300882060),(1006,220001),(1007,16797136956100),(1008,215863),(1012,16524545479340),(1013,13080367521295),(1015,201509),(1016,32805067465),(1020,16797136956052),(1026,5174288396266005526),(1027,26881102468),(1028,24202299085329),(1029,33484288183),(1036,16524007018663),(1037,566865534806481813436712090),(1038,5047132831443332113),(1039,217935),(1040,215861),(1041,211767),(1043,32805857940),(1045,4602061611485199522),(1046,17209723291290),(1047,204601),(1048,213819),(1049,8777708874068147),(1050,20149851936808),(1051,24441270807),(1052,8989225404431522),(1053,14041895736457),(1054,6128983214411520585),(1055,204607),(1056,208751),(1059,201541),(1060,5858627669931890732),(1061,8317625661741716),(1062,207685),(1063,208709),(1064,215881),(1065,295535712162958065967576086),(1066,213837),(1067,1163827537165161588665478),(1068,28485937760),(1071,32805065364),(1075,15212555105970),(1076,24262142864398),(1077,2093088959878151705),(1078,20218434833935),(1079,7588219999861902358),(1081,7083676930625537058),(1082,199535),(1083,8811239547181722),(1084,208745),(1089,32396376248),(1090,16593392079502),(1092,201581),(1093,8174891275718697),(1094,1755617073034107052073),(1097,163627),(1099,1106771108093971396581925),(1101,6627328378825237),(1104,34291184318),(1105,7711229236749),(1108,17143962128088),(1111,8777225958695113),(1112,8600753134480077),(1113,33484271767),(1114,4439367835568378503),(1115,586654635569794725979140),(1116,4439367835577029255),(1117,10071468409634321),(1118,2236026391146584168602),(1120,1163753714160276426813065),(1121,34291180222),(1122,1750639122602799624),(1123,7570453819867314236),(1124,43850377),(1135,33483487415),(1137,33469591216),(1140,66970299),(1141,17143954774676),(1163,9857679023157780),(1164,17556950855864),(1176,64313509),(1177,2301059322084894273686),(1198,8530729332982897),(1223,17140733544596),(1241,33476151444),(1259,27969757192),(1260,66968759),(1262,2642215118685384490513),(1270,159513),(1288,9859944751049745),(1290,25282048176),(1291,17143552121545),(1292,389390747736080220227266423816),(1293,33481133752),(1296,32395851448),(1302,54890121),(1310,8949636777393680),(1323,19662099985433),(1336,26881104521),(1339,605641052396746676372600474),(1340,4330716417789031441),(1357,8495820638624432),(1365,16524007542949),(1370,14579822505993),(1376,8601357543961),(1377,32244822552),(1378,33331143212),(1379,4473629147085428761),(1380,32943220915),(1383,586691203354214036417553),(1445,8949360566234156),(1447,63272632),(1448,28642218685),(1449,1750392832935080982),(1452,55939717),(1495,2273154701721233337481),(1496,5174429134292276250),(1498,2143214869714853450252),(1499,8670227180917398),(1500,17075643205832),(1501,37032582),(1502,1071571583007286896648),(1503,55650951),(1504,16039743163012),(1505,4439684908055106198),(1506,27295045803),(1527,8458008239550985),(1528,8739484290003465),(1554,4602199319946030226),(1556,156459),(1557,14041888381492),(1558,14584800111128),(1564,17555867409094),(1565,33604335277),(1566,32931145365),(1567,2180107440861656144401),(1570,8951423499806783),(1573,62212749),(1576,4439755275993715350),(1582,1885176834432374691853),(1583,10281334062729737),(1584,813100675710062962705),(1586,1750638641696484369),(1587,8495820101751472),(1591,101029),(1592,1587452352362197524),(1594,32528492181),(1599,8317624584854180),(1601,55650955),(1612,32928516740),(1645,17555574014030),(1646,16521160354416),(1655,34154267188),(1657,17488064594484),(1679,520356568290487494519825),(1720,14311925762056),(1726,4330928912239732817),(1731,16524544690348),(1757,16317309628629),(1789,7858783024910377),(1793,8949629135909912),(1796,4602165716927988884),(1797,34291410578),(1798,34288008379),(1799,32932193938),(1800,32529540747),(1801,8178122433302569),(1811,7859057902819373),(1819,4023838196001434132),(1821,8811378329097403),(1823,7858783025449001),(1836,4023908841238330413),(1837,4024542159935938605),(1838,4023836817830732329),(1844,8178123510205481),(1845,16039725567108),(1848,34142484601),(1854,7859057904404525),(1868,8318861535430701),(1870,32125832838),(1872,27425577607),(1880,4330711334426779663),(1883,4023837646242478121),(1895,16799286261885),(1903,24202299088921),(1908,285722634629463719613838361),(1909,2253823700426430638612),(1913,10351428197436934),(1921,66974903),(1922,4185825808144715817),(1925,6203878968185385),(1927,14536653850295825),(1928,2143972039879884344361),(1932,1034820835041950834692),(1936,3970782161138690180),(1937,2180036654174075640332),(1940,16868546303148),(1944,14595962014345),(1945,62215845),(1955,11757088458445326),(1960,24202298040347),(1961,5064866169173584910),(1965,1921636923615767436297),(1982,4185967232828887085),(1985,832670106457524189549093),(2033,16247378249356),(2063,3393193098364350517),(2070,2254040297070268808252),(2078,31326309001),(2082,66942642),(2085,4257672570829038637),(2119,4258096021861596205),(2129,1140123200426818990326938),(2133,2180108711355797757997),(2148,4258306302629927437),(2150,4185967233640484909),(2167,2254760801820231104557),(2168,2254760801407108962349),(2190,2253678528049456635916),(2203,2180108711771348426797),(2209,8600954451063346),(2222,2254040225876890908720),(2225,3807595047698377874),(2230,2254761084115815012924),(2240,10280714513697284),(2241,1145039672863351646028962),(2242,2309849960703174187652),(2243,8319690472528580),(2244,4493762873621835912),(2245,2092913038017704470),(2246,2861373215942148647446),(2247,1425851497592925201),(2248,10103969626205192),(2249,3085761198471752987665),(2250,8495681052187332),(2251,34290105531),(2252,16383207117454),(2253,27836912270),(2254,13353362459780),(2255,8425243860378778),(2256,32928516757),(2257,8847113526539938),(2258,41280851924197894279029089185571615894),(2259,1201699009486669683989658),(2260,4439755275991616150),(2261,8847524772546700),(2263,8742244632813583),(2264,211743),(2265,147217),(2266,32274501324),(2267,10351220562611727),(2268,12806297311397),(2269,23381421615641),(2270,7155734524663464994),(2272,4439367835572841607),(2273,16861283309733),(2274,16868142848172),(2275,16861685962389),(2276,491939214894153164399112),(2278,203557),(2279,187173),(2280,51730597),(2281,45173380),(2282,199467),(2284,61167781),(2285,15695473642125),(2286,203589),(2287,1804118820294498826),(2288,1145719587597311039528),(2289,19670831480345),(2291,207629),(2292,4331633287440468104),(2293,3699790403672807046),(2294,17074705257188),(2295,38401764895),(2296,31998188233),(2297,28506688165),(2298,16731107346604),(2299,27432946341),(2300,59857061),(2301,16524813650120),(2302,17205419931314),(2305,4401504215877573157),(2306,28507736741),(2307,16383072373902),(2308,199463),(2309,8813030826407607),(2310,156455),(2311,20287290890280),(2312,4511425016225936533),(2313,8354875116201114),(2314,2217886738614036568218),(2315,34291184366),(2316,203559),(2317,15696548432516),(2319,62212740),(2320,20904826656808),(2321,2032968233056112547972),(2322,32936921749),(2323,4257884074858010149),(2324,16864778488452),(2327,16383207118025),(2328,4403866597176980628),(2329,33753787108),(2330,16868545252552),(2331,65137383),(2334,10315903189158404),(2335,1750639122602799633),(2336,2309849960703314965645),(2337,6626779440683053),(2338,8316454708729381),(2339,8316453904472613),(2340,4511953607518925965),(2341,32677140652),(2342,30783661714),(2343,151333),(2344,16524545479372),(2345,33736451730),(2346,32931145362),(2347,34140123706),(2348,4367909821669803170),(2349,8811376985609370),(2350,10068163423646225),(2351,8812267649988250),(2352,2253679302109797833253),(2354,33484286660),(2355,1755833665338289711647),(2356,3085762254072306213390),(2357,4422058708693517474),(2358,30646815373),(2360,47394352671),(2361,17555875025072),(2362,17557219559636),(2363,47270111824),(2364,34288015038),(2365,4422058708291650722),(2366,2356454124851857813666),(2367,2356454124851857813154),(2368,4602519352599741602),(2369,6026879402484973073),(2370,66972879),(2371,16524807346319),(2372,185097),(2374,6556816810206744),(2375,4257600674257446925),(2376,8953889749516824),(2377,5174429134292280346),(2378,34123072024),(2379,185125),(2380,2003297548416342053),(2381,30784711859),(2382,8386960924953739),(2383,8987851014896802),(2384,15147331820165),(2385,16270016564),(2386,16521317686420),(2387,17471556075572),(2389,16509483401268),(2390,4602165716927988757),(2391,33350345965),(2392,33350343347),(2393,16592593068208),(2394,55405747),(2395,32805857988),(2396,15147331832453),(2397,8600133714397829),(2398,2227092236094366900367),(2399,8988400770710690),(2400,185157),(2401,62216357),(2402,1644936749329871821354),(2403,3212766672973224491),(2404,4401999414895340082),(2405,4257884090161715749),(2406,4257672983957496877),(2407,2254760378779105778212),(2408,4403828865614538797),(2409,8738522223373876),(2410,45173389),(2411,4258024414549932077),(2412,1921854294323869284397),(2413,12789620957741),(2414,17067980975280),(2415,181009),(2416,12425587352410120),(2417,31854774916),(2418,1755833598076016681005),(2419,33348770537),(2420,3392910653373043239),(2421,4257390680305859117),(2422,2180253250130732677176),(2423,11413562613336580),(2424,2253679091003568709677),(2425,14112771093652),(2427,17144229513944),(2428,31328406153),(2430,8988952148429004),(2431,4257884226808998421),(2432,3212766661833941013),(2433,19662099984910),(2434,12814822678501420),(2435,1034856863838970322959),(2436,2021310365301481487),(2437,14389802781321),(2438,10280714513697293),(2439,5282166917628467244),(2440,10280714513697289),(2441,17140310936708),(2442,10277415978813965),(2443,27686409353),(2444,185127),(2445,5318195439232651304),(2446,1034912775658805415430),(2447,66605072),(2448,66605086),(2449,16509752636016),(2450,20218434833926),(2451,32140284639),(2452,6489131755068493864),(2453,6489096157701104168),(2454,16316501430413),(2455,20493313791498),(2456,10351222039006729),(2457,20218434833929),(2458,20149715357199),(2459,17488065916968),(2460,25550745773),(2461,65125928),(2462,4023837646518253609),(2463,6561189349643294764),(2464,2273353494594457809080),(2465,5279627789579062276),(2466,20493045356042),(2467,30917873289),(2468,31320526473),(2469,16378902418055),(2470,31320526470),(2471,43848324),(2472,188265),(2473,30646815369),(2474,31317904009),(2475,19662107328025),(2476,4259256831234300429),(2477,31317904013),(2478,31859758733),(2479,51180145),(2480,3356741605425482884),(2481,5282448598629926952),(2482,8316453928327717),(2484,17488096063585),(2485,17488096063600),(2486,34156378152),(2487,297672465148727416129361566250),(2488,65137387),(2489,8531211577296034),(2490,896327230841352891409),(2491,25281261229),(2492,4602484304986602658),(2493,28389473530905),(2494,45173385),(2495,39129734),(2496,32400839310),(2497,14043916868228),(2498,5146419632601118),(2499,1996074744839839223940),(2500,2179892115261703333900),(2501,33347719880),(2502,8668024525903510),(2503,16934844335766),(2504,8457045773939757),(2506,66970295),(2508,4330500226315229712),(2509,8600133716494996),(2510,2180145159680927757869),(2511,8460632373433486),(2512,2198591908025611411626),(2513,26887393924),(2514,3064414558519615314449),(2515,4582918000808050191),(2516,2236405857491958192802),(2517,16586944639149),(2520,31729223835),(2521,66968763),(2522,8386962402663078),(2523,16933634019990),(2524,8811377389573274),(2525,16383072345223),(2526,10106235355671569),(2527,16796194261652),(2528,3357090281319328821),(2529,64309892),(2530,14041903602308),(2531,3429363253769483413),(2532,8390194910039181),(2533,12798625085976),(2534,16317309627028),(2535,2355930438593145549965),(2536,8811240487490714),(2537,34288008375),(2538,2179927578348851841556),(2539,14042574690948),(2540,8668436978543751),(2541,15191795761),(2542,37556868),(2543,17488500085946),(2544,14937676148402),(2545,28497488530),(2546,16524543891627),(2547,17549017314986),(2548,2273281189951211673750),(2549,8949636786060831),(2550,32274487485),(2551,12942929381004),(2552,16311525660298),(2553,2309849960700758283930),(2554,2179891268079539214865),(2555,4257600133638937105),(2556,2254760801819425822765),(2557,32529540757),(2558,34157218490),(2559,31854774933),(2560,17074703671945),(2561,59853461),(2562,66972913),(2563,33349030595),(2564,4006810749037784198),(2565,34291178707),(2566,2253895969122390403605),(2567,64309901),(2568,33738008716),(2569,14256553936849412),(2571,1921998830070982023740),(2573,1182495317449808838210698),(2574,16315023724741),(2575,2309849960703166056493),(2576,7473259769817678),(2578,4403895196728857),(2579,8458432386474520),(2581,8494579929420973),(2582,4259610603434612873),(2583,17143545558711),(2585,8068373395606660),(2586,24460148247),(2587,3500503231390880388),(2588,1587239527471389704),(2589,3320853476362448941),(2590,8318657665518220),(2591,16311928313499),(2592,30917873295),(2593,25550747299),(2595,20218437193225),(2596,2003297549625090597),(2597,24266312269337),(2598,188269),(2599,45173397),(2600,188199),(2601,16315023723140),(2602,2291727934438850536598),(2603,6592073953781907),(2604,66972783),(2607,1140123200426475392943258),(2608,32400841231),(2609,7755433908709509),(2611,4330716142911122449),(2612,16383207119502),(2613,4421846912977966220),(2614,4331774299940685964),(2618,4367979984651125922),(2619,27425327757),(2620,5047131592479484945),(2621,1750639125022396953),(2628,17487013397070),(2629,605513308044460573248545434),(2630,27836912305),(2633,17486988755480),(2634,34154267160),(2635,17488064594456),(2636,16509749477912),(2638,17074673992208),(2639,32946903764),(2640,8777844702417592),(2641,31317904021),(2642,7472842062967305),(2643,28501166741),(2644,55674517),(2648,1736953237594834229796),(2649,6626779844909188),(2650,32946890917)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35905,get4 s35905 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35905 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b3c7ea8ef4dfb37e96cd6c3c3f68245b0b2d09b0d1f3c80603487cd6c1c2de0b884e166ed9ba6f999d63819bb56c0db02923a48a8625b0382fa1120f7a09d640c0f2294a3229ab54f73a094f5541c3820daa08144de16a0d4a1092c5cb1644da819540c5aa83554ff15f91f953ed4fa15c859e83654fb839858689554f739da2f552cc1f263a870615754932c487163978a422af8f1551fc7b224f81960b15463112a6f9502c652393860d4fccca232599014efd3be53f95023d094f54efd4f64ef868e6c053bf4ef94fa5408f4653d53bf51f9b0619494625248cb21df871254193be50294b204986364fc86f67975b0751f94fe5408f263cf95069ca94f96c0db02541547f52493f251f946223695016c0cf2e540464b1928ece90b424b08a86320925aff32f8b7d6adcbae3aa5aa7142902a90c90d96a8c70a0f255ff3918f1d323c9aa26b8aba2af8c8d55ad56a52ce94a03f80f252c556b55a95fd6a7cbb61e95a9b21c87e21dc5a7b26e99c1681cb9e01e9a0667d5a732eb8ce125dcd4e239897569bca1a17d80e168cc44a8fc5a2b2fe80e3008834a0388a41681cfea26ea82567dc5b215059ab3ba89ba6ee59538e7830957ec81a57e57a799a83054dbd36e5e958af654984e62b85aa15da049654d95266aa11a162a0d966ac57a16ba0e1654dffa800857e80258af613a042161a06d613c5b2169858289c58435ce973e3c99741604d6565948f2659357cb94aa92d5ded77a3cd8f4254b577b5458f26544576700e802a045575796ba5d610783f27b75677354a67d59ce21a841834e859420b26e807e082566b353a67d590d64201e80828175643800807e841563320a8125406cea22078c513e3c13a0eb819a3e3901958bcb920c1560f0d483050ead00640780130cc80120ea55fb2ed8c4d40eca6640e55e32b7895e76f55df3498db51b4c2061b4a375571ceea60f4fa70c984e9082c20a3e98779569d4ea8f4899d1eec7ba20e559b014803606154f301380320614bcb2f2a3b553aca76267485f217891d511c02a511543b50e8f4a3d09835511c14ea59543b60c8f4660f542f5d58f2e5d454273cf9ab9500da2a6a799aa2369b9d4eed8de0c78bba20e53af69293a73d08f3e690539f3d297493dde5be075410f2e387ea0438f761dc53973d08f263cf9bd54e2e43e11fa3a54dbd7ae3cd979d4dac2daa19831d4d6cf363d099e94d4dd5e39d9da14d2cdda15553232be885225fa855457cb8e3c287724238ff51ddcbaa3f7908e1dd8305456d15e456531b94e83c902bca6e02b530332183c947ed1fa838a272163a26147ed1fa846856a8a951fb159857683f48632518861476c7163978a7293f519f31d8c6e1ac519738a931e3875187023917f2ee831d45ec0be0cc51637ff858a83f515f45791620fe83fe7e551634579f56104a155457c41610684027d0515b456915e7b8841e855515f102a961456e0ce7bf840684450af0e890ad178ce3e1785157148a6e636b50e3375a7fa38a50b7094a3628c9508726989ae38a4ffb2518eba2a38eff43d82bd38bce9a2eca46e3134db300b80261568b5a0d247770818775345c02e00a867e10c83ca2d9855d018c0622e18882342c7ea1dc4bdb10ea5c52c5e04e81585aa7ff4b0b068a77529fce5e94249f330e8c2e23b42bf0b082be27c9ea11e1c2528d8a505095c256091826229f894625a89721e14a7f091825629f82622c296311e1d5fa1e196292c2c77e3d1962929fc2623918a5643da4ee065824604a8afa29f8b0a09682bea2c8a8d2c2d5f25788ae23d1901257a942e5774a7f93b8e461ba8f163c78ece3398a7e0968a8e0ad89f22c68ae259091fa47f8a4a3df4a8f3f38b1640f89ea23e4a7f93b91de47695f25788a4a3d48f4657a4a57065a3620949e1e1ba8f1e339a4d1095c246189812a57b82625998a561c68e860954a571898e5e57488da56f42573d19659091c2620918e469428255292ce1629c9161280d2ba4e249bf29d915d23dc71a46148f3395a41521bc25e45e48470fe9f051f1ca525de425709882462978afa1f182568d890f6211886e29d8e462c4871a3c78f1634c8ac62b38ece23c892225c934e4d28f7e1e0a5ee23148f32c6a4ee2b89b7e4d6935e1518fe121bce4621b484709587c609882463918a5e211886f065894623d42571f182620918e46089812a21b8256096a3de9ab82b61ba81963c78f163b388f229d8e464d6935e68b8f7e1948c3a3ad48f3091826239187c604a886e29d82569ab86ea089825a0ad81963c58ece23c86524058eb630e89be1d5828e27ec3a638a49bf1948e463c78d323c584a218182e623b8f464d348f33d193b9095ce46095486f1f182620918e46089812a095825a0ad8196211c846218c97225a9afd211c99a21188626c148472668846218c0f64eb48473d19afd095d4f20959aa23d19a991fec0f650c47c7098877e09147873918a76301898650b8c3e1d4873e3a98dbe3c58bbe93a477f391a809) (ReplayFast.packedGroup 6 0x49cc4be1d5526f7cf9eea0f49f1d460c5524d2904d42be5360c750a778083628204fb397fa0513dacad2225a309397c71639786522bf8f15383c22a14c8e0d298c0f629882268e48e823bfc19624f87b20899ea640e4ebb95c9931277ca6603da391270e38242b424308b824123ac1962778eba3bf47d73928c263ad467b3928e4236fa4d636e40af19e926e02b87d63cb8f4664a47d764d8f3a64940af19e926e02b986e3cb986902bc67a49b88ea3ec888618d80ae64d87d6624927209990a651347d718d8cb263580fe32c8ae25ae82263da845d02bc67a49b88ea3ec89c230f87d602b969e49c47d714988863cb98d203f863602b8e4e1c487561f58a725a7829e5ad98b21bd9181270c8ea02b8eaa37b969e3cb96b602b98b249c825a1bd8e4e2708eb629c990949cca5e49c8f2e62c988e5ad8a8b1888a8949cd93662d989223696b949bc88619e8fb2565991a6478f2a64487d629c926e2bd985e18d96aa02b969e62986f623698823938cb21c491837559e5e269918149bc0f250f4f6b513896a6354f5f8e7830119ec67a26d87d519ec67a64292864a280ae3d7992e3918a7214d8eb6385871a2a44f5f19e96b6189867a6464d0b01b8d092cbc046015823a9c74aff3918a7627c8eb52a5d5067864a9339195fe9408f1519ec0ae19e872a9ca9b7e2a592726448a925624a9702b872a6dfa72a3d18f42648927a2a4d1da1f5467b02b867a3d18f421c68a921df85268c4927e1d587d60a39c112a4c71a02b992249d927a2a4467b02b926e49c867a644958a1c68a933918a9693e467b56598825aa877e56391d26299596620927249b825a1bb877e6458a6a1c687d695698e102bcb2e3d780ae391867a18686521c6877e9428de22a495a2623986a5ad991a64998f6250853227586ee080820689da54a6424a9302b8f5e391871a57f8d2a194867a378877e2cb8afe2a48f4662085325aaa4ce1bb874687f8d7635fa27e855a2792cbcf5e02b8e4619e98a662c8f461df98a92bfd86262198aa23696ad2a5ca721f54a936178f4661a4a07022821d02bcf5e19480ae5a580ae281944e02b8a063cb94492a2c6fa38f822a3b285327744a0718688ea08a88864f68fae8d890465a48f6243f95e25a68a063d18f2e2b8992a9ba98ca42989466358aca2a598f9281c8ea08a88864f68fae3d890fe578861a8d890465a4969a64d870a22193da3eb90463da822a1868f3a38f96b61be8a060c985e1281cb2e8d88a5e2bf8eba52b82c22a08a8a2a4818a9ba8a062c189221eb8ce624684ea14998f15a6e36262d969a6268f3a1be8eba62a82c2a30989d5a4e3de5ae969238f86f28c653db297928f08aa8f1429cae208a928e4a4a2729ba98ca64398e625198d62bca14663e40af64796aa3d78652620959608a8e3e617888618686fa6468ec23ca991202b98a6090c53209686c242940af56586fa3b0822a18686de099873e1d487d650f80f202b82c2062819663b8d2644284ea631832640e93da17840af50f8af608a8e3e3f28b3a3d88fc2468824240e85e22c18202631832633982b20e980ae9e284dd49fd26e49f8f424a1631349c928a3d092813d7cf5e1956273257a47d89ac0f289a4f5f5628f5e3ec626b096a871652d262652a3a5774c25a77490a5643d90e210986d855cbae3628cd1853e58230460e331a8d92794578322a9781813e7a639784a208c604b2eda3b56cccbe20db80be6cc406708f80660425fff29085faa045f2f027a4828c25f070f3a3b17a8c3ce9ad5e9b0dc9e99193d05e1935e9f021a7b97a6cbe21fa806e2e6915e3c28c9e98d47ab0269a1101fc07e1ea5e970f3a3a179bc0ba2f883720cd5da70f3a6f9768c0ca0455d5f0d68be202fa639756c81204648bb22e8ca571ecbb66fcc09e1e890be90d5bcb448912a1dd8f720425bc72f89b316edc87607194a96e9cea63938e421565ba38ec8ea9696c3ce9615a572f39a31694cbce690c3ce8fc5a3b9b88cdd689c0a2684c3ce8e949c70c5993238a9196271a5711a1c686379855d45bc9ba01f81ee372858a45b59f329da311652c0aa95d57b71ec893e23e56eb3cb9471573ce461928ea5521ce468cb53a734e827393c82714b4cbf231252cf34e8f1938ec40e7a041df03d81dd31fc206638486731f886534bd4866958d2e38e9a5934bda425ba95ce34b86ea1c399f29aba36243d95e20919a1134bda565ba95ce0898e3a6968d2e68e95ce5ed994938ecf2e6904d2f2bd92ce4b48b124e99a5229c8e4657f8e3a3c58d2e2b3854623b8fbe2ed8ea538ed6ea689819657382261a395fe69099f23398a5ea33825a38e57b721086365ed5b9b3758ad16e4ca7620f5b8f2eea8a96e0cbcea015b7f0b982de1815b7b3ce8f2a60a4d0b2e38d09004cbe631980116ccc33298c8c156cbd52a3cb950d6c5d78a31d81520f24dff15aa28937ecdfe37e5b1326b855d5cad6d65be85325ba4e0337f96d937ecdfa5b74dff37f9752381972937fcdfe380972d)) (q (ReplayFast.packedGroup 6 0x13a3d5484c0821de51031c4a6913e6c9862ca42bf3e48f9a8d891020af48f33b688f1482d15a482520f80483e67b1520b12180ad47fcbaa91e830147dcb9e8c0468304ea68907ec68207e9c1d47ae0f639ca0fd479caf2a3151df6089b7a60b51cf677979d46ed1ba473a0c60d9a121473c35a0d3a23d46ee17e852837e82151b383e840e7ba51af172a0d5463cc768e251637fd9ebe801840e02b492b24a94e5433e3f28e98b4600a83c9410dece7b685727b2503f2e7a62122ecb9a22e87792b5d79e5ea8f2e5eb45bf16f95a916dca366e442232b585b618982221b785b62dc80564e08f264e1870e0bc98493fec93e6304ceb7b49ec60fe9ebd088c5b608892f63d0930d2b5d03e16d4a8f15690cd16dcad62a382224bd85b61a3938516dcb722de8b4e2da8b5e2b5918e2b582224bd870a2a38ad608892f648485b6014804606991b206586de46c8036011a85e4b291ea045924e1be80f27734ad72b58a8e08885b6014804646b81a633a91ce4588ffa4c3920a3cb91dd3fec68e33985b646e88e23fe86dea1790421be9205458d1e64c3870a1499161479d1ce3cb91e5477c9464ba93123918a5643d95e247751e7479877e4c451e71c291f600d8b6a2d3852647984e60f38ca2057a78a3379eb947dd2ea1a3933d479c5261df84e64c483b64a451cf06591ce48250ab4438f9e0744ceb0888b6a2dc8b7a2d78b4e42a8996011805206985b646b8b6a2d7868e34f8cea065934d33ac9462da8b722de8b5e2d39fee4ae8cea4e451e33cb9391472ca7620e51af08891ae1a39356472516313a8b5e01186dea1783492b5ca8e2b591c2458868e3cb91c933accea3cb938d473d1e61a3922946ed1e648a4ad74588ad604a922a3cb920d458c22246b825648250fb1c695fd42ad2ba4bf505b2bc931d410d2de3cb92e52b5ced62c4876626a826692d4a8f16d82224c18ad64de48e308981962518a8e2384ad746e91f62b593a23cb93992b5c2662518b123b5905a4e68ad62be9dbe4cd90fa21290aa9d287264a042234588222486916208891f608891624e6937a2b885b629790424b5a3de8d890f62c6894646e50430899162088937a4e685b63cb93a24ec8ce641091b945dc226640516345d93823b191ea458903e09685b63c99386473932e2bb89f646c51cf1968b6a014804619b83ca069852634891b71c684e545dc62640f51639af93762da8b722de8b5e2d38f424ae938d40fd2123d092213eddce23c9944929be1ce86583fa82947fb29ba56d190ca6a190a26919bcafa1d787660608fb5088c5b645887fa251866e00d8046088811a40f91e247380fa3f3503f458866e1fe822200d804604685b62518fce03d80f248f422319b8e462c48a769c7822201580464ec8239088c66e3918b1229da71e458903e16d87fa2da8b722de8b5e2d38ce646d82222da8b722de8b5e2d39216410ca5e251825a68f47fb19b91621fe85b540fca761d780361d88c3e76888393f3c77e41047fb47a8e462c49212096819608982b63f28f621fe8ce64ec92ca2cb8a46a3c924d1fed21247a822609681960ad8fce40f8b6a2dc8b7a2d78b4e1fe97b64c58cb246347fb47a9212089825a4b28b2e1bb8a7651f931519bc5b6458935e19b8f2e4ab91ea3b2916216d8b6a2dc8b7a2d78b4e4ae9376484825a1bd822623691764b28fc63f28cb24188f624c58a661fe466f4e085b6458935e47f866e2b7933a483c262483466f29780360158052011866e9c2535f48193864ea89462b89dbe43da36248a91f3096a4b946dd2ba47c51634d791ca2da8b722de8b5e2d3877e46d4c93324a59215c8586458535f4d591b146dd2ba46d53573cb91c14d3cb6a2dc8b7a2d78b4e485d2ba48553471c6a6714bbd2ee02b53431c687554bbe6ca5d552c3562a0c282883da7bc52a728b8ead49ad1fa49a950253e526b47e859653e52470a0a421483c0360158052011a709479c03601580520118f2e9c249f708989f5463d2ba4dd5043266800916dd35e16d93563d09345324e592775856e160a0fd16dc5b6a5491e632492c22d38b7216d8e2a4d092a64d78e06194820681586364914c934a985b64d091e6560935d16dd3464d78c924d1935e568865a4a9935e16d904248388da4b050432dc86521c5a04e1d545b74d1935e16d92c23cb93625a5a72a4d345b74d1935e16d8c935a492ed16dd2a614c875e4d78ec619680562dc85ba15686ba4d18ae200d8b6a0148b4e1b98af6932926a0f28322479931e37b862208082a216da0964108c9246356972dc8b7a2d38b6a2d792b95a4c68e568cf2e4d855972af8ab2290558f3178b9e32aa39e988558b56283fe0f9a18d562df460f49f2554adeea7c783ea7de4f773dd8b19340c6de1a94cff5de95292ccccfe2cc8d0152bc41a82e512719a9125513e57245f49df08989dd512cf424e1543f28b8a220a7827a909528b7e08e827e85287330a751449c6fe44983b149fe4263f4527b2e287ea01f52772f39591) (ReplayFast.packedGroup 6 0xbedbfa01a837a2218fde40982fa71481b614142fb6fe84f20be88a67428b1e36587d224189992c7dbfa13c82fa2299d0a1f4806a0de88863f6a412744a88e7338bfa2c78b363549d0d0bedbfa01a837a2218fea3dc861671482fa70d81c204180ba73384d27448d622cd42fb6fe837a01a88863fa8f721859c522e982fa2cdcb366fe42fb350a50e0be4ba701c83ce2e948a701c82ea19d88a611e4ba721a88aa29a9d012cdc06a0de88863f7902601c83ce142450701c83ce1414b1f2eb8d9e31248a726987d21fa9d02229a839221c0720f3801673ca3022e98b92745812e742479f2fb85c11b3cbb620c46772698675191c9a626c8a050cdc7ea457407301c8167005875273c412f26b89a62ec8e9a389407373980ae0ff9c360a59cf60fe80ad005c016733833673d86ce73983fa0dd812e01c8fde409816614145c326b89aa2eba4b1059dce60599c52134850a0becd62744416706b81b606f9c366fe9d06029c0860339cd501cc6ce73983760cd9cf60fe80a60be82fe01c8b9e743412f1b39ce60cd9cf60fe82ea04b847602b412f04b8073269808201c9d021b59c3504bc01673386466fe80ce1b39ce60dd80a60cd9cf60fe9d0a2e482fe3fb90f23d98fea8f382de26a89a626c879e02485c2204a8a61b5805a741886a70d812e07281651e7c6466fe86ce739833673d83fa74282ea740879e11c80ad1e7c01673380ce021828a71a879e1f481191e7c6ce7398376029833673d83fa2e482fe3fa909a0059cce0b789ae26aa89201f9d127458bfe935464774286ce73983760cd9cf60fe82ea269888619184721fa86d674046cf0cd80167338ac22af8aba2878a221288f22127849a744891e7149cfe1ac879e2c786ce5c14b1f3c1a74d1e7cac20cd8abe0059cce12686b273f9cf626b89b2197855e73b46cf0059cce1289d121268f0673f46771f487ea1fb9d021e79d05191c06a02983760be8fea3dc8016733a5321859d121349c51185c0b606d8105170c092269a45279887a6745886a2f08e7a7438d6e9828c150cdc0a60059cce0b7861a0ba89aa26989b22888a0a0a39c6a01e83366fe80ce1d39ce60dd85c2742962e3faa3ce1859d163ac8e7a66f89ba74082960249c3601683fe04b986605a847a21aa8a5185c74e73982ea4c59d0e10082964c5861311e80ad170dce6269a5f25e69d0226e9d160a5931611e934e02b43370a39c6a029838208f9559029c58e1668b1e73d4017186832600580a6163856a2cd921a73d867673b40a7005835226983363fa8f721708baa2e78ba62e49d027439d1674286d697c9c366fe807202e861604181021f4823e0299c69170c33600586121709cee26b85ba26c856219d9cf61968fe63e0864673983fa1b346471d08015184d44a70d83363f9905e3f6a4120d486460a29c6a184823e6fe929671480be0ca544b005944a54086ba0568ac226989b22a78a060ac55031cd9cf5512c0160d49bfa02e86165129c6a0a3815a0ba9cf6104874211c88852c7c28e71a4617070874273943370cd8b822e9908674540170d4832618689a62888a261859cfe1718b360058ff63f78b1e2ea8b9e2e49d027439d0a1b59c3698a83ce0ff9ce63688d2e33692d62299d123579d052c7c0163fd8fde288861a28983261858b360cdd60e01e807271a828a70d4017288861a28983261858b3673f85c60d489a600581ea3f6950277983367428b1e583808201a9d0297c9bf9540c352269800202e960e58b9bfa2ea9d0a97c9d012cdc56a95a9ced005dcfe17183520cb9cfe17183522cd950273b82d60058329540ca221868a260c9861695a529702189aa26c813ea1b46131868a2228982e60b7861273b9cce170929553fdc7208f9c0953eca0a9e8544b0d5806a166823e9a1960d511c3564ea497706e887225d53ab2f990daa288cf94e4c3d67e553870f383de0c59ec14d8d3624e19f160fc9f414e1c41e0fda1894d8df5686783ee889535fa1d9e460f6a1bd4d5e876883534f4d383fe10383da82b534f4cf9efe0f49f314cfc3de1009edd4cbc3fe1039cbd4c7e3ee6e08fbd37fc59e37f53172ef908549ac96a25c9aed431c9a69dc507b2939079258d0c6258895a52d50c752a89726ba4b171f89bb5176cb1643185da800859e81b51fb49a94fa47e526b53f92694c4d9c695199c9431cb16176858e165a0091a6c30247da2d11a5c69a1a549774b787e28ee90c625d530f7e6a116106a2f94c1e23a7d2526f49b930682e83da82653070ff83e686152eb4baa24a35aa24d4bacd4a355a24547fca3e69b515f01b915d043c06e043477701e877545bc13e5114a6b02091fd092ca6a0924ba32e8916d3feca663fe52e72b7a27123ac93e23a52df2e69a99486c9b248652170149215484cbaa48446830f786813e8c43a3e852d731aa15501fcba201f5293023a7854a0c442a1f41570558c89292caf22924b236c18b21222c4fe222523f1c7a74144bc41644b493b24ea84d486ca268b15217))) (q (q (ReplayFast.packedGroup 6 0x15c9f594e7e21282e858687d538b288a33e3d553532e680761dc52972e4838a8c052632bc90ed486ca72290517b2ee8c4520cca7620c5167088a53e34f515f0f781b61a09852143513f3cf982144acece3b48f7e4154efb3d18ef9417cf82651501f7a28eea7a046cf1b38c513f9cf466724f833d18d2d3d4c2de0b884dd3c8cece3b48f524154efb3d099d53accf4251b4e7b3d0a5552b0db822b048872219e19360ca723604e27187a03d360cd663858ea519dc62219d4b271948b1e40549ef2868b1e45945d714c862208a86ee8f78fca1d4874a3d88fc287fa26617785d60d889ee2c94d6f6dd8dae359cbb62ec8fbd356d3b269245472b38aa629c85363ad8bee1514c8f4e79751303d9da3d299e12e9cb863178c169a88cf52cdc0be6f14b1f2ec8eb5221c88685b4ac36378bce4654a9f11c8a0b92180ad281c4766c080ad229de3a0dca221221c38a820483f858a2160d383660d8a1028af918679c46b726c9b1119dc53289546472e7995232b45c33548c5e2208cad146ceea32a4507729837e75f447b0d988a5119c61a3a0935110cc43202b446326b89aa93d431b2f9832d0becc669978d5a2f7901e04bd08233d40632afa815005c01672080624618016720806202382fa7398aba26b89a626c8a9e742847a740846270d9292745812e1919c6a90f89ba74388d622097ee66283661629cce73b85ea156412f04b801672080624a49d167429cf239e82fa73983922828a223ac846270d847a7408aba2a78bc674388d622097f904bc0167208062043c08e0c740730238115018c01672080720439cf26fe82fa73980622ee812e45f9d160c4a3b2637a8060179c360f384667409c6a0709d0e220831a05bd09e3e1816d018c01672080726fe82fa7399d0a0e5846270d81c214183ce1199d0e2e18d6e1469d021fa8062220909a44f912a9828c19146c0167208aba26989b22a7a40a8f980aa234821e2619c6a4f1946a08193bd141dd0a11880167209bfa2878a0a8e89d0220e87ea14693169ff9d161419c69146dd0270d82fa7398aba2a79d0e235840e62e45076fe8016720a3a274087ea0be9ce60e589a626e97d5118c016720831201c410f6fe80720059c821469c6a08f8506742810e70d809a118888619d993256c85a2745410f1419d0a6fe801672080721469c6a08f8a0a0be9ce62698a1e070810e902a3e68e8883e11989867438d6e4f1410f0be9ce66fe81c21419d0a0059c821469c6a08f8a0a0e38a1e740883a04387ea22095b274385a24c59d15141dbfa0059c821469c6a08f82fa739838e1419c3601c80167208aba2a7a3b2637846674088d67438882559451b26989b29f145070059c822ee807202684620c840732b08abe26b89b201c86b21ad8706156407326b89b21579cee73d850626b89b21579cee1709c3601c9bfa0059c8202682fa739917e742839614648872698a1e282883a20f88aa902407373d801672098961419d0e73d801672089a64a480726379d1671a9d023be9a79197c08e4e245c305682fa0059c8217080a2a59a89d170c15a2b08a9e0ac451b74280ea0059c822878a0a6379d0220e87ea5e4447b00598de72042fb0059c8211e844a2b08abe26b89b20be851a157855a17986b1146c016720847a1129cf673b85062af8ac21ad82fa1149d0e1139c362ae8a9e6379d022358882656865e2cd45070059c8215e857e71a9b8274542fb0059c8211e8452743844a73d9cf21469d161658efa5ea8016720851a73c82fa6fe82da2888a0a0da839a7339d0a2fe8bba141a681146c016720847a113844a2b08a9e6e082b111ec0167209262745847a005a89e720447b0059c822b08a9e11e9d0a2eea6b668c82b111edc6a0059c828e89d0226e8a1e28282fa303883a6fe89a655a42fb0059c829be801672080722b08a9e113844a0ac416720488d101cc08e26989b2087401726989b20be80162819c69005c01673c87520be816671485c2745807a1469d0a01c82ea739847a0df80862218fda90488a69a79ccd229cbe245e41671709d1601e851a74282fa01c82ea0599ce60df88863fb90f211e80864a5900e0b787d27338d7e1e9447b4c58479170c0720f3807a1469d0a2e485b20c28fda90485c274088a6733851a7428be20d68b1e45e9c512cdc73a73f4b1f0be80929ee48a70be80929a747a72e4835a2f88c19170c0720f3807a1469d0a2e485b20c28fea42685c20be451b0be80720f3801673c89a697c9d020208baa1469c6a04b9d1616c830a3fa909a170c07e1f48125146c6460be45073688d9a32342fb0be816673942fb6fe806a01c83ce0de88863f790260be9d0607385067448d6614345076fe82fa74181ce01a837a2218fde40980720f385067428d8214645076fe82fa74181ce01a837a2218fea3dc89a62fb850617082de00c9cce02e81061f487e26a79d01141dbfa0be9d0601a837a2218fea42684f201c82ea2698a1e2829d0e11e92de7408bb602787a6060a70d) (ReplayFast.packedGroup 6 0x22096cd259d4d225994a96d5cbc28ed4beb3a480e1030cbea0308331644c3ce06158db03c98d93c3cd1e3c3495325494cd59ed67a54e80fa54c567b03c9679636c0f65f6570f4f080fa580401f0078ad1430ce4653a90c1325cc966f4970e6d54f7b3dea65d325dbfa6448c9663658a73268ca26d957df2d2a3e9321cc863b857af62997ae0f497dd277c8565e29aa22775c177dba0e60f9a1b1704df6e839841a8a75bfb3268ca26d45bcb273a425618c3fe618561f6f2965e328961d6f2cc9a3279621616ce0661696656edc56a7ce5b937bf85867d95b778459f9a0f9a1d96d3c6529bb5b4b67488da6b15b472fe8f116bfc9826bfa76d66dde3a88787e2886498b06599b5148c5222625b4378e81aa7f05b1331980ba2f98332a288cf5359cd66311535326ea2194cfc0f603e957d090c6ee0904e032f98cf937ecdfa380497701b897547fc40e4cf4a2728991fd4a5c06a4a5518f220935127bca3e27b4443110918d5e0c45296152df01b92dd485c03a4854d130279781341cd123418d1e0888b7d6c3cb0ea455b070bca04d31fc07a6f242433b18241294ca5231f49c72f389c56c0cb927575a3b2ef9a3937ece6637e5aff28d8e568c155a323993a944ac7621d98b2541cd12a41c51d747595a16beca723a953f34fc80ad6bbd1720455aeb253a8f5244c9120885ae79098cd1455d2864555a7f3678daa4825a7b3928e424a15a6f06a9f6d3c4ceae91a8eb53c3cf0e3c45a0b22588b22b4591711d9915184d34e18449c362889c13dfcd3a0888f7d662c8ee90b57ef85b8d6a85c57b70d3a1095c3cc9e02b52cf1c692cd585ccc230d8dbd4fcd3f23279bb94cace4694250c397ba5f9428e73e26549df2b18aca1ab47f79c583c91ecceaa3908e29076c96e29980f606589de355896e1ec97b642e90c24288f9e1fd8d7e0764f233c8a6f14c9ccb66bf4b27247822119ec67a3aa498b3318dad08ccf5629041e30789b4e6d08f2e6d241e36d081e269f868e69b41e3585970e69e9b463919b4a1969b424ca932666288da682871639786524ec8f166b98ece08c8bfe23b8b269f09c1600f802e9caa50a5fba6266be898a03f81e169bda6e6d15a9b149a4e569edb4269bcf426d24a6324f8a6116dc98616d4e6317e8e614c7e5724c7a7869cd5a3f0b882e61c286a568cc08e90f59db023a965656c09a45f59530d6a15164dd2be3cb92b564cc3f679a552b80ba212162a1f5540d50286f952a0f9a0f9647d91e64c83fa0ff9f9d64ce5e288b591f846a0d21019f01646dff616ba0d129bca6e64783e2646591f647a109398cdd23984dff64c992e1008dfd64cc56a15ca59d64bdee682d840e837592b963a589649d26e4e7856a15c98b5634d35e6344b8b2e28e722cd45a70f883fa169a011648d8b2137591f29b83d6831591b87383d2887490f1d887662438221645c0ae643db0264399160f5840a82b591783383f2824590f6c0a48e105a26d4d8d36202b590b9f596e65bd86f25d04c2b3468c2a36e590305183c941ece9a3134ae72b9907963ec2e262c58f763da0e686c83d288258f763da1860fea09963dc3e20f5a0b962ccd26088a6e54e4d3920d98362770539376b83967c453634d898b263d83da4e458f762ca1d61019f3162cc40a10383de7c858a76299ff5559d8b255958f3023a5c55f5e1f6835840289755675f5a0b94d3d34e55958ef023a6aa64c8ea9639c40e86058e3638a01a870858a86958e3638a02615ba1ad638c5a215ca015635c57263058d380898c7804840e7b058c38689f36103a1f162ec3de7e9535f4d783da0fda0354d7dec60f79ed50c5c3162d2a7f54d5e5c63ef4d176148d160c84fbf4d793553aeceba3ef4a1b8ec8e4e3aa8eb68e18a1a502556755998ba1069b0d62edee20fa9f1562ce59662c58b77c083da82c58b382683de83e58a75eb83de801589b62698a670c4fb3100a5fe9ea8fb162ac4027d9856a7de58a76298402752856a75958a7747856a746589b9ac989a627dcc21039c8d626c56a1069d49624ceca09686f6949a3c5623d3022b45887621988e80b858287d588f166856a80a588782ea6027fd5883301812561bc572724586b1669c31619d1b282e5863103a0f9617dc4672783fe74758532d18b4a70883c95d8c25a5d8a3dd612cbce93657fb155820e2d9804a0f257df0faa0355f5e44e86157af808a0121009ff154dcd2654d579b13c81ce06d9eb55e4c0ae13f947159ec0f659e5757504941e3ce940d5aecf4622756b73ce8d2d5abc6a692986b15aad6aa504895a50156ab25c895e5fd560f583982d5a6d7de55c51df47798365a5cf2e60e569338f962f3f28fc2383560f3d1984544fd13e50e982544fd43a44f9829415cb422d590553c3cac63c3891d56ccf2e5f455ab3cb968d568c7a227845b73018c3e16d558b42aa4ed434d5e208990d1559d34e833a19e0f99f551a2c68a9f9550354a83f6106a0994e7d39e540a20615aa0d1540c59e15ca0b5512df3a)) (q (ReplayFast.packedGroup 6 0x8bb846e7f88616773a2d1185c7ea733446f2e484029e28096027a06a8b487ea9958c7e02e842b12d8d51041c0664828a060f3842a76b810611ba2fa8b98616845446f76b83ce775846e33c83ce3dca2e28bb87ee2e4929694ba6553dcc3ce2e7903e3fb90f212da16e85a87ee351410701983ce10a9dae0418f728be9d168454f7376b8e61382d022142442b482a0be889a22a88892ea2e7958e40f8eea3fba22e43c8d461f487ea2f2a219041c3ce0198dae482842a11ba2f27f9a1164a580b606d806a3fa8f72740810511bddae382a1127f8a2ee708846e4a54e0b76b8c5e3dea10e7ec8b862f79c2240a9022409826e43a91123058cf63c98e093deddae2e7903e3fb8fde43c90267089fde7418d461f487ea2f29fd510aca0610a84b685d442b76b83ce019920a3de842a8bb8b922f792963fb90f299582121f487ea8bf8bca8b44f7b2818cf312da08110ac3ce745433b12d8a05019ca06482833a3de806602b842a887a22688a8d4e31795a22a89fc110ad20a0ce8f7a01980ae02e9dae779a88e4008f7210aa2e284481ce01a81061f487e2812a2d110ae88e904902202b840284281ce145406702e8db64828a060e783ce78ca21e82fa22688a8d4e01a903e3178b9e5638be63f68fea3fb8eea43a909a3dc8f6688b92de59aa21a812a44a1f4a0320418066257893210a8cf23a68f266f35e3302e9dae775a2fa8b9a116073806a40f8fea4268f724b781068b587d28125dd7a238ff69048fde408850e073a10a40fa2e13ded20a0ce8a063dea21e82fa22688aa14277583ce12d9fc277389768865dd701aa21e40f8fea4268f724b7a21a81287d212d9fc202d81ba0414f7b482833a2818f7a02b8d5212d94467465dcf027a7893deddae482833a36d8f7a5119411746ddae36d9411511c1ce06d9fd93ded20a0ce8a060f39dae12da08285ca16a185c06a2e781ce78c433b2818146344833a0b3861682fa21a74ba226749a22a01a8b9e1d68c5e3528be63de9d1a7f090da5e994463fd900623790e642081563708cf63c1a216775a20a77385b2160a22e87e8bb23a6a6e291b85e60395dd7166856a80ca1fa1a4a7f5746c0ae889a22a3528c5e2a88a05185c33a344861676b9dd67465de78be84028455dd776b8d121858a06051a78a0099d0e774c8de0695dcf80c827e0a986966234aa32f984be9998aa2847412f3c1812d759c29a09d8ad1747c2e28d19301746dd1e7f89d1a8be5d1f02b84028459fb2746e88e06d8899743c0ae2819d0e8bea88e40190822cc84be3c1a11d743c4028459c373179c353dec0ba34483ce185a0be88a806a1a68fda904a649185c3ce3de8d761854f7b8bea112a23806a9278699185c3ce185a116398e41ea2346170f3806a41a86990cec6160ce80ae3dea22688a8d4a39897f53deddae0ce80ae35486165fd9d668448e633289835354dd0e820433b18583ce3988d520f38d122fe8f7a82fa22688a9d1e352958e3ba833a88b4f7b76b83ce50481b63de9fb1398ca0612d9d1a8508d7685c4d53850a17285d8d523985d1f3448f7a7f080b6344a21a0429d031f4899d3deddae3de9d027475dc30a29fa976bcd76358a2f9185ca0618580ae770a112845a0822fe9dad770c61602b8d422819d0e2fe9d66889a22a76bc4b28478f069e280260d2a72a6118ca26005d6702b8a0612d9d4a02d806a06d84028be84b28478f06145902a4088f6e43a81062cc87d2757c8de2635d570a2a069752dfc21009fe1743e142100a171185cd420f39d1a1858e6141edfd67f09fe67f88baa59d4e63850a08285c9fb640f846e70846170f38d423448a060b88bfa12c8e6282fa112841a1167ec9d0e7088c5e2e6806e40aa3c23db8eea185a11a1f48bb241e4e6301a9d1e1d5869a3fb8fde3d99026708a21a3988baa2ec8519398cbfa8869d2e8899d2688aa2160c08a265638f063f68eea43aa22e2cc8e9a2378c4e08898a241c8e61747dfd67f09d0b41a8301146e22688aa22e3178519741dfe27428eea7fa410b0c08fea3dc806a1859d060425d1b0f38a0612da142820a172745d06a40f5d131429fc1743e0be841a0e67ec81b601b9c2202d902a3db810208f828a8005d0306d9d01742dfe65639fe13dec06a8b4a21a7f58b9e3de5d07882823e0a2a031740cbaa01a9e313dec1b678c473b7a7873a13b4b23209812509acbae0b880ce9a484b60218b9609a8b2105ac1363de816973fc34e1008b9e59a913244ea4128e6a64a00091f573dc4ce4595cf3342a5823515cef203a3ed739cb922f887a644791229048fde0cc9ce3000a301735e65e001a301733c06e2e38616944a655730c5fa2905c833fb90f23514807768811e20188227ff5c6b0219cd549ac87229a495b2568c1b257926924ac92a53443ab2f88c1a43c83a9714e57a2675c37a23a8a23805c2306d850d351cd469945bfb3a4a3515b3cbc6114a6a505bc076103888205b918d555c08e40349672fb9555256c966256a73152acb86) (ReplayFast.packedGroup 6 0x78080868458c5e842876a7ec81be23995a2539a0828cca745000c06a36d9dae001800e000a2e60bf9fe5000c06a001800e4829dae0c680028b8a1727f88be606fa60d000cc5e066842a81e87da41a91f6000807a0b3850e40a902290c90ea9928cfa2399fb510acc5e742a1665689fd5066cb9e85a9fda02f906a0c091f68b2807a81e81990c6d19248242ff06f94110b3c1be770400f482808676b8a06003a2fa8b984b685d82ce8b5a07a8bc94e21f49ce50b3c2fe49a400f48280862819dae0ce800e81e82ce8bba17273982ff1f4900d0b3cc5e81e87da031814606988de33e90ea382419b8b7a16a8189bc69128e728ba400f10a9d0a8b4400701a9dae0199e7a7a09e860039dca06f88e6143902a408a39a3e291f60008006066400f0199dae01a9e7a7a09e86003833a78641031f79269003cb9e31782ca2f99cfe41a887247d82fe79d8002003807a9929dde3fda44a44490e67a28df232a406b482810211b920a04088b22259dae0198a061bf83ce74c889a780808601aa69e729814613a86964c09d6501aca06482a11222aa1062e6875a3179caa728886a12f84b6847a0823c1806a0b38be633da10e453914a2e9a4328de911239f8e6a39c831a0308ca617285ce2a8cee6373489b74c83ce48288b222588aa76b8a0605182e21009d8a7a0a2d202180822ea889a1858a6a02980ce12c8dae8cea11e3da8f064c08ed660e4a6b7529d320f3814635484ea5e986964c083ca3da8b462d9827e097919662b489b281920a10088aa8b4886a12d8d5201aa2ee1e987d253847a72ea80821dca5821e94703031897e06946ff482818e040ddae019920a040a2fa8459de67a180861c09fe62268dae8bc8a6a85d847a3fd8fde1bf4a6b0339d5a8b583023f79026910489b3449d0a8b5470348280660409e862818086779a11676b84b685d900e1f48826204a2f28b587021e941030198a064828102213c0ae9e280861f9de021009e81040ddae019920a0f3817a0409e021f99fb29a79aa682047e7040a11231783ce76b8a061dac4b68208be612fa1023c1850a33d8107420902d040c3ce76b806648281060408dae1da87e67f8a1728bb90da2e29b023fda2fe1f48fde0a28bca1a6d6421a647e741a86ff47d807a10886fe204899d1f6cbde2f9a16d1dad20a05e876a9a79e811dac17a0f3906a47d807a1bf84220339d59108c28a77741033448422040876a7f8a2d21ded0da92783011dacd1241a91f61bfc28a590442334480a67429e75041c3ce76b8a06041833a85c84be8b08f06142902a408a39a90c90ea99284227384107281920a019817a0f39dae12d842a1da81061bf470394b83011bfe1667868812403442b040810741a91f6000850a906a649040dd0a859406b20994e1019c06601a8db6040886a82fa22688aa21e3538c5e04186fe10aa2251bfe22688aa21e3539fc206e80b5040c066482810211bdde6063c18202b410301a810284281ce746410301a920a0198db676b818202b84028b881ce28180b612d86fe85c40b7752a8d2758406b019886a48288aa040a0be889a22a8868b9e01aa2221fa9cf101ac102482806688a886a82fa2263178d4a041846e7f088aa886875a2e7806a0b280b68508be643697a63fd908e439877a3708df626d8f5a88b40b74828066225810221aa0be889a22a3178d4a041846e1859fc222aa21a1d6886a82fa22688a8c5e35281060f38a06482814612ca11e3c180b6145818d185c7622c945172d18bb20f2a22e7068eea54b418f12c82e241c941d02dc0b601a82ca7499d2e051828a759a0324c086a287e858207b98be3f690ea3d3818e2cc446f8898d4a10acc5e28184b62a8a141041cb9e987903d040c06648288aa21a810204180ae11b9de610aa10e84186167ec442b1009d4a8bb86168b4410748288aa21a83ce041a2f2845a2d61fa8a69040ddae019920a22a886a10a80ae779846e0409fb206d851682086ff226a88d145e11248288aa8418b9a225886a2fea1123179ca602b9d32281920a05184b28478f06145902240990ea4448b3232988de3ba82228468bb27479d65040c0ae752920a22a80ae100a2d221a8baa06d80b602b840201a920a145902a8e6a3ba3db83061de81020819d5511bc0ae7799dae2488a0611ba11212d8c5e2a8a08111bc0ae7799dae281806a1009d8e761a2d22ea84b685ca88e7438ff642387721f687e6a238ffe41f818a02b920a05184be2a8a11e316884e33b83ca7a3865a42e87021bf822e17490dd10ad8fe01941070f39dae2818106844a1063178b9a32b91323d9a41240ba88e708a08212d9fb1041c3ce76b8a0601a869a3f68fee3f7a4123d99026a239c2241e810612da171041cb9e59d4067019810602b8dae281920a10aa0be88aa2262e7a2229e28096027a03288687ea35191221dd961d10ac0ae281920a779846e843842a7ec8616773a10510ae1128438b869e2809e84187ea995911e904a88e10a446f02b920a2818402)))) (q (q (q (ReplayFast.packedGroup 6 0x60ca81e3aa40c704f80da60d81a6608913e4ca969502dcbfa3a88be901ade5a7f3a29e457a1b1019e1d279fa2ee4579fdd000d20a000806682f80c601a8102850a5d28888b228878db6889a22a352818202b9e9e7f0a8d202d88e66e182565c8406b01981068878db6031806a0f3920a021a22688a8d4a317a0be2e782ca7499d2e0008102850a5d22f9a22281e9632768a21a2fc875a02088721918cae44c913a2cfa3ba484877237d87d291aa22d041c0c60198002040a1429748b2288841030c680c7000806682f81020bb83ce031886a88a8a0678e8356850838a88884b28858f062fe84b68898d4a2e7920a04188aa225a21a185a22a8858f06749a22674b81460a29d6680c93021a89d1e87e8bb214581ee88b80f20824103031818e48240c7019a22a281a0be0009e3a0d5a1420e2a2220e0a20a12ca2163c1a226352920a03182ee0f39d2e2fe8a2612d84b2749a2269e28102041802603ea69a17ea7a66289981031c066281a0be0008356850838a8888382882920a889a22a35284b212da2163c180c6041dfc288a8db688781ba239952209c94e5031c28a80ca22a12ca2163c18bfa8898d4a344a21a03181063a695fe88b8eea6fb410731482f61f49a0688b40c7889a22a3528b9e7499d2e09d828a0a6a032031851a88b913a8e699f5031cbfa28984b60b88bb23a68c4e2078802628910a17e8222055a349019c00276b80660f39d3213d810607a82ce354a5d20d3835e843a0e68449ca64828a060318db6542951e3d08eeaa4e8e9a84640c705180862be9da258c889671a882603480c629084ea3a486961fd42cf0c6810507ad20a03a83ce2138a05066c4028bb410704180667798a0600080061f9837a12ca11e3c19d320f384f676b920a7298afa09d82ce5488db62258afa051827675982ce4c093fe04a9515041c0667798a06000800601e87e60de84b28478f062fea11213d920a040c3ce9e280260d2a7a65378ca254b406748280ae0609dae000920a0198106844819a820a5d2843a07a8419e9e7ec8b2236d8102842419b0c68065041ddae000920a0df834e7a7831a7eda16e85ca07a8598b2236da16a040c1be21c94d1030c0ce0218805019c002019a1160de9e85019c002001807a2fe8a0612d9cba76b920a0198db60309ca6844a10a7809fb20e38976839a1062898bb68129bfa31140c312d837a7729e7a06f88e612c9e723c18b32041851101ec07a7808396843407b0df837a79f4067000800672e9dae4828a06019807a0309ca68449e027ec8c5e0e5838e06da10e8398d122fe8a2640684b2841a1022e68f06144902240990ea4448b3232a88de3ba89c28468e920bd40c301e80020019cba76b920a281837e0de83767a09e7e79684b279c8f063449e76020901a2fe8a262e79c0a02b84220ee83b6040a69a03880463a4860203082f66138309040c5fa9f4407b01980020019dae4828a060b88dae344807a8449e028419fb2317838e2e681b683984b28408f06144902240990ea4448b3232a88de3ba82228468bb23a68f2233f407b4828dae34480020019cba76b8a060de83767a09e76796808212c80ae2e78bfa79c8f0601e803e01183ba0ed833e030830a0839e4e1608421030cc5e70282e23f68fee43a8f662cc8caa2378eea0559e8a7598bb223ba7bd01ecc5e9a685ba17a9e4e0a29dde16081ee1508fda07a90ea10f82d5019c0020ce8007429837a0d39e19000c066000a22688a9e3a35280060f3806a01e8db688780c27f0a8d22399805030c07a36d890e0f3806a4828086889a22a3529d260bf8a0501ec3ce01a886a4828086889a22a352a0be2e79d2628182e222a889622ca21a020807a030861629a80a603384b2888a33a8478bde0b38f066fb93962e940c382f80821d6a2263528b9e31782ca7489d2a28184b612fa1428478be63c18cf6453914a8e6a4328eea37a4448306030832e1dc921232985ca17385d22938df62a8407b22c889622a80860518dae029870229a406b48280869e28a05001c0020199e3a48280ae0018db68878182889a22a352a0be482806a888a07a88688725fd406b889a22a3528b9e2f78102886806a4488212351a22e1f48bc901ae22688a8d4a2e78fde44491f6146807a912a031001d20a019800278e8086889a22a3528c5e82f806a0019fc20668dae888842a033a1424ea9ce623787d2264442b2e79d5a046a21a1f49c820c0419b34480a6886877a850406b2e7886a22a8cae3d7a219001c0660009e3a031920a021a22688aa0be2e79d5a88683023fb90f240387d22098d468884003019920a2819dae01a890e36d8002001819a779846e729a10a10aa8d27ec81be758446f0669de6281920a019806a36d8002001890e76b8402762a2e210a800e02d442b0f3920a02182ff0b880c62bea33a12fa11e3c1983a0b3dc1a9e7419b482818e000400f8b881be7f840071f9818d000c066281920a00083ce213400301a8db676b80664828a06000a112) (ReplayFast.packedGroup 6 0x1cfa2160828f06203db6659892e66f5476b888a20a1c885ce47747230e6836e78ea14207ac08e9a7407788a8d4a2ee80763a68ea2a01a22e41398de80c8eea4d49bb901de20a1d5871a88a8d4a7499d2e477820a07a8eea88b8e963a287226d4964a01d862a03c9f4234b9e3a0269aed1c8e22a3528f2e598863667741eb6d89bd2597807625795e203ca5c1059c06e0318002059a222889a22a3528392315a76688b81ea6e0a786026889907ae20a1d58e8254686ea6d79bce6b2895e59697462b7a89676f416701b80c6889a22a352800207a9f4201d81636d79b523d09b6101dc88221ea21a73ba21d01bc00236b88de36b806e0008db6031a22688a8c5e3529cee88681622ee8e9aa01995a88ba0327d08eea01d416336b8c3e36d9cee886a2260b6a20a1d5812678e995a7d085d222084b2850836a49094065ff864a0c1406f0008dae237800236b8db6031a22601b81622eea80680c880e115a21a6569f4222081e226e8e2288b41632eea80688aa3ee886995a7d0889a22081261cf854278ea2163c1933e6bd406f1d580c6882800236d8dae88981661f4880e209a21a78e806e1c89f42174888246384be4279fc23e181aa04c81611c8c1ea36b416736b8bba889a22a3528c4e0498b5e2fe9e3a059a142150836a055416736b8bba0b68f223c08db688a8c4e5dc898e2fd8bfa1da8f0e850a18a5559e3a0da9b11031c0c60008afa253816663788069d888de0ac80a2a019b82292977ea368a763a98a361c84167253816676b88b1201c09a060a3a5143d8de9d840df05380d706980d6037416725380c6000850e25d88de3aa8afa76b88066e081260ac8aca059a761143ddae143497776b818211b897614349936ee9baa3cb9bbd082d522082951d22ec8ba90b49776128ea9253c0c636b8002237d17e637a3b2028909522ecafa2b1a87911bcbba060a4d904bcf365d640c7000812e031808e36b9dae11ba7ba04580ce1cf84e922cc3924ec8655226e8221cf8f1911bc08e1d5846e9e18ea91fdd77e04546ff3cb98a661f9b65031c12e36b80c6174800276b87f6201865263795a620d81e61bf802212d8919201c1023aa98366089b823cba82290b98391fdc37614684b610f877b50e9821173e42e3918ece17346ff07988de1bf45cf3ad8eaa29ca969079e3ee24989928b7a2ca7e3a2e207987ea173412f000918604b45cb17289ba8b645cb81a9ed2220a05d170ca722bd931d04bc00263780022ee85caa0185c21f480c61749dae1fd812e1cf877a3a68ea21948c3e27893c634b946a54795824ef477b0008bba0319dae0b6877a31194122fe86151decdb626085420888f2104bddae14681c212d9f9a7e59f0e317a88e2f9873e401812e7e145cb00098de1d585c21f480c61749dae1fd88061de838e5048c3e0b345c30008bba0319dae0b6a3ee226a8061728e9a3a88652278917e009802a00da69a170876e18588b250445c31469dd217045cb0008bba8fb80c617482da3148c4e5dc8db62d78bf62fe85ca263876a207861676e9e8279d888253394d63cd94dd185c3627c3a172859816e22080fe4ed45cb8fb9dae75785c101dc88201d89ba22e45c31859dba7a09e861729e767868c5e2e68e02a2685c1226c0028fb8bba03185d276b875622688062538c4a5048bfa1dc494f00080c6174875620182da12c877246988b3192a63d226e3ee2ee8c4e2fe88060b387731dc9e5a0d79e191dcc38e1dc481f505941e3cd940d201c4be146480385ea16626ea00d1dbde76407876d1fdddba7a09e861729e764638c5e2208b9a424477b7dba29e05ba2911dce1529768362501476b3c884be3c3470376e9e822209e751bfe3ee26786fe53494ba542894e7e3a2e2220a2c91bfc616191ddba07281e5185c1c27e69f9670d9f0d146c51a76e81ae77245d311f9361173c1c205b45cb38e9db9150d77a6cb9525146c1b60709eb1145c1c27a141070419665031c0c6000809a10da696045450f1d5846f1c683910c6c31a40783968bd431b4078eea0e5a2ed031c0c6000831a07a843f10a9e7e0d99e1910ac3960d8a16d035c0d6069431b02684361389dae0c6995a36b982260d943a3cb983a0eec73e57f43939b593969919bed0ddd51e5428f4254641570c1815660f433f777901e7a29e7626e98190cec3060cbc0f65f9431b0629dae6568dae5fd94121d586ea5a0982255ca6060c2cdc657843070b598da03d82ff3cb97e90b5d56e3cb957d0b3d3d6503862650542cb7669d7226e9c71004de2e7a19e1a142902a408a4328ea8011055c15603d9b363cd9b1d055d54e1899651041e52259340c70318002026843604181fe055420b3cb950907fc73e13941ef77283967f741eb6568001063dfe27f59faa7fa9fca3ba8ba1055d95a0404107026813e036810609d828a0698b0e036831e4da8b42a208a2617a81fd041d17e040c10279f838e8a641030e5839279640c7000809a10d9dae6568dae03184e61cf806601a8e82)) (q (ReplayFast.packedGroup 6 0x40827613381260459cd229d804609b433f0198a0612e84c247787560018652021820a34b883e9c1880e1bc86fa5be42cb000800e031995a2fb8a0632084ba1308d3e1d5829a0a28e9a3a48ea271e8ff20b28d76844a06a85ca2fe0d385b247342cb477899200182ca0218126768976d09bc2da3aa826e3ad431b8b7a16a8b28b8e6f1418f35d8d868b840c70038002031816f05580660e441572eea3d9031ca0612e839235d913e844834e85c406735d8d7e8bb400f00080660318d222be800e48285d212e84c213198de9d88156059e89e0ac415748288de36f898627681566d38126146a63e20f831a51e93f9055db82143a5e5003c8063e68a0600384ba98f812600140c70008d2200080c6174920a0198d420ea87061f48cb229d84ba13084c663781562f387fa3a98a3620e808e045a6fa00f977e0f387c2083818e05ba63e4ef816620f85ca51e93ed05bc14a06b9f927e78b8a7c34157637831e8fc808e0f3851a059a63e4e4842a05b9e8102aca7605580aa0cf44634f493ce3cb93c10eac06603185d2482800230c8c3e170918612e84c61e6851a98f87723a686161db433f29d87ba0238155059e2ce7f5a61285940c70008d220198002031809a059800201980c6a3b809a365846229da81e3aa8ea62888a2e28d93ba030873e9ee84d909bcbce4e241b70a2829a42191963759d65031ca060318b2a12e84c6049846e001a63d031ca0632081460b88e663508d9611887d22608a76088886612e8d1a131829a09d81b607b8b4a2e0826e2b48c860ed869a02b884e98f8396031426f1419d7e7168b3673641ef3d58b7e3a989ae6e641b772b9d827379b02717416745f8dbd055e78645440670008d2201941430bc8655019c0660008142174920a1318542146929204989863f8a85a36f4143019818202b800215084f6003a6b636f88aa261817e2be828a9e189e6055400f06080ae21a8a0612e84c6354800e36588aa26180c6050833604987e5050e106100a2d1031c19a843400f003840284281be7ec40670198d220004077026831d01ac29a0509d65019c07635080023498d1a09b83aa36f8066023a61676887ce150898e208806a04585d203384c21d592921fe814a5df80c5052c16606b8149059df920d99f0d031e6760318a4219585f24db818e06b9ed27e7858a7d8414b7f783667ed406ba3b87d201985420239da208882da000829a09d828a5d98116115886603384da1c4870a1cf814a73481662f38069059c31e42b8b829fe818e2b49cda75f9d521199b3101ace1a26ba349019c0661468541019e8ee0008ce6150806a026a7860a2873e9df84da902806607b816617a8655019c0660cf81b67f89fbe7fa8b860f78c623baa3c101ac10201a80663a098265a1843f55d88e260243ab09b800201d8d96150918611b426f000807635084d213185d20a2809a04fa7ba9e181869df83ce902917e36f9c521f4843e0cf850a40aa4328ee826e3c2a2ce8bd807e819426f85ba17a803927a859414ba3b809a38880c609b83ce87783228dc818637ea7fa063814a0658ad25009d9ea10426f142902a408826e90ca3aa0ea8682307847a53d8e7285746838bb868287443ab7f79fbe7f89fb63188b860ea47233cb9b6d108c1ce0709f8d059c1b61089e76793901e2e89e8901dc0023488a06482807636f81661c88c820518d420f2a7be12e8d260f388ba219898e75987d21419ca67369ce675f4723150869b4828a0613183b602b884e06d9d4a7ec4167482829a01d8dbe281920a3208146350872213183ca12e8d260f3817a22e886626382760a281660018506768945a2088ad25658dde3b8416705980c61428ad240aa7fa8e69bf21a64723099807636f8a0648281461c8898221984ba22e88f20a288b123cc006021a70522cd36e62b86a22b49ca671c85b2766472301d870736f8463349898d01dca064828542173872201d8bee2ec8c4e0b88c821188d9605184c60f298fa11b84ba05e8dd258c9da220288ba29040772ec8bee32082e209980762dfa34637687061ab4723482829a3658a064828c8215081460b8872213183ca11b84ba349817a81e96327688222219a56e09d88b2202a8ea26b88ba2b48dde29048bb99ea6751c8cd962818c8217382e21c88c3601da8ea23c86551c8d20a812872222cc542049846e1348006055c126150828a055833d1c8c28a27947071c18655173c4c21d5446f5119e7a06f9dc9059e0827eca10e2e2a119031dd7e7369c5a2e29d9901dcb7262c406f59880f2548400301d806e0318002059a22a1c895fe11b873e17347238898d4a47787221cf83ba3c1a2151c8d1de8828722237a2211dadbd2098974911bc46e22e416701d806e0318002889a22a35283924ec8d2e1de81661daa222315a22e6e0a78605f88991dacbba11ba8062264167882862e18a965901dc002031806e01d81650eed6626fb95223ba80f288b929278e4077889a22a35280761da865234b83ba35291de) (ReplayFast.packedGroup 5 0x1c68d3a34a91662ee8bce8888c5688b44670cfa2260e48d6a055a2210cfe226281920a82f84ba850829a0a2a0320cf839234c913e0d5835a78ea22258c95fa0bd8d6688699aa88b433f35a8d72888a21e44fa8020ccc35678e430f6d09f41063c002003830e348a2260cca22236f85420639f4217484c67f081aa78e81264a48986204a22e8868e723ba88826da418f3488d2602685420cf9fc29e1a22e39c8eea06381966e7433f02684d2850a7ba9e19e3a88b837239c95c50ccc002003830e3488d9688785426569f4217481b21319fc10c3cd260888d0e3488d4205b8a06482a0be13084ba13187568509fc202f830e8888dbe0d68be26c083321f48ff62638126423886a22a9e3a342a2190c3e0be7499d2e365a21e0c39e3a06e8356207430f021812620a880a768a8ea2908e56195426f06e9fc1079c58280c418f39c8eea5d4416f0b682e2281414b3848535031c4221914067019834e0d9a10d019e0820dfa16d003c00200380c60198afa052920a1749fc60b684c205b8e4641c8f162f4a35505bc5d209b9209052c066060817e05d80ae052816e13f84fa98f414b1a38d2a0f2814905bc18202b820a13d91dd052e3a628140670528d3a34c8d2a05b920a17482da13091662ee806505bc18202b913e13e84f60dd414b05b818202b839213f8541031c00200380c60528e460798a0617482da34e8d3234a8996a07818e1c691662ee8ea629d81262498fce8b783965a641e7000800e031814a39182e2320868e12e84c21318d3a34c8f1645989962a98d820cfa8ee2ee8bce433a8223a9830e5df8a7604581e50cfc18e2b38abe2a98e46482a79e05e833e045812676887be29d95950cfc46e0019411052c0c600380020cf920a1748156019c066055877a0dd84ba13181490cfc33e05580661de8156026837634ea786265828a9df99ba8bda2ea0e581be7a2a7ba7fa433f0cf8d763618066844a2e22c89e820de913d0cfca06173877a0dd84f602b817a12e84c634e80062659da20cf91ba06f9fb60d39fb10cfcc5258c880a52486550b2cbce387a4663948f15031c00e00080c648285d205b826f083806647784ba131814a082420f32082da2fb8bba34fa3f61308b0e29d87563a686523a4a8068ec917e2cba8220ed802e2df820e37a416f05b9209031c00e00080c60b280660cf809a477820a13d80ae6d38d2e0a6828a09b880e9e198de9df83ab264828a1cfa05a1be97125cd92e6551426f0268756))) (q (ReplayFast.packedGroup 4 0x597951e6e58ffa6c94077063807e000800e0cf8e6688980c28888d6a2e182d20cf809a889a22235a820a01da3a64778bd22f381826d38eaa9328d2e0ea83b9030c07e000800e063833e030820e17440c3000800e063995a0cf407f000800e063833e399a22605b8d423498d0e030a22236f8b8601f82d37d085d212e84c68509fc22f898de11ea21a1f4a14e46340c30638002003833e3658c3e237a21e6378126656a21a78e8b167d0407fa07a22e3aa809a8888b860888d423999d2674b84ce1f48a762618ea610d8a363908e4e3d5a18a2f482d2318a21a20e875a030a1422f88c1244791222cf908e372807e87e98ea80c44cf201898d11ed8de049a21a78e813304c81aa52a44677f08b36850433f399a226281920a82f8b9e12e84c2131a1427f080be119847a0cfa2221d58e9a0a2a22e133a0310cfcd6a0cf44cf3ba85b267799cd11ec46628184ba85084c67f080be130a22682f8b9e48281463208e6605b948634c8d3a0f2916606089968878d72249833e30ea221119ca0612ea1421319fc202f84c2889a0be2e7920a3998d420cfa22230f87563a6828a88b812680c8eea78e85b20d597a90cfe5d26f1418f0038002063833e889816e1198d32) (ReplayFast.packedGroup 2 0x20f12092ed063e82e21e88727e2416f85a9e1a06e9fb5030e1ce0faa10901fe0820faa13901dc4c241c400f4fc81e1000c18e003a22605b80020cf807e01d8e461a3871a34c8d3a34a8f161d591663b386522f48bba2f38556886a22288b8ea687e8d6a3ba8a762e8972a))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,31724757052),(1,3392558813812908585),(3,8458845255948884),(4,295085089793931354929980526600),(5,55399466),(7,2310084218940549592243),(24,66968787),(25,4185966545613120041),(26,4511848054402947213),(27,8953340125794825),(28,43324038),(29,8988469490177698),(30,4185966404416070185),(31,1737062242565716204070),(41,16039733435017),(42,8777501243183781),(43,88108),(45,4493798471515860135),(48,1921854083213476001837),(49,1921853905645966746129),(53,4439367835583061642),(55,4439367835583075983),(56,4439649723683007655),(64,4185967778805604905),(65,34156376088),(66,61126330161709864980276772201042438),(67,59853449),(75,17471421858334),(76,3842321367702025),(80,34290628281),(82,17144231078584),(85,17074705257125),(88,17074696020044),(89,7753504249951372),(90,3910693898951172),(91,1921853940967777782801),(99,3753903964982385212),(102,2180901762968771123749),(109,8635869051848845),(118,3981272690733585),(119,4903334301642531340),(120,28507678796),(121,1737169688483731365925),(122,43862665),(123,158112739727438867494925830276250),(126,32932980379),(127,16380111967374),(130,34154274832),(131,16243074091148),(136,105667),(140,603152198860711980064916630),(144,2255955631571495455),(145,14100519989777),(146,19257708261908),(149,14183752285713),(154,576570043540108270653741705),(155,1737169478821546566153),(156,17555464748174),(175,9612010123181582),(178,17556816886949),(179,65032208),(181,34124091416),(190,2273726899629872650),(191,8950591208591400),(193,8950591193621001),(194,19735529140753),(195,1737169482886199402513),(197,12805892819605),(198,287705929575987114876993556486),(203,7045401008153097),(204,1737169266270592585253),(205,7225763712521),(206,8950579781181961),(221,33348968464),(228,34156437616),(264,3753619180717613577),(266,4185966531651588617),(268,25412061740),(271,2291111460929760411153),(272,16868134976171),(280,66596880),(281,233159054498876502444809936936),(283,3753619328360014353),(321,4186777297999651369),(325,2198554044333031694861),(326,3391712739615334929),(328,16593398635181),(336,66711568),(337,1187615046803840412774562),(361,3176525659607685669),(365,8777497611432072),(367,6407892711269912),(372,16243075667084),(373,898959164214650060684825),(374,8597930790430773),(376,5588936221332884502),(388,16241463478412),(400,2181820919266419214),(402,4602449121966916770),(403,14046818465239064),(407,6626779440945289),(411,32400311981),(413,1737314859203776244249),(414,1178151776774779635327138),(417,33738286738),(418,1182753896725522791618731),(421,4006951489216804523),(429,55407795),(435,2291727934506762603656),(436,4403895196725768),(447,161289303416499766230911334504977),(448,2180253247106538829832),(456,4584396981268431436),(462,4293948140301130377),(474,8953350732177425),(477,7082196636039131669),(478,33348968488),(479,66974449),(481,14538715573272081),(487,16455825729186),(489,2021312224493325861),(490,43325997),(492,8777913559263416),(497,2092913033848825864),(501,17143556845752),(502,8175715895529020),(509,28493288068),(512,2254040225189696141350),(513,53824141),(524,8775229331048584),(529,1626308801674851144229),(535,16386830994574),(536,8458432382542353),(537,16451657373322),(539,4367239045208172204),(545,2143214871364120891942),(546,2038869295147262478),(550,8988395399620748),(553,2143215221273492738599),(568,3876957330354705),(570,3418322745441809),(573,66974961),(579,62496963),(580,14320815146638),(586,4330717656757084688),(590,16520375738904),(596,7185390113165840),(598,16520107311697),(600,14045646463560),(601,16524813635749),(610,4602088394321568271),(612,17487014977620),(623,17143019446473),(625,16868810250405),(631,3700107065175398026),(635,33480339607),(636,4602520039787431074),(637,1126911498020117295633),(638,8636831930618516),(640,1173383275489212345697400),(642,6626779710703756),(646,4492283066124687525),(649,15835324567191),(658,33480354509),(660,1533409159787852825),(661,7448935515048132113),(664,4262747667444241),(667,3753621669412905005),(671,66952887),(674,2290928897293041177),(675,4367273267508898962),(676,4602448570858699938),(677,1736990112672211292710),(679,12942928595084),(688,32946895013),(693,66611240),(697,23380213668425),(703,4602520035490623650),(706,31998188167),(711,8777846584881336),(712,61186697),(738,4124282219154959),(754,16863704746637),(758,31854512772),(771,17074675040820),(774,8458294943588881),(778,16592452817584),(801,17488499274923),(803,17074675040798),(804,8597655107217461),(805,16520099977824),(826,1737170257492674095116),(832,25550480554),(833,8988677405264034),(836,31327619725),(837,6662652217611941),(843,32260022326),(854,17555442942006),(859,4349859687687105200),(864,17144227412181),(876,24474635909),(895,591071923398432836759609901),(899,5588619562386745881),(905,1737314866362547202601),(907,32944525497),(919,8989153061072546),(920,2021521471534288393),(926,32245084724),(940,17059232901136),(942,7755433906362533),(958,17074675302964),(959,2784589441151505),(964,4494257107996086456),(968,8988606929140898),(980,31993716899),(986,1182643179880368784874116),(989,896327513966534466572),(991,17556010027170),(992,16517134860854),(995,2002345645007969798),(998,8777501773238960),(1000,32274470565),(1001,16380783041575),(1004,1116178802755366868507173),(1005,66684537),(1007,4257884090183741485),(1017,17059238961716),(1038,9856648229432337),(1040,2253823699325828737036),(1045,8988401173363874),(1046,17139791923348),(1047,16517134838836),(1052,17554119163042),(1057,64342227),(1064,8460632641868942),(1066,12425583190874120),(1069,7442766772962079761),(1072,8989158306849484),(1073,17209721459866),(1075,25009673893),(1076,1750107985870594574),(1080,17488500074682),(1086,66974446),(1088,31322885769),(1097,2273548092224329226),(1098,62490254),(1099,2161662320496036829733),(1101,1921853942472090087977),(1103,65134632),(1109,2236405681570097748642),(1110,8316454739974189),(1112,2179892397837290326036),(1113,2217922979068116565154),(1115,12942929370763),(1117,785105595571998831121),(1118,17074703682725),(1120,14872044203187),(1121,61164169),(1125,8636831934548116),(1127,8354870812833434),(1131,1700312792289846775332),(1132,2180036229888750148132),(1133,17555456611470),(1134,4186670920545378345),(1138,8776878598490248),(1141,2301023187322036889732),(1142,8989154671685282),(1143,34154274856),(1144,8953349390262369),(1145,14872049166469),(1146,4403688677065388068),(1148,10068167183053329),(1150,8597930794108981),(1151,5992632068366893),(1154,16243075664012),(1155,1626381143147302636052),(1157,27563993227),(1158,4494255868762229910),(1167,4294054382629904554),(1169,8811376984816277),(1176,8810758510844570),(1179,3320853479591800877),(1180,12944003913359),(1181,32939009701),(1182,11407790846519817),(1183,2217886914535896995994),(1184,31859234459),(1185,4367980190405057186),(1186,4403688673844193292),(1187,9857678891561489),(1189,20080191621641),(1193,17143957401784),(1200,3428939870648695853),(1203,66974927),(1204,2217814681019461767318),(1205,32140284588),(1209,3418182885061137),(1216,17273598334602),(1217,2254039801739206746124),(1219,2199420568770440624173),(1220,33348960308),(1221,64346835),(1222,2199384611858842474150),(1224,32400841389),(1225,4367980190407951522),(1226,66974415),(1227,8318033647131149),(1231,17471677669897),(1232,34274898096),(1233,34274898093),(1234,32932195507),(1235,8315629300946989),(1237,870541850795745584640045),(1238,34123072052),(1239,4257600687010240020),(1242,11358345694340),(1249,1078270508649607589013516),(1250,1178151740606210692957338),(1255,4401999416510147120),(1257,34279881870),(1259,16517133811766),(1263,55617552),(1270,9858297366852113),(1282,17136699139222),(1289,8457047932977210),(1291,17488064594462),(1295,33214027453),(1298,2253715542005131796492),(1299,16041222711973),(1304,25413634697),(1311,1015996634260212034577),(1313,34290891963),(1316,17552509595286),(1323,1700276766653921909261),(1324,32530851477),(1338,17143418954444),(1340,27425588877),(1341,8600954972960825),(1342,17209454072986),(1343,3807662936205324825),(1344,4257883677061574701),(1345,3392558803611570697),(1354,2253823701251048630832),(1357,16593123646128),(1369,4257884090190032941),(1370,28506630153),(1378,1750392826890819592),(1382,27431622797),(1385,4494045449186019464),(1386,17471549755422),(1388,8949629135909928),(1395,2356454056207012955298),(1399,16593123909296),(1400,24202295128593),(1407,34290916542),(1411,34124390952),(1413,8495198403649709),(1415,16520083429912),(1419,5174288396668660249),(1420,61190793),(1436,1811173830022269007913),(1438,26851418633),(1444,5174605056017459737),(1450,16520080302632),(1451,3429363253768696978),(1453,16517135385142),(1454,17486989017624),(1459,31856085641),(1466,17071106064),(1475,13756791009289),(1493,34154237968),(1496,2199942180328199199),(1497,71305),(1504,62218917),(1508,11836422645809),(1510,7328126363509257),(1515,4257602202086955540),(1517,1921853866328222618151),(1522,34156364312),(1525,2180036724958357906477),(1527,32677943980),(1531,4259573764133779494),(1534,12806297311403),(1540,34156363800),(1552,34156363806),(1554,32928516749),(1556,15761771681963),(1558,8740308532881944),(1559,4023696908755169325),(1560,4257883250225338893),(1561,2180036653761758779940),(1562,4022990733028108812),(1563,3807312189445138980),(1568,17144230539401),(1569,3320924260654934576),(1571,1050398291188904394306698),(1572,4472546355854873),(1574,1116538622845715538274861),(1575,4259256279864985613),(1578,1116178801904413050161676),(1579,8597929985124405),(1580,16662522611874),(1581,2253571004612508670500),(1582,2254759108830943270412),(1584,2254760379191422638634),(1585,1626381143155489920020),(1588,4257602199937374740),(1589,591071904842752242809068074),(1590,13756786811401),(1592,4401999415700646442),(1593,1644936745538219693069),(1595,17135890942601),(1596,31854774921),(1597,3393192961734897709),(1600,16105367230093),(1602,17479759347775),(1603,8316454741559341),(1604,14037734197293),(1605,16243075667108),(1606,2253679091545940451364),(1607,4402140014942677037),(1608,2236405538076844706978),(1609,590826360341536381848544813),(1610,3212767088534905901),(1611,2179928567370700315172),(1612,2180035238952417630728),(1613,34134082100),(1618,29583825061),(1620,1737314440083822105125),(1622,61164173),(1634,4602448914733434018),(1645,1921998832548505221168),(1646,17074698119792),(1654,3392911280600062089),(1660,8776878597959816),(1666,4511425017169654925),(1668,43321389),(1673,43330093),(1674,4439755276799274151),(1676,62212745),(1678,17075375806636),(1679,49378979),(1680,59853357),(1684,64309805),(1685,32932979365),(1686,62212653),(1691,1737313522197224234505),(1692,16524545479213),(1694,4494292362021395106),(1695,8495473412360332),(1702,34288818408),(1703,16040144767620),(1704,16106038318730),(1709,17143961078456),(1721,2217886738614036551834),(1722,1750638918863966745),(1726,17144231350485),(1727,583790496118499569739580566),(1729,8988670545718961),(1730,32274501292),(1731,1182624498666335961440922),(1733,2310120247737564354731),(1745,2301059639500154695847),(1746,4582210190073425439),(1749,16313948932749),(1757,2198555244323287889965),(1758,33350184),(1759,25549696675),(1760,64309909),(1763,2291727934025726773910),(1764,2179928143505896008204),(1768,17143947155621),(1769,8777707397670546),(1773,1644935686434047674892),(1777,2165675699789123078),(1778,2264003845087975519381),(1796,2180108992830774472749),(1797,1737314584886498062381),(1822,8601025859889293),(1840,2051487104609281724054),(1845,2753828983690658336805),(1849,2021311945849720357),(1853,2217922979068116553378),(1860,1437336580273323994271758),(1863,4529722125584520842),(1881,17209720673421),(1896,39654020),(1897,43323949),(1947,20217633197577),(1957,51726893),(1958,3842321375579657),(1959,37558921),(1960,31316056621),(1985,61164077),(1995,2309849960702234670221),(2104,16868412056236)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c5ce000847a010807e125848e57f80be047c94e20240bf25891dd020d9de671407f010847a3998002067818202b886a173807e17087fa2f8811e12b84fa02f888235a88aa844a1d68b4835a020a36e0cd8ff61f3908e977812502fc19e06080ae01f8002173847a399804204784ae13e80be17087fa2589bc5047c0ae170894e02b844e7a7873a13b833e1c691dd010c47a000819e05d817e0608afa17380420b88496123849257f912a0478a4e21e88b222582d612a875244a82320a2827630b8c3a1299d1e3da44ab7648d4a76544a753f9d510cadc0e7029d6508cc99a2478a1228d8bf63c4411f2be811e5dd812603280d229d8c3a20688c62ae8aae2158231010c47a00084a612a87ba391932a3c582220ca9776049804227c432b067818202b807e00084ae13e80be12a847a39987ce24987521db8a6a171828a0ca8a963ff823e19347bb1298bee000819e2be85ce1ee8126a468826206a30e34f47bb067818202b8b2600044a7129847a06785ce21e811e43e819e129800206080ae1f388b22c546cf0a28a95129c19e06080ae01f847a000817e17384a612a84ae1db84fa1b38e464ca8f1620489261d48a6a17187ba34b4813601941206596811b3c19e06080ae00084a62fb807e17391de249875206080ae2be8a6a0d482767299cae049a91a8d344a711e819e173800243e818202b91de08284a61db84ee7a787ce22180f23c19661129c4a623c411f209811d11ec002067817606085ce11e86ce125848e44f83aa0e497ee281880b8bb8d4a8bc411f05f811e2c289991b3c002173847a1b38882290913d1b3c002173847a067818202b88121de447b000819e05d8182173847a125848e44f83aa0e4887aa0088b10eae7660ea447b000819e06080ae173847a44f8a4225b447b067818202b807e00085ce314a80e2d8877a0e483761c6876e41c8926a00882a20286ce03294921d48d2e1718a69113c5c21fe807e11e87ce02ec0ba6f1419f113819d2b2e29e35aa2992a8c21e62b494f3558d6a8be419f0008aca173899626787b6253851e128849a122849e02b819e09c818602580862a587ce1d48a6a2a8838208f961e844406f03c806e2cbe9325924acb25385ce2b280012cad36638a4acb14784a2122849e02b887a03084fa2b2950a24aa3322564acb06e91921f349db25d8d72844a1720d4a29d25dd1368a5494f000851e750977600085ce276899e26587b625394ea147959a53c8b2a125848e124a7ae428885e0278ac62b2978a25d95a61ab8c3a1d48b7e3d58dda3ab4b2b253800217389da265932a14780ae2c9c7ce2498b170a28a961d48aa329a823e0b54a97807a0020faa06929ae1b28a783ea83949db27680021479d4202b85ce21e849612b84fa5dd80ae03089261f396aa06e940d276c0021479d4225385ce27689964ca977629349db000851e75085ce29a84965dd89d929ac00229a80867a7a7ae23c4a6b000851e25385ce276848e57f8a4f24991dd276c0ae03089265aa982125dc99e30b95a5253c5ce000894e25d899e26587b644f851e2768496290c51e02b807e249a8021708a0735a835a84449db067907622c49c32708f4a3cf9511270e93a5434977253887a0008496173851e02b913e25bc0c201f8d7284483521d4a29d253c5ce000894e26583924b38d3a1de8ac64289e9e249494f1738392000851e1c694f25669d421de90720dd8b4625386ce258c7520cf494f12581469d983c91b3c51e02b80c21b384ae13e81ba5dd87cd1b3c71a3c788f22858a367a786cd249c75222e48f31d084ed237c96e25848bb22e8a9685448bb22e8356541a0e522ede020d49e5922cc886352a11285c83567a0488785da1160d59e85220c8828b88d6a8b7488335c8d7a8bb487b21ea2e6352a2e121ecd5e35ca2f91fbc002122820d059e3a22358aca05947e35f682ff0bf97e50eec7e21fb433f0ee833e8a68352843487379e9dba06c9dc9213c3ae7ec44831209e8520fe2ee87483f67e4481f1f8a2ce1fbc7ee79d47e31f787e279f481317087520cf480f7ac9fb67f786827ec44cf1a08be21339db91fecb862e4a111170c5c28bb47e78b7a10a0e29e791f3de027a083ea78b47c31efa0da15ba0011efc56a166a0411eece4e2ac8abe045812629d91710cfc33e0ee40c3030a2e11e6c79a8439e020e6a0e51e6c79a0e0838679f479b8a6838a7964773839912e8a7476f871a1020faa2c10cfc36e0d6a0e5063c18e8b8833e7e5475b84ea1727c39146859470786c9f6e8a791468a4444f000844e96a469b2f784cd1a0cbe22e48c1694ba61911ec47a22146474318e29185e1028b0841a7e142d30b4a171173c52600045cb4ec849a415834901fc07e85c45c384383ea874447b11e835a0dc9e01143d4c23cb94b50b5c2d655e44fb7f89fb20fa9fbd133cb920e2a6c64a5448378b83ae772447b8439e7e0d5a16d10dc9a648643bb85ba0820e1a1510ead3023c6433f21da2d10b4df0e106a081) (ReplayFast.packedGroup 6 0xc1864e01786ce0558012961405f000830619398962f182ea3688d9e031a63e047a8063a68ea2961a43e63783ce01789e24efa2ba0e388020d89e2e7a19e766b8887605a4157055842a85044530008306114a3b1197d896197476f88a8d56888475b3588d7e8bc442b05584291cee80e1bfc71a95f43772708375193c64e1bf8041145c5167e6470774b9d26924442b10a9e191bfc6fe193c6ce193438f7b49f8a26e9f9d047c11e786a1520e3a1411c0c73e13746ff1bf86ce0c187020b4854219781565da9e1a070a1411c0c0020c186ce1bf8d9e1509186031c0c678e9f42071a21d1bfc00262583051b3c0025e08305193c71a137462f18b8d5e361a22918be21e358a2e516dd52e3d184f9138cd7a357a2f112bcc7242844ab2978a89129c8b643043070c184ae12a84de1c680610c1c4ae2a784aa13884de1c682d21299e9e004c4de1c6800298f83ce1c284e20628d421cf85b6493982a4929a7a30183060049e3916dc002331862e3cb968a5f385b65ff462f331968e5f4980216dc25a43482d5129c4aa12b84de1388a9e04f871a1c4870a0b482fe02194e29a581868f881a50bfe63e02b9cfa2a780021cf84a622d85b629b82fe60a86175ec967e5f088da5e742ff25a82fd129c0021808cde0a6828a09da42612982d5180cbbe6ad44af12a852612b45cf8439f920f9a1d1171e10287183e67e144af44f90fa01844ab12b89621d484a9146c08a1fd44ab17184aa00088ba17387422c895fe14689763c18d5e6f59522147896a2518cda6caa3e2a4445cf85da1160d4a2a1171c96212a80022eb8b62a0380421d0a57d146e28e858835284044fb545950a3ca951113bcc3e04944ab12a84af2a78006021a7ba13844ab0008da2258419f019800699e9d26850a0be06780bd01fe21e5eda169019c066850a5d2888400701f8006850447b142902a408a39a8ea9cd5113db226c98f426c643c75d38f2e5cd43a32f3a7863a79086009802e0d2823a2d683a22a68ac10eae22a8629fc288788e63e34103040a222882839a78e407b01ea0be78e838a88843933cb99810d9e21a1faa22109bc46e09b9e390d7c4b644a82de12c8f210bdc2f621c433f0e6875269b9fcd0c3c51a0c343371c690710ccc332780426f09ba21d079e1fa079a0bd0ccc30279d42f70bd9f8e06a9fd90bdc1c606e9eb1032c0ca45a42d39b6a66e3d08f2660b419f3a48ea2768975e049415722983660d89e7d047c11e0d8835e796411f78e836a88240bf0d4834e882407f001833282f406f2478999018c162477404301f8391000c06e00084a201080be0838062000833604740bf01b848a000406f0558062000851e01b8496067406f0008156010875201b85ce0bd82d202f9b820ea42d30108002147875202b806205882d200081560cdc51e8ec42f700081561478062067e3b204741636de960d055c042083806e0188002147848e12580ae047887a57f930e1858f065838b2222c406f01885ce000806e055833e128811d055c19e01bc06e173806201f8042000851e1c680ae1d4913e058849605582d320f97ee0db8ac9058c11e3c78e5a45e406f1738062000913e2588752276a80222e406300085ce01880420bd816212284a2147806e02b81ea0cd418f128849a57f416301082f601885ce00083920588afa12882d1058c5ce0bd8392018818e058433f2fe9179063c0421738002128849a127851e09c818d0bdc062067c0421fb41671d4879902fce460cf406302f804200080622be851e059406301880be01085ce000819e0bd8e460cf9b821d483ab48c8eaa29d89650cfe8221d08f150bdc00202f85ce067849663780420bd91dd067c002173804202f8062637851e1d490fa02b820a477819e057a5da0cf9f0e0dba6aa7e4433f057a5da1c0836a7c342f7147875202b875a1c182f60daa6aa0cdde2e7a083f676e406301880be01085ce00084961de81560bdc51e02b87528e8883e1d6836e1c1418f265a3a2063406302f804217380020e480622be82d31c6851e3c6a3a28d54063173804202f83920dd877a00081620188b121c6851e3c780ae1d4a3a22858a3e057a5da6e39f0e0db9f9102fc04208380be1258001067db526d88f2e6d940bf02f80021478002010820e12395fe17380ae4c386163c19bd66fb952259886fe091974d02fc5ce010800214780ae0b4839214780ae083848e185a7664ec83aa34b83c61718335010c19e2018041029d65a5978f4259240430008042122800201084a2067818202b800217380420cf811e21e80a61f3849a02f95fe08c875229a823e1b340bf2fe807e0bda7663c786020a298ae02f433f0108002122804200084a20109192010819e06080ae17380021f3833e01bc49a57f820a01b91dd0cfc5ce0e493b234ba766067804206080ae000849a127877a3c6827213e8ed28d7862e0cdc7521dc42335ae96523ca965502fc0be3d2a54502fcfe6678407f01fa6d26f78f2a6f6407f3cc8f4a3cf9be1)) (q (ReplayFast.packedGroup 6 0x1a3865237897c660d97a25a0a4ce34b41e71c68d3a0888c6a2eb92d69289072060a7dd05ac08e1c680020018d3a34c820a31a816a07988b622b889207b8011082cc6a0b68bc645941ef0888b123918f162668ace29d8ea697b81ee9f79e51079c0060238d3a265416b34e822231a8bae4b5a4a241c88b69f7415726480821da8d2e0f19582048c8da57a410f05a820903bdc766c5408f00081e62f1810e000800602380ee0488156079832a31a8bee3ea8d3e068890a24180726378831079c15604880ee023800600081e631a8bee3ea84d61318d3e1ed87562a789063a69e9e20c828a22f9c79055c08e055806106bc1ae3618d7a88841af8878d7e8b7415700082122f181ae0488155084c1ae048808e079c06601841af02380020018c6a2eb8bee3ea8d3e8cd8ccd024c1269ee8a76024882d067de2e0f99e01048c08e00081225e08962018412302380020018c6a2eb8bee3ea8d3ea468ccd03bc08e01040bb02e84ee084408f0008006364812203b808e3308d8e362815698f842213199da2a74157019810e05540ef00180023628d926258066048a63e0b48e6605b8cc20f38d8e35098b2390842e1b582d6034819e142902a8e6833207380ee0c6419f019a14282fa22266d9ce5023c0020488cc20018d8a364819e11a831e02381560c3a63d067c00204883ce0018d8e3628d9235080660b48e66067a63e019880e06b80b9067c0060008d8a36480660488ad60b48d8e0d8816e69e8cc63308c6a34998b226b842e1b5a63e034843a11b828a37981e505bd2564978f2e4924123000816e63c80060008d8a36480660b48d8e02b812292184c60d882e205b8d4231aa63e0678cbe3d597666a8a7e20498d1a62ca3460998a7653b419f01980ae337865e2ef815e0674123000800631a8d923628d8e05b806604888be0b480d3049977629d80d220b41233378bbe2f08b4a02182d23aa89be1948ad6048803e932855a2a8416f000a58600080063648d8a0558d8e0ba80060008d8a364815602b8d8e11488be20d83ba00088be21a80063628d920558d8e350a63e11b816e82fa22266d87a6886445300180023628d9205582d202b8d8e31a8cde2f089be11483bb131a19a29b83ba1f8445300180023628d9205582d231a8cde18086522e08e6602b8d8e350a63e02f846e119a19910ec46e74b8069067c0660679ef910bca723848ea50d8c7621d9891102ec3627ac401344f845a019400702e8012001800231da766123842e10e8452047806643e8779114c42e004800200182e22eb90fa1ce442f004800231d800602ea766123843a33084be114842e2438d9e019924e4968f4249444bf000801231d80069d982e202e848e330912a1bf448f1c69319114c4be57f442f0b884be95f42137f081b288740bb00180020048c7610b80ba0848bc614990fa0d3c96244f4213124912a0b8848e95f40bb3688fd1001c00200480ba3e880060d3806602e806106bc1ae08443637d081be7e3419f067991d0d3c012000842e02e8c760108cd2037c75218040bb0008012799852600080ba33180ae0018dba22d842a713897e08888ae22489860198cbe0048c760b882d298f8f5604983620c3931a09990363028a120374213019a14282f8682888419f7c38b8a7ac40bb00080ba00484460f3800614980660b48e6636e8d4298f819e5d9821204989821cf85b5084c2e249c988244a9a79067c066067851608481c23989f0d084de0278684ce79f419f019a14282f84ce88840bb001852601982d2000801231d8cde18082d61948bbe2f08b8202b865e3998d4298f815e02f9efa6479f9a7c39eee7e287da6f180ba08480b2049811644887d2022877633a40bb7c380ba76e40bf31d8cde2ef8b4a0a2829a21b98ae2b540070048006799800101fcf2a67440070008012001845219384fa1b380620d38b22018804218b807e08281ca02f819e58c8e9a0228092479a2ba26446cf00080121148bae9f2464f11480022eb87fe00444ef07281ae7f6445300180021148cc681e80121118d9e36884ee193465f60097fe3cb97f102fe14202fa0bd193c2d2150834e01f967206c8876072a22a7f084be8858f066dc9b6e3d09b59114c0021148da2001801231d97660499aa28f885b798b84e913ee6ba021a7ba13a44530008bae0048c76337434f7d09f0e0d39eed006c14641d40070068452001806110adca674983fe712401b11480060008012367801a11182eb108a63d006c42a11480060048002367890e3098bae31d82e2006a63e0d884224c688a28d182e9114c0022eb801231d8da210b8cd110ac452010442310a84fa887842279e44fb07181ca78e44530008da200182d110adf421089db90d8cc769ae9aa2053830d0c1d38e4789375047c75a1db40130c1800200496ce197401319390fa004811e1b3832b05580610bac8b609d832a1c181ce75d9d7a924411f11480120188702047416b16d8f3a13e4013193877e004405f56a967d004c002) (ReplayFast.packedGroup 6 0x1d33e5fa400300480021278005000c002001801212d80da01c91922a74003037800600484d203682de00084b6132875602a989602c83429ca91c648f85fa17a85f615082d201e9d6e2eb8c4e01a9e3a862a21688aa1fa03c8f0619a95f501acd9e2438bae15084f602b8cba331928626b80ba9198e226bf806902ec13e37a8ac691781a502cc01200180aa000989613284b60378d4213480da0b7a8829a68b422d58b5a2d78c0236e807a41c88b698f82d23378e660f382d602c86d638a816a3a980ba29d833902ac00600484ca1d584b603784d20008a9e02a810216ea72a17a82d296183ce04285420318d9e038410b862a2167d0a22a87e813631982e9040c0aa0048006132a5b9038c51604081c20e59f9102ac00600484ca1d5800212d8a9e2f1a80603784d203691c657fa8829a6a58690f98de36c80aa0f386a60e8a4ca038810a78ea2ba55a410b145810255a81c20e3410379f9dba78b9e7204d8f060be40e311893be816947a4f893fa56093dd037c00600484d203680020379896038804244f93b29a68079038c0020379896001801213284d203691c657fa69a01e8061037c00600484d20b7800212d84ca2a78bc603780424ec90722d7a881037c01200184b62a780022f184caa0184d203691c657fa8829a6810e90f98de8da811e36c905a1a98155033cade6ba40bb79f9e0278e9e2e7a18b8e11e40b3000801200184b62a784d236e813e0368cc202c898206940b322da65a2639b5624082760a281b6918406f2d081ad019c2661ac4013001806e464800600484a20b7912a01b80ce17280025b3851e02b8526122849a01985ce1719b763558f065489bd61d49c163a09bea18094363369bee334885e09583c501bc012147852600184a20198002336806e62588a222f88b6245883602c913e1f984e2207844d02cc002149851e33688b622f88366258006128818e02e80621f984e221881e501bc0121498006128912a12680660b7800201b913e010a57e1d48bc61e6406f0048526000851e33680ae001848a12684a2019818e04380b20bda3a2224875250d99f201b40bb62581665d540b306785ce1719b763558f0660e833e548401300181020339776001810203380ba004806600080de36e9a322a784b21d5a6fe0498116516882200b889a0b480b2038810a17d9cc1042c23aa04410302e80120198002040989601e82d234891d21c68b96139410302e801201980060b780020c385420b38d221c6807a44a8bc63c840bb004800601080ba1c680ce1d591929bf80de22640e31419d25037c4ba07a8a9d02fca1635b40bb00480020dd804209b830e1c688b64e9899502cdd8274b837e72b408f1808f563014013019800600480ce471834a2d08b5a30081260458a763a996b238a401301980120238dba00091c61df80b262588b601e80ba11180bd02ec08e1df806600080b2625807a98f801236e88b6471811e44a8e6600182de139870a1cf82fe9908eaa0f39a7a3018bca05a80de744850a0649e3a82f836604240b3023877e0198012000830e98f807a0409e6607f408f019800202c808e0c340b300490fa043401301980060008bfe0048d8e348826e0018002471834a009a43e01ea63d004c0020198012023d89601e800201885fe129826d004c00612e800231a830e2a78bc6004810d019c00207b8d8a44a8d9e3688bae0018bfa0198c4e023854202e826e09a9102139408f0d791b5019c00207b8d8a44a8d9e3688d422eb80062fe82de1928c3e47180229a6a692246802600e80b209ba63e08498960239d6e02b818632d88a24c98f5626b80e202d8e961d59d660a284b237998ae29b80665158936517421307b80060b78002362912a1928da236791c69a4826e98fa69a0098bae08480ae0c8842a2a79d6e12c80b61d5421307b80060b78002362912a1928da236791c69a4826e98fa69a0098bfa4a189ae0848a9e75b84b202da755084e43e00041ef00080062fe845a07b8bae3128a761478cda5f78212033a692405a6fe27e421300081ee1478cda0018bfa116818e0438bae31282120bd88be23088322878a2a09d927d084c00207b851e33680062fe845a063810e01880ae12288b61d4a58608442eb3c19125084dc1606783827bb81aa7ec420b24a950907bc0020018bfa1168bae0b791c69a6a69201181ee662820a09b810d082c0060b780022eb8bfa11691c69a6804607b998a9a4810e0c388b612b8ccd07be69a0118bfa1168bae3128a760b78c6a1e7a64e3d580e1079c81e6c6408f0f384460ea8512408a3aa120837a02341af2d58cdd067c19e76e416b8b5a1068b3869a79d40df40a90228e6a3aa02383028b59fd60eba1c9023e116213a09d004cbfe0b78d3a73d40070238006348801102ec0ba209830d01dcd3a08882e201d40675198e26520401302380020018c6a1c68d3a34c820a004851e4b58cd20d380de00040130008006023871a34e8d32082816a079806606b80121c68756))) (q (q (ReplayFast.packedGroup 6 0x19081960ed446b195862611a44a709495850d9d5b608c95e5064c656028861a06482525618366544973e6f4982a140817a03c9be203183b729f9b890d9cc8e3d283a266e90d66ee425302881921b980021b08e79064c2520649ac10afcf4257942533d09425090c22a544959e6b042331b08001068c1a26af41e754c88da55641d35a4a3dd068d4266b0417b8f182269de417338f8241059e54e672415b3eb86f238f8165039e4ae6af40b7367911502cc23259240a309986da1c283b614787263408aaa02c865217a80ce02882d205e80b60af828aa07a73502dc70a0ed8d0202c85f214785ea13686da2aa80a205c98762af8ab60999a3e15280ce05e836606880d6291a7ba062815a48f8ce602d872619482d2079861a29e82be637995a150883603c89220748f923e582523d8824e27f822623e971d02cc70a1b683b62aa8d0214b98763b68ebe2af826609a87261478ab602d861a63aa5e61b8817a05c8656156803e07d977603980b212f956d039ca724139e420ea80e502cc0b255093f65cf97265b480f21b440b30ed84ca02c9a4a54499ce6f89bae03c82061be9de102cc22611d80b212986fa38f85de4148fc214e919a12b82c1132d5ca594961a58e965656d822e38186fa38f85de08c904a5928c221348ae6a048a7658044bf60a97b260595825e744a76ec99d2381a31511dd9462109a3511cc4a669140e738580e50c7dda245a8115079d6525938f260bc965502dc70a1b683b62aa98762af8d021c9851e2ad9a3e09980b6194854a17a85f2136916e03380a205e81e60d981a2035831e0a284be0ed84da7a7815a0628aaa0af98de656a81e9cd8a7a20d892215080f2562972e1899bc10cbc32e506431f02d86521c9831e0b443670ed84da45b8aaa2ad805a134936a2d3a42a11d431f2b881e61c2851e0ed8d0202d85ea13686da2aa80a205e815a099916e062854a48f865209a87260af995a90f936a0c781a22d08d3e36f892276f910e3e784d615042bf0ed84ca11d41e702d865213340a302886e1033c18297980a3a5980a211c40b71c286da0ed8aaa340852e61d8eda2af82661c9851e2ad861a63aa5e61b8815a05c836619596ae00f81f607980b65ee98465a2941a5ff822a38f86fa33595e102dc3b613884d202da81274e8a7229d84e636e818a24880ce03c958a074972e62282bd033d48a53680ce53044e31388f3a119810e4b99b61138da666dc92e654b41e72ad81e63cb80622b597be1349582a048a7260741e72b88ab61868f2e3d184e213480b6a049d3a29d8dba0798922089a6ea11780fe53144e3116810e6d9822612c44d703c81d112fd83e18996890d9c70a1b683b62aa98763b68d0263a86e205c8266979852e2af87261478ab6186836655395d6588966e4f3822e38f86fa2b7895e177889e5ab905200f81f63ee84d22c68a46a0443671c286da0ed8aaa61d8eda34098ea1b8817205682669798abe1c9851e2ad84ce5ab803e07d80023cb8eee3bc846212f96260d984d2a048a7229d96462239611134c3b69da84da34981a5133c7265f244cb0eda76a136a5ce9ee911512ccade12c44bf3d1a92512cc95e9ba448f1239a4512bcfd62c144a709b93ad126c7226da448f6938f26692448b9e3a5e5120c55a47e447b66588da685446f3cb970502ec0ba667446b488921e11691da323437b1c2837910ec98210e44675ad9a65116c42e5d68f3a5d244535b78f2e3d096e21a396d9111d9de1a383a110ecc0630f867910bcf463cb974d04bd42e3d0812d108c4f23dd43c70f18f4206443c71fc9ad509bcd2e3d1826d0eed96e3cb99710ebd6ea51d434392b83426b541ff07f8f4207f8f2e69843ab39297850e8cefa303438f3ac94710dfc63603c9dd907fc1fe699409308a94760d799de2b580f218a918a4b998ca2488946667998266c8a7630fa3361ed80910dec6da99c4367481920225a8946257961258da146589436326992610d7d35a679434f251980d0d0cf2e6b6416b24b816908ccd4208c433f21689dd0cec9b661642fb10382f9067c526067433316387bd052ce42052432b28c8a250c6c4f237f430f1948a190c0cab215142ff28b93890bed38647f42f739292650bac72a6c142cf90198b509bcf4a697426b3b7a4bd084e4869f8915907fcf3669741ef3218ad107acbfe36e41e75c6970a6ba96f1075c3fe7b041cb3d18f2e6b4415705594c1071c2964d341b71bb9761024c09221f411f0478a7e08841af1e190f502fc52602f419f348871a3d480bf34888f61c68e8641c8aa602f41933d29acd063c8da57b416b13f815e065884a075888a3e48a8242d41674118e0d040cfc60e79062040415703f941904dcfae48b411f1ca9071042ce4e3ad9b4618140b32ba80b1031d1f28d980c5040ceca19c40e388394ae7cf40df4d5926d031c94a17b40bb2369a1d02ccaee07840ab06f81ca76a407b0719ea901cddb664c9e2901ac06a03c80fa582406b52f80fe4f240135f89575) (ReplayFast.packedGroup 6 0x39c0a2024954d028cf2e02880e602481e603386e601d96e25c195821b0973219d8a7246040e73cb80a208a82662b8809207980ce01d810614a93fe489922a5b8862256098ca5cc970a2bd8c0630f878a69e80e5041c092079842d028cf2e02481e65544093024810629781e609b80a209881720728a8a8f1830a66641cb0dd97cd05cdade0729b71028d47254b8a8a528409304181e61b9826e05c8f2e09880920ee862202841733cb81721889475041c10609b81e657c95c2080861e0b5410709b81e61b98179020c08200040e70bf8dad033c1e6092826e0419a466f6973a03380e5041c1e609285420d08105063d66657495be0639549092c6e601d81e60ed8e360008042604848e14a87561ba824a3f2843e610424b08a86323d88fc209285de15e816510fe6ae09b80e50edc1e60ed434307f812e098849a57890f68d8826e8f783410edc62604b416705999cd079c6e607943ab1b083b611d43a30e893110dec5564d290650d9c7b23ad42bf0528e1645542bb52093f652588da51942733bc9e6909bc0760de425309b8471090ca760ea42333928a76a5041e701d9345064d4e213a40cf23699c901fc07e67140bb34b8f2a69340a35f499fe57d94a66a4822a12c407702e80a2064865201d805e5ea97ba55e97ce5a2982a12a9845017c0ce01781d307481e65e788da5ec41e70248f2e5ef40932b888da3cb8091074d5b25f04077064877e01d419306480ba5a2983e1899829072e4e2578419302e865601d82d21b980a24ec8ce634781ca0648f425a141cb5e782325f04193189843e505415b08c96f5048c34203940bb01d80a2186812219480ba06481ca07981d2553973e5b796ee5d6815a4f641d309096526739a4a6f8a7d60744243a1a820203c8a5e0938fae8d8a3c68f79a65080e86a59b95d657086f638fa3de9469009079c37667e41cb01d877e04841934fe94a24f3951251c948a2978a8a1df952d02ec12201d86e602881921df80ba09081e61b98652028824208081ca2b8852a1b98182331848663788ce00089221b0a47e5af424311b96f502ec65214a86e6028861a0908ec605e80f2089825202ea7d6000a6ae1b08fca2ce998e65199d23d891a20ae8e3e40e8b06668997a3398469094c73e194852a1b980a233182463e6a7d604980023bc9e9105ec17a0d942431cf865214a86e6028861a09080f2089825209c9ac69f59a8267b82ba6a58d260af8fae40e9a6a11acc3e63342bf8d890460b085e20628fa50aec22624c9e1e8c78fae27a824d09cc22612c8f2e6a4425314a80a2186932233182463e69a963bf9a69090dc060d941931b980a2064812219480761b980a2186877e05c42035548f2e55041e708c96d1072c0021b096be4b996c5064d3e608c93dd02ec17a08984b23cb80ba6a4417b7018f2e205417305e9516519949605c948105ec17a3cb8252000417b3cb94a5048c61a048817a5d49526599846a6f6417b048807635080a205e93fa5cf812e553973e01d81ca5c592e69ca96ed05ec6266b09512594817a19082426f8898a356412301d86e604880021b0819207986e600086c20d799c9079cf4295341931b980021b08ef61cf81ca06496da672946e14a861a56f822612ca6ea63293364cc89226bc96163c841931b980021b08f425b486c21cf8d4209694660798642064818a065898a1bb82724ec9a21079c0a29e541cb1cf852a1b9818219b8cc69f784863c88bba6a6419308994221aa82b9048c076028861a0488656064a72a03941933d096fe527822609184b26a2412302882be57b407701d81921b980a2194861a04897aa60a957a50697ba5f3968a08a825a1bb89d68f78a520808fca8d8981a3d890f640e95e25f983a65ff412319486160008f465f186c25e840cf55781e65584077048819219480a20728076547974a6f4965e4b982466d840770288192048861a19481ca0dd87521cf80765cf965267395121bb85d614080f245d9e3e154934a6eb90be04940770288192048865207283761d4873e1b98f3a12984ae4fe845a4b995fe45097162b18ace0338cca01d44af194a3de3f28f624f6947254b8de217544a755395c24f3889e1bba51a1408de287f437757c97025289ac24b983370919a8d072cd2e5229a4a57599fa5bb850203c8466031932a68b4123028819219486e600081ca020861a1cf837604883361b096d6671946a4b98246664437757f8e460008f469e583761b094669ed96d203c80c694299a10ddcf464508ece2a98e460ed92f23608f7d072cd2e4178f469e040830dd81ca1b08081072c1ca6ae43773ca8f4667486c26b143374be9aba0dd92fe12981ca2928335129da864b99499048d54604895b911dc47608996e50edd9625609aa9064c19218683b65d49bda599983e549846b08984b20919b690edc1921b980a200083b63d19abe1b099c90edd9d61b09ac90dddaae5bea84a65942531b09475064c656028819209484a60dd804244f846a6b0973e)) (q (ReplayFast.packedGroup 6 0x491826f6279c31092c05e00c817204197fa614811e01041739f6805e09280ad041e7da01780ae05c8106092c74e4d341a30f181a1041c74a041400f01780ae5878206003410705ca7da01780ae1d3a59a559856e041422b9c89a863269a8d05cc74a9f6805e02b81721d3822905cc74e9f6828e01780ae621824a09ba5fe103827215b9c9a05c9ee909cdc9205c9ee509bc05e02ba006718840e05ca711092dc9e725856e719420b01780ae64b820a458422b08a82a2092826e1069bb67cf426f880856a883424b0ff98a908acfb262142232b494fa4318a224218b1e388420b15b91b1080dc8a4cb9c2d079c3fe106a252161a201074c1866e48586072c4027ce41877e984027d64183324939e0a8831a5f598627e085867ba417b649992905cd78a05182860ab988d044c11205c817a24c89466d4417b0828113044817a250894a533417b04494ca25c9b3905cdb8624a895e6cf416f00d80321d1873244f8eaa180a0e295f8061056e1927ca411b0f783f67d340f70b3a4c2834408302087c1039c2e20b6a7de282403300c92b64aa99363d08f464ac804f1df805500cc04e039803201780ae2dd8b6e0b882da0b78b5203d872e1c6870a3b8816e0bb861e71f956649b9c9a1098cdd03dc04e039803201780ae0b882da0b980f61b7923a14c829664a40f701780ae1d280f5013c04e04687124b6411b013811a4b18f2e1c692e1046c712013c0e6013811a4b192da3d48d223cb92e1046c0321d29b7d013c0e600c805e02b8b762db82e20b68b520b98cd2966934e0139b7e1948e1e968858a041c2a25eb40f70b682de0b982ee187a0ea46ba07d039c74e00c404f4b18d2e3d192d900cc05e02b80320b882e601386a600080a31b286be4c2404f00c87420b882da01780ae6438b522db8cde00086ca1af937e4c2812a487403300c8056013871a4af8f3a4aa404f68f929a00c805e02b8b6e0b882da2d482e601380a2198866a83683ea3348665028da3e4a68032015805e02b8b6e2d492b63348c9a9ce404f68f929a028803346a805e02b82e20b680320138526921990e06188b629b92aa251896a4a88e6e4a740a301592b601780ae2db82e22d4a6dd026d9de01f99cd015d9c65b595ba015946a111996634ba3de3f28f624f697a1015d5ba51a99de4ec8ce634e88e26694053961a3a602685d1011c6be000403702880f64e680f62da8b722de8b5e2d392ba4e380f608880362da8b720158b7a1d880522d380463ed938201780ae61c8d06296959a47080e64ce8cde44aa7662b7815e062a6c2108811903dc22200d8b6a2dc80562de87620148b4e01181063d08f3e4dd8fb601780f5041c0a22da8b722de8b5e2d38a0201780a208880362da8b720158b7a1d880522d380464de8f2e4e880f761c8d065668cde9d9a6c21498119028c22203d81064ca874e01782222c3875e00d87662da8b7226a8b4e3b89d660c880a23378cd22be8d35041c0f6017868e041959a2be815a2d78b4e2da8b722de92ba0c1415b088875e1d8a32a364a791041c6de017875e00d87662da8b4e0c880a23378cd22be8da623240f7017803601580522d3804603d8106061811a9b086de0c880a1046c05e02b80362d383224d3410700d8046088875e1d980f62be88c625e811a8ca805e02b8b5e2d3815a1b7800247181061b2832248d8c4a788415b0118afa03d8052015805e00da6c27f180ae2d382960c8990d03dc05e2da8b4e33780f6334410700d805601480469c2812a4e040a302b820e028915903dc22225f8d2624340e74e0895e4ce40cf166a0d102ee3a23ae40a3125849244a4007001941d024c0f61f1407701d895a52d8952542408380f833216485667fe407730688de6c689566d4405f1b980769bb805e07986e601d8082692948a5bb826268680929d586ea57595e243da3629ab826e67e409301780820798466692408301781e603386e601d808269392c65b992ca5208ec214795ca08980929d5826e1ba99ee096a6ae3f18fca4188f620289a0e2bb89f6688843a68080f6299943265140a309b99ee01d86e69d586ea1478182331847e651839e1b08671024c05e02081e602e40833cb805e07986e601d96f252395da3e0a75609b86ea09899fe687830a9ab405f024805e6738092079805e6f8973e1be8e3e1b99652020870a6b0962e9ab408314780761d5405f02486e609b805e05696d1017c1e602480e6033808209b81063b086e601d82ba017852a0008ef23bb8ef602892aa4ab998e658825a8f789f63f299a23d8843a65e8a664a381d1028c62223683aa4bd92f22bd8a7205287d60de9286897a2b615d82be513a0f9017c6e601d80ce020a75614a80e602481e60608cc63e6847e12180a213082ba148918601798da000862a09c40830798081041db4a5d040e702481e655086e609b8179020c6e609b8081028c6e6099870a122409303980a202481e64fe80761b9845a9d586ea5d68e3e5b7826e5c08e0e414853e4f69689) (ReplayFast.packedGroup 6 0xf3a7e114cc3ce433452b0f39161148c3ce49f451f0f38f69145c3ce4b545130f39a39142c3ce8e245070f39f2d140c3ce6a844fb0f3930113cc3ce4c644ef0f39e51138c3ce18f44db0f3a5c5135c3ce9ff44d30f3a789133c3ce9e744cb0f3a34112fc3ce21b44a70f39789112c44a02b442f0f38cd90f2c3ce33742b70f383c9042d64a12f8d2e0429bce01082f24ec9aba5cd950a2628642608410b12f8d2e194964a6f4805e02b937201586ca000800e0ad9baa29c842e6f586de5cd9aba624852e1c496a204242b701780ae6f480561b28002592a376432a36259284be34b86de5cd9aba089825a8f182b66f584a64ec44bf01584aa6f4805e02b86ca00044ab1b79aba01584aa6f444b31c6846512bc3de0f683d28b09f86625a10112ac8da5cd44a72629509126c71e9ec448f1af86ca6b3406b005806a0f583d2729406b74983e2722401301a80110c2dd3a0c2448b5b499d21be9945106d5ae1b195c10aee2e2842840288741cb16082ba10681c9079d7ca60441d307981d1121c05e02b8286458419f1b1800100dc03606740bf00d80bd023c036023447f00d9d1d11dc0364c9447300d8f5511bc0363c8446700d90710c0c0360c0444f00d8afd111c036397443f00d8a9110ec036573442f00d91d9109c036a3a442300d89f10fac036a2f43c700d90350edc03638c43ab00da3390e1c0368d1438300d8b7d016c036016437b1b286c65e3435777ca0760daa0990d4c4160d59e6a0d49e250d5c3820d5a1590ddc37684a83e287b437710583f282a43430d083866544343820836e839419b0d0a10e066a2210d0c3420fe8416891434384a840a832433b16b9c650ccc3d677c4187061a59d07fc1fe1234323846a132102a0d10c6d91a82f430b9a68dad0c1c0b601b834902de58602d42ff2d08b460f2803a0d2412300081661af81210b9c4161079ee90b2cbbe56442bf0af9c9a75a858675142bf0af986e73142bf15a859e75342af4c59bcaa4f41d7075a01105bc16e70c42531b7996267486f65b4401f1b7801d05bc3da72340bb61a9c29007c16e01797de007a93e29c800e4c586023348c7231b81c26c280ba0e982524d28e4e3c440bb29c805e0038af202e809a02b924602c80620bb86367274253017816e18081c25f7801ea4f8a720038af202e8cd231d809a02b811a22f874e092d92a621926e15a856e078401f017816e1808cd231c8c6e070809a0038eaa08f86de007824a8ec8c91092c16e08f805e1808cd231c8c6e0038afa491828253e8a223ab401f2be86b6007423f28392a505bc05e0e880ae05b82ee44f416f092805e5f7a55e0e8816e31d8cd21b7985205ec28e324416f1b78036092823e010805e5f7a55e0e880ae00c82ae41c8bae0af8c920a8817a0ba816e18782510afc03600c804241c800e0178afa09297de95783a202b8de29fd82ea9e6913e0a5863a18d80f60ce963d0abc71a010424b00d80420179b0a00c8bc633488ee31a871a3c6423f1d3805e5f7a55e83f800e02ba0ba08f926e31d8fd2334a0f62f08d7e66e8af20a389e508fc05e5f7a55e83f9b0a00388b622fa0f283b8d8666e8fe21138c421f7a0f5059c35e059422b70e9c860ff9ce9078dff20f69ebd070c0366c28cd22db8c6a662418f3ef81720f783f6512415b06398c205689ba631418f0f783f64c141736399f1901dc0763ef411b2d98b2a9b841070468106897858a8ad410704685a215ba28901dc07615ca2527e983da87c40778809f660f6a1a9003c736041805e02b807601081c200381721b7830d003c07602c805e0708c96041818e8d0804208fa3a202b86221b7936608a845a00389d5070c07602c81c2041805e063a3426128076010874a1cd823e8e8a7da02b82061b793660c3a37204381e20579f7a15b9f65070c05e041818e1d2a342612807601098ee1d3a7da77aa0367b581c204341a34d7a021063c05e0418076010874a6e8411b81ca04615ca05101dc736041829e09282ca041811a08f87361d286de0a7824a0aba7da06380764ec411b1b7805e8dc9e061a1802e8e94077041823e1cd874a1b7828e0a7824a0ab82961d3805e8e8a7da02b818e1818a3a9f0a6fa12e883a3ef98e201d899e046935e15ba281063c1a209485328a1818e188a25a8988c5689742af00d80322ee9071092c74a1cd805e4508ece2719ba108fc1069f6805e01598561d2809a09282ae0e898ee1cd874e0a3a2320c3a20e792a036378823e16fa2010abc05e02b84fe0ab41070a5810601780ae1d380569f682be663a7ee51942bf1d3a7da01780ae04180563d1999a9fb94710aed92e88083fe7d942af5e48f46519424b02684461a3931105ccd2e3278c9a68640b3a4a80b1041c6de0a5805e02b810605c97fa09282ee614803204780610a1e51e9c4426f9ac9c45061c186106a2520ff8185092e7da0418172092805e5fe86521d3805e00c97fa614811e5e280ae619828e09e9162168a59e3768e2a321826e4314273)))) (q (q (q (ReplayFast.packedGroup 6 0x13920a31d80b602b83aa1d5800219581aa06c84c60658c3230f812603e4197445819636e41b348284f613a8d8e36291ba7be88467b881b27eb41ab149805e12d84ba06a800a9a48db906ad20a69f9efa06a81269a3898601b41ab13d81aa7b8838a76c41ab1049fae06a9df502dc52601e804e4828c760179c4e077838e2b5819e00c803a012814e5d9823a002830602d921632f802205985be641407b067805e077838e2b584f6149804e05187aa06e84a614e84fa0a6827674c8ad201e9c8906ec70a0f0805e1ea819e077838e2b584f6149804e00c944219582c23098c3230f8ea23a4838204989ae03e84b668a9c5674ca65a74d81ba70040fb067805e13d81de013911a12284520e4826203e83ca0af42c30b081de0139442195829a099870a0f0805e1ea838e2b585260d78386160806e0069e210e1c70a14981de017819e013803222d8cbe22884720e18c2630f83c672c9cb6122896a0e4438736e8ea6346838653e42c3077804e51086560a2829a1c283c201787aa1498e9a0b08eda0d78bbe0f288be465435f01787aa077838e149819e0138dae847819a12e848a0d7801a7858ad50d7c05e3e68262049967a0af42c309986ae95aa4aa376802e12f81b674c851e36f41b72ef88be06d424f0148a9d077c4469ca8165062c1de067805e09396ca5b0a70239b818a5b1895e578815e42a424f0e3906e0678a5e09386ea1c282c23f2a3623d890f62a182625e593da64f424f0e3906e149819e297804e1d5826218686560938f6243f835d0e3c526013871a1dfa5b90d7ca86661997634984690b0c2c29ab818a655a70265741df0e3835e119906e067896a077824611e41df149819e25a805e0138ade578815e11790f6443861a8d88f9e1d5944207786ea9aba5b511ed93e5e5999e4f6a47e1be8fae2a0a6f5119d6e23cb96dd0d7c35e111c04e46f435f0d7838f013877e9ca865614993410dec37a5ea419f51c94663cb9476067868e0e3419f017804e0679451005c06a625801510fc5825dd443b0f584ad10cca72475411b2d1811908dc236126411f0b8811d0cfc33e01744231ea805d06fcde606f43b716d84310ecc51201743af142805d0eac50201743a31c7a8860e186ae09a854e0e0439f309a565005c0160e783d60fc9d3d0e7dd260f79d890d0d53e24f953907acbfa07a430f29a830e826841686f430f0f883f283e41bf1a88c8502ac07a7229cbe1029ca501ec07a0fe841674f407b7628402749400b01e800a06f80aa77141cf0c3a24101ec1ce01e432778283420c983520dc839a81f43270d49e0a77f836e77b42bf0c9839e0af9df50e7c4021029e010c9de4a78383fa7a0430f105a0c50b1c85232f83b50afc41678e413b319813a0ec425b0eaa425094dc026ff8ad102ad79a02a422f23f8865088c17a47e41bf06f81b276c41cf06e85cd01edeb60738079076c6b60af41b73769195065d766049898298b410319f854903ae1ba8ab83f67dd40c7348843902fd92a03d858a1619ff501fc04e82d992a16c82a280a404f17586de1cd804e03199d202f8252673807e03a994638f822e14999623b186ba56da3de06d8fca2ce839e3f091a22c18ce61378326178862a2b540eb149804e658825a01786ba1c4830e0a592c204095b5031c04e02f803203184461c5a7a656d94669ca997a34e805607699a1031c04e658825a0178032651822e1bb877e12a800e51984fe1c690fa4ca84664508ce656d99a251f819625280c665e82c603a84221e087ae47240bf013805e00c816667283a21b79962519a72a65186ee1c680be14990b2388a23613d979d013c6de013822265a8f4265b4223088804e0eb99e251b85d6096803256f82263d180569ca80be65399be96996a6091895e11e43af18985d5088c35e013c5d617b843e0138526017827a0a7874a0eb860209883ca31b943e31c8c0653e8eb63ab9f060888ad60499bf50e4c39265f45ef1df843d013c43e017804e3cb85ee1df947613d8ad517bc74e0a5843e01785d61df9476098999e328a7e9013c43e01385d61df85ee0eb4103040a6ad17bd9ea1bd95c2297a6ae8d890f62a18262666443f1758056003809a3d18e4651c89721d2843e670a4ee43d8a56177d32a66b443f391803229c8a4a3ad873610f43bb12988d5013d96e3d1804e0ee45d75b496de3d18f2e3d080565b8877e5b645cf5e69eb606a9f4d172cc820ad45c7630a2520fd9f5916fc47210d41af696805d029d5464f1810a2cb9662015965e2b891ee029868e57a88da34b93b21118a7e339960624e962a06b90110f3c3ce64040b70f380b516dc3ce34542ff0f382fd0c1c3ce0c1458f0f3a495070c3ce07040530f38051084c3ce65240af0f38211017c05e02b406f0f3806d037c3ce03745830f39d4103bc3ce03b401b0f380190cfc3ce0cf457b0f397dd11fc3ce11f456b0f39ae5159c3ce61445530f3a9450c5c3ce0c5430f0f3830d152c3ce5fe45470f3868914fc3ce6c5453b) (ReplayFast.packedGroup 6 0x18241672c48bbe11b8569001c00605994c603c961105bc7ce06784160f89e35059c0064cf80fe029415fa08a3f9056c1f21208015053d48a5bb8256692413b0a9850504dc2de0d183c5034c43e22f80d104cc4a607b40eb36a8ea901fcaf6084407354080ea3ef813601f807251881327c783f27db41330fd841e86c407f04d807e3ef9502053813a0fda13612781327ee413b7c29f1e0fc9f6e0139a526899a426849f827b38b4a00b858a49e849e7d7908a1289eae157a3aa7df865a04e414f04d9e9a01fcfbe540814e0fd841e86d807e86c414f3ef95027dc9f1e01f83f206e41373ef950286f9f7a0fba29e518807204d9a568ad41370fba29e01fa2aa0138dee6899a42684a0520418b4a00b927a1578022422865a16ea4128ea9e6e856849e1289fd204ea2b1020c08280f40b702d842a1018412722412302f952d029d3c204880be4f493ce1df8f4602941234f293ce3d093c1046c2262998e3e1888b0204d40df1d4920902fc0de3c08462043805e14980be013874a0a5803298f82ee18d811a0028cb6696808e049850e03f9dfd046c05e046986502fc0de3c0810e00091be02f91be149805e00586be1b2951252893fa099870a04a86fa002a11e1089a26008a8221ab411b1b7804e01783126949e966899f0614ca4ca3aa93be1d1820605681a1037cf0215040bf5208f2e522407f7a58449002c05e10b8526002874a01f800a1b7805e31d83ca1598bc6110822201340b70598429002c00a01f8c76017858e10b83ca2f18bbe1d581de08e406f269805e14f8036321400b1cf807e01780de14e814e00e80be163a7f631d83ca2eb842e01b80b6046a6fe0488d8e12e8d22002911698f412301784f20bf832a50293b204840df000805e02d811a01f8c760f28bbe02f8292163842e474991e037801615f85aa7b89ee60cc82d213d8541037c07e017842e474811a02d8c760f28bbe2eb858e02f805e1048406647829204f8eee005857e82d8332150815e6da40bf046805e02d807e31d800210b83ca2ef991e02f8406104831a00540bf000805e33a85ae00540b701f8c7602d805d01fc11a0d4807e093805d01fc05e696805e013835204680be03d807e0a380de16c81d5037c04e01782aa7fc40bf0178352046816e16383ae0d582820ab407f01782ce0f6822a16386de013835204680f602f807e9fd855e7fd802e168874a03740bf0d4805e04682ce0f6804e14b828e02f42cf08a828e04683527b8805e01383567af82ce0aac5a21d2926d08ac05e16386de013835204683e60f4822a0d5920e16c9f5908adc3e05b804e0aa82829fda42664a83ae1619f5905bc22a05b83e60f49c410d5c05e163a93e2bd83ae0ec8bbe1b7800e013835204691961d2943e0928c06157802e1e84353017852610b43071d4874a2a7405304f8752014416770f83fa70b4053014816610491ea39d8e8284b413f04f805d0bce21e104a0c507cc23a07c91fa005425b29b8d7a866411b04687520a2825a2e586de31d811a625805e163842e0f291d22eb8bbe0bc829a0b9833219585ea0c14333017865212f42f3096801a017425b02182590b9d8ae0054087021805e5d99911096c05e04698960a5806a73e80da16082e6163842e005825a62b855e15682f219481e5096c58e00c8bbe957a93e3a783ca2bda54209642e70178296000829a09d9cfa01aa4260cca46210b83ca2eba19a0b980150c1d1160b442e716986ca0b983060c68396606433309d829a017829601a9cfa90985090c1c33277d42e716982060c683d67fc411b017842e625811a0b0c296090c28a08e411b0a28bbe01783ca31b842e163a55e38a90860468af629ca5428ed8c0628ba83d08ec5da00541df00594b247e4113265811106ee29e0fd9f6d06cc4920839e9e06941ab13e8ad1069c30e22e835206783560da83f2823411304480c303081a60fc841682941a787a83e2849419f77c83f2783407b01e9c11065e1e20fc841682c418b0dd85c1059c1667e88e767dd416739c928904fd91e39c9ef903ec6ca00540b72f183c901ec2e67de841283e405353da29a39ca2a5005c1de017804e00c807a005852601480b62a79cfa01a813e1a98aaa474826601996ae4678eda00f81f612f8cbe22d847607a81662b5977609080f904fc70a00540db012802e64440236849a4200ba499005c04e00080221ba805201e81de017819e013803202d80da1498a9e73e80160de873e0a6827663d841a909812218a80f2023994664e96be23a8189036c71a00840b706b8051008c0520179a5a013802202d8001008c07a01385262a7819601e81de14984e604f84de03681a60178052008a8829e4806d065c1de149805201e805e067804e3638d223498a6e64289465b299421be99b102dc07a013805e02d852697240b710e83fa828405301e804e149991601e805e013805101ec07a077805e01380b614c9a126909a261c2826600b8b4a2a382b102dc19e01e805e077838e2b58526)) (q (ReplayFast.packedGroup 6 0xe881ce0af956a00180022688e0603f85ae05397e6603968a046957900dc00e00d9ea200e85360528e4e056403b00380367a8823a02581f2087403700d800e7c19a7d00dc03600e800e36684c2174403b00d874236d40370039105007c526482400f00781ae017874a1d3801e00d82a21d3801e6948552003804e01c86de0c540370a5805900cc08a04981161469da20848fe1007c74a017800e1d38296184800a0078cb632f828e003874e49b8612013824a00c80f6033817216881e100ce56200d9591003c05e1d3800d00ac89608b400f003802a1b78b9500ac74a003800a00c801e32f84b200e800e1b7853a00a8bda31d804e06fa7be05e403b003800a0078cbe1b7853a00a8bda01284a62be928231d803253e88f600e93160449c1e28c8a2e6178082021808e00d8366367a445021c04e07f862207940831c4860d00ec00e1b7801e23d853a00a8bda00e800a2be8c76021854608f82d20459bf500dc0320528a7206e400f0a5800e1b784a600d874a3aa8186013813206040371d2803669486de1298296013a38e4d2856637681fa121811e321864609b859a62780b900dda520a5804e0a38081003c29604086de388a6e22698af60ad804a707818e0448036003418f694804e1d29899040c28e040412f04b9841040c04e1d2805a0408291061c552016416722a809e134415305182767599a0a32241130ada7be1298151030cbbe31d8ce1014c05201740af11d8009024c0ae4508ace2a9805e03080921089a260ac40c3003805d02bc05e57f85164508ace2af8aa600c816602b874a3aa40af57f851600291422b38abe2a98e4652181663aa9afa69680ae03080a332f846d024d14257f8c7a52180920f3849648240936458002391948645095fe04480a21b286be6b095f25c082261d483020c3844e5289ab2165859269d8ada02441130838e4606180169428111061c016030c18e4508ace2a994862af84ce6458ac639195fe0008032061817e1d4844e0c080c24ca8999030c0c22318d7a6a78375063d1422b38aa6391948657f800210b81c21458602360818602b88b62e5875209640af0ac875264180ad061c48e015417712981a9058c40a1079db103fc16203c80fe52d812a4fa4163029970e098834101de7f20c88416100a22d016da52013805a0589a520138fbe01d98d1033c0ce168859e7fd40cf033a03905cc24e09c4107682898d01dc5a2041407301d818e01c817215c840e171416319f83b504cc6b60138186040a7f63799246080859e09b410304098661688529041d8c2171822a62e410316c8285021c1da013405b041805a10382aa54a40830409885016c2a64104057005805500fc08604c817605f8afa099852600c870a09a828a02085da376805a00f89b207da8ae5dd80021b281620e082322668232176808206d959229c82f671b859213841632d08bbe2ec834a0c9941a5a2825660a405b00c805a92a8e4e08d40870a6868e149800a036828a02180821768dda92a8e4e058a7ae9c6809e27b9195058c0020c3859202c80620df810d04cc68e09985262c38afa214a91a1c29b0e0a281a22af808217681262ec903204c85221a881a605841a3a468852149828a17680820a682761d09b0e04986a206d830e062816e0e6806104ce91a0a282760a6813217681a23a28bb23a59032042812a3c4a3f62fda40e9e481b25a041a33768b0e1ad9c1e15580da07da91a43b81a22ec8e964b441a339382ea2c3943610d90e104cc08201540e305184a613e9d65003c00e03881a20a0874e1d2804e0a5828e040c20a0728485003c1d206882821d381fa376800e071a38e19f810212985662be811e0a588d238a81be0d8a549038c74a09e81d206882821d3800e37681fa01381c60a5828e0a786de04080e21218222159811e1669c8e04c427b068874e013828e1d29885074c1d206882821d3804e1d2827a4e742930a58185074c28e06882821d381d209ec1c619f81021ad84a6159874a0a7827a047804206f823e2b441d3013829606181d264b858a9c4840e80141a30a0874e00382960a481a10aac2aa168856e88142ab80e857280a42931d29e96694804e0a382923ef822a17185a24d7a011068c74e69482820aa81a263098ba17141a3013874e0a0874a0aa8fbe16882ae0a381a10abcfbe01385a269482ae7b185523aa8c567d442af0be8bba3ba8d7639d8eaa6f941733ef807651283de63581710aac00e7a582820a442a70a99f6a15b9f810a9c5a21629f5d0a4c6de0a783b908ac04e0f6840e08a42831d2801d09cc5b2483424f0ff83d216c9ec108ae1f208a828e808422b7a5a1e6168858a86fa1aa7699e367c1802287b85ba17a927a84f908a2f88372904a661080c2a20808271088caba4219316a35421300c8e1238585be1f28381081c2067809e1215f9df9081c20679585aa793420715d85867a241ef0b682e264541dfa0d8ad1073c2ba073840a0fea125075c2f27d341bb1f58381067cafa) (ReplayFast.packedGroup 6 0x22888b606f94fa007915200583c616a8339007c04601781e600b82d202b84f603c80360944013000800e016802601182661cf875200882e201780a60028c7632f80a22be804e00780ba3bb803e00c807e04b80ee04a8d9e00482c66e2893e6c78c2a038865500cc03e000800e016875201780a601182660028afa013801e02e8eee0088c76024802600c801616a803a60a812a5a2403f000800e016875201780a601182660028afa013801e02e8eee00882e2009873e028812100ec4f677d80f201b812a5944027008800e1d4800200980a631d800a017805a02480460998afa013801e15e80ba69c8eee014807e194868e00c807663a80b2043806203c8101009c046003803e000800e1d4805e009828a011868e02180aa01c810e018803a0bb84f603780d65dd8e8e3a780c9009c04600387520088002017800a22888b601086521a38c760a280c269c807201880d202d9c2695a8025010c00e011803f050804100ec06203c80b1008c002008805600387520c1800a22888c2017808a01a803a09d9d6601185223b580fe00f8109015c002008800a003805e32d8cbe0118afa09987521cf830600e808a025806622883c63b681ea648402300380021d48055003c046003802202680421c380cd01ec3a6115878e134402301e8022011407b011874201e402b00a9419008c022031800e0268041031c496706400f011800e01ec70a008400f02680461a38002017870a09980c600380ea01e806202c863601c400f0178046000868e003807103ac602338409b5a78045000c05e1ea800101fdbda04a975100fc12a1164003000807e0174003000805e011803e689874203a403f000804600f805e1d49f0649d8eaa125a7665a7804100fc03e1d08066a53809900fc742340400f003803d014c00e0144103003820502ac00e02a40ff003825903dc00e0b940ef003813d03ac00e05740e7003a3f9038c00e0e8407b0038079037c00e0af406b0038069019c00e01940db0038199035c00e0c640cf003a7cd031c00e09a40bb003991d02dc00e62b40a70039209026c00ea084097003a885024c00e713408f0039cb5022c00e73e40870039d31020c00e84740570039915013c00e0ac40230038755000c00e011942a0038046020800209980560179da61c2802219482d2079854213d80f2013402300380220178046689815d008c02201740830178ed678180228224077003804600580723b5870e0249e0696e40730058099015c00e017800a135819e1364047003805e011800201599621b199cd015c6ca1af9ac1011c04601780723d1805501cc6ca0164047003807201795c201195f101cc07201d8056017862651c99e20918f3a66699ea05a85dd01dc00e000805e1af807208994a20cd805e1af94a22b7895e1e597cd01cd702003805e01196dd01bd68a03c954d013c162792403b0038a9e22d991500dcd1a30a81ea064402b0d39829009dd661a880e1004c00e004a5b1007c00e2ef84ca0a28a9e71380b631d83ca00780260b2833e00a869600382caa4f8dd68fe402b00384ca0a28a9e31d8bbe2be83c9009c00e132828a2a78c762ef83ca02d9c4e0398afa31d84ee2ef81121c6846d007c00e132828a2a78c7613b80b671389ce007806e375853d007c00e132828a2a78c7613b8bbe0f2801e363897e22489ce27280b671380e603b82669198472085821a0ef8696035813613a401f00389ce2748c762ef83ca13b88ca0cf987a46fa561004c00e07583fa1019ef5001c00e007828a003807200984d200e8afa02a9d3205182e600183ce05d8b660974007003823a0b9803a01c802613480aa74c95362be82e200a803647486a21a783c214781ce00b842604982be001801203f8f26012402f1538655009c00e00e80aa74c807200a80960b9823a003814600b804e009817e0a6827603886a275981de34995de24084ea17aa69901cc00e149991500ac00e00a818a00d80020208e723bb983e01d919201c84160d683e284f4073003983e00080860fc8072823408760fa07601cc00e645836e01c4083003819501dc00e05b9916062839a01cc7520c3402b00a803b1d482c100ac00e02a9d320518dae36f802a34681662f5847e7594037003807201d80366459d3202a808636f81463098c3200e808211fa4ca09f8139021c00e090807500dc75200d408330f8c3200e8ea2278809e10c407701d803700d8ea901cc00e01c920a03a807700380dd01cc0721d480e901cc00e01c991674c80aa0598bd601d8a7636b81461728d1a0998d2611f810501dc28a00380720b980760369ba501dc00e0b9991602a9d3207b897e03181be054407300e8d12932405b003800100ec0361d48039013c5e61a485622d982b500ec00e7a8991602a9d320389ea20a28c2630c8c3e00382e601d801600e800e645807600682be003956a381804a0bb831a13d8156029404b0cb957900ec00e00599161a481ee11b869e051847e02a9d322be9a0a43b8126))) (q (q (ReplayFast.packedGroup 3 0x3e801e0098022011801205191d20a68266003873e1d482e2017802a01f81e604b812a00c8cbe22f88b60fa9b8a2989b1e30a847611f802e0394033009804600880124748002003801e00a812e04a81e601f828a1d4805e00195366e28a62388807a6c7402b004817e0a68026011800e1cf87520088002017801600a800602a80863e68e2e3a38e9e0c78dae03680de12e9e16012402b05182660b888be22888b60fa839e32f8c7609982e211d847e0f180e60238dda00a82ee732401f00980220118012474828a0a68002003805a099873e1d482e20178dee00180f631d8cbe) (ReplayFast.packedGroup 2 0x5e011802601691d200080be03e952d000c026008804600491d20a28002003805a1cf8752017801e002801a0018582134808237b809e00a86523a69366005830a36f86ca445892262282d61e4982900ac05e037804647481e603c82d1007c026016805e)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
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
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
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
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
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
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  intro h16 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u79 := (R u96 (R u80 (R u78 (zu 15 1 [14,13,31] (by decide)) 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 (zu 15 1 [13,11,31] (by decide)) 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 (zu 15 1 [13,7,31] (by decide)) 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 96)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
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
  have good : Claims4 f s35905 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1108,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u84 84),Z1108,Z1108⟩,⟨Z1869,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1869,Z1869⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,23] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z162,(zb 47 3 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z162⟩,⟨Z1220,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u72 72) u126 126),Z1220,Z1220⟩,⟨Z2026,(zp true [21,41,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2812 u23 23),(zp false [20,33] [40] 1 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z459,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(zp false [23,24,53] [] 0 0 (by decide)),Z459⟩,⟨Z1401,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1401,Z1401⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2962,(zp false [3,17,29] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z906,(zp true [28,59] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R (R Z1596 u23 23) u32 32),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u126 126),(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [35,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3211,(zp false [5,17,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 25 2 (by decide)),(zp false [9,24,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1130,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z1130,Z1130⟩,⟨Z1889,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1889,Z1889⟩,⟨Z2675,(zp false [5,23] [46] 0 1 (by decide)),Z2675,Z2675⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1278,(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u79 79) u112 112),Z1278,Z1278⟩,⟨Z2057,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z2057,Z2057⟩,⟨Z2840,(zp false [23,53] [46] 0 1 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(zp false [23,39,53] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1433,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2241 107),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z980 87),(zp true [38,41] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨bk113.1.1.1.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u64 Z3276 64),(zp false [5,23,29] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 5 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1146,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),Z1146,Z1146⟩,⟨Z1962,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z293 78),(m.conC 1 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1315,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1315,Z1315⟩,⟨Z2081,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2081,Z2081⟩,⟨Z2859,(zp false [29,51] [46] 0 1 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z703 78),(zp true [21,59] [32] 0 1 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨Z1498,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u79 79) u84 84),Z1498,Z1498⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3070 64),(zp false [3,29,53] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1003,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z1003,Z1003⟩,⟨Z1769,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1769,Z1769⟩,⟨Z2522,(zp true [38,41,62] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3378,(zp false [5,27,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 38 5 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1189 87),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u72 72) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,(zp true [21,35,41] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2773,(zp false [17,53] [46] 0 1 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z365,(R (R (zp true [7,61] [32] 0 1 (by decide)) u72 72) u126 126),(zp false [20,27,57] [] 0 0 (by decide)),Z365⟩,⟨Z1362,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),Z1362,Z1362⟩,⟨Z2178,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z2178,Z2178⟩,⟨Z2893,(zp false [3,5,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),(zp true [26,38] [32] 0 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1526,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),Z1526,Z1526⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z1083 87),(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u76 76) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3460,(zp false [6,23,29] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 2 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1112,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z1112,Z1112⟩,⟨Z1876,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1876,Z1876⟩,⟨Z2649,(zp false [3,30] [40] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z167,(zb 48 0 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),Z167⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112) u126 126),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2044,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z2044,Z2044⟩,⟨Z2818,(zp false [20,54] [40] 1 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),(zp false [23,27,57] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1410,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2975,(zp false [3,17,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(zp true [28,62] [32] 0 1 (by decide)),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 (R u87 Z1603 87) 96),(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3258 u128 128),(zp false [5,18,51] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 4 (by decide)),(zp false [9,27,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1134,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u72 72) u90 90),Z1134,Z1134⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2679 u84 84),(zp false [6,20] [40] 1 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 3 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R Z1301 u90 90),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2061,Z2061⟩,⟨Z2844,(zp false [27,29] [40] 1 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(zp false [23,53,57] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨(R u96 Z1446 96),(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112) u126 126),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨bk43.2.1.2.1.1,(zp true [26,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z991,(zp true [38,59] [16] 1 0 (by decide)),Z991,Z991⟩,⟨(R u96 (R u80 Z1668 80) 96),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u79 79) u126 126),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3318,(zp false [5,23,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 2 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1177 87),(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,(zp true [21,26,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2734,(zp false [17,24] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z305,(zb 62 0 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z305⟩,⟨Z1319,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1319,Z1319⟩,⟨(R Z2098 u72 72),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,(zp false [29,53] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(zp true [21,62] [32] 0 1 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1503,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp true [28,37,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3087,(zp false [3,30,53] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z1007,(zp true [55,62] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1774,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),Z1774,Z1774⟩,⟨bk49.1.2.1.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3392,(zp false [5,29,51] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 3 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1193 87),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1993,Z1993⟩,⟨(R Z2782 u126 126),(zp false [18,23] [46] 0 1 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),(zp false [20,29,51] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1378,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1378,Z1378⟩,⟨Z2201,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z2201,Z2201⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,55] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1541 u32 32),(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u79 79) u90 90) u112 112),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2328 109),(zp true [28,55,62] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1096,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u72 72) u76 76),Z1096,Z1096⟩,⟨Z1837,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨bk113.1.2.1.2.1,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3465,(zp false [6,27,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 23 0 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1122,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u90 90),Z1122,Z1122⟩,⟨Z1881,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1881,Z1881⟩,⟨Z2654,(zp false [3,39] [46] 0 1 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zb 51 1 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨(R u87 Z1231 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2049,(zp true [21,55,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u87 Z2822 87),(zp false [23,29] [40] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z512,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126),(zp false [23,29,51] [] 0 0 (by decide)),Z512⟩,⟨Z1416,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1416,Z1416⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z2995 u90 90) u126 126),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [35,62] [16] 1 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1611,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1611,Z1611⟩,⟨bk49.1.1.1.2.1,(zp true [35,55,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3263,(zp false [5,20,29] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 1 (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1138,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u72 72) u90 90),Z1138,Z1138⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 56 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1306,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1306,Z1306⟩,⟨Z2065,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u112 112),Z2065,Z2065⟩,⟨(R u64 Z2849 64),(zp false [27,51] [46] 0 1 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [21,37] [16] 0 0 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3047,(zp false [3,27,39] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z995,(zp true [38,62] [32] 0 1 (by decide)),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3326,(zp false [5,24,29] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 35 2 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1181 87),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u72 72) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1979,(zp true [21,28,41] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2754,(zp false [17,29] [40] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u87 Z345 87),(zb 62 5 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨Z1323,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1323,Z1323⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2879,(zp false [51,57] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z714 78),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(zp false [27,29,54] [] 0 0 (by decide)),(R u78 Z714 78)⟩,⟨Z1510,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1510,Z1510⟩,⟨bk109.1.2.2.2.1,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3098,(zp false [3,39,54] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R Z1063 u23 23),(zp true [59,62] [32] 0 1 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1780,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1780,Z1780⟩,⟨bk49.1.2.2.2.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3415,(zp false [5,51,57] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 5 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1197 87),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1997,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1997,Z1997⟩,⟨(R Z2786 u126 126),(zp false [18,51] [46] 0 1 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z406,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(zp false [20,30,53] [] 0 0 (by decide)),Z406⟩,⟨Z1385,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1385,Z1385⟩,⟨Z2205,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),Z2205,Z2205⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,9,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,62] [16] 1 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u78 Z1553 78),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.2.2.1.1.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3153 u126 126),(zp false [5,17,23] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1100,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u72 72) u79 79),Z1100,Z1100⟩,⟨Z1850,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3491,(zp false [6,29,53] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 24 0 (by decide)),(zp false [9,23,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1126,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),Z1126,Z1126⟩,⟨Z1885,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1885,Z1885⟩,⟨Z2665,(zp false [5,17] [46] 0 1 (by decide)),Z2665,Z2665⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 0 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1255,(R (R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u79 79) u84 84),Z1255,Z1255⟩,⟨Z2053,(zp true [21,59,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u87 Z2831 87),(zp false [23,30] [46] 0 1 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),(zp false [23,30,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1423,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),Z1423,Z1423⟩,⟨bk107.2.1.1.1.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2999,(zp false [3,20,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),(zp true [37,59] [16] 1 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u96 Z1653 96),(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨bk49.1.1.2.1.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u64 Z3269 64),(zp false [5,20,53] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 30 0 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1142,(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u72 72) u90 90) u126 126),Z1142,Z1142⟩,⟨Z1955,(zp true [21,26,28] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,29] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z281 78),(m.conC 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1311,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1311,Z1311⟩,⟨Z2069,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2069,Z2069⟩,⟨(R u64 Z2854 64),(zp false [29,33] [40] 1 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(zp false [24,29,57] [] 0 0 (by decide)),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1490,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u79 79) u84 84),Z1490,Z1490⟩,⟨bk107.2.1.2.2.1.1,(zp true [28,35,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [3,29,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z999,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z999,Z999⟩,⟨Z1754,(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3357,(zp false [5,27,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,(zb 37 5 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),Z88⟩,⟨(R u87 Z1185 87),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1984,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1984,Z1984⟩,⟨Z2759,(zp false [17,30] [46] 0 1 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z357,(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112),(zp false [20,27,29] [] 0 0 (by decide)),Z357⟩,⟨Z1327,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2889,(zp false [3,5,23] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z722 78),(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(zp false [27,53,54] [] 0 0 (by decide)),(R u78 Z722 78)⟩,⟨Z1516,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1516,Z1516⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3102,(zp false [5,6,29] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R Z1068 u23 23),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u72 72) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3433,(zp false [6,17,29] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,(m.conC 4 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),Z158⟩,⟨Z1201,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z1201,Z1201⟩,⟨Z2018,(zp true [21,38,55] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2808,(zp false [20,27] [40] 1 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(zp false [20,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1390,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1390,Z1390⟩,⟨bk43.1.2.2.2.1.1,(zp true [26,28,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2953,(zp false [3,17,20] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z898,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(zp false [29,51,54] [] 0 0 (by decide)),Z898⟩,⟨Z1585,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1585,Z1585⟩,⟨bk109.2.1.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u64 Z3173 64),(zp false [5,17,30] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1104,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u72 72) u79 79),Z1104,Z1104⟩,⟨Z1859,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1859,Z1859⟩,⟨bk113.2.1.2.2.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3498,(zp false [9,17,20] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 5 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1109,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z1109,Z1109⟩,⟨Z1870,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1870,Z1870⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,27] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z164,(zb 47 4 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),Z164⟩,⟨(R (R Z1222 u23 23) u32 32),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2032,(zp true [21,41,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2815,(zp false [20,39] [40] 1 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z475,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(zp false [23,24,57] [] 0 0 (by decide)),Z475⟩,⟨Z1407,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,(zp false [3,17,39] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z907,(zp true [28,59] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R u96 Z1599 96),(R (zp true [14,28,62] [] 0 0 (by decide)) u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u64 Z3220 64),(zp false [5,18,23] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 26 0 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1131,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1131,Z1131⟩,⟨Z1890,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),Z1890,Z1890⟩,⟨(R Z2676 u84 84),(zp false [5,27] [46] 0 1 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 54 0 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1279,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u76 76) u79 79),Z1279,Z1279⟩,⟨Z2058,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z2058,Z2058⟩,⟨Z2841,(zp false [24,27] [40] 1 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(zp false [23,51,53] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨(R Z1434 u32 32),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2242,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2242,Z2242⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u96 Z1662 96),(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨bk113.1.1.1.2.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u64 Z3278 64),(zp false [5,23,30] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1147,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z1147,Z1147⟩,⟨Z1964,(zp true [21,26,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z296 u72 72),(zb 61 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R Z296 u72 72)⟩,⟨Z1316,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨Z2087,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z2087,Z2087⟩,⟨(R u64 Z2860 64),(zp false [29,53] [40] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z705 78),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [24,51,57] [] 0 0 (by decide)),(R u78 Z705 78)⟩,⟨Z1499,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u79 79) u84 84),Z1499,Z1499⟩,⟨bk45.1.2.2.1.1,(zp true [28,37,55] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3076,(zp false [3,29,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1004,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z1004,Z1004⟩,⟨Z1770,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u84 84) u126 126),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3380,(zp false [5,29,30] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 39 2 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1190 87),(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨Z2776,(zp false [17,57] [40] 1 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z366,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),(zp false [20,29,30] [] 0 0 (by decide)),Z366⟩,⟨Z1365,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1365,Z1365⟩,⟨Z2195,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z2195,Z2195⟩,⟨bk49.2.2.2.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(zp false [29,30,57] [] 0 0 (by decide)),Z750⟩,⟨Z1528,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u79 79) u90 90),Z1528,Z1528⟩,⟨bk109.1.2.1.2.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [5,9,23] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z1084 87),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u72 72) u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3462,(zp false [6,23,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 3 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1113,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z1113,Z1113⟩,⟨Z1877,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1877,Z1877⟩,⟨Z2650,(zp false [3,39] [40] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zb 48 1 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u72 72) u112 112),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2046,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z2046,Z2046⟩,⟨Z2819,(zp false [20,57] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(zp false [23,29,30] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1411,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(zp true [26,37,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2986,(zp false [3,18,23] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u96 Z1605 96),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u64 Z2449 64),(zp true [35,41,62] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3260 u128 128),(zp false [5,20,23] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 5 (by decide)),(zp false [9,27,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1135,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u90 90),Z1135,Z1135⟩,⟨bk109.1.1.2.2.1,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2680 u84 84),(zp false [6,23] [46] 0 1 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R Z1302 u90 90),(R (R (zp true [11,19,21] [] 0 0 (by decide)) u76 76) u84 84),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2062,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z2062,Z2062⟩,⟨(R u64 Z2845 64),(zp false [27,30] [46] 0 1 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z618,(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),(zp false [24,27,29] [] 0 0 (by decide)),Z618⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z992,(zp true [38,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨(R (R u96 Z1673 96) u128 128),(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3319,(zp false [5,23,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 33 3 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u87 Z1178 87),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1973,(zp true [21,28,35] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2748,(zp false [17,24] [46] 0 1 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z309,(m.conC 6 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z309⟩,⟨Z1320,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),Z1320,Z1320⟩,⟨(R (R Z2099 u72 72) u112 112),(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2872,(zp false [29,54] [46] 0 1 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(zp false [27,29,39] [] 0 0 (by decide)),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1506,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3092,(zp false [3,33,39] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z1008,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1775,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),Z1775,Z1775⟩,⟨bk49.1.2.2.2.1,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3394,(zp false [5,29,53] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 0 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1194 87),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,(zp true [21,35,62] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2783,(zp false [18,27] [46] 0 1 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(zp false [20,29,53] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1381,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),Z1381,Z1381⟩,⟨Z2202,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z2202,Z2202⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,9,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [26,59] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨Z2329,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z2329,Z2329⟩,⟨bk109.2.2.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1097,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u79 79) u84 84),Z1097,Z1097⟩,⟨Z1840,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1840,Z1840⟩,⟨Z2574,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2574,Z2574⟩,⟨Z3467,(zp false [6,29,33] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 23 1 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1123,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1123,Z1123⟩,⟨Z1882,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1882,Z1882⟩,⟨Z2659,(zp false [3,51] [46] 0 1 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zb 51 2 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u96 (R u87 Z1236 87) 96),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u72 72) u126 126),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨Z2050,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z2050,Z2050⟩,⟨(R u87 Z2823 87),(zp false [23,29] [40] 1 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79),(zp false [23,29,53] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1417,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1417,Z1417⟩,⟨bk107.1.2.2.1.1,(zp true [26,38,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2996 u90 90),(zp false [3,18,53] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z936,(zp true [37,41] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R u87 Z1613 87),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u64 Z3265 64),(zp false [5,20,30] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 29 0 (by decide)),(zp false [9,29,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1139,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90) u112 112),Z1139,Z1139⟩,⟨Z1939,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z270,(zb 57 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z270⟩,⟨Z1308,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1308,Z1308⟩,⟨Z2066,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z2066,Z2066⟩,⟨Z2850,(zp false [27,53] [46] 0 1 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [21,37] [16] 1 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u126 126),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3052,(zp false [3,27,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z996,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(zp true [37,55,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3328,(zp false [5,24,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 0 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1182 87),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1981,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨Z2755,(zp false [17,29] [40] 1 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (zp true [7,19] [32] 0 1 (by decide)) u72 72) u84 84),(zp false [20,24,27] [] 0 0 (by decide)),(R (R Z348 u72 72) u79 79)⟩,⟨Z1324,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2882,(zp false [53,57] [46] 0 1 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(zp false [27,29,57] [] 0 0 (by decide)),(R u78 Z715 78)⟩,⟨Z1513,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1513,Z1513⟩,⟨bk109.2.1.1.1.1,(zp true [28,38,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3099 u128 128),(zp false [3,39,57] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1064 u23 23),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1781,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3417,(zp false [5,53,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 0 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1198 87),(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,(zp true [21,37,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2787,(zp false [20,23] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(zp false [20,33,53] [] 0 0 (by decide)),bk1.2.2.2.2.2.1⟩,⟨Z1387,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u112 112),Z1387,Z1387⟩,⟨Z2206,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z2206,Z2206⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [26,62] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨bk45.2.1.2.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3160 64),(zp false [5,17,24] [] 0 0 (by decide)),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z1101,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u79 79),Z1101,Z1101⟩,⟨Z1852,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),Z1852,Z1852⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3493,(zp false [6,29,54] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 24 1 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1127,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1127,Z1127⟩,⟨Z1886,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1886,Z1886⟩,⟨Z2666,(zp false [5,20] [40] 1 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 1 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1260,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u76 76) u79 79),Z1260,Z1260⟩,⟨Z2054,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨(R u87 Z2832 87),(zp false [23,39] [46] 0 1 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [19,25] [32] 0 1 (by decide)) u84 84) u90 90),(zp false [23,30,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1427,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1427,Z1427⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z960,(zp true [37,59] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u96 (R u80 Z1654 80) 96),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u64 Z3270 64),(zp false [5,20,57] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 30 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1143,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u72 72) u90 90),Z1143,Z1143⟩,⟨Z1956,(zp true [21,26,35] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.1,(zp false [9,29] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z282 78),(m.conC 8 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1312,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),Z1312,Z1312⟩,⟨Z2072,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z2072,Z2072⟩,⟨(R u64 Z2855 64),(zp false [29,39] [40] 1 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(zp true [21,55] [16] 1 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1493,(R (R (R (zp true [14,19,25] [] 0 0 (by decide)) u79 79) u84 84) u90 90),Z1493,Z1493⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R u64 Z3065 64),(zp false [3,29,33] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1000,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z1000,Z1000⟩,⟨Z1755,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3359,(zp false [5,27,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 0 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1186 87),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1985,(zp true [21,28,62] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2763,(zp false [17,39] [46] 0 1 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z359,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),(zp false [20,27,33] [] 0 0 (by decide)),Z359⟩,⟨Z1330,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90) u112 112),Z1330,Z1330⟩,⟨Z2155,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z2155,Z2155⟩,⟨(R Z2890 u128 128),(zp false [3,5,27] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(zp false [27,53,57] [] 0 0 (by decide)),(R Z746 u16 16)⟩,⟨Z1517,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u79 79) u126 126),Z1517,Z1517⟩,⟨bk109.2.1.1.1.2,(zp true [28,41,62] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3103 u128 128),(zp false [5,6,39] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u87 Z1070 87),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3434,(zp false [6,18,29] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,(zb 47 0 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),Z159⟩,⟨Z1213,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),Z1213,Z1213⟩,⟨Z2020,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R Z2809 u23 23),(zp false [20,29] [40] 1 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(zp false [23,24,27] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1394,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1394,Z1394⟩,⟨bk43.1.2.2.1.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2956,(zp false [3,17,23] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z899,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(zp false [29,51,57] [] 0 0 (by decide)),Z899⟩,⟨Z1588,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [35,37,62] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3174 64),(zp false [5,17,39] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z1105,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u79 79) u112 112),Z1105,Z1105⟩,⟨Z1862,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3500,(zp false [9,17,23] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 0 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1110,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z1110,Z1110⟩,⟨Z1873,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1873,Z1873⟩,⟨Z2626,(zp false [3,29] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z165,(m.conC 10 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),Z165⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u72 72) u112 112),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2041,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨Z2816,(zp false [20,51] [40] 1 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z483,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),(zp false [23,27,29] [] 0 0 (by decide)),Z483⟩,⟨Z1408,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2971,(zp false [3,17,51] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z908,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z908,Z908⟩,⟨(R u96 (R u87 Z1600 87) 96),(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [35,38,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3237,(zp false [5,18,27] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 1 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1132,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u72 72) u126 126),Z1132,Z1132⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2677 u84 84),(zp false [5,29] [40] 1 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 1 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1292,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79),Z1292,Z1292⟩,⟨Z2059,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z2059,Z2059⟩,⟨(R u64 Z2842 64),(zp false [24,53] [46] 0 1 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),(zp false [23,51,54] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨(R Z1435 u32 32),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z986 u84 84),(zp true [38,55] [16] 1 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u96 (R u80 Z1663 80) 96),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u64 Z3281 64),(zp false [5,23,33] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1175 87),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u72 72) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,(zp true [21,26,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z300,(m.conC 7 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z300⟩,⟨Z1317,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1317,Z1317⟩,⟨(R Z2096 u112 112),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2867,(zp false [29,53] [40] 1 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [24,53,57] [] 0 0 (by decide)),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1500,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u84 84) u126 126),Z1500,Z1500⟩,⟨bk45.1.2.1.2.2.2,(zp true [28,37,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3080,(zp false [3,29,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z1005,(zp true [55,59] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1771,(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨bk49.1.2.2.1.1,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3382,(zp false [5,29,33] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1191 87),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,(zp true [21,35,55] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2779,(zp false [17,57] [46] 0 1 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z369,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(zp false [20,29,33] [] 0 0 (by decide)),Z369⟩,⟨Z1371,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1371,Z1371⟩,⟨Z2197,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z2197,Z2197⟩,⟨bk49.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(zp false [29,33,39] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1537,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u79 79) u90 90),Z1537,Z1537⟩,⟨bk109.1.2.1.1.2,(zp true [28,55,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [5,9,24] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1093,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u72 72) u76 76),Z1093,Z1093⟩,⟨bk107.1.2.1.1.1,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3463,(zp false [6,24,29] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 4 (by decide)),(zp false [9,20,27] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1114,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84) u126 126),Z1114,Z1114⟩,⟨Z1879,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u84 84) u126 126),Z1879,Z1879⟩,⟨Z2651,(zp false [3,39] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(zb 48 2 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1227 u32 32),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2047,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2047,Z2047⟩,⟨(R u87 Z2820 87),(zp false [23,24] [46] 0 1 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(zp false [23,29,33] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1413,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1413,Z1413⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2993 u126 126),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R Z2457 u16 16),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),(zp false [5,20,24] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 27 1 (by decide)),(zp false [9,29,30] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1136,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u90 90),Z1136,Z1136⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2681,(zp false [6,29] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z247,(zb 54 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),Z247⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z2063,Z2063⟩,⟨Z2847,(zp false [27,39] [46] 0 1 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [19,61] [32] 0 1 (by decide)) u84 84) u126 126),(zp false [24,27,51] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1466,(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z993,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3320,(zp false [5,23,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 4 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u87 Z1179 87),(R (zp true [7,28,55] [] 0 0 (by decide)) u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1975,(zp true [21,28,37] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2749,(zp false [17,27] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R Z323 u23 23),(zb 62 2 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨Z1321,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z1321,Z1321⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2873,(zp false [29,57] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(zp false [27,29,51] [] 0 0 (by decide)),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1507,(R (zp true [14,21,28] [] 0 0 (by decide)) u79 79),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.2,(zp true [28,38,55] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3093,(zp false [3,39,51] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z1009,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z1009,Z1009⟩,⟨Z1778,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1778,Z1778⟩,⟨bk49.1.2.2.1.2.2,(zp true [38,55,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3395,(zp false [5,29,54] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 1 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1195 87),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u72 72) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1995,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1995,Z1995⟩,⟨(R Z2784 u126 126),(zp false [18,29] [40] 1 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(zp false [20,29,54] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1382,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1382,Z1382⟩,⟨Z2203,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z2203,Z2203⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(zp false [29,33,57] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u96 Z1547 96),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,59,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1098,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u79 79),Z1098,Z1098⟩,⟨Z1841,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1841,Z1841⟩,⟨Z2575,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),Z2575,Z2575⟩,⟨Z3488,(zp false [6,29,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 2 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1124,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),Z1124,Z1124⟩,⟨Z1883,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),Z1883,Z1883⟩,⟨Z2660,(zp false [5,9] [46] 0 1 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zb 51 4 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1242 96),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2051,(zp true [21,55,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u87 Z2828 87),(zp false [23,29] [46] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(zp false [23,29,54] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1421,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [3,20,27] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [37,41] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1616 87),(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.1.1.1.2.1,(zp true [35,55,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨(R u64 Z3266 64),(zp false [5,20,33] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 29 2 (by decide)),(zp false [9,29,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1140,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u72 72) u90 90),Z1140,Z1140⟩,⟨Z1943,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 57 3 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1309,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1309,Z1309⟩,⟨Z2067,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z2067,Z2067⟩,⟨(R u64 Z2851 64),(zp false [27,57] [40] 1 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,38] [32] 0 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1477,(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),Z1477,Z1477⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3057 64),(zp false [3,27,53] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z997,(zp true [41,62] [16] 1 0 (by decide)),Z997,Z997⟩,⟨Z1731,(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3339,(zp false [5,24,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1183 87),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1982,(zp true [21,28,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2756,(zp false [17,29] [46] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z354,(R (R (zp true [7,25] [16] 1 0 (by decide)) u72 72) u90 90),(zp false [20,24,53] [] 0 0 (by decide)),Z354⟩,⟨Z1325,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2885,(zp false [3,5,6] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),(zp false [27,33,53] [] 0 0 (by decide)),(R u78 Z716 78)⟩,⟨Z1514,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),Z1514,Z1514⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3100 u128 128),(zp false [5,6,23] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z1065 u23 23),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1782,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1782,Z1782⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3418,(zp false [6,9,29] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,(zb 44 1 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z141⟩,⟨(R u87 Z1199 87),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2008,(zp true [21,38,41] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z2795,(zp false [20,23] [46] 0 1 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(zp false [20,39,53] [] 0 0 (by decide)),bk1.2.2.2.2.2.2⟩,⟨Z1388,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1388,Z1388⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2942,(zp false [3,9,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z883,(zp true [28,37] [32] 0 1 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z883⟩,⟨Z1572,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1572,Z1572⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3169 64),(zp false [5,17,27] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1102,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u72 72) u79 79),Z1102,Z1102⟩,⟨Z1853,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨bk49.2.1.1.1.1,(zp true [55,59,62] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3495,(zp false [6,29,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 2 (by decide)),(zp false [9,23,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1128,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z1128,Z1128⟩,⟨Z1887,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1887,Z1887⟩,⟨Z2668,(zp false [5,20] [46] 0 1 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 2 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1275,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u76 76) u79 79),Z1275,Z1275⟩,⟨Z2055,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z2055,Z2055⟩,⟨(R u87 Z2833 87),(zp false [23,51] [46] 0 1 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(zp false [23,33,53] [] 0 0 (by decide)),(R (R Z559 u76 76) u79 79)⟩,⟨Z1428,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1428,Z1428⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u96 Z1656 96),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u64 Z3272 64),(zp false [5,23,24] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 30 2 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1144,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z1144,Z1144⟩,⟨Z1959,(zp true [21,26,38] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.2.1.1,(zp false [9,39] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z290 78),(zb 59 4 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1313,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84) u126 126),Z1313,Z1313⟩,⟨Z2076,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),Z2076,Z2076⟩,⟨(R u64 Z2857 64),(zp false [29,39] [46] 0 1 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(zp true [21,55] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1494,(R (R (zp true [14,19,35] [] 0 0 (by decide)) u79 79) u84 84),Z1494,Z1494⟩,⟨(R (R Z2294 u76 76) u112 112),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3067,(zp false [3,29,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z1001,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1756,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1756,Z1756⟩,⟨bk113.1.1.1.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3372,(zp false [5,27,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u87 Z1187 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1986,(zp true [21,35,37] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2764,(zp false [17,51] [46] 0 1 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z360,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(zp false [20,27,51] [] 0 0 (by decide)),Z360⟩,⟨Z1360,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z1360,Z1360⟩,⟨Z2175,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z2175,Z2175⟩,⟨(R Z2891 u128 128),(zp false [3,5,29] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(zp false [29,30,33] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨Z1519,(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3104 u128 128),(zp false [5,6,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u87 Z1072 87),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u72 72) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3437,(zp false [6,20,27] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,(zb 47 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),Z160⟩,⟨Z1214,(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),Z1214,Z1214⟩,⟨Z2021,(zp true [21,38,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2810 u23 23),(zp false [20,29] [46] 0 1 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),(zp false [23,24,29] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1395,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2958,(zp false [3,17,24] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z904,(zp true [28,55] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z904⟩,⟨Z1591,(R (zp true [14,28,55] [] 0 0 (by decide)) u79 79),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [35,38,41] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(zp false [5,17,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z1106,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u79 79) u126 126),Z1106,Z1106⟩,⟨Z1863,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1863,Z1863⟩,⟨bk113.2.1.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3501,(zp false [9,17,24] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 20 1 (by decide)),(zp false [9,18,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1111,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84) u112 112),Z1111,Z1111⟩,⟨Z1875,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),Z1875,Z1875⟩,⟨Z2628,(zp false [3,29] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z166,(zb 47 5 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),Z166⟩,⟨(R Z1224 u23 23),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2043,(zp true [21,41,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u87 Z2817 87),(zp false [20,53] [40] 1 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(zp false [23,27,53] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1409,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2972,(zp false [3,17,53] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z928,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z928,Z928⟩,⟨(R u96 Z1602 96),(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [35,41,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3252,(zp false [5,18,29] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 2 (by decide)),(zp false [9,27,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1133,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z1133,Z1133⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2678 u84 84),(zp false [5,29] [46] 0 1 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1293,(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79) u126 126),Z1293,Z1293⟩,⟨Z2060,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z2060,Z2060⟩,⟨Z2843,(zp false [24,57] [40] 1 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),(zp false [23,53,54] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨(R Z1438 u32 32),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z990,(zp true [38,55] [32] 0 1 (by decide)),Z990,Z990⟩,⟨(R u96 (R u80 Z1665 80) 96),(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨bk113.1.1.1.1.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3317,(zp false [5,23,39] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 1 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1176 87),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1969,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1969,Z1969⟩,⟨Z2731,(zp false [17,23] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z304,(zb 61 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z304⟩,⟨Z1318,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1318,Z1318⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2869,(zp false [29,53] [46] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(zp true [21,62] [16] 1 0 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1501,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u79 79) u84 84),Z1501,Z1501⟩,⟨bk45.1.2.1.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3082,(zp false [3,30,39] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨Z1006,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1006,Z1006⟩,⟨Z1772,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u90 90),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3388,(zp false [5,29,39] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1192 87),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,(zp true [21,35,59] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R Z2781 u126 126),(zp false [18,20] [40] 1 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z372,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(zp false [20,29,39] [] 0 0 (by decide)),Z372⟩,⟨Z1377,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1377,Z1377⟩,⟨Z2200,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z2200,Z2200⟩,⟨Z2916,(zp false [3,6,30] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,55] [16] 1 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u79 79) u90 90),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk109.2.1.2.1.1,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,9,27] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1095,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u72 72) u76 76) u126 126),Z1095,Z1095⟩,⟨Z1833,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3464,(zp false [6,27,29] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 5 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1115,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),Z1115,Z1115⟩,⟨Z1880,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1880,Z1880⟩,⟨Z2653,(zp false [3,39] [46] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zb 51 0 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 (R u87 Z1229 87) 96),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u72 72) u126 126),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨Z2048,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨Z2821,(zp false [23,27] [46] 0 1 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (zp true [14,61] [16] 1 0 (by decide)) u79 79) u126 126),(zp false [23,29,39] [] 0 0 (by decide)),(R (R Z509 u76 76) u90 90)⟩,⟨Z1415,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1415,Z1415⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z2994 u90 90) u126 126),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u87 Z1609 87),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3262 u128 128),(zp false [5,20,27] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 27 3 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),Z35⟩,⟨Z1137,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),Z1137,Z1137⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z263,(m.conC 9 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),Z263⟩,⟨(R Z1305 u90 90),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2064,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z2064,Z2064⟩,⟨(R u64 Z2848 64),(zp false [27,51] [40] 1 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),(zp false [24,27,53] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z994,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3322,(zp false [5,24,27] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 5 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u87 Z1180 87),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1976,(zp true [21,28,38] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2750,(zp false [17,27] [46] 0 1 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z342 87),(zb 62 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨Z1322,(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),Z1322,Z1322⟩,⟨(R (R Z2101 u72 72) u112 112),(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2878,(zp false [29,57] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(zp false [27,29,53] [] 0 0 (by decide)),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1509,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1509,Z1509⟩,⟨bk109.1.2.2.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3094,(zp false [3,39,53] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨Z1042,(zp true [59,62] [16] 1 0 (by decide)),Z1042,Z1042⟩,⟨Z1779,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90) u112 112),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3399,(zp false [5,29,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 2 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1196 87),(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1996,(zp true [21,37,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2785 u126 126),(zp false [18,29] [46] 0 1 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(zp false [20,29,57] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1383,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1383,Z1383⟩,⟨Z2204,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z2204,Z2204⟩,⟨bk113.2.2.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(zp false [29,39,51] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u79 79) u90 90) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk45.2.2.1.1.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1099,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u79 79) u90 90),Z1099,Z1099⟩,⟨Z1849,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3489,(zp false [6,29,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 5 (by decide)),(zp false [9,23,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1125,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1125,Z1125⟩,⟨Z1884,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1884,Z1884⟩,⟨Z2662,(zp false [5,17] [40] 1 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z194,(zb 51 5 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),Z194⟩,⟨Z1254,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u72 72) u126 126),Z1254,Z1254⟩,⟨Z2052,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z2052,Z2052⟩,⟨Z2830,(zp false [23,29] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84),(zp false [23,29,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1422,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z2998 u90 90) u126 126),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u96 Z1652 96),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨bk49.1.1.1.1.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨(R u64 Z3267 64),(zp false [5,20,39] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 3 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1141,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u90 90),Z1141,Z1141⟩,⟨Z1950,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1950,Z1950⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,27] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 57 4 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1310,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84) u112 112),Z1310,Z1310⟩,⟨Z2068,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z2068,Z2068⟩,⟨Z2853,(zp false [29,30] [46] 0 1 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(zp false [24,29,53] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨Z1489,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3059 64),(zp false [3,27,54] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z998,(zp true [41,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1742,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(zp true [37,59,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3353,(zp false [5,27,29] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,(zb 37 3 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z87⟩,⟨(R u87 Z1184 87),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1983,(zp true [21,28,59] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2757,(zp false [17,29] [46] 0 1 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z356,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(zp false [20,24,57] [] 0 0 (by decide)),Z356⟩,⟨Z1326,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2888 u128 128),(zp false [3,5,18] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z717 78),(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(zp false [27,51,53] [] 0 0 (by decide)),(R u78 Z717 78)⟩,⟨Z1515,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1515,Z1515⟩,⟨bk109.2.1.1.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3101 u128 128),(zp false [5,6,27] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1067,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u76 76),Z1067,Z1067⟩,⟨Z1784,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),Z1784,Z1784⟩,⟨bk113.1.2.2.1.1,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3432,(zp false [6,17,23] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,(zb 44 5 (by decide)),(zp false [17,27,33] [] 0 0 (by decide)),Z146⟩,⟨(R u87 Z1200 87),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u72 72) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2801,(zp false [20,24] [40] 1 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1389,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1389,Z1389⟩,⟨bk43.2.1.1.1.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2946,(zp false [3,17,18] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z894,(zp true [28,38] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z894⟩,⟨Z1584,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1584,Z1584⟩,⟨bk45.2.1.2.1.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 Z3171 64),(zp false [5,17,29] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1103,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u72 72) u79 79),Z1103,Z1103⟩,⟨Z1856,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3496,(zp false [6,39,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 3 (by decide)),(zp false [9,24,27] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1129,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),Z1129,Z1129⟩,⟨Z1888,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u126 126),Z1888,Z1888⟩,⟨Z2671,(zp false [5,23] [40] 1 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 4 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1276,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u76 76) u79 79),Z1276,Z1276⟩,⟨Z2056,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z2056,Z2056⟩,⟨Z2834,(zp false [23,53] [40] 1 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z579,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(zp false [23,39,51] [] 0 0 (by decide)),Z579⟩,⟨Z1429,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1429,Z1429⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z979 87),(zp true [37,62] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u96 (R u80 Z1657 80) 96),(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112) u126 126),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨(R u49 Z2505 49),(zp true [37,38,55] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3275 64),(zp false [5,23,27] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 30 3 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1145,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1145,Z1145⟩,⟨Z1961,(zp true [21,26,41] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z291 78),(m.conC 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1314,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z1314,Z1314⟩,⟨Z2078,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z2078,Z2078⟩,⟨(R u64 Z2858 64),(zp false [29,51] [40] 1 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [21,59] [16] 1 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u78 Z702 78)⟩,⟨Z1497,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u84 84) u112 112),Z1497,Z1497⟩,⟨bk45.1.2.2.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3069 64),(zp false [3,29,51] [] 0 0 (by decide)),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1002,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z1002,Z1002⟩,⟨Z1768,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(zp false [5,27,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 3 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1188 87),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,(zp true [21,35,38] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2772,(zp false [17,53] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z363,(R (R (zp true [7,61] [16] 1 0 (by decide)) u72 72) u126 126),(zp false [20,27,53] [] 0 0 (by decide)),Z363⟩,⟨Z1361,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90),Z1361,Z1361⟩,⟨Z2176,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(zp false [29,30,51] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1524,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),Z1524,Z1524⟩,⟨bk109.1.2.2.1.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3105,(zp false [5,9,17] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z1082 87),(R (R (zp true [7,11,41] [] 0 0 (by decide)) u72 72) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3439,(zp false [6,20,29] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,(zb 47 2 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),Z161⟩,⟨Z1217,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1217,Z1217⟩,⟨Z2025,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z2025,Z2025⟩,⟨(R Z2811 u23 23),(zp false [20,30] [40] 1 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z455,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(zp false [23,24,30] [] 0 0 (by decide)),Z455⟩,⟨Z1400,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1400,Z1400⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2959,(zp false [3,17,27] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z905,(zp true [28,55] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z905⟩,⟨(R (R Z1594 u23 23) u32 32),(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [35,38,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3183,(zp false [5,17,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1107,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u72 72) u79 79),Z1107,Z1107⟩,⟨Z1866,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,23] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3503,(zp false [9,17,27] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
