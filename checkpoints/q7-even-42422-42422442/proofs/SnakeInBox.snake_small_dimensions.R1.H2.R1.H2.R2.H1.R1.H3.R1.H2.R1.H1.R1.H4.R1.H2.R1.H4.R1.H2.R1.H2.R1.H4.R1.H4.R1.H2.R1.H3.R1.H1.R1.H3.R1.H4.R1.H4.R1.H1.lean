import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s42319 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134705544077493) (lf 7010528450110397169700) (lf 155653)) (node (lf 123705863954577) (lf 878307490654584856) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866551) (lf 138554572243056) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827037) (lf 6493992579054663139336) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454791) (lf 115457101795695841518534718) (lf 7674728333653995716650) (lf 92918464454791)) (node (lf 11342749833) (lf 1135014320695902262) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485877828) (lf 9298059838636526469184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 747685508469276684) (lf 1990887) (lf 1990887))) (node (node (lf 13892706439) (lf 3473695) (lf 1153051262549065832) (lf 13892706439)) (node (lf 62126769446929) (lf 8265006115321614434320) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929432590) (lf 1004396184921784334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789159081) (lf 1153051256375050252) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405033) (lf 139649252048936) (lf 12282405033) (lf 12282405033)) (node (lf 1744981) (lf 950357389721616432) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 936838893184614436) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597579) (lf 2105591) (lf 8560145024297365651492) (lf 1597579)) (node (lf 1368227) (lf 13087752250) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 9371810767442782191646) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 7231889363602151653384) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 141304358904033) (lf 1153025970023153712) (lf 7379382255801213173892)) (node (lf 7315218469) (lf 1144021520621748288) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443769480) (lf 8265060189303468556360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750792) (lf 3162419) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619602099) (lf 92369177608216) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523123217) (lf 116010289201200) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941613) (lf 1153011674090078222) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581209) (lf 113261912113206) (lf 1581209) (lf 1581209)) (node (lf 679959) (lf 140752455188542) (lf 679959) (lf 679959)) (node (lf 141303419363505) (lf 1062942981286101034) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11074084997) (lf 8523833451) (lf 9003074047650059616292) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 16912769148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 7600959370658021179432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 8560145008904202862600) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 1153052358302613552) (lf 7453250302387237781643)) (node (lf 11879669903) (lf 1144052856904466556) (lf 11879669903) (lf 11879669903)) (node (lf 100344237589254090412032012) (lf 950352988990685192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274535) (lf 8707628891700623392780) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 3195205) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852171315) (lf 7822176175558769311768) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573325) (lf 1004399484933111844) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994218402152652) (lf 792721505279934484) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 112163071557696) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826967) (lf 6051162634893771505672) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 140749435043890) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 13355786375) (lf 139105067245805) (lf 1153035864956862502) (lf 13355786375)) (node (lf 57727649128485) (lf 878307491728326696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 141302345441441) (lf 720654015100207116) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 43432789794823) (lf 3326223) (lf 1153035866970128452) (lf 43432789794823)) (node (lf 855780697633505422) (lf 123154966773776) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 121509793800333) (lf 950352989259120652) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 1153025967607234572) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013756563) (lf 3408207) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 950356289807319082) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194343) (lf 7010564470111323176980) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613777399822) (lf 878300893047848976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 123158993305676) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 8781289765007005958152) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101521842143284) (lf 1062977066146562152) (lf 13724936101521842143284) (lf 13724936101521842143284))))) (node (node (node (node (lf 548883) (lf 8523800631) (lf 8781415881189735350308) (lf 548883)) (node (lf 123708011454609) (lf 1008913529116033048) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292319) (lf 6862945487022662680606) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 9445881521099734106334) (lf 8560226092389193351210) (lf 110512261111943)) (node (lf 15637815465) (lf 918841538850160698) (lf 15637815465) (lf 15637815465)) (node (lf 110514274869385) (lf 7822347334334842257472) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 882793497290637324) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3195173) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 7600959357463881646096) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 1062972117136277518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976939) (lf 738678309348737038) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3490145) (lf 2080579607) (lf 2080579607)) (node (lf 12953510041) (lf 109963242962996) (lf 12953510041) (lf 12953510041)) (node (lf 102762974726248130400632852) (lf 1044951123838697520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 1098968479770247204) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1089541) (lf 2105589) (lf 8560172045895129923620) (lf 1089541)) (node (lf 3557105701) (lf 13423370312) (lf 3557105701) (lf 3557105701)) (node (lf 17248559265) (lf 8855256902879259574312) (lf 17248559265) (lf 17248559265)) (node (lf 8389369941) (lf 8781415865796572561416) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454317793767399556) (lf 17249050849) (lf 1153029268558086192) (lf 7379454317793767399556)) (node (lf 401445) (lf 1008916280780783688) (lf 401445) (lf 401445)) (node (lf 13893214411) (lf 8855365006862502707272) (lf 13893214411) (lf 13893214411)) (node (lf 16443580645) (lf 1153011673955860492) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015053) (lf 3309875) (lf 97316511015053) (lf 97316511015053)) (node (lf 133602810945683) (lf 105563317338136) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750395977) (lf 116012436684880) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637))) (node (node (lf 1261056275853262868) (lf 3457393) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228341811) (lf 138550679928886) (lf 4228341811) (lf 4228341811)) (node (lf 974871) (lf 1098994320709419076) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 855780696961564720) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221601413) (lf 16980599019) (lf 6567806593440074252326) (lf 13221601413)) (node (lf 12282290311) (lf 17047249022) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 8855446054063609479208) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 8560226073697495678984) (lf 1826975) (lf 1826975))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 1153055656971763762) (lf 9887797105876965343236)) (node (lf 16040468647) (lf 7600743184681767469072) (lf 16040468647) (lf 16040468647)) (node (lf 114912724082885) (lf 950367282642059272) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577798375) (lf 6567833600744187363340) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844690577) (lf 3342661) (lf 114910844690577) (lf 114910844690577)) (node (lf 3557072917) (lf 9297969744653746339864) (lf 3557072917) (lf 3557072917)) (node (lf 132505178595529) (lf 1062965521542905892) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 1071944682177413140) (lf 1957999) (lf 1957999))) (node (node (lf 2080595987) (lf 3441023) (lf 2080595987) (lf 2080595987)) (node (lf 8389140539) (lf 131954281152576) (lf 8389140539) (lf 8389140539)) (node (lf 9076798002143725928598) (lf 7231754255613330292744) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846332147) (lf 1071961175657136190) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208417415) (lf 139104664527069) (lf 1153051258119880742) (lf 11208417415)) (node (lf 97318121824421) (lf 954870334661230632) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 9371810780636921724982) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191840) (lf 7674485122781442850828) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9731956875) (lf 3178773) (lf 1153051260133146692) (lf 9731956875)) (node (lf 1071961176731336846) (lf 6862945479326081286160) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8117504253868195217548) (lf 950357387305697292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 1153029266142167052) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801155093) (lf 3539279) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579116744491030) (lf 139648580960286) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8265082710607389065360) (lf 950367284923760682) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718443) (lf 1153029266679037972) (lf 17114718443) (lf 17114718443))) (node (node (lf 88521357615247) (lf 900827137522073616) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 116562057658446) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564270233) (lf 738678308946083848) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 140753327358060) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1204357) (lf 2023607) (lf 7674638258362913259556) (lf 1204357)) (node (lf 1008911880453079184) (lf 13087522846) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751548574) (lf 9371702681051725103134) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728715) (lf 6272640657369000624136) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325701) (lf 9408965512754617893054) (lf 1153049059365027882) (lf 92919001325701)) (node (lf 12550758539) (lf 1144021520219095098) (lf 12550758539) (lf 12550758539)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 1071944681640542220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3211559) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030800529) (lf 9298059812248247402512) (lf 132503030800529) (lf 132503030800529)) (node (lf 8781650092016033906830) (lf 950356288330924052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 1062937482520002574) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 3195235) (lf 10671562903) (lf 10671562903)) (node (lf 1499289) (lf 123157382692916) (lf 1499289) (lf 1499289)) (node (lf 9003002018649834406036) (lf 1098994319367241776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1044926383753330726) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630585349) (lf 2105577) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 125905424130181) (lf 14227767331) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 7379562412976084877352) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 7674638242969750470664) (lf 16980386013) (lf 16980386013))) (node (node (lf 10403029131) (lf 141304224555201) (lf 9002947953457562779696) (lf 10403029131)) (node (lf 892977) (lf 927853686511222860) (lf 892977) (lf 892977)) (node (lf 13893197963) (lf 8855446073854818779212) (lf 13893197963) (lf 13893197963)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773263) (lf 3522871) (lf 97317584773263) (lf 97317584773263)) (node (lf 6863008549520194945170) (lf 116558433779736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395921) (lf 129756533358700) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873101) (lf 8560226076996030562318) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84122774184073) (lf 3178869) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 1062977069569114216) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 1062946279820984368) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 7231862348606289805445) (lf 17114816699) (lf 7674638259462424887334) (lf 7231862348606289805445)) (node (lf 1384489) (lf 918841536971112478) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7600959377255090946100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 1153035862943596552) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918813498284261508) (lf 3178761) (lf 8560226103384309628990) (lf 918813498284261508)) (node (lf 12819194023) (lf 98965710602256) (lf 12819194023) (lf 12819194023)) (node (lf 112713566560397) (lf 140751649439752) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 8560081960708442816524) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850316) (lf 3424585) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170917) (lf 92369580261406) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595473) (lf 140752454975524) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438324303) (lf 6567779561946705330196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671579275) (lf 1597475) (lf 10671579275) (lf 10671579275)) (node (lf 532533) (lf 113263120072776) (lf 532533) (lf 532533)) (node (lf 5973385241) (lf 1152998479547695112) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 1062957274937262148) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40133852209157) (lf 1153060609606910172) (lf 7674638261661448142890) (lf 40133852209157)) (node (lf 11879653543) (lf 878307492533633076) (lf 11879653543) (lf 11879653543)) (node (lf 13893165191) (lf 8265006138411358617658) (lf 13893165191) (lf 13893165191)) (node (lf 942183) (lf 720657313635139596) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 3408153) (lf 9003056057440805912656) (lf 113809185431687)) (node (lf 3288670225) (lf 7822176171160722800656) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 1044957718492545036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 9002947933666353479692) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292339) (lf 105564391079976) (lf 12819292339) (lf 12819292339)) (node (lf 8855446076609772716176) (lf 1044957720505810986) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372026984762366017742) (lf 9003074038853966594068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191210140627843104918) (lf 1135014318145765392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405471) (lf 139651802185806) (lf 106115691405471) (lf 106115691405471)) (node (lf 761883) (lf 882793497022201864) (lf 761883) (lf 761883)) (node (lf 16980549845) (lf 6494001601647080685604) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1204359) (lf 17114783927) (lf 9002803831672416895012) (lf 1204359)) (node (lf 319523) (lf 13087703092) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 9371765731446508404766) (lf 12953575601) (lf 12953575601)) (node (lf 1663131) (lf 8707610875103090622472) (lf 1663131) (lf 1663131))) (node (node (lf 110511187435657) (lf 141304359002305) (lf 7010564485504485965872) (lf 110511187435657)) (node (lf 401451) (lf 954870336271843392) (lf 401451) (lf 401451)) (node (lf 8560262142083443769540) (lf 9371954901322555981888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3424553) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284441139) (lf 8265069165716397735952) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434573) (lf 122606553661476) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3211625) (lf 12282159251) (lf 12282159251)) (node (lf 12148088985) (lf 102266795671606) (lf 12148088985) (lf 12148088985)) (node (lf 974937) (lf 1044957721847988286) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 801734202898137130) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 8707908128071660404772) (lf 4630683653)) (node (lf 1026913085091496068) (lf 15033983072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1135030266232471756) (lf 7674647250169005228040) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11476787339) (lf 141303419248833) (lf 1153049059767681072) (lf 11476787339)) (node (lf 7315169293) (lf 1144026468625399884) (lf 7315169293) (lf 7315169293)) (node (lf 44535388872717) (lf 116009215262728) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 3506497) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061901273685835922) (lf 139648178307096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843385361) (lf 1004393987374891044) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 8781713106670514438158) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 131953878499386) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023635) (lf 140753461993582) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014928) (lf 855781796473192498) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4764852231) (lf 2072701) (lf 1153029267886997542) (lf 4764852231)) (node (lf 26940786663433) (lf 1134996726899245086) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 9298086853637220974644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890896033) (lf 9003074032256896827400) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112159850864772) (lf 3244301) (lf 1153051259730493502) (lf 112159850864772)) (node (lf 16040583339) (lf 109960827043856) (lf 16040583339) (lf 16040583339)) (node (lf 130306960662733) (lf 116009215295500) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870068535266164902) (lf 1153018271025725452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 1044957720237375526) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 8707628896098669903892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 837756402512576650) (lf 10939924496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 6272532570977943535624) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 1062963872007028816) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 40134926082057) (lf 14093884496544902529118) (lf 9002803834970951778346) (lf 40134926082057)) (node (lf 128104447402121) (lf 900827140072210486) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 8559955859918876213260) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 3522841) (lf 1153051260938453072) (lf 10671480971)) (node (lf 7583703057) (lf 7379535378184181071888) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 116009215311886) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241449) (lf 9003056020057410568204) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 3490135) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282290327) (lf 116559507521576) (lf 12282290327) (lf 12282290327)) (node (lf 1745107) (lf 1071979318270083114) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 792723705108496420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88521357598865) (lf 878294296514854936) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 139652204838996) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 1071944681372106760) (lf 1007691) (lf 1007691)) (node (lf 16443416757) (lf 8707610890496253411364) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 286725) (lf 9298262528114529304756) (lf 7674611236765148987428) (lf 286725)) (node (lf 123708011454623) (lf 900827138058944536) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 139654083887216) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 7010501413119470108680) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499207) (lf 141304358985975) (lf 8560172049193664806954) (lf 110510650499207)) (node (lf 15637749925) (lf 1144021519950659638) (lf 15637749925) (lf 15637749925)) (node (lf 99135164195684672269221896) (lf 7600977398250670227520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 765699906978791436) (lf 1892547) (lf 1892547))) (node (node (lf 13892837519) (lf 3490079) (lf 1153052362060709992) (lf 13892837519)) (node (lf 11216124835161333628944) (lf 8855301925681393827856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644899552838074382) (lf 950356287928270862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638012073) (lf 1153052355886694412) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087049461892) (lf 3408225) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282405017) (lf 100067638165556) (lf 12282405017) (lf 12282405017)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 1044925284241702948) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335443) (lf 2023657) (lf 8707718976887310499876) (lf 1335443)) (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 141300197744801) (lf 6715425583125804515368) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 7674611221371986198536) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454313395251101828) (lf 141304358904001) (lf 7674728336952530599984) (lf 7379454313395251101828)) (node (lf 352269) (lf 918844288233209928) (lf 352269) (lf 352269)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605734408) (lf 3195187) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602945179827) (lf 98966247473176) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192783) (lf 122607358967856) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501035) (lf 6494019603950962294798) (lf 8389501035) (lf 8389501035))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 1384601) (lf 116560447045686) (lf 1384601) (lf 1384601)) (node (lf 778263) (lf 950373883738456132) (lf 778263) (lf 778263)) (node (lf 132507191877809) (lf 1098971778305130538) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221568645) (lf 8523833403) (lf 1153051257985663012) (lf 13221568645)) (node (lf 12282306727) (lf 16912449603) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115941660810297348) (lf 7822320299542938452008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 7674728314962298044424) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3252619) (lf 1153055656837546032) (lf 1155085)) (node (lf 16040468651) (lf 83572547584016) (lf 16040468651) (lf 16040468651)) (node (lf 100344827885064449117683724) (lf 950356287525617672) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927751) (lf 8781415867995595816972) (lf 7449927751) (lf 7449927751))) (node (node (lf 97317584773257) (lf 3227973) (lf 97317584773257) (lf 97317584773257)) (node (lf 29140480991253) (lf 8855193843688383250456) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 1004407181514620964) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135039063399416012) (lf 801728704534691860) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14563942553) (lf 3359103) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 113262583201856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 6124949611188743929864) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 936853186835775550) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10134610055) (lf 141304224719085) (lf 8707908129171172032550) (lf 10134610055)) (node (lf 57727112224777) (lf 900827139132686376) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 8265006136212335362102) (lf 5302198343) (lf 5302198343)) (node (lf 141302345375905) (lf 6051171644292049518604) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9961376916589078724614) (lf 3375377) (lf 8707908145663846449220) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 131951059927056) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130305886822541) (lf 1004396184787566604) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 7674728317161321299980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 3440975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 123155906297886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178546321) (lf 1004399485335765034) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 9002812830075578630164) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960982613777367054) (lf 878301992559493136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 131955086458956) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843417) (lf 1152999579059339272) (lf 1843417) (lf 1843417)) (node (lf 16980549875) (lf 140753058922600) (lf 16980549875) (lf 16980549875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023667) (lf 1153014974101405732) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 1080971123154092056) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325175) (lf 7084306415907579953182) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432581) (lf 9445881521099733975230) (lf 8707800044979138199594) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 954870335869190202) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 8265069192104676802624) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 936836692819181580) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 3309861) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 7822320286348798918672) (lf 12953460881) (lf 12953460881)) (node (lf 8191291231262545068174) (lf 1071979316391034894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960491) (lf 792721504877281294) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3514795) (lf 3691192343) (lf 3691192343)) (node (lf 1581239) (lf 112162266251316) (lf 1581239) (lf 1581239)) (node (lf 134705007206549) (lf 1044957720908464176) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510795824) (lf 140748495519780) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 872488965) (lf 2007273) (lf 8707745998485074772004) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 13691805772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197630113) (lf 7084387486198430908456) (lf 141300197630113) (lf 141300197630113)) (node (lf 8389369933) (lf 1153014972222357512) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 17249050817) (lf 8560226095687728234544) (lf 1006739467)) (node (lf 3288637453) (lf 1080973874818842696) (lf 3288637453) (lf 3288637453)) (node (lf 15772262603) (lf 8855446071655795523656) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 6272640659568023879692) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3359031) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 109961363914776) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418185) (lf 122609506451536) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501005) (lf 8707655914397899292686) (lf 8389501005) (lf 8389501005))) (node (node (lf 10330573011789929414664) (lf 3482023) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341803) (lf 139650191573046) (lf 4228341803) (lf 4228341803)) (node (lf 103367511432038938879508502) (lf 140751649931332) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 882802294725836848) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11074183301) (lf 16980598971) (lf 8560054953404329705510) (lf 11074183301)) (node (lf 15503646887) (lf 878304192522305566) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3326211) (lf 7674728344649111994430) (lf 112709673787531)) (node (lf 12819243151) (lf 7822104113566684741648) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323595) (lf 950373879711924232) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257863) (lf 7010555458514021908492) (lf 15638257863) (lf 15638257863))) (node (node (lf 6493974569610265067656) (lf 3342663) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171301) (lf 7379535382582227583000) (lf 7852171301) (lf 7852171301)) (node (lf 114912858284177) (lf 1062972118612672548) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856929871) (lf 1098966279941685268) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2080595979) (lf 3473791) (lf 2080595979) (lf 2080595979)) (node (lf 483381) (lf 138551351017536) (lf 483381) (lf 483381)) (node (lf 1777753) (lf 7674476113383164837896) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 140750240350270) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 9445872513900345131228) (lf 6567833617236861780010) (lf 13356032135)) (node (lf 11342766245) (lf 1135014319756378152) (lf 11342766245) (lf 11342766245)) (node (lf 15503794375) (lf 9371954895824997842998) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005126304) (lf 8559928838321111941132) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 113809185431691) (lf 3277077) (lf 1153052359644790852) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 7084306408210998558736) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707800064226900869260) (lf 1004407179904008204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257865) (lf 8560226075896518934540) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 3244369) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503578662) (lf 98967321215016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8855378520966094717072) (lf 950373881993625642) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 8707800032884510294036) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014166282395) (lf 918841536031588368) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 123159127523406) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777817) (lf 747685508200841224) (lf 1777817) (lf 1777817)) (node (lf 139104664576181) (lf 140753461575790) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1335429) (lf 17114783987) (lf 8560081973902582349860) (lf 1335429)) (node (lf 8265006124671624741008) (lf 11275624488) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 9297969747952281223198) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 6494001586253917896712) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370117) (lf 17249067261) (lf 8781713122063677227050) (lf 110511187370117)) (node (lf 15772115115) (lf 900827140743299136) (lf 15772115115) (lf 15772115115)) (node (lf 128107668971721) (lf 9298113881832055013440) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 1098966279404814348) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398543) (lf 3260711) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607889) (lf 7600977371862391160848) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 1062965520469164052) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 1071944681774759950) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 3228003) (lf 10268893319) (lf 10268893319)) (node (lf 12953493673) (lf 131953475846196) (lf 12953493673) (lf 12953493673)) (node (lf 9002984002601856041108) (lf 140751649767472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 1062940782262845478) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2483134469) (lf 2105561) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 125906229436549) (lf 14228414548) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 7527136365566029725736) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 8560081958509419560968) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476770955) (lf 17248952545) (lf 1153035865627951152) (lf 11476770955)) (node (lf 7315267597) (lf 954875284275494988) (lf 7315267597) (lf 7315267597)) (node (lf 8634004080183119200394) (lf 8265096221399022469198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676901) (lf 1153012773467504652) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817679) (lf 3350935) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273753084066) (lf 123155503644696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418129) (lf 129757338665068) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127639757) (lf 8707800029585975410702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 88520954929289) (lf 3228021) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610987) (lf 113262180548666) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 140753059340392) (lf 2023641) (lf 2023641)) (node (lf 141303419314353) (lf 1071953479075741744) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1006706695) (lf 16846315707) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 26940786663461) (lf 954870333990141982) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 8265042163909842763828) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 8707908112678497615880) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918813498284261508) (lf 3211529) (lf 8707800055974254477374) (lf 918813498284261508)) (node (lf 11476983951) (lf 100065222246416) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871693) (lf 140752454746120) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12148170901) (lf 98966650126366) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556937) (lf 950352991003951142) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291535) (lf 9002749779680795328532) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550660251) (lf 107213658325027) (lf 12550660251) (lf 12550660251)) (node (lf 8389140533) (lf 116561655005256) (lf 8389140533) (lf 8389140533)) (node (lf 6510288969) (lf 720654014831771656) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 1071964474192019524) (lf 2007157) (lf 2007157)))) (node (node (node (lf 22541666230281) (lf 1139548161054703836) (lf 8560081977201117233194) (lf 22541666230281)) (node (lf 97318121824393) (lf 1080971125033140276) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 9371810782835944980538) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671497359) (lf 3424537) (lf 1153049061915164752) (lf 10671497359)) (node (lf 7583703081) (lf 9297915697060171284496) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806791) (lf 1062965519932293132) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388489) (lf 1153035863212032012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388647) (lf 109962437656616) (lf 12282388647) (lf 12282388647)) (node (lf 696403) (lf 1062965521945559082) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1153055654958497812) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104910) (lf 1144021517400522768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117051) (lf 123159530176596) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 936836692550746120) (lf 680011) (lf 680011)) (node (lf 16980549813) (lf 7010510435711887654948) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1597575) (lf 17249001717) (lf 1153018272636338212) (lf 1597575)) (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 12953575585) (lf 7084387480700872769566) (lf 12953575585) (lf 12953575585)) (node (lf 2056347) (lf 8781397851398063046664) (lf 2056347) (lf 2056347))) (node (node (lf 110512261177481) (lf 17249067249) (lf 8707664940288851722288) (lf 110512261177481)) (node (lf 3288686605) (lf 1008913531800387648) (lf 3288686605) (lf 3288686605)) (node (lf 7969930299079227113608) (lf 9372081002112122585152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 6493992581253686394892) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 3244331) (lf 44533509398537) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 8855364976076177129488) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523155985) (lf 122606687879206) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250155) (lf 6272631653468280750094) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 3309929) (lf 10671546503) (lf 10671546503)) (node (lf 1482921) (lf 105565330604086) (lf 1482921) (lf 1482921)) (node (lf 729111) (lf 1062972120357503038) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 882798996190953514) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630814725) (lf 8523849851) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 16107462768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9298023796645367906344) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1153019370268934152) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 9482770506746634698944) (lf 8781713125362212110384) (lf 13624270987)) (node (lf 892941) (lf 1080980471888609364) (lf 892941) (lf 892941)) (node (lf 59928820162573) (lf 122606285029384) (lf 59928820162573) (lf 59928820162573)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 3522881) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 950352990869733412) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590605) (lf 1153051256509267982) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780629) (lf 3449251) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 138550948364346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728663) (lf 140753864646772) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 936846589766008882) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 9597689991) (lf 8389566573) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 57727649128487) (lf 1135014319085289502) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474209) (lf 1153051256106614792) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1171471) (lf 3211535) (lf 1153055657777070142) (lf 1171471)) (node (lf 16040419471) (lf 112159850332176) (lf 16040419471) (lf 16040419471)) (node (lf 121510062301325) (lf 122606285062156) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 8560090967907697573900) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3457357) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 109961766567966) (lf 12148056213) (lf 12148056213)) (node (lf 123709085556881) (lf 1062965521677123622) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194347) (lf 1153014973027663892) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302559) (lf 13087408144) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 139651399532616) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 6493893499862860808200) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798452) (lf 1071971071261786192) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 79791760605864921497911300) (lf 14093884496544902398014) (lf 1153018273038991402) (lf 79791760605864921497911300)) (node (lf 11879653541) (lf 918841538581725238) (lf 11879653541) (lf 11879653541)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3359007) (lf 1153052360450097232) (lf 113810124955787)) (node (lf 35737416572945) (lf 9297996761853464100880) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465414) (lf 122606285078542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108474212521) (lf 1153049057351761932) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 810731505810817156) (lf 3359067) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577388711) (lf 123156577386536) (lf 16577388711) (lf 16577388711)) (node (lf 1728707) (lf 1098994318964588586) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 801730904363253796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 106113677910169) (lf 878300893584719896) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 131956428636256) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 140748226887688) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 8781397866791225835556) (lf 139104664461525) (lf 139104664461525)))))) (node (node (node (node (node (lf 90119) (lf 2023543) (lf 8560054952304818077732) (lf 90119)) (node (lf 123705863905425) (lf 918841536568459288) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 7231862342004387381256) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325703) (lf 141304358985967) (lf 8707746001783609655338) (lf 92919001325703)) (node (lf 128104447385737) (lf 878307492936286266) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 8265060184905422045248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 792721504743063564) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3522847) (lf 1153055660595642472) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 9298023783451228373008) (lf 12953460905) (lf 12953460905)) (node (lf 114912858300615) (lf 1004407180038225934) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855486620552901755048) (lf 1153055654421626892) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087250813060) (lf 3440993) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499317) (lf 102266661453876) (lf 1499317) (lf 1499317)) (node (lf 102762974726248130400632900) (lf 950373882396278832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 1062939682751217700) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597587) (lf 17248985321) (lf 1153025969217847332) (lf 1597587)) (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 12953460897) (lf 8264952085320225423400) (lf 12953460897) (lf 12953460897)) (node (lf 8389402717) (lf 8560054936911655288840) (lf 8389402717) (lf 8389402717))) (node (node (lf 7379454317793297612932) (lf 141304358772929) (lf 8560172052492199690288) (lf 7379454317793297612932)) (node (lf 892971) (lf 927851487487967304) (lf 892971) (lf 892971)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724190736521) (lf 3227955) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 100065759117336) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412305) (lf 122608298491966) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727060930637) (lf 8707628892800135020558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1261021641035644936) (lf 3375473) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 864791196094234776) (lf 123157516910646) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 974919) (lf 1004417079266902084) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 140748898172970) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10000375941) (lf 17114833147) (lf 1153052357497307172) (lf 10000375941)) (node (lf 11342766215) (lf 16913031292) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115943859833552900) (lf 8265042157312772997160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 8707745983091911983112) (lf 1827023) (lf 1827023))) (node (node (lf 5167521805) (lf 3285391) (lf 7674728338052042227762) (lf 5167521805)) (node (lf 12819243175) (lf 6862873421732043227152) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947084) (lf 1004399483054063624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 9002776796880513089548) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817673) (lf 3260741) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412517) (lf 9297915701458217795608) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858316945) (lf 1004417077119418404) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135037413930598604) (lf 936836693356052500) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362559541) (lf 116561118134336) (lf 4362559541) (lf 4362559541)) (node (lf 1630359) (lf 6272523563778688778248) (lf 1630359) (lf 1630359)) (node (lf 7852679219) (lf 1044939577892864062) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208351879) (lf 141304224719069) (lf 8781695105466144456742) (lf 11208351879)) (node (lf 57727649128457) (lf 918841537642201128) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 8855301946572114755638) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191888) (lf 6272532573176966791180) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9961593089371192508422) (lf 3457297) (lf 1153049061109858372) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 138548129792016) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306960629901) (lf 950356287794053132) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145191) (lf 8560172032700990390284) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3457359) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 131951999451166) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 950357389318963242) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 1153019371074240532) (lf 17114734831) (lf 17114734831))) (node (node (lf 86441664369572064459407374) (lf 878304191582781456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 138552156323916) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 7674512142180183867400) (lf 15101272217) (lf 15101272217)) (node (lf 16443662549) (lf 1071986464424575084) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 2089207) (lf 7010555471708161441828) (lf 1106053)) (node (lf 1008894837821472912) (lf 1135014318682636312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551833759) (lf 7379454321087469649950) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 8781388844198808289288) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454789) (lf 9445881521099197104318) (lf 1153035865225297962) (lf 92918464454789)) (node (lf 1400875) (lf 1080971125435793466) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8855365002464456196160) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 1044923083876270092) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 3326245) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174817457) (lf 8265042144118633463824) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297806) (lf 140752454795278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 882793497424855054) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 3539297) (lf 3691241495) (lf 3691241495)) (node (lf 12282306713) (lf 113261777895476) (lf 12282306713) (lf 12282306713)) (node (lf 9003002018649834406084) (lf 1062965522348212272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 792724804620124198) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1409359877) (lf 2007257) (lf 1153029267752779812) (lf 1409359877)) (node (lf 99517145063557) (lf 13825064995) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231053472) (lf 7379535391378320605224) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305045) (lf 7010555456314998652936) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885804043) (lf 141304224686305) (lf 8707800048277673082928) (lf 2885804043)) (node (lf 7315267621) (lf 1135017070347386952) (lf 7315267621) (lf 7315267621)) (node (lf 13758980235) (lf 8265069198701746569292) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 6494001588452941152268) (lf 15638241445) (lf 15638241445))) (node (node (lf 88520417992841) (lf 3424567) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 112160387203096) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 127557510103144) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630630988) (lf 1153018271159943182) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261056275853262856) (lf 3506545) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 3959840811) (lf 105565599039546) (lf 3959840811) (lf 3959840811)) (node (lf 1777875) (lf 1062972121565462608) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 936845490254381104) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221666949) (lf 17114816755) (lf 8707628905994274553894) (lf 13221666949)) (node (lf 15503515783) (lf 878307491057238046) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 9297978767246163886132) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 8781587002582412951560) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3514795) (lf 8560172060188781084734) (lf 112709673787525)) (node (lf 16040583345) (lf 86871082516496) (lf 16040583345) (lf 16040583345)) (node (lf 114912724082829) (lf 1004417075240370184) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257831) (lf 7231916387398939181068) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674566190327676371080) (lf 3375433) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171285) (lf 7379562404179991855128) (lf 7852171285) (lf 7852171285)) (node (lf 132506252353743) (lf 1071979317867429924) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897103) (lf 140748226986004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3959676955) (lf 3506559) (lf 3959676955) (lf 3959676955)) (node (lf 8389091381) (lf 139650862661696) (lf 8389091381) (lf 8389091381)) (node (lf 6510288981) (lf 8559919828922833928200) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 936856485370658884) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 1153060609606975724) (lf 7010555475006696325162) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 1144021519011135528) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 7600923351756606799930) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397715736690848) (lf 8707502790911056789516) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 87420906365063) (lf 3293461) (lf 8707908152260916215888) (lf 87420906365063)) (node (lf 1450033) (lf 7379454313390888255504) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 950367282910494732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257833) (lf 8707800028486463782924) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182981059645083369476) (lf 3375445) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578646) (lf 100066832859176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8855446076609906966672) (lf 1004417077522071594) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 1153035863748902932) (lf 16040911055) (lf 16040911055))) (node (node (lf 105014166282383) (lf 1008913528579162128) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 131955220676686) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 765699906710355976) (lf 761931) (lf 761931)) (node (lf 134706483601589) (lf 140753864228980) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1597573) (lf 16577880247) (lf 8707655926492527198244) (lf 1597573)) (node (lf 1008911880453030032) (lf 13087604776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592305) (lf 6863008537417445982238) (lf 4362592305) (lf 4362592305)) (node (lf 1728667) (lf 7674593206973476683784) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 141304359002353) (lf 9003074050948594499626) (lf 110512261111941)) (node (lf 1053944578863022218) (lf 918841539252813888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 9371900858127027437632) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315726437) (lf 140748226920460) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175837705) (lf 3309863) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564830864) (lf 8265060158517142978576) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 44535523156041) (lf 140751649538068) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846282987) (lf 1098966279539032078) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 3309923) (lf 12282175639) (lf 12282175639)) (node (lf 12953493657) (lf 138550545711156) (lf 12953493657) (lf 12953493657)) (node (lf 9003002017000365523092) (lf 140752455073840) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 140748629737510) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630618117) (lf 1908953) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 810740302977712260) (lf 14227767363) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1614019) (lf 7600923341861002149928) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 8707655911099364409352) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 17248952513) (lf 8707908134668730171440) (lf 13624254603)) (node (lf 303117) (lf 1080976073842098252) (lf 303117) (lf 303117)) (node (lf 1679437) (lf 8855446074954330406990) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 6494019602851450667020) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3375425) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 130856850292846) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 8781587005880947834894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805780631) (lf 3277173) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 116560715481146) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 140753059438696) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 1098975076840013872) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617319431) (lf 16846250171) (lf 1153018272770555942) (lf 2617319431)) (node (lf 22542605918217) (lf 1008913529518686238) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 8855337974269622157364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 8781695088973470040072) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112159850864778) (lf 3293449) (lf 1153035866567475262) (lf 112159850864778)) (node (lf 16040419495) (lf 102264245534736) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323589) (lf 1004380791624548364) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 8781442889593360089100) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252833928) (lf 3539273) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443154611) (lf 100066161770526) (lf 16443154611) (lf 16443154611)) (node (lf 132505178579145) (lf 1004399485067329574) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995278) (lf 1153011674492731412) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12550627475) (lf 138551552344099) (lf 12550627475) (lf 12550627475)) (node (lf 1024065) (lf 123158724870216) (lf 1024065) (lf 1024065)) (node (lf 6510288921) (lf 6051171642093026263048) (lf 6510288921) (lf 6510288921)) (node (lf 68727329415253) (lf 140750643003460) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 40133852274697) (lf 1153060609204256988) (lf 8707655929791062081578) (lf 40133852274697)) (node (lf 11342766217) (lf 878304194132918326) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 9298086856935755857978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3473689) (lf 8781713142954398154832) (lf 113810124972175)) (node (lf 4362477585) (lf 9297969740255699828752) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 1098994316951322636) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789388457) (lf 8707908114877520871436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388631) (lf 112161460944936) (lf 12282388631) (lf 12282388631)) (node (lf 942163) (lf 1062972119015325738) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 747687708834709540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843072142) (lf 10939990040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117047) (lf 131955623329876) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007699) (lf 1044923083607834632) (lf 1007699) (lf 1007699)) (node (lf 16443547861) (lf 7674593222366639472676) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204363) (lf 2023669) (lf 9002812838871671652388) (lf 1204363)) (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 9371783745845017919518) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956932425629850) (lf 1153012773199069192) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261243017) (lf 17249067233) (lf 1153019372953288752) (lf 110512261243017)) (node (lf 352293) (lf 1080971125838446656) (lf 352293) (lf 352293)) (node (lf 8560226109437932765320) (lf 7600977402648716738632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 7010501415318493364236) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389073414974177288) (lf 3260715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319406406334308386) (lf 8855446040869469945872) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412361) (lf 116009886548010) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 8560027918612425900046) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 3342697) (lf 12282224791) (lf 12282224791)) (node (lf 1482905) (lf 109963377180726) (lf 1482905) (lf 1482905)) (node (lf 680007) (lf 1071979319612260414) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 936842191719497770) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 9463472261) (lf 8389615675) (lf 1153049058962374692) (lf 9463472261)) (node (lf 1026919682161262724) (lf 16107724912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 9371810772940340330536) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 7231979435594699227144) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3162371) (lf 9003074054247129382960) (lf 11476885643)) (node (lf 11879669927) (lf 1144030866671910996) (lf 11879669927) (lf 11879669927)) (node (lf 59928551661581) (lf 1004392885984198664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 97317584773261) (lf 3547567) (lf 97317584773261) (lf 97317584773261)) (node (lf 3557187621) (lf 6862945483724127797272) (lf 3557187621) (lf 3557187621)) (node (lf 101553901283135817486237712) (lf 1004396186398179364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368016167116) (lf 738678309751390228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268876937) (lf 3187075) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 139650460008506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827015) (lf 5239505895649074839560) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 1062947379332612146) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 10134560903) (lf 141304224768245) (lf 8707800042780114944038) (lf 10134560903)) (node (lf 57727112241161) (lf 1144021518340046878) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 7084387493895012302902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441489) (lf 1153052355618258952) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 43432789811215) (lf 3244303) (lf 8707800059272789360708) (lf 43432789811215)) (node (lf 12819161231) (lf 113259361976336) (lf 12819161231) (lf 12819161231)) (node (lf 130306155323533) (lf 950349690724188172) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 7674701295563557027852) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3490125) (lf 12013707411) (lf 12013707411)) (node (lf 16443154597) (lf 112160789856286) (lf 16443154597) (lf 16443154597)) (node (lf 132505178579089) (lf 140751649685542) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735783) (lf 8707655917696434176020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10551960965571011592206) (lf 878288798419763216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 113263388508236) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777877) (lf 7674485120582419595272) (lf 1777877) (lf 1777877)) (node (lf 13724904574675183108148) (lf 1098992669026058320) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 79791760605869319544422404) (lf 14093884496544365527102) (lf 8707718980185845383210) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 954870335600754742) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 1153002877862707212) (lf 1876131) (lf 1876131))) (node (node (lf 13892706443) (lf 3408159) (lf 8781713156148537688168) (lf 13892706443)) (node (lf 62126769446953) (lf 7379562399781945344016) (lf 62126769446953) (lf 62126769446953)) (node (lf 100948774286038799349235726) (lf 1004392886386851854) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145161) (lf 8781713105571002810380) (lf 16175145161) (lf 16175145161))) (node (node (lf 954846693886673028) (lf 3391835) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 140751649718314) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 855774099891798052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123705863954585) (lf 878301993096364056) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325111) (lf 138553498501216) (lf 12819325111) (lf 12819325111)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 1153012775078117412) (lf 139104664461493) (lf 139104664461493)))))) (node (node (node (node (node (lf 155655) (lf 8523800691) (lf 8707628904894762926116) (lf 155655)) (node (lf 123708011454617) (lf 954870333587488792) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551866527) (lf 6641584558137745408030) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 7674584199774221926408) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 140204310388927) (lf 1153029268155433002) (lf 110511187370119)) (node (lf 11879653513) (lf 900827140340645946) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614661) (lf 9298077853035035983936) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 855771899526365196) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3178789) (lf 1153052362329145452) (lf 1187857)) (node (lf 11879653521) (lf 7527172381168909221904) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 1004417075643023374) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 720657313769357326) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 12953510057) (lf 105565196386356) (lf 12953510057) (lf 12953510057)) (node (lf 102762089264516544363790356) (lf 1004417077924724784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 1071946882005975076) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 7158066364012550996100) (lf 17248985305) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 1351717) (lf 13423108168) (lf 1351717) (lf 1351717)) (node (lf 17248559281) (lf 9371756729744811786280) (lf 17248559281) (lf 17248559281)) (node (lf 6241820749) (lf 8707628889501600137224) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379454317793767399558) (lf 17249050865) (lf 8707746005082144538672) (lf 7379454317793767399558)) (node (lf 7315218445) (lf 954873085252239432) (lf 7315218445) (lf 7315218445)) (node (lf 5302231115) (lf 8265069196502723313736) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 8781388846397831544844) (lf 15906709733) (lf 15906709733))) (node (node (lf 88520417992845) (lf 3277107) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213615283) (lf 102264782405656) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434513) (lf 116011631378500) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389533805) (lf 1153014972625010702) (lf 8389533805) (lf 8389533805))) (node (node (lf 10330573011789929414664) (lf 3441009) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 1062965523690389572) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 801737501433020464) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074117765) (lf 16980599027) (lf 1153055656032239652) (lf 11074117765)) (node (lf 15503532199) (lf 17046986878) (lf 15503532199) (lf 15503532199)) (node (lf 117111747322053) (lf 9298059825442386935848) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 1153029265873731592) (lf 2089183) (lf 2089183))) (node (node (lf 5167489029) (lf 3293443) (lf 1153035865762168882) (lf 5167489029)) (node (lf 11879637135) (lf 7084234350616960499728) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114897932) (lf 1004407179635572744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 1153014972490792972) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559497) (lf 3293509) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 7822230218754297856024) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573321) (lf 1044957720103157796) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135039063399366860) (lf 1062937482922655764) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 532539) (lf 123158187999296) (lf 532539) (lf 532539)) (node (lf 2023575) (lf 6493884492663606050824) (lf 2023575) (lf 2023575)) (node (lf 16577896691) (lf 1062953976402378814) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 141304224653533) (lf 1153049059096592422) (lf 13355835527)) (node (lf 10920940892388331913224) (lf 927833893154439208) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 98531217785703672605851654) (lf 9298023804341949300790) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8302034753247350751392) (lf 6493893502061884063756) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 87420906365067) (lf 3522833) (lf 8781713136357328388164) (lf 87420906365067)) (node (lf 1071961176731369614) (lf 139647641436176) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898132676) (lf 1004399483322499084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 8707745985290935238668) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46730922074131) (lf 3490127) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307680295) (lf 138549069316126) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 1004407181917274154) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 1153025968144105492) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521357615255) (lf 878307490117713936) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148511) (lf 139651667968076) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777865) (lf 1153002877594271752) (lf 1777865) (lf 1777865)) (node (lf 16443662517) (lf 1099008062188847212) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138821) (lf 2023655) (lf 7231916400593078714404) (lf 1138821)) (node (lf 1008911880453079192) (lf 1144021517937393688) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 8855193846986918133790) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 1153011673687425032) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499205) (lf 9445881518900173848766) (lf 8707908131370195288106) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 1135014320964337722) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 9298086860234290741312) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 1062937482385784844) (lf 1597603) (lf 1597603))) (node (node (lf 26939175854089) (lf 3162407) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 8855337954478412857360) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 950352989795991572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 936836692953399310) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 3162467) (lf 10268893331) (lf 10268893331)) (node (lf 1499305) (lf 116560312827956) (lf 1499305) (lf 1499305)) (node (lf 8117540287063797563540) (lf 1062972119417978928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 936839992696242214) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 2483101701) (lf 17248887001) (lf 8560226089090658467876) (lf 2483101701)) (node (lf 125906229469349) (lf 13826023502) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 9371783751342576058408) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 141304224686273) (lf 8781587024572645507120) (lf 9597722763)) (node (lf 401421) (lf 1144024269602144328) (lf 401421) (lf 401421)) (node (lf 15772278987) (lf 8855365009061525962828) (lf 15772278987) (lf 15772278987)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3506487) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213598867) (lf 113259898847256) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192781) (lf 127558315409512) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 7674728318260832927758) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1261056275853246472) (lf 3539313) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911276715) (lf 109963645616186) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 1071979320820219984) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 1044931881311469616) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221798021) (lf 17114816747) (lf 1153014974235623462) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 900827138461597726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 7600923348458071916596) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 9002947931467330224136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79174300680324) (lf 3547567) (lf 1153029269497610302) (lf 79174300680324)) (node (lf 16040468623) (lf 92368640737296) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871749) (lf 1044957718224109576) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 7674638245168773726220) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638247921714299016) (lf 3408201) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 7822320290746845429784) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573265) (lf 140751649669156) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826572574799) (lf 6493992585651732906004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579283) (lf 3539327) (lf 10671579283) (lf 10671579283)) (node (lf 1024059) (lf 112163608428616) (lf 1024059) (lf 1024059)) (node (lf 5973385289) (lf 8707493781512778776584) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 1044942876427747396) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 1153060609606975708) (lf 7231916403891613597738) (lf 1122313)) (node (lf 128104447402149) (lf 878301994975412276) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 7822284280641524072506) (lf 15503843527) (lf 15503843527)) (node (lf 876647) (lf 1152999579327774732) (lf 876647) (lf 876647))) (node (node (lf 9731956871) (lf 3375385) (lf 8781695128555888640080) (lf 9731956871)) (node (lf 4362477609) (lf 7600815242275805528080) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 1004417075508805644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608430249) (lf 8781587004781436207116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503480342) (lf 102265856147496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8855446076609906933904) (lf 1044951123436044330) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 8707908119275567382548) (lf 17114718415) (lf 17114718415))) (node (node (lf 8191075032088930599054) (lf 1080971122617221136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 138552290541646) (lf 12953575611) (lf 12953575611)) (node (lf 1007709) (lf 792721504474628104) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 6272640672762163413028) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1138823) (lf 17114783975) (lf 8781442902787499622436) (lf 1138823)) (node (lf 303139) (lf 12080930868) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 7084369466302363254814) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 8560036922513145774088) (lf 2056395) (lf 2056395))) (node (node (lf 92919001391241) (lf 141304359002337) (lf 1153051258388316202) (lf 92919001391241)) (node (lf 3288686629) (lf 954868679756505152) (lf 3288686629) (lf 3288686629)) (node (lf 128107132035209) (lf 8855446067257749012544) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 3326247) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 8855355968876922372112) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 116009483894820) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943819) (lf 140748226936846) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 3178857) (lf 10671546515) (lf 10671546515)) (node (lf 1581237) (lf 139650057355316) (lf 1581237) (lf 1581237)) (node (lf 729159) (lf 1004417078864248894) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 792727003643379754) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483200005) (lf 1153056760913527000) (lf 1153035864822644772) (lf 2483200005)) (node (lf 1026919682362613922) (lf 14228676692) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 7822284270745919422504) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 1153018270757289992) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403045515) (lf 17248821441) (lf 8781695110963702595632) (lf 10403045515)) (node (lf 892965) (lf 1135019269370642508) (lf 892965) (lf 892965)) (node (lf 59928820162629) (lf 9298167932724164952142) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 6567806579146423091212) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417976457) (lf 3440961) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061900174174208146) (lf 138548666662936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750363153) (lf 17181696160) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 1153035863346249742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893321) (lf 3309941) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 1099008065611399276) (lf 1728711) (lf 1728711)) (node (lf 141303419117745) (lf 140749300826160) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2617368583) (lf 9372081034555501134010) (lf 7674728331454972461094) (lf 2617368583)) (node (lf 57727112241189) (lf 1080971123556745246) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 8265069185507607035956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709890961569) (lf 1153049057083326472) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112159649513604) (lf 3326217) (lf 1153049060707205182) (lf 112159649513604)) (node (lf 12819193999) (lf 105562780467216) (lf 12819193999) (lf 12819193999)) (node (lf 114912724033677) (lf 950340894631034892) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 9002803818478277361676) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3375437) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 102265185058846) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 1004407181648838694) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735787) (lf 6494019607249497178132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550627467) (lf 878285499884830736) (lf 12550627467) (lf 12550627467)) (node (lf 1024053) (lf 131954818023496) (lf 1024053) (lf 1024053)) (node (lf 5973286937) (lf 6124958618387998687240) (lf 5973286937) (lf 5973286937)) (node (lf 68727329300565) (lf 1044949473497514064) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 40134926016521) (lf 2089087) (lf 8781442906086034505770) (lf 40134926016521)) (node (lf 15637749927) (lf 878307492667850806) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 9298167921729048674362) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 7674512144379207122956) (lf 1925349) (lf 1925349))) (node (node (lf 13892722831) (lf 3490073) (lf 9003074071839315427408) (lf 13892722831)) (node (lf 7583834161) (lf 7084369458605781860368) (lf 7583834161) (lf 7583834161)) (node (lf 61028197556239) (lf 140751649472524) (lf 61028197556239) (lf 61028197556239)) (node (lf 15638241481) (lf 8781695091172493295628) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292327) (lf 113260972589096) (lf 12819292327) (lf 12819292327)) (node (lf 679955) (lf 1071972721200316458) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 765702107344224292) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140077751713934) (lf 13087473688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 138552693194836) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 1062937482117349384) (lf 679963) (lf 679963)) (node (lf 16443547829) (lf 8560036937906308562980) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335435) (lf 17249001705) (lf 1153019372147982372) (lf 1335435)) (node (lf 1351843) (lf 12483584058) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 9298023791147809767454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810525) (lf 6494019600652427411464) (lf 1810525) (lf 1810525))) (node (node (lf 6198790635083801870468) (lf 17249067201) (lf 8707718983484380266544) (lf 6198790635083801870468)) (node (lf 2885984269) (lf 1135014321366990912) (lf 2885984269) (lf 2885984269)) (node (lf 8560262138234951729288) (lf 7822338331533634011208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750796) (lf 3178801) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031319405306755432466) (lf 86871619387416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843434569) (lf 122606956314666) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224444023324234301610) (lf 8707601871202370748430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159239) (lf 3244397) (lf 12282159239) (lf 12282159239)) (node (lf 1581225) (lf 112162400469046) (lf 1581225) (lf 1581225)) (node (lf 974931) (lf 140750239719486) (lf 974931) (lf 974931)) (node (lf 141303419363537) (lf 1044928582776586282) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 10000343173) (lf 8523833459) (lf 8781713118765142343716) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 16912449571) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 7527172394363048755240) (lf 55530505183301) (lf 55530505183301)) (node (lf 1040479) (lf 7674701293364533772296) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3187075) (lf 1153051258790969392) (lf 13624500363)) (node (lf 12819243179) (lf 1135039060579942512) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114947140) (lf 1004393985495842824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944167) (lf 8560054939110678544396) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817677) (lf 3178821) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187605) (lf 7084306412609045069848) (lf 3557187605) (lf 3557187605)) (node (lf 114912858317001) (lf 950356289404665892) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135039063399416036) (lf 765699907515662356) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805780617) (lf 3219847) (lf 10805780617) (lf 10805780617)) (node (lf 1126004372998013082) (lf 109964048269376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023647) (lf 720652915320127496) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 1098976176351641650) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 11208302727) (lf 141304224768237) (lf 8781587019075087368230) (lf 11208302727)) (node (lf 26940786647049) (lf 878300894658461736) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 9371783759039157452854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709622460577) (lf 1153055654153191432) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43432789794827) (lf 3293455) (lf 9002947964452679057476) (lf 43432789794827)) (node (lf 16040583311) (lf 116557896908816) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629957) (lf 1004392886252634124) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040680) (lf 8707718963693170966540) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013723795) (lf 3359055) (lf 12013723795) (lf 12013723795)) (node (lf 16443154581) (lf 113260301500446) (lf 16443154581) (lf 16443154581)) (node (lf 132506252353737) (lf 140752454991910) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 1153018271562596372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10551960982613777399830) (lf 878294295977984016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 116561923440716) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 8559928836122088685576) (lf 14564368537) (lf 14564368537)) (node (lf 112434676543674628493180980) (lf 140751448309840) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 84122371432583) (lf 14093884494345342271550) (lf 1153025969620500522) (lf 84122371432583)) (node (lf 128104984289445) (lf 1008913531129298998) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 8855337980866691924032) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 738678309214519308) (lf 1925351) (lf 1925351))) (node (node (lf 10671480967) (lf 3440927) (lf 9003074085033454960744) (lf 10671480967)) (node (lf 62125695639569) (lf 7600923328666862616592) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929465358) (lf 950352989393338382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145129) (lf 9003074034455920082956) (lf 16175145129) (lf 16175145129))) (node (node (lf 954862087250813074) (lf 3318163) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953510069) (lf 138549740404776) (lf 12953510069) (lf 12953510069)) (node (lf 1728659) (lf 140752455024682) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 882795697656070180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106113677910161) (lf 878304192119652376) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911309471) (lf 139653010145376) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 6272631650169745866760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 6494019616045590200356) (lf 139104664330421) (lf 139104664330421)))))))
set_option maxRecDepth 524288 in
private def p42319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246c4dc892513260c7418f8365001219cc35e86bf2366392403580691046462a002d1631c4613c471c91851c9e1f140008e07068a390c71f821706ce0c7449389a1122624743378ddd059e393438586c5000919be05680570cde0a3a8b1c4f11c72461472787c50002381c1a28e431c7e085c16082bd0586377470a8e4d06ce015c362831d22e6090248fc2bd0592247c711515b8252033a002c241000a0a3a721d1bf0002381c15f917881b302f430e40d581aa003c06c4de58b6216cc8ad46938c5a1642278c69306e638548d68365230e00047038217199633342788de522c600dc8de8e23076a0edc8b48e43056e372c72591b70e260b0c1608e4d22fa3774362874100ae1a9c1208e49121e095c4de8907045545a600091691c0d46f6000829d1c0d13c60008e07237a470c8d69187199633341da83b71c86372c8db84f0a38700048e18e068cdf19bc12044f1808a13c2349c0011c0e1a4c8e1c2b71c9546ee30e910f09a2035a349c0011c0e46b48dd8693076a46f28ddd1ad0002381c1db91bc8d27332c6668693236e390c6e5494792fe251a721c001056a381a349d1bf0e2646ec8c382250002381c10b82bd05860b0470a8e4d1bba1b1402b917d0e8219e434986b10d4e0cd47218e49067600ec12b822b047e47068c98906a37f000470391bd853a388a278c4f101b146ee00e801102c246b40008e071996333415a829d056e372c7118e4b076e46e606b91b789a6139430e51b588d612828d9c271049d46c6418886ca35f01140bd51ad844a000470382b5053a0adc6e58e231c9646ae0598713052946a63648690a34f11b4013518d8862160c221518b906a17228c3c0011c0e45e61548e30a2d31a8c34d918d1c9d442e3c88704936301ac12749978e1a1cfa4c7c1d703aa009a490c63710dd247e3858e4c917b22f400548c183aa0ef245fc8c100151f6e359873e8003263c718918b131e38c410f82af1b96011c11e800106ba393a000c98f1c620ac472582991c461c4c10f82af1b96011c11e80b3052a0e9c48f8e430002461c885826b05060d441ad8e15093a38e46f2821922f21f140ab831f124222fc474816c80071afc3be86de8003461c128910b0002000c01c8de506c20d5c7278e390d421f1418f8921117e265c4d887db10b21cfc72887730f261e9472691691c91247e02384e301ad0c0e48f830288bf10d4271845ea34b10c435085830889468e2ed8590a343137c267861ca30f263c718821f2342461c11c51a1931e462c718519f937a248247cc1ad119f233c47c519d8c2e13b28cdc7df02da21d646489b690db21b4303887480cf019c2e449b3886a117a4cfc06b0b91230e4cf88c313661f6a8ccc6c70e09465e21884450fbe26d64a288c5934226d23eec945118a26d43ee51958d6e087c1ae8236a32726f4487510b8676263c718821f221608dc11a86b3008e392c1598dcaa323087c02786b90475442e8858e392322012c19f8de4a323442c71c833b043e08f435b83411c9d462e35982b11c95461e02382af1b95442e19d821f230e3794025823d0cf2442c0ae833b2315463e38787110c39463672488251ca1462e1c6817a923f243c4de891ea313087c35b87cb047a004419a5187869a393c8c2c8291ca1460e42d87e0a3031f7449089bd136145fe0ab831aa2fb1eb4728517b886a013c35c845aa2f316042c18e4322ef10d402786b908b923b62ee85929193232447651758e261d028b9c911124726fc49144f1827a37ca275c4f10c0a13aa8b8c4ad09d945be2f484a091b323644a1c9b91285263e13d821f22da390c8b88029009637944c7823706760d441ae8e391c9e08740ab87c50b0605b48b788e8931f012c6f280471b9600a40088431043e19e434986ad0d661adc1198e491c96393c25e8583088a24fc45f890f131e45cc1538e22a2e70b0c16082bd1c9a377470a87090d7e015c10c867304821f141b283351c7145c613d916d1c86087c11a823906760d6c1a8835d0d261acc6f28e391c9e392c0ab8583043a1f1442d87df136245be45f8921063e0eb41d48e23057e38fa8b6c21f009e1ae411c516b8e3a02fc14a51698d7e1b7a3a3c62d0bb2199a3a1c7430cee1d1a8b3c21b00ae08fa8b2c9c511f5458e70383491bc9458602a86c1047d457e05f861ca2bb1a443af8740a2b7190c330865f1112185c28449539356254a8acc6430bc21584333515784b6094c70451558c86178c4598668a2a7190c2a084a90a154546322913aa29f02cc067514d8e2a1dc28a5c3c12293215442986908e2f44940fb84a383a2009a24ec4a30b62127238ac7170e2a18728a3c983228b27044b7514383a20302260c4a709814506258851092cf191c2e488830c39233646689668b4716a42d1887aa27f191423484a90a7e142a89ec6430a8e44ee234850ea27311a432185470a1544de428888ca26b190c2a9862f0cc944ce4258872a26312a4273512f8c8e20644288891225b0b6c1df512b835a44a647d89c511dd449e43d83bb9206262c4e643b98776186c1dc5125832e073c0fb51238e661cec3485121878e2eda88fc1d303e1447618c836ca237027424f511987c2445288bc63b0b9a18843285115831a077a889c63b0a76175432a51118baa1932887c0b1016a1872886c6890cee012c11e510b82ba0cd2884c04501a1) (q (ReplayFast.packedGroup 6 0x49363f8924ca5af23cc0d652d587c64b4e8d9891d082d4b4642488470d214b3e2a284e6a59b26ec4a852cb8d22264c4058836a58b1cd496252c98bae06b2963c895108a46f2948c631252148863049220a58b1cbc348528d908a103c94652bb8c8618c445686689387271431f89c310f5490e3219242a3b3191c3b292ba9373191c8ec492593722492961c9c513864afa960c8a7108a191c40691d8a57f210c31f83e9101221ea8e6d1cd0117166c2cc912680ff07e40c88649061e03cc0a981ef00fe022c0e784a2a57b07e40c8864901ea15440f786190ece14328f8c78909f61c848f851fd8c9211a42a591fc8b23177c2c848f78c92103447b52bb881e223295cc95f129944ee324913aa56f0334013513b820644ea2c3c5730b0d4ad632486310bca07f433452b3894e13122c6c58d23ee11343a052b18c8619a433292af8aca082a48fc641123d4ab63a49150a55726943c652a9837e38ca953c46309094a964dd89a6a5470594913c5dd244d4a8617e8416a533191c4068889253220da489c6471126244a463c00b12fe231a94dc84b253545e632091788b231ffc2c8529f831206a294ec1d7095a187294dc40525194a663c8886ca52f01cc0d651158c820fb488a4e1b8c8e244a49ec95311e9239e49e88e69c1b395470682571c35257e4e2895ea52b212c3f9886ea5271b1c3b851d5909647520d7c03d019d06960d7859b03494a464569258a417190c0fe920aa51b191c94652278af2489a8fbc57923ed23462bc88d0a51f1124275528d912a1d9444649a9935626a2945c80f0dca20da944c5c9106e1bf423a52879096101494052859096101c9405283889a1632940c6471126203444551a38af218d43ff91a2a23f0ffc0ce911ea44f1fc4913511f83a6192488f898903ed24ae49589c524ff24d420b45918af218d42c8527d8722085293dc8a7237949e631b8870a4ef15248a852758c6e21ca939c40103a644bc93751278c7e449a938c17902e6009a937c649033a074c0fb526d8c6a21ca929c4a90c39492e31d86251076492a893d12703bd226640c86471132494a935c6070c120ef28c2c6492309244e2008912923f077c48f8416a39f182430091cea493190c45c9248a4d3022c03f8026a4cf15cc21e8584a4cb00f40695263938a24aa930c76924bd25ce4e289730b55497e40988170d2149768e48416a4b717f48c352598c86157c2f08664927724f449d5257939625964d58964a4ab1ce42ae84eca4a72114445525180ea06b2927c7ff249b18d4437524b90f6471c32852498aca19aa896d12d23fd491e4589242a48b1924203911ea48718c4334459182ee1642326c5d30a6a1932920c0f5227d48fe2be861ca47b14dc91dc075000948e68878026a46f154428752359076461a919c62f0ab21992918c075034d48be397884910d548b63568236a4531924914522b8ba614dc327522987e2447a913c6350b21478607b913e931303cc10a48fb926a24e44e2898b11f626248f081dea44b182430d88728d2715e43495179a2f206244c681df120b24f448252238c5e156c33352218c3621ba90fc34b203d24b64dd892ca43b06a490dc98511e726ec4795219901e202c3484e15938a385290bc84b10dd48562d588ef138a25ca909c403062e0ef2908c935127227144c588fb1312077c2f88650923b24744e1520f8c92100c88f520d8c92482e201890ea413191c1fd81f10c36222a8e8d1d111f5481e427884d0d214816022817b003a035a901c57d109a1f42900c6a70e0923b62bc88eca3ff191c4288407112147f607a850aa3f715e43198590a3f315e42c851f7888e16328fac545095213a28f9c6a70e7d47c625284eea3df15e42c651ed931626228f5c70d0f220022894d129035147a60c49168a3cf191c2078765111d02a60cd846d0b91029e053800d01514796323840f1115478e318886e99971bc4665510b8d8e1a9c88551e18b3619428efc7e50fea47763b4876b0d21476e3f387f70d2147663b28888a3af0c841dc51d586420ef28e9c7570eba1a428e6c63f239947464e289809c2b18fc70a51cf833a07c28e6c6511302271470ac8fb138638528b1c64322c5472e0e880e703dd390e2e885731c8524c649e8930a39326244c58938a35b18848d651c7930247164e289c2a3871bf43e151bf909646f631b873910e146ce31f880907c621ea8d6c1691c99462e414842ca30f18fc40483ed10f546161ff819d223d45f637e87c0a2f3175432851638bba18b48b149278c86249a8b9c469094145a632083dd039a077a8b1c8b70cd1393e4b7894f9382253a726c5730b9a16248a391169c8716240d48e3992de27044784e1583be16a443d4ddd880a222a666c851101a191c44f83f31115249e2f189269997203432386e50d22213c3ab88889363037409047158af21fd438a869093271f8c3f786909207262c48149278c6222a4334491f91f624764e28934921f064488f47478c861d1a468c633088e163a36bc07b121e26f446846d58dae1b542e4491390a223de40c888a8cdf088436b89b089e31a143448161066d00160008e07000a45e21d4c04501ad01ae4c588f680131a9c3a040059c8638fc2788e39075213c471c91851c9e1f140008e070d460d1410b8ccb199a458c71180051c2a088416482c7123e39346ee80ad051e) (ReplayFast.packedGroup 6 0x4f1e20681f0a78b25944e5887ea7871d2443c53c187d64b629dfc04908b54ef631f818b1012232c4e68878a7771d9c28453b989f6495c43c537391e64dca9dbc5c703e14ed631481690fb216229d9c7f123dd4ec621d81650b1d4ebe2d381aca75b185c27753ab9032103444851e5908a47929d4c1cd26594e9e06e89bca74b02849d1c01902f54e86207939f90a2222a9cec9c90316252a9cdc581087a4d7c8745399911622241ec874903c613fc9cbc96512014e56968861ca72720ec43c53918db6127a9c7c043007a13aa9c6c045019d4e2e2558690a7130c8c89188728647205419187d0a70f17e443c53858bfa21ea9c1c291077d4e068b291c524b7496c88a537f9032102c44549c58bb227129bec3b70c394dee1ec937983a607da9bbc03f01414dd600e817a9c9f393c2c2537391fe258c4de537187da4d448c3536f8b4e120a9b6c01701414dae390878aa6d311a42855367a5164b444375365895a13a29b1c46309f94d8636f897592ea26629afc04308b14d7620781f6a6b71abc39f5359895618729abc0af01ad4d562f188b30cd94d36318934ca6a7178c9115351939a240c0f1534f8bc622cc332534d8bc622a4332534b81ee14329a4c0f702a54d1e3b3850ca28f451c2c2534381364d0a9a2d1c70ca14d0e2f3870326014d062c391451306193a076c627087a03b42c348cd89f61e2446689ac929f12044a784bea67f065c013533d907621ea99dc6190a214ce6392878aa66f103c94053358baa1952999c6b508b54cc62548508a65f118c280532d90860f9c893532b8bf613f2994c64f228e1622993c19702c54c8e2049322918f231c33953259032222a71cc6ab08b5069e71c81a6a647090c17448e98166035a45ec8bd11d14c8638c8294a63b4c740d6531f809e1ae411e531d91e6261432a531ba2ca260432a53198ec64c5e4228888a62b129c27d5303a3de47e40bc845aa46f013422d522b81e649ba908c4a90a1547c671c8586a32f132c30e517f8e9e13ea8b0c703093926ee355845691a726ec3e04167805a059c03d88bf11a545762348498a2af00fc021858ea25f01842e44e4d88a247ba665c6af0d6220dc2e18498938b18b433249c18a321c944abc4bf09f6257c4ab49bf8c7a47c238ac7e50e2926f631e93028b1b15e42c649bb8e1a45724d5c63b242123ee31d88fa93471a848cb47178c921c5a4d0c89b199526763108e4c932b0ff489749918c8a48da4c5c63b245502a632480a892ff09648ab497d843a45fa4bbc25d22c1078632081e08cab18ec32a431d843a0c7218fc21d063d0c6e10e831a847f086411f424184320902147c21b051d11062188440888710c422144458862111227ec63d09f916262b985888b0b15cc2c246538c76194a43dc63f10f5079632081e483bb19040ee41e38c82078a43ec63f10f921e631f8878910318fc44045038c7a140a280c63d0a0113ee31e84fa89ff18f427f422b842e08aa465c98b119525d64df8976917f26fc45f4941937e2502484c9bf1211256e4d5895a91cb26ac472494b9376252a48cc9bb123125664e08974926727044ac45ff938a17fa233c93308cd25ee49989a292f324cc4ce49499266252246fc97f11bd23564bf88d491d7268447548bd937a22f2339c9950ce525de4c886728bff25ec2ff497592fa17fa2d5c9770b55252e4ba85aa919725e42d544679296119a005c8cb0015193631d864ca62706340efc64103bd4c462ea864f8c76193a8fbc5db0c6647da987c19103e121fe31f887ea233190488c47fb8c6a1fea911c643244549261049248921f192448752478c86491a8d2c039234946261ac9188a26f191c89b51418c8a450211ec21f047908ee10f823a88af10d422b445d886a11723e8c57d0fa1058e2bf8162846f087c11b4239843e08e211ac21f0469093e110824e8cd7190c33546698c8619a2333c6430ccd199632186648b2b15e42ca458f8af2163a2c9c5790b2512ce21c84b288b310d422c530d8162442222dc43508b5142e322850a8cdb190c3364475886e11d214ac22305291436322850c8a131914284450f8c8a143a288c6450a21224632388909113191c444488d8c8e2232703c0011c0d0cde11283368673089419c4335844a0cd2198c22506610cce112833283eb19240fa41ef8c9207ba0f8c64903e107ce32481f29117191c445488f8c8e223a952c5e1254949be1ff926ea5032114940489987ea2262901c813240546ae11191aaa2d7088c8b551358bc244d2892c64922494c2e021809ea613067420481f78c9207da983c46b0b914c16297872521f14c0e0ee85fb09f94c06234854b09414bfe0c591118baa18ec0d6921b22214bf62ea92f9222d4bee25484eca5f323e44c652f78bce229c97ac6fd106d092e12586d8a5e700f404f52f1828a029a941c55709351fee2bc87fb25054bbe397925ea5db191423485c8a5d71b742424ddd8c8e20346ee51cb8c92472a974c5831b214a96321862f0aa6199a4b7c6430bce22cc2af866c91e325bc4e088f1034925463c692a512a125764c5895ca467190c91952e788c61304241894f929e2562972c80d11364b8e3238ddd90a23772076ce4f0901039e07380ed004d4b860c892448ca318ec32852df861e085296ec4a90c5e150427352db8ab6082a96cc6410312077a916c21f2459))) (q (ReplayFast.packedGroup 6 0x26caab9c013003e033a709c5c30b66384a7f8c6b10d6a21b2709c49f093205142b64dfd9c26098412d82651bf9384e7f8826304ae384aab8d5712ae53fc67f88e00aae7406c15a8ed8aae30aa41578ea8aadf0044068556daada0a641549004aadb404c14e9072aad755ac76882a91d4555ae15a82af202555a631b873b10e1559e6fa8f9104aa3e0aab2c03f0149558e0de817eaac3557c80582b51d8d557e151829d1d515576151829d1d41556e75e82b52005556674a82b51f15555eaab82a3056a401aaabcec1053a3a92aaac6b310d9554e0be8362aaa304a40a0850aaa9f003c00e817caa9b003400c817caa97008400a80d6aa93076430e5547aa8e0aa41589022aa8f403415b909eaa8b1acc11c53298b9a4ca2aa1c8e7131955060fd81f0a3a317348e8553f8a821992a9ec207248d54ee35b8236aa733a0c14e8e7eaa6f2b540628bb0aa6b011c11a553381664c82a98d10f27193dce1a28f729fe309747f8552f84fa08d2a96c6b3046d54ae0228182aa5318b42ec8668aa4f074c1dc82c103e5549627f95238bda193aa90c88d111e205c903551f8c46193aa8ec3fb01cd546e311852f0c9d54660249517815e0342a8ac221043e0a2aa89c04b0b295446025804f0b1d543ea3f9457a8ae1942a86d0b3027e3b62a85c6e90ec21f02a84c6250c9d541e2fc84fa92bb129c3a784c512ba21e2a81d1ef2a0647e2a82c1d30419540e026817aaa03181c30483bea9ff158ca7ec701094153ee12386d8a9f312c401354f78a1e14342e2861903ed23462ed88d0a9eb1c4425954f38bb61282a78c0450092163aa77c08101de052a073d4cf01cd53b6353828a81cf039c251d4cf03ea07cc0cd84a2a9d7497c44754e981d203bc01354e7811a020401354e5808e5222930c88b24c22232a46c5372919538e98f828aa9c3175432854df8a46270aa5ac1ff296952b60ff94aca9bb210c4e154db8c2e139aa6cc3f103a60ef2a6bc1d303e5526e2da85c5093d3deea21931281e311c4078850a9e87026ca4d4e439e860cfc7214f439e860d247bd54d5915e46f2a69c2db03ed5346404924aa99f073c0cb81f0933b1f644ce54cd90120db2993c1cf264d532e1f881f2a99323544cd54c7839e1872a62c4a709fd18a60b48628a987212c1de54c18c2e2232a5fc74f10fd52f60ea8334a67f066c99f517f8a56129c231917ea97703cc0f954ab8c5e52aaa5cc3ef085948264529208a96f062c0c48b54a96b0fdc9dbc0f303e948269db86690b6616d490453b78c12181c1fd93b729670fec44554b187ee07d2a57c5e10ac219b2a56c3f1085952ae2ad866aa95317842af866ca94f040c0f954a58d0a1d02996c8092659528ea2f81e4a9430fe44474e43867a3cf2314c6291c85527e1fc842ca93b0be47db549b8e02158c24e54998b6a19a2a4bd49705520a7415a8eb4a92f525c74d82a31ffd525e14c82af1d3152560ac81a0a9273b5c1519078a923012ca47c6b7047944a60c4912925b1523603a91108d9717bc32846c98d961b242e445898c421622a41c76d0a1951a63549468a8fb0a74154907aa43f51f41a0921ea8fb51f48234fbfa9063efaa45c8091387270c32754838682520aa44c6b3047952160c581a89f7f52147df4587887a161aa43c0dd1cc1521619e8f88a9070d2c7bd54818a9a19aaa3fc5f10bde449aa3ec33d219124c649889cea8f71784334547988fa3f52730ce611ba6045478554778a76194aa3ac7fd10d944c639c91309387270c4c051d1a3a2511a0c2c6370e72139a0bfc185002205faa39c5e70dfa1262a38c55d029d51be00780a0a8db011c067546b8172009aa34c6a710d9519e1fd9280a8cb040c28854638e261f6aa30c54d0ece1f02a2fd3970a0151763b2888ca8b718143325459a22e515e9c08980a8ab150c286545380be4bcaa28c0431365513e21c861ca89b1d94447544b8eca44daa24c98d11ce0482a23c6210c9d51163b18508a887474488b544187f22232a1fc6db0f1950f61fc876f111d50ee3639206a873171c0fb5437852209240135435a40e2222a19c3e7039a26048b29312a86306240b481a91c8623bc2f89165222950be497892d120650b64e4925aa3ab074c8ea542b839a0fac42191cc8df7011c11e44678dde1bec348400b88ce002aa14c41b25014f4606e93d109fd509e14983bea84b037408e542381ba07729e0c1cd2781508603986210a764442a0fc07325fd50764a4890ca83742a42c18f5ea8331ac422d541783a203ec0f7541588ea17229d4c18d2751504e06e936292bb25744e65411907a17fa91ac18d246a20244a589c8a7af4f5c0ee540f895a13baa06d1ed0ca1502e06e8f0ea81302bc067540790a22242a02c54b280711a428454018bf213129ffd1ed0ca54bbe39a92eea7fb129c2ff53fb90161f429fcc5b30b8e07129fbc6bb27eb012422c53f38c3213b29f8c0490d6a11729f7c0dd03c14fb62319314a68318842e68529087a4d029f5c45d0d6213b207fc1f701f303e407f8026a74f118c9d351318a8644c29f4c76713214f9e122806ca7cb224c42293e3901a22229f0c32d0fa14f7e37c8690a7bb1ae44d953db9fae3e3c12b8f80a7b325944c353d78b4e13f29eac51726294f4e1f381cd26254f462fd81dca79f11a42b653cd8ed61da44c953cb8e1a1d029e4c5c30a21) (q (ReplayFast.packedGroup 6 0x302c6758cdb058234141618d9d09ea365c3d78c650629334e6058d9b19a60adcb048d1b1a8533ae60595c299b7183c3068d67077e58241518cea98e7347c152829d19b53196692860b0c0204f40a48cef05760ad46d695e91a89302e15083971816191c5e64c0b872e302c1508c7298170e5c150838507da0f64322860f0c1a190c6058c6118c60efc16182c11a1231941878af701ba149468387b71a19342632183ed18c61914630874f0a4634d46858daf01ba052457b4cdb9a32336cb058d3299ab0a7415282a319fa3424b058cd499e30a8c6784cd399a633aa697c2bd0db1334e15d8d9a999f089411183c099770a7415b8d7485430e6c1504c099a460aa468c4977843225da5a1c219005e1a6c60442a19686578420986430c92580c1504c0992ee470411542a196863024af08413197604e401e83151a36453c68c8d371a3e1eb41508d329977334caf08cbb199d346e307860d06a232fa65dcd1b1976571412e95ff1a5d333e6048b4305da191c3248b8116a20f9420b8d25126a0ff48b291c524b62db265fd5ed077932f665f8d391a8e097465e4cbf9ab232fc12b8cce9ab309541318d5899a72d0c604860f0c1a0b1415e83be981f04e4a294b43abc216f42d78c0f073a0e14669961110622d0c4538d87007a017c052809f049e04ec33a867f0da612643de84e30e89361e6699611073a0e144188b43181e361c20985bd0b5e570469195f92c0234bc65d82f50f560b4c69584a102a611fc5764cd3873a104cb0a8385073a303c6c395e10826190c3248cd31aa234644188213026e571a669c25f19a600f402f809f026e576a669cd951062334a6cad5c72ba5357e307860d1abd361e604860f0c1a0d446afc3bd05a20f02624c2a91b0d303eaf08c49007a011c6aa8c0e989736541548d509893303c6af8c0f18125784209860f0c1a16f42e088312b7e087c1a8835b04720ef41e081630cf61acc05982d905ae009cad387bd00da30a609d80ce981f0e141ce96111686229c6da4b438c8e190c324961705ee30a45a18c49181e312c0c585d507ca2024a87561788265856ae08d22ac2726ac20b56119812180494a8db587aa2dfa6afcd5f1b2a094c12c825b1aa2334c1428db4ac1f088c14a8687004d583600980d69813104c32486472b5630226bfcd1f053a346260acd7f053a3542604cc0904a2578460a9609ac12366c8d58d67053a350cb05c0472a89582615282b71ace350c0598295008e19dc11c4c1588265732604cc15082630246924c158826190c3248c152c0f0f1c5b756058b9a515a604cc0b07023022b01c13d0421580668c8d23052e347aaffc6ad2bfb011c11c55fb826e0842afccd191a660ab469155e7abce336aafbc2d7078157d6321864907320c1c109431f8f8a0c7aaf9d5f319ce0aa466f55f3856a0abc6a055e1abc2104cad155f1839a4b62142c6ad050a57be0208238ab9709e4ae555ed857e0f02af5c67f0e8157a6abf916d09d1578666d95e32bd20a8caf055e988263494ae6860f0c1a0ef41a895e7856a3462af2c35d10dd578e69182af19b5578615f8d1eabbf1ea418a55c7ab8e333c12f8d46ab8f0984ae355dd97462ed41f48bf8abb7094468c825304c2346cae58d2eabb3129c41d9582892f125c05155d78376083aaeac683049a009aae9cd41198a098c6c555d18d9a093aae7c05f00b60b92ae6c385181531ce3248b589817191c3248c0b2b9a306c610cc731841573660586470c92305c6348c5d87d63172ae5c6cd2b93017c12755c784ca32f2ae2cd1b1a32095465d4421883e108469b4d55ab8a355466282551a815716ae2825304b232f2ae2ccbf04be34e2ae1cda108563492ae0c6430c92083aadfd5bf2b8234e41308d58ab83096c1298d46ab7f35046c582571aa956f6029807aa75320249d44c3d820e0832615d1c1185530561cc820e981719246058c1187ca0f8c1ef8c149817191c3248c0b18be0f7460c4c0b8c8e19241ed83e11839302632386491812191c3248c1118160fac61e4c118c8e19241ee83df1821306e1f683e9183556ee02a95ae98e70f9c63955b98c8619240a18210ab6f1f1418e55a78c1a191c32186012b4e22eaadac6430c92349466381bf042556ce3be86bf0dc156c608380d0985f0ebc2084c2b80ae56ba604cc2b18120f9461755af8d8a08faad6c0570d8208faad5c385082156a60df820ea88f1734a2355a78fe621caad2c6430c920842ad1c6430c9256861ce820eab3f30e461a85171865567611f959b8dc225e448b549580b604121b5c5e50cd10da61b585a906d123662f385eb014906c60d89494819300d422088d901915666359957f115e1d12a5dc3f72975565e2f2820524455656231851d09f952ee0ff94baab27040c93755918f960cd2a8bc03d024a545a654cca9194614746574c9d8a5e3272ac7c5190a3e328264ec5230a6a3272654c5170a5232a2ac6c70d0e794ece2ee86352765450e3af846f0a1103ee07d9142a72b18dc9ca49af92aa26bc242878d08c21d2428854258a365092ac5c6a70d5e20daac4c5d30a3a193aac3c5d32a1156162e98654ab07148c3a7958110f216642d2864f27b213eaac0c9cb139a25948f684fb0b2e193a9e2c74f22fe20249e2557f8e2655f63598740aaf7011c06b5579826e051427455779352261aabac6350c6e) (ReplayFast.packedGroup 6 0xa2ab18c0dd09f94c9602d809e914b22941fa9324ac5f1adcafe45af8b5e1872b16c64722d602cc30e884f052958ae35786b10b2950463209410ac53560443f562788da1282a8fc5172a3d589605980d2a86f088c5359436ac471adc11d542d91fe50b2b10d07b0552402ab0fc4710a2158764228870ac3715443b3934aac330404013561787e644dab0ac46b0db1204e409944cac23228c1fc944cac13423415290f8ac070c3421656018e560314262555b8a92556a9e7c49f279e1272075c46901d557e621e90e0abeb1cac6c355ed8a52451e21e91470c9d57a61dc837305c5579e286851108d215c28afc64710a2457c1df4b0f8a522c3aaf0c0830939576e439858d8bb6163262fccd510f5307635b887298330f841ee8c5e9823304460c8c1cabab17842a39172aba7129c06e81dd272e13f2ae3d5c7217d57360e683dd123d571e7d886632159571687b8f6b0b064372a00c5ef2801570e80a829d20e93c9678f829d1e49570614a8677047956fe21b857b0b9156e6394878aab6b56d428b8bd0ab6b14542948beaab5756ac85c87a7217d56ae3d887ab216956a616482c51121569e07782492b19568e19295a2ab4b3b5c2c18e74ab47063c0b15599a01e0adc85354f9a9f2093a9f3c46d27cd563ea9682370d6e21aa62acc550e9e3142ac6c46d00d930661ee8c18ab07016c01e80a2a18f42341d690c6963314cc2978519163155ee2b9862712b155765198a37004d286e50e8a1b004d393e7278480aab71d9ca015411839a504252cca5914b6009aaa0c40329ad52660f981f50c125262a9fc0f726d3152c9b4553d8bc2151c333552f87be0f6c5d5550f833a10240fa40ed82d203b2a83c54f0cce16c42da850b0c3207ba2c3c6270b0d30661ed83df183153be18394ee8c531f643145371831a4dc2076c5cf01d9332e3538ccaa9f30884aea4c1b87c6306a654cc9d19515246291958ea653188499454738e2656626cec6471b39303e41d91b284e709cc60754538c5e54fa9f7c1912a8106c602e81b081f712c407d53df816655ea9e3c0412a5d4ed60ce93c6a3ab0ffc8ea53398ba24ed270bc1911c2d33ae2ec8ceaa4b71794a9e5209840648228e8c36129211fee2ed87faa39b212c92750ef864e480a832c74f2a0e21f2829c83b07ca47327fdc50f0a1a11c4a7c4ff78c9a14d44c389a90f1d395610395289c2f07ec9144813902e204c90391d31119383628e846309f537f6030848908e9255e25389569383129c31589c09b5f074c324884b0c6e18726d6c1d303dd368625395949b3b15ec21b85eb101a17226cdc8432b0536661fc92809b2f14442b34d959156363e3f9886c9b0f422c14c90ac9aff35fc55b8729157d35fe39587271569257628c895c9af3176431691ee9aeb10e421b854f01ee142a692cd251c1a09741318ffa9ae322dc2f1862f0cd134ce2ab8d329adb215c30e4d67887a438a3bcd0ed21561de48774d5f84fa08e26acc61b10e1349672a906504aa40ea4bfcdfd1a4a25fc7fb825f1c2d355eaae955a9aa30fac6a6c87b1a9716a40ef4d47802a008406780d70aba06126a2c227056e555a6a1c3b10c39350642588709a7b17a421a84370e02446a69cc84b0c3934de1f593ee9a6b150c0c24ab18a26347c0c28aa59562145c2948aa495632ac428e8aa2830b10d421c81849a6710d421b80990bd2126a692cdfd1c66404c12a90529a3f10d421b94729a3709fcaff4d198bba163a686c5eb0af610dc40881950b91342e0b48a369a1347440ef4d0795722abc21e8abc9a0b02cc14a40eb81d612c42854d0191364f8a67ed58d0e7a1c3c4444cf18a664ce2677c54922b933ae316858e99bf1bb49ef4cdb8e4e1e2a66ac5ef0bfa45e2669c45d09cd331e6638299055234f2663cd41053a358a65ec3ef235532ee65d82a1189532ee21082a108523022639c32507793196006801701a5305660a82a9056e363a60acd410562352a210c2a108420e7460a445f80921ac422f4c49960232142968c7c982b190c324820f1811302e6248d4496871d843ad869088430e6c10f82a108420d441ad8b43047219dc33d86b3181630546328d23056234ca632c6430c9257ea60ac6430c9256a4af14c0b8b82183c0b182a1181602ccad195e29817183c30685bd0b82009c14a83bd1abe0b5c0364b438542190c32480472b42578a210c60f0c1a0d441e084212b9a336a210c60d06a2183c1e086470c9256aa150c6470c922d0c15084210616346cad54421968610845a182bf1816569468f82a318e50a865a1841918162d0c16682cb057e0b141508c65198e334c65d8315182a568c65e8cd50282579a65ec64509ea30d4646877b106232f46b8813919e132ee5a182bf198e32ec3d68c1499ab0a746b64cd399aa3402663cb43057e0b341508c6518160b2c16286451a7a33f415282a31a96331c3d787a91a8a13d461a8cbd2b7231ca663c2a116860afc69e82a319be0b2c67e82cd18ca302c1628645062a050409c8d511a8a13d461a8831197931966bc829d1a99302e1828b43057e57d413d8d7e9687302c19d8c6504a209c413d8289050e355c6a18d991686331a632c2a119d6302c3228cdb058234146698cef18ca0c3c3d78aff1b2e0444ada4c65854219146758cef1816336c1618d9d062a32346d088311b321dec6324cef99a6)))) (q (q (ReplayFast.packedGroup 6 0x5dde35b8802aeeb0f9449a8939135647148f686cb0b453fde36e8ff6988726043294af195e201d46215773809608f2bb8c6af10055dbe2128429203549ee21c843509dd3ca6425927a9cd339a408a8f28a9ab212ca6a576d8afe15f419a576b8b6e142abb4c76f2e794a3e2ab928eaecf21fc2d29064aecb11f47fb575f85220302477c8ef11e645944c2975ea7ff0c3c9ff576391de06b2b0fd13f059e5cbaa2ec4a92c3d228e451945caec347b4481975fa9c217c496c51278baa06241f6880928ae33542f89126aebb22ac94a575b9012449abacc5dd23f55ace37e849ca7ff53a40a752ffa7fe27323ebc07925fd19ce3ea87d70ce51d6642a87592d654cae4af916501ba078c0f085a726555d5e0c481e2aeab1754b5557538d561ef2b59c6450952150cb599330ae9f0aa481b40eb8a9603aa379c6f32e9d5d4642591330f5621ba1bec5b506f95d3e3738690a7134e243f586910ffa4e22a27c57b289d5d3617a811eae9714ec32a5655acaa2602ba4c0ab01915d1e57e97458a4a31ea581cb0315fa14ec63f574389de13ac254856eae8314dc28e8afe960714dc29a8b02ae7f1ce42aa84e6ae7b03dcb9dc5452e7312a4286511b8bd2446a475c8eb128916163108584ae6f0c3c0a7545589525152929c64524a5114e229858eae6312a4aad531d8a6e01d498e561981fa58629e8d73127a15cd64a08998a7a314949e8573381ba5cca9b5c4a90a7e5cbc276874926d55cce9e897318b4e1402b97c4a90a7e500ab96c40524c1548e480916512ca2604a9184fcae5719148a1923eae532224445874907b254940f085f10bf6193c9ec84fea47f1a448a4923eae4f20641fa888ea7af129c06e93d683bb07749e885f112be26049885525920245944b289812a495116254854328895c9609f813d0f855c8e2378990865711a49f441638656058a92ac63724a93926724902f04aa416ab6ac3072da95c86422966ca47316ec0c9923887770eec0f2571f8db61e229c1c98f27055c763a78bc2a55b152c956571ba21e035ab8cc94b13095c5e8fc85950bb645eab8ac6b113655c4e7c582531f295c460ae970f8096060ab30c2432cc15c365dc83c517255c2e15c8fb0ae1324e48f69584ae0f14d432a491792f6245ab82c4632b0a26044af93d4a81b503449c5703809608d2ad1cdfb1f1609547ca416f82de568ab80c18d07c2078ab7fc5e902ea113ab7ec2cf2cd930661f28c18adf718c445685650cd556ee1e88b90ab4f0964add419f8106067cad356f9972e05a45fc56f79f9610547db56f5844a088c1dc56f380925bc67f889b2a4db1ffc93656ef9766145c5d856ed82d22e229f4c0f727d15bae303888aadd303c44c756e781d2054ab72c4630a2a120ab71c405226d0196032824ea3a7222487791d2adc30a44175493d8d621abc8f741ab835624f495356df808a05f2b6ec969120a0772b6dc6b10e7d26e630389b8a423151490856d987ce45e2b6bc67f0e7d5b56a74814aada71a2439f56d1831244ac0ee56cf811a052a8bcc62522f1016e0a8815501d2016c01356cd97764ea45d456cb97ee2f6421e8be4ab470754ad153eba7d613a2b64c3e1031a247ab63c55b0e8d44e63029138a7074e0c01356c58aba13aab61c3c9176d5b0633d8026900320042288594ad7f12a42a284ecad7b0f245dc4d37839a34da259d10f09655aee5e9851517d15ae6a7880d0889f113c8ab94f12a220142b5bc3c9164d5206a4087630a9a181430385090b8622229f6c51527d95ad606f88c6ad6716dc30e56b18a82199ab57c5e50ccd5ab634887310e3f12ac149871ead57189432856a98eca59b2b53c1890c51336e17b8cdaad4b1dbcb3656a387922e12b50c3d32c755a7e2b187c2ad3b3edc6fd825f1f155a6e28c8beeac770f145dd440190321004b1d4c5d87da31728afd15f0c395a6676c8e3702123cb2b4bc3fd04860c24174568181ba129cb40569590321004a0356938d62115ab48c7fd0fd61a42b47c9cb12ca504a4acc4a512b15a3617b95b8ad1717842a38664ad03078c9cb9680ad132064205966aa2bf21448af9687877e5a1638e84b28983146c26056838e92501ab40c51b09f9504e29684a7282559fe1ba85c8acfb2284a25c40528951a4e2ec8692acf7178423485470935469e21b91a6acf3212c1df82930e8159de4718120aceb238c08f56738bb253c49994e1b9142386ab38c6b10d4e1262b37c937082d59b640c840b1121513640c840b289959ae450944cacd31d9c3de55d38a66031439484c4a90322843b1854d29023794332459d8c82129c06e851b2ba607742ce895911f9599e4509258accb2064205888e98d70f941f08c6aacc71ff43f591dcacc30ff4174565f8a964542b2ec09b094117fe253895f0bfe167498a565b808e588ab2cc6d5049d58de33a96369adb1a2c34384391ad9595e24f87a709352d06288879f0a152b2e5a08077159559568e2887eaca701cc6f753dd809e4f72b28c0751bf5593e7f88456ac9b0d6c025823aac971abc8ba564980965222b23c67d0d121d02b22d0bd05524102999c5d90d264ccc67556438e520be40628ed2a94b19e4a5256418552410a263c7130529130e26185ed098d58fe077824505c938e62468e38ac7b05741de563b8ede501ab1cc7130e7958de33f873cac6b216c8805633848a) (q (ReplayFast.packedGroup 6 0x18cc22384e6b097178c336584993421ee2c23c40f0206224430b861b0a2217140fb58458a52511a06cd16b0e26036414a43c3844a088c1e158438afa0cdac20c4bf0eea1202c1fc19103dd27be17a89eeb07b3a140848dee896712cc30e583b849e06dc36a5239a4723de2b6bc6752dad48e67cb829f1d09063e0c79238b073177422e55f1827a04a40f7512b80e6174489595f0ac6b07440f75105ac6a4412c1bc27f24590fce1f99280a8eb1cd4a3a54a388c6148406e94a2a5c307e4970583583fa6062c19c69122921f9c19393faaba309dcae85735ae6a1b8a0e1c1c3036a1722a65c203299560c63a78527107633c44d2982f92be471498a85a510f160b62ea924aad6318bcb58582b8a5e194ac14c8b92951580e1fb9602b04f229c6c7512d83a62144406912cb04b2034320c89d25c50796320896312d2252c48281e4b0474d643485821901a47924d0c9a1109a340216fc2cb05be1f02bbad7d3130123ee49a977511f647149c2c5992709607e20183bcaedf5dbc7c5408b811635444c05439a8722242999c7370d21455e3169157266523c60b488f0b03b06744c4c1f1131207da5a7c3ef05292c2e406888e95e358ac2ca91f909c6176c9df49b58d4226d2565cacb15e201e40398b0a95972b2c5a7581b8d561172246c4b708f6110222bc48d08ad60662f2866c936b160c8c689b50fc11f762c187dd231914f63bb84f50a79605e2da837930255eee33f870484775eec11d581590623edac09c66f049e01a42e44c2b985608aa80ec0cf016207ba7b1cc7d0a42322a7a9c017001e028a7a8cf5106920d2c19e8f629ea33d4419f834d20393d467a883411ea5555e00b800f013d3a66aab82bb054a3a623e6c7c70f9a0d8ac08c139301f00f48a7580d8d460d3c01b822ab017003c11c58098d3608aaa8cd5192a2e126abdfc19d2f7e601e30d81f6b00b103c3b7810329ed600e2b098018bc21992bffc20506d549462eb9250810f17a48d38027010e126aa53c3f7294d5ff63b387beaff7073c0f756ff82060854a87567581ba5cccb3a5507840e0daa478c8f10b0d21d62a795068fbf02642f48633088e23442ab96ff093605c48d380cb26c905ae0ab85830f8a05ac43a87de91d705ac4758444aff3095412f9054afe75fccbfbd3cf0ae15fd6bfa8f55067e407abfac349067a3d92069c021002a034abf9c5e70bc615c2bf8c4af0a215fbe3be8783220d5fb63a797d2afd718843118bdeafd30f345c75543944228741f38a10a2b308048ac54d3aa86047a9cfc40703a64e7c89b85c729a55f9e8f69446ad83087cb60823aafcb1ab411d41838afe15e40c157e3afc642e43bd90b2afc71dfc3be90f2a96306440fd94b0afc31a644bb97df8882250448857dd850e06fc04f57b98d4a24244a097b904553a9629297a09d373a9474d515f880e074c428864722bd5f6e03b852d00015f660e988512259113e2ed844eafaf1c6c14a57d59a5234ac30e57d392be4714bc957d18ec62114680562386ba588abe7c05f04da0292752c2a9056e0ad47694e9b9d4a0ac415d8e9a9d4b40541578ea4af9b3e2479e85831efd5f2e36a9414af932114318889710dd5f1e404836ea2bb14fc8ae536ba27e036c180936aaf8b188c298865289f726944d6895f23da194c32a85ed0b2e13ea9fec63d0c464ff2be1c15b02f55f062bc857d10055efe40c8890af27140427f85a5270d541e07a950704021814304850b2f2317140f752578ece5cf20f2c5f703c9140e292973313025e44bc941e183c607842d385a90bf617f4281925711015ef64288888af77004400683350d02093abdcc16908855ede3428336af6b11f42204c97820e2c0c63e8539192d5ece31a97b18fe2485abd7c56526a95eb62f1889d0cd15eae0e683dd03c151761f2978482030404a2e57a9913e5e9e406943caf4b1bdc375920681170734421808b0ca95e168e291652f095cce4af91652e65549648095252f4725942cb8500af27194c32a85ed2f255e863128652af3f0f94b18c52527cf4cac4c096309c9b1fd42ee8e4ca6374c6caf84c1981124f9a608cc191821541e10095069997179c66548a387f2228a2c4c5cd0b1116162e68584a7c320549f045878b9e161aac1c1252b054a269459288a73711dc9cd50538c4a414a91ac63f24694e9e29093a6a8631744a1852e78a2a4b9ab6dd6db09d158464069610a7934f24447579d8f8213543dd579b8b4a2202bccc6ff014d5e5e3f891f6af2b0d643e58802985b01cc61653c388c216949e185109aa307348e2916510863542bc0c3e50e9e352a9b5c11f01864daabadc18d2eb551fe29d947728fe1952b18c0dd0a4a5e0432a85f10bda165c0f093972c6157deafb83bcaf27166cb6e57918be2194ab6ec0dd2dba13fabc7c80d2ef95e36bb683bcaf172034b94c76f2ef94f4606e85252f02194c1ec8981112245944af874927a14e6644583d901ba1494b94859b0b2e4e642fd94a298874e0462157898caa194ca3fc59b0b3251fa70ac3e51c295e1e292932aaf0b07840f185fd0b455e0e29b9584af031494329932b1301548e375846b09314ca60b49328a22b202488a85f712e5262e29280dd0ba6262c23189812a46257c4de577f8342505290ed21d0ca95df62029406aef7148c66d57798eca34026a5d165238a21f443f85fd1a95) (ReplayFast.packedGroup 6 0x4a02c99c07509f964c6406889b23cd64be21a8015004a33ac6bc992d8ff205ea2acc84b289d06162ac8184b1fb0f8ca6858c78ff2631aa27c64903a6513ac63c5df31f95ee6bdc98c6b25707fcc4954ad83fe52b2c94c8110c920674adf59278c2618342e45925819a648e04781549ab318246ac59218c6a47bac8fc62f0cc9647609f80d4b23700440ec48e18c621992384c70911c164662f1889d106d645e5df89c188c610f44e057958d6e5e52c8ac2812c4562bec578e8c834f173c0d38586b227042c6df52b9ac4620da27ec463087a129cb7292b909f94d9e9b3843527656446b55859926794d9e2ee9366aaab0d74aaa8238a96b07fc32480f330c252eca5a830b322218540e885b50b8e604c33f86d3052a0b9ac88c1ff01e66184a5d830b05c20ba40e89320b21f18dc92954ad83a6212c1f881f3077e0b04a56590d8e9e60babbac5230e9e5dd2498c3e9101224c495f590b83de18648fe59098402249ac83c20130c16416c3b85b5245159be0c580750bae59bc0d6561d912e5872c81c30107c65d9c93f43238fd60c8ac80c7af1a8163fe21e90a8a9031864273493192624472450c8a1290144760c5911cb1fb05dc2c958fb87420842c7cc19103f2483aa17c18d285e5f1aa26c89b289963de1f1938124fd63d629398f4aecf47144af874f0a4e5d9ac7ac3e503c15e4e0c880f303dd07863a7979301ba0782c72c8b731c949160e99245080e171cbec81f2b1e7040caa051c1a38225dac78c8b7295d63be3a78725220d63b66e5935f1dc563ae10097aeb1d305a494f52318bae48c2c27c463309d4dce06e852108c606249b99250b1cf18bca835511aa22523aa28c6b528a15f2e4cf97ca9c9f173c21e851508c6393ac72c20707f25baac71c57f298d44c631b91309243211c49094a4a74b00fc9d257b580625ed2c70c01b004a0684adf58df8aae13b2a1dc80d161650ec44552c980f24b22973c43d25cd63767ba82611f21636e12f8f7488b3013422c58d9840a5ebab3bc0732ced635e2ea98d583164a5a9b3d3b30fe218d47f89366a9730c34a5c58d3804200940ec944eb1a31524a01541f8a62507ac67d52d2a7621b2c65c0dd2e6659dac64c20323094abe1029818a37754a495789c4a2cf157c4e249158d4e1e4439f48df80ae459c07188df122938e638687970e8125ee26b8e3891d701248dd437b8b920decb2c48e18eee1b1427a80e50eaa25ec470416b8b061a7c0ab816b0e5623aa8c1c25d2305566e01e813928113d4e1528f52a3071b0423e80310d3e5f844bb87292b353d4ec6487211eee3d4c23b98cb1f3662b402382b11f2e09ec8c1823506b63cfa8c1c0392305463601c918cb19763247bb916d04f6632a7a9d8c91eee632c13d98c91eee1c847a98f9f2bfe62b27a9d8c91eee3d4cc66c04b06b608d27a9cf531bda63247bb916d1f3611f401887211e7e62b48c1d16d1f361a7c023962f046a3e8c19d8583231a251446291829ea73d4cc65c2b11f2d3d4ec648f7700821c8413e98ad02723d4c06758c98e425ee20dbc05d036e027aacec2570d82015cace431f82ae0c7a8adc0af22b562b6c568e83054a3a3ac63cf77054a3e12c62c5831fa9630e2c18fd0af730adc14e8fa080131ea4004407d9332266cbdc88d500f9357e0208d5e9f333e64c5d58c18b8620dac5fc4b9022e2c1ac5ec8371022202c19a58bb85460ad47bb4f9985463e62c58c68510053e66c5893dd1f3662acc5686b331763e8c350827b2a5a59341a883971e7e3e642c1919b07aa2f12c5dd8ad315662e61ae98b784f654b2c58d8ab316262b4c5b8863316962de3a187ad316b0a8c7d258b1b15662b42ee98b10b2662ce13d916cb1630d6cb2458af85463e7ac56c2bb05463e82c55c0d5315a62aa14bd8af1d060a5c73f58af85560a6c7bb58ad855e0a6474158ab81aa3e5c1518e84b1531a143a258a788ee02828cdc5830072055c3e28347233562967d389a38b0600e43e283471345628e17d8416b1430804c49589f84024612c4ec3e51a955e4e48289cf1202259406e874f2f25626e2f0854728b6500ac4cc3e51a9649fac4bc5a9312b16640d65513809e544ac49c0f32a1d624610a821103224de2c47d33f0b914aa69548faeac03129cb005775aeea511ac46c5eb101a226c4d08836ae135c2420b4323908e0c8a9c3d3871c19622e2f3849ab0b70824c3953038c5a17643fc8d7930b64c0abc6c1d30c394df61da937caebb18dcbae884b1b5e0fc4bc654c18c624a529e4d4c12791622645b9134aa7b18b42ec85472a7a10a4332444f82f2113ac43c5dd23dd62163fc9758b107028400258818c5e1504274587f8e066152c3ec8b10cd561ee2f18203116e19b2c3cc513269961de1019246b0eb203444e93a0b0cf061cc335873916e178c3345871a4e247e2c37c6350c3961b61028926b0d7074c0c881f903e161a60c8986788064de2c32c3b9077e0754ac858638d921c12a69d4d30ca54f369e693e4a25305a4894586181e65502b37c8f32cdd617e185842cb0bb07348bc585b8d5620da976c5e725d961662e1849ab0af186430485570896033427458558bce1282b75c80d2dd65eb2bdac6992f69614e0e98851080e0efa724d8511fea09747245851844e098c724584f87ca0624b404e5d9cba440c23e90ea9c47420423e8e22b09b))) (q (q (ReplayFast.packedGroup 6 0x2034bbe8749199a377444d8893145e4bfc27d8a25148a336c51e545fa8be6182699ca290baa34cc4fb54a189f6336aa2fc1ff144a10e42bd8daf28470f5452253a1901a226c9d0540b8f5a3f7a71dc1d3299507760c480dd0a4a54940ee4de79c760cfc6f353ef8a36502a9ebc3f92cd541de83b82a920114ede83882a9200539560fc81911ca94e661ed9938a48f546c9ec93ec9cab103c9db4aa983f24eda54dc523288e26149668983126618842e98463094e10f4c20970494e710d44e290e1087a28da52fc201295529662078fca94ab29fc4fc4a0981ba3cda4fdc1f9312523f667591d11af10fd620697be830b0f1c5128a2f07ea39542928a59020e23f40c280150036297c0508a55140629cc52a88fd14120e4c4fd4a5587ea23f452f8a591caa06141cf8107002a006c0508a2f0a4a295453fc07500e6298a539c9f900ee295252fca59113e28bc1fa8e5514122034323810711fa061421a8015086e006c2f395bf030e29fc1cf809f093e126c36d856d15361d241cb882b23ee27ec52f8abf14e618a455d4a5f8baa149488984fb130a1e3447982ff0352297c0b48a6893f727ec5064a9b804a006cb93888f07f6068253fc5e7086a005421b86fd073e06dc24f4a55ac2264da504ca59101a191c1fa88fd030a0f1c517928127ca0f643a492471536282444c946714fe2954c70818b039a179ca518aa8a48f29641fa83c7145e4f943a48893108a20346cc93993042293252cca59072e491a6b6c5cd2bd92ac651786870d061dcc3a787710ada43ea538c7f923ed29be06e884314dd296651783c7030a0fd45248a59156129be293979a94b3278c51c852514b127ee1e689fa94b329641e68a71071629ba558c1851472291447e89f7145e0fd40c283c713c6289421a93b31432149400a80250042006c6858ab1031635b2558d311130a23cc2ea81a887eb2ac4524924707ea4cb61cb8a1887eb23f44fb92470676009447e801502f60fd41c58d0b004a0e9c345833b066e227c00a80210036286c18c8f6487eb203444f8647086a17742c78607111652cc1fa98e0a5ff14742918a29328228f2923c3c714492ac61e38ab114493a664c0951e95632ac400a80250042006c6b6c38b14352ac66b68e551562276c1f488090baa210c0c28a2f13c6537c51e88b5142207fcb014e55830a28e2558cd6d039a06241c5932d030a29fc1f581cd0baa45e496c9165120a26044e78a2f327e445c32a8ab1328935b647e89f6957b0ba4553c39f049d2a66406889f294129f66a28e9894b34bfc95f4a07886a005401280210036294c9d98a5893c728e4312994893af0b3444548fd878e0e845124185878e28940c288b72a0e182431789d711fa294445b95070c5e190c6868a7b31ca4ea455c48fd830a22dc92d88fd31ca636454c48fd945e061410388b73032541c30489d7140e144c92d86431a1a284452281cd094e18f441e957b12c223f40e693d327ae278a503c8b71caa294c45b8e550c86343453e98e527522af24ebc3f727dd061600a80250042006cc97955d030a0f1c51289d7030a28441e38a25116e178c9238a0713ee005401284350042006c9049929143629241f48a9931d6650c4ed80a1145210f403a83f71c792a665248a45096a28bc34386830cf61dc439e98ef1479281e0c283c7144a28ac317987313af080c50848a58402488a0c2c3c7145e06144528a25124e18c421a93b310b2076c32183a70412634c41c884513ae64f425381cd0c7a189cabd859d11fa4f044f949d7894e073431e8a0713ae283cabd88fd1a6d229654c89f7154e129c3218d6d031222dc0e681db0bc6190c40688a531c2181cb9386650e92144cb6e89da9adb008401281db074e07640e6857b329e35b430f859d13b52a9ec9788b703b60824c2d97af295e181c4529423329e2a9c5065423907a2a9c5038a0b1406283c8bfc74f13812a9e5538a48914b178c321880d114a6382553c4a7039a18f49e088fd120255ec4b28abb22fe2a9a54cca9f0c7a07342538a01107a18ac2ce89e7284623f49e092d915420f64406889d1116223cb3586070e922a74c979803322e2a62a11c83d2af664bc54c459d831216720c2c1cd03b60f1c1d38a2f002a008400d818528be041c06e8105145648ccca68a01153a2a7c0c48527107a508cbcd8aa1113a44d40509954b29b18bc2f186430af6009401081d91ada20341c598e0a8bf28ac0ed85e30c860e9c2bd8025004218bca2f994d13cd517e31798730412276a0c2c3c7124e4d340c2945f0ab6276aa2fca95041227aa0c2ca2f14560614a2f8a3d269a144c318864332a5655654980751bc5654e0e68189284603740ed83a731a620e44228a492f3724144e7890112ca1d3c1f5979b0a01517e4549135030a03749a685130c62076c32183a71416280c23198d3108a283c3a7945f1a6d65362ad81d9329a1992ca8ca2b2b2e276aca7c843107a2b02ca6c89d1ad9652e1ef993eb2931884c9e594783223672558ca2f0a3a144c5588d1f1559651621a8abb27662afa47ac015004a008400d8a1b2aba276c5158a29031617449288075087a23d44a996e4b287157c68f52338bc622cc91959418ac6347aa3cd4791fc564fe421874f10f964f621a8015004a008400d955d27662912c9dc385143164e60e68f7ab26f15bc0025935881a) (ReplayFast.packedGroup 6 0x1a1c3418a691e6e224c3b88f350e9e29745048ab894d3192c52b8ab5141308449f74a05907e192c2b6801b0042041451789db0a4a0614343867b0e7a2814504880d10a229a47998a6b14ae2ad431193d094d7149453593e70a060f64b414a6b94a21c9452d4a698a4a03745288a5714b62934bbe83010e9213ec6784a098cf61a1c39e864b0ada006c0108105145e149468c8a8711764c1479b80dd14ad20fe325856d003600840828a2f13b614940c2883f140a333450480dd14a2295c52e898b14b5282633d86870e7a14946bf8f32940b19ec343873d15122a3c5258a8d01ba1c94799483f8c9615b400d8021020a28bc4ed8525030a22ac41f8a09149520fe455864b0ada006c0108105145e276c2928ccd107e037452b8ab114b920fe2928f368a03077441f8d9d0a0229141f881d3151520fe41f8a2493ab6244aa0483f83ba28146ce8a2f13b614943258435002a1a1c010868313aa4eccbf580d1150620fc2b687711492194c4c08a69156a29ec1f1976694d3149420180c51dde3b743a783e3174d20fe0ee8a051492275432581dd1b3a2a0c21a93b32fd6276c51785250ca626048e2883f13fe20241f1887e907f36744ea864b1506005401080250036286c51787510ea6077421a93b32fd6276c2928653131a24ec4c091c507c646ccc51883f13a2229c3b981dd1b3a29a453284030dfe2a42534c8a70ee607746ce8435276628bc4ed85250c9629ac37e86ff0ad2298cafc8a6894d7100c54849d583ba276c5028d9d0a0228bc292864b085e2b044ea8ab7094e188c3298981130626344af91c5126624ec5438773154e2a0440483e3236621fcc51883f10821d4c53584030dfe1a547e290d10ad234f410a4695a6c21a6434a84be952310d421790cf21ae1a649b04a87958222ec5588abe940b36742808a2f13b614943258435086e333440693a1250a651c8ff856d157e2a7c55b8a0d0e920c042ea924709f61e3455686db0bce1262280c64b030a28bc21a8015086e006c54c856d140a2a24546850113162a1c54885e709361264ca38cfb8e06027a502c8590cf61a1c54c873d0c9615b451789db0a4a28147ec885b1fbe20a47ee4a0599f6192c54c856d0c4a28bc4ed8525002a1a1c01086831d4a33343b880d11e0e2ad45028ab926221d3c55889812fa63bbc215810b215d3c1e51e898b14913a9667d864b0429346655a88bb15622ae267dc8590cf61a1c54c873d0c9615b43128649145e276c2928435002a0084ca38e171a1a22ec87090f90ca603444c08ef3238a12f467d8a9495332a6451789db0c4a1494329898312663464b008a949a3328bc0c289db1442189429293a10ca626044af8aa7130624cc8e2960119f5342e2f3849e99f72ae46078a7a954f192451789db0a4a192c00a801b325249bc68685e701b615a4050838f000a29fc5028da114052a660c28a211c2e28bc4ed89f70c4a149498889831266451454c8aa715674ce49964aa78c4a1494b008ab295330fc470b85dd32520e5c21a80150d1600940bd833524d63462545c68b004a212c1cb83bd07160cd2542c38b154d2a0e32491851a1a08524c5c6232bb107760ee898a94eb224c971498b9a16276a0eecd0b0c9607744c598fb14e929de4048f4894eb28bc53b80dd14e929de00d8d0b0042262c0828a2f1b3a33ec6868a7515162a145418cfb1a1a14949f38f170a060f943a78a77116a2e9a545c64b101a21444f193d0950b29d4517852527ce0fb41f083a1154129d6508898b9b3a342c517920d0bd6651c21c857b1b5e385cc9485250c96278c329898112be47144c58ac1153e2a041f191b32ece17e455f9387155a100caca80db3121262eca38a491c2e17acc948525002a0094010801b143620ec32589e30ca626048e291b3144907764fb898b1a1636740ee864b14ea46141c5821494eb175451785250c96278c327898511e627fc0c59251145127fe00a80250042006c50d498b83ba179cc9485d5145e14943258435002a009421b80210036278c327898511e6286c0c598d7142a1c0c40dc49f00de06b20eecd9d1a16192c5178015004a008400d810513c6532c106817d13164e1c50885d50a4a192c4f1864f130210d400a80250042006c06e81dd2f0e3c34783874907b2557451e85830e9e3c5478b8a491036501a4c5ca110312262c51445018c9606145468a2f13ca11dc2b78ea513fe14044c097828a03118c292895f14ea1404aca874f153217b45488a8515164bfa53ad1c512be17ac06d80dd1496651cc9494b1152229d46998a849d4b11dc4f28525002a006c0d18075310536760c28a2095172a2c4c080dd131651740c38d9d15212a2e29284351d4a2a2a9c3c5551a3d4bfeca38a4a9a1706146858a209517511c54793b315152a663a4874f15322a427a4c74f270d34ce1f190649a1734cc1c8945f0c96342ca92820e9a170054a518025299605f432594df13c634cc51786870d064bfc289855d0ca61dc44c08a4913ee28f43a797811e922894685837f14314bfe6998a2f002a0094a65817d25fe27dc7a28d0b327555ee36e92a6aa4b0e2c699d4a30c9628bc00a80250042006c4f194df25fe292450d83ed1012549441d89c30ba634caa92c64b13c65814c9e54dfa8be284266dc74919b5532e21a8015004a177431991ef325a52ce3198d18a947)) (q (ReplayFast.packedGroup 6 0x34340f08565269a29120f0d9432466104c0f089f1141a2adcc278aac82cf28bcc7a816713b50786105892682cf28bc1f2836f01c2190c686818502ce0f9451089f725b2071ca1181dd8c8610e42bd86311a71059e3a785e3086a10e421b8901120a25944e794bf10fa169441d90650a26146428f934d156e2ab4911862f2af2126a070c9ff030a28841b7982507c20dbc3218a2f087215ec0708a4902ce29149a68631109661b4289861d13b6071c989890112ca078451e9233328628aca098a2882cf29141f08643086a005421c857b004a008400d93b3115218c4425955d252a18744fb85d11432071c89440e194920f840c68c0f139a240c070885906de28bc34386830cf6078c06e995113b612d4c6c82050e7a28f43b8874f0901038660789cf1276273448189c911e60f840c6836f145e10bc00a80250042006c4fb89d1325e4b64aae81e3285e105c2fb81cb0ba203740709235290a06b4231825902cd00d601a81dd1471169e7a98fb088cb031477641dd83ba28bc320846503fa27dcc9785e3325228f491985a688cb178cc94846503ba061451787511492276cc818a1c8ea361d4510464188ca07743208a49113a103cb754641830a288443b89db124e178cc948a2f0d0e1a0c90686410ee61dc43a8990315011d461808015003660c43a892a501421d3c1808527086a3f4c6fc875313fa280c1f1847d2ece4aaa3a9c075320629e23a8d90314f51906320915514791906317862d147a27dc2d3d94311e911960ee836f08ca28f4512846524122924517874f0bc661dc33d8687040661cc317873d0d0648243b88d7f1fc912063928fe488cb2894ca19233030a28bc00a80250042006c101987b22c6144c4ed8a21145628a4aae8e3b1c2e173c06d993313ed0dbe01a8a3883bb06140ee98611441077601a82011471034e2f188a480e3203401a8641147100d60ee80d300e20dbc6ce803527422922071c8f3290900d65158d9d145e145c31184a703b6041c3258a49101a4a148ff88510e92513c6bf970509f618e432985811302260c4af8933298a4f5425f84c508ca02ac01a80e311ba250c22186990f1228f21b7cd9d03ba034c0388a2b145e145c31184a70b4e1d4440496291012169c28b8623020e1d3c3a9836f090261823a9c5a70ea6174c23185170c4618f432789c3130226142fa895f1b42252c06d98668ea763e4505994114050dbe404863d0baa062c32789c3222226044c2898d0bea498c479893b12e60dbca42841708c61194ad3802d04b21b5a3a8d22b1439169e9159861143a0f8c240c1ff144901c60ee8a2b030a01c451040df81c25ad2038c1dd01a601c451e8481101a28bc28b8435086e3334943977d0e92037c39285a70bd65c1427d875115261e2404c93908b4f1c9428b8623086a10dc329970509f626044c2878912be23cc36d93d50b4e165c3a88a011526179c40d47518a2e528206fc80d2efa1d24666851701be2a7a240c4811479159e183966089031a1c3418771145e12043a887530a2e13ecb4685172e0a10d421b8a930bce1ca42b347538cf61a1c3a04751945e1d3c524469587fa57a2240c6870d061dc45088481149115a6455842c8acf43d427d8fe50f1205149c84481945e145c311818513161d3c240865309f6260418597d32702036c5408a8f002a00941f782e705d25984a1b8d7f05e61e2a240c64b145e145c21a8437115613ec7f590eb21f6051409f85671e06179c25e971f093d037e27d968c80e32844517818503ba034cca08aa50ad2282452b8a21149a01c452481dd01a6650455280df154629e43118c4281bf6504552958513024e044ff4071949a65043b989f90baa06245308071090219544c080df28b9120655c8aaf2a3e118c4c0916512be26f406fc0db2d2d01c60c4807115722abc536862314b501c60c485d5085e1d4c3a883e519aa19544d5976111de26044c18985139a517470a8933259a317c07080df09f213dc2f881c9100e29a45328a6313a61a540d68071118e10fc2404a6985de105a530c1890baa2a4c54a84630c46547c4c0916512be26f406d969714c2296e03c911093f327e41c88a00941f01bc36d92a693f32934ca083911406283cac283e513025e1418780db2cc227e4177970894af65045148a210ba628aca8f898112be368406d831307de0ba4341801b15092826504970514552826ca08a288ad315a4515483fab0a62744c04569b2822a94517874932825c1451445018ba64fb44af8e9881a707740c28a2f0042006c4ed8501020a20fc2b48a4501a62822526c80d11365ef2504ca091497189429297a1130624ccb004a0995124b9455c40d38c4a2824292883b01a65e849b889831266580429293e707ca29ec1c58a9481a71a1c33d8a5101a61d1439580c51cd9282606e8a5114b62824069872b018a3c0445a83d5149921e631184a72b0260bc43c89810b32193a504c6870cf61d122b4c83f0036008408289db0c9628bc21a8437141215a42f386fd093e01bc5088859327a28ac2929447131a239c06294249413149450880dd1e1e192c503c211140b0e84106483f945e276c292864b030a10d421b856d107e281442c8a0901ba29445258a57149a281c94383011536511c52e8a4f130e1d3c2f38499135250fa504ca05107e192c2b6801b0042041451789db0a4a) (ReplayFast.packedGroup 6 0x20c46b7818304560c5414382711982354c4bb891112120d2cc04422b9afa3c1c3d68e4a83073c1c01787230c0616b40a0813d0ccd00be783818304e2354c1448d6f0ce6330478686a3005e1b7c78191c10455060e6be86df056a33843398cc1005e3c4c78686a31e0e060c1158907121624348c988d512f230ac6a988311ade0b1c7aa8cff00a6327c18a87731d81327e08381411d4a01ea615c977154b20c46b746738dbe35f47898f0d0d463c1c14382b519c204e401e83152b361e8467f8d770ce6060c7278c2b1aa51b7e36f8d7d1e263c343e98f070c26180c1288edd1ade098c4398cc10f5a0c5409c8723856a3382339c05f0ce63c1a060c57b0afe088402f80270c2a1844139809f025e030236fc6df1c9519ce5528d1c886335a42188d731ade18442bc85b70c0616b46b5849909ce11e425b8ca50882327c39189470ce51b7e7838f131afa20c46b78f551e1a1a8c01987ad11761d0c7a484b50dbe35a47b98d6b08f25cd42204f739e0e3d5478686a31fa6251c485899b301a1b8c687847708fa3dcc6604fd3a34a5ed42208d0f198211dc7b9c287028e06f405346df9afa3c1c3d68f490e8600cc7aa8f0d0d461ac426a873f1ad61c346bb877b0dbe2664484834b04553d5636086bf1aa60b246bb4f499e0e184c2dc82572b52354a55cc47d15713c4e7898f069e2b05243324f13884a3472786cd7b105235f2783c2a91ac1060e19d834f0306343a781c57906760d141a78d651a1e5db41c6817e9dbb20c46be40338af200ec0198d6908be3382760c6e10f6e3a9623f8d6a9d33014c087807a830701140c14e4f805e00dc6608d0f1a3a15e42bf81b902f939367258d49054a34ea725c2b7053a35ca2d7c5ad0b5d1236088848c8a7b043429e448d896e123270ace151c960ac414c8ec09c970abc70ace1505760a9475a4e159da60a8c83a4de18f6e15c26d0c5370a76328a6cec5cf24cd35d6a2e89809adb35b4299852f161935b6583853b1941221e2e188870a11350e30285089a7310f45c444bb9a723ba487084bb21d134f623d98be9a7334e487c84b91e0134e625b84bd1de5247620b891d10f93206640843d192534d6341821092d75d0c2b849439222248c18e47098766350a29ec0570e111236246847b128625ac29e470981561c2268cc8bb19f720944394815902a46a2678c15d02f9334ead28ecc852f0a5c91c4c5f80ea391a62ec47d1c9530a623e844291f70f9447d49b5807226d258dc5c7302d2afe428972c957b101cbec4abb83fe547255cc0312fc1022e1ee808a956f175c98e448184a212024e1c62b13852ad645393669567155cc924ab18d42466a555c6271c9d2aa6311941e954f22bca5c469f8bb2455a246c69f09192a960a197dc9547188c6b64aa19152530254fc20332092a6e4069918863f0d1c18f49158e1a245254cc89d2dd52a56350918c95270104be74a91912a4c62547c8ab2f652a366ba803495170104c8a4a89817e5a12543c6331c992a1669a8034950700d49444a818c6e4e2253fc85123a529ee31a95da8357175c0d545ff8c7a17fa53cc4b5273529b632595b494d718dcb9f4a658ba65c1a531c5d5253d298604d94fe94b718b4b394a5787ca317252ac8b52385293618096c9082e17c449c91ed28ed28be01e9408941b214c9f04a0b807a02cc6144a09a202410c1318e5a9407012422f84e329e65062500c2ad056639fa1a1c343068e411a229c63308a527fea0d90c293fb27f44ff901104b640ba4ffc25704a642aa4fed05b20a209847fa47dd8d421f724fcc6773161277e7b98f5493a7145c58d49d1846e08d433b800f0529270e28d9600937b164c31c40938bd2024c0e248f589da15bc22584ee91bb03cc17448c7ad8e18bc9528cd2914b1dbcc234883881e1dbc08193c9308e220ca1c481b8ede06442078103308e07dc2e1933a900f148ca5047538b8661523a8d0f321f21dd487d46838c6219ac47086418bca082a2c7c5b3262d15663d687af0cd90dbe8f783610b1d07861ab83590b29059e0c88aa881c318d42ac40718b8e262201ac035142203846ce816703c201c455041e182ce36746668a48830b0824bd741679b3a059c0c2836f03c1120653f807913d110be52a89de86df1a2c012838b072e106c19a926a83c30dbc0b38015004218bc21780d1003600d408281e1030a22dc6ce8683309615ac24083ef061a0e2c55e4481945e0054341867b00361e6c3d1839707160e841cf823d049e02844bf948713bd10be0f0836f030a22dc0b3862f0c5a18c443b8a2f0d0e1a0c10497af0ee23fac33d86870e7a10d43a78abb156a2aac21e8d7f1fa107861b78185116e078410494ae83c30dbc0b386310cf61a1c31799430e7a21dc3418771030a00d451780150042006c08280d103c210bc3a78a3c885f10d47898fe51fa63a4406e84bd13d507862f18435002a10dc00d82070cb2126467d849a82cf059c0c2c0e11449059e1b788b72a0e64bc51b836f0bc622dc33285132a0e616c51789f713b6174406e8167145606143a78a3d328664cc5144185945e129c0c4836f1b3a5b74b9981c712da07745598a4482cf276c4fb801b006a0084082887706de28bc00a86870d0648cc89a8771147a28a4050874f00ea3782070c185144203840388a4881c30dbc0708035145e059c1ea8a3d0c86))))) (q (q (q (ReplayFast.packedGroup 6 0xd2895c13f028a158c895518d8ece00d45a151578e5e0c4c457879105d204b409380f701de00d401386f32257593c0284ec5803e5832469c55111a53abea4982af05323b126e1cdc304b609646e64dc39b86099475751299b8e3ab412e8ed0a1d70b6c3df4d6385463b62673c61722864b42671cce319ce0a8c6b14ce385320abc67150d7803a004406b50cf8af261ba84cd7131f6d41d62a8850a894703e4251505bb12652d407996ce9f73177c7dc50518a5610f42615047807a035a7d0cf531f41309e8938c269403411c5008f8505563a3a823cf792e163a1280ec2f11bdd3f4e01e8a2f20393ee631a931f2a2264822cac6350b293dcea8891ee9ec305840ec4f558e7203527a4c01102c246e2789c01d0022033a156c2ad1d9506e60dc803f02f53c3637289929e1718dc06a4f078d6e1bea781c04104690cce19983310d0a007414a4edd85da046c0878e68855b3b7c1568e9c9d833f847e884791fb1205e3b588172ef9163e2c792429d4b14eca2491129c9f0074ab74e4b934a1e2a445c80d1115369e4068319111535f619387d09af718ccc434d778bc6199a6b9cb5116da35cc5b78b7b06d20e845904d7396de0f245b84d6f88b6164a1ddc5090a161d2406d83bb110135ae30c8609019a151407a84e90086053246dc4a9259d22fe45f88da9ad3211444988709acb0f8ca454d618bc622dca294d538eee1dfc7d84d3ba21e0ea268ec5e7101a226c97a4d13833a102407f4d0f9af248dc3494cff8a9a4d52670c5d7259a23cc9d7848299833304089811b1ba533066f781111e1532967d68df3022a3a2a650c6b31abe135466040c18b92329465085c90af204d409780c1198345dc8b6827f094103060988d17053e0b040604ca1826204d42e48ca11a51328e33a95ea994317241878ca5025204d4308860309d204bc24d81310cce32e4693847b0972328c65080f719393296094813119b1327e3f187d0985718dc276432986521f42552c5dd0b912676356827f0e0925de31b84e88daf01544bb847f005a1b5a450c54f2695213e426884f23ba53aa171c22104460b8a351c00d2745113600793748633214422686a306320e8459343198d460e842268319079a2c8a351c6a3170e21445528bac889b0c643518851114211344bc47158a3a1f5a314c5350fad1136450831910a211341e68a1e889b18a444f83f916162034a1e88a103460c64428844d0e2a2ed40b4899c8c5318a490488a1063221446154629863222841fc889f101a50f458583cd1142068c18c8851143e2d5c22681890c522ed238acaa5114111362ee876b006a2034426861b0c0e191c8ee8715089a47e2450c31911422e4464f8b530baa1a8c5c3861b29762b44b55898511e60e7c1c58b6b31ae2e0a64fc8a117221a8c5c38851170a0c64c2e83e707162e0a637c07925f922863518b87113e21445c281a30c0e4824bd685e330b62d4c3328ad10312144c1cf838b084a106c4508b6b17062c2c5c9807305fe0f9c3a48e2d319644ac0538b8d2a7a2e3a450d20916a6599c450924917122e349b98ad098570f345db4aa5879a0c624bcc3cd175924960b48bc486d30734b6c431986322114351838b17950c66552884512f22cdc4288bbb0d462f2c492884d0c360ccc5d4818b06320da40bf8bf702d23d841f3839f16ce2dfc90494bb32622ff4572942118010da6422885117762ea41cf8b7f06d230ac5b343698632062c1f393d31f7223fc21288f3125a42641b6836904b26252615c8451482227c5228b0b073e2dfc426861b241252ec5fe8ae515522f9454391dc954b211435183f9179525e642286a307422f2a226c6750c26181ca8191ef003205642269414924b21145ca46a3908a1a8c4928b9486d707f41b5492590a21a8cb51491b881e082a486d26903891a8e1e986a292132d440fe8b7a920f06440fe81f08e471acca7646dfadb61d0a351c851108a58ea339c19d01e607da338c57f3085115e9c0896c8863100c07f431d8d56115a18dc48f26bd09c66898db70b06369a120c2230afa15ec38986b30d2108ae2bc85b70b5a5c54b4980430941001e18d831d000e19c412041819236249418f402f805e34ec0c0835b04560f5411584311a1e09c40c080c11ac200bc69d86150c2615e415883cf1ae6117c6b4835106ba0f046bd858318dd08ae0608d610456343c1388181005e34ec2bc845f1ad20d441ae8d65156235ea218c39f01823584138802f1a76582c1154271818235841578ce08303060467080c11ac200bc69d94e504570ac46b942178af216dc2d6849f0942135c9ee418380820a0411a418181820abc6b040c1805e34ec0609195005e09ec69d40c1805e34ec6bd80c104f600bcc668d3a818300bc69d86150c2615e4687827b22da35a42c180c11ade60dc1a88d6507822ac41e78bb48183343c0178d3b04f645b46b48583018233042db85ad0db611f424f857917a503060178d3b008209f4b118d7b0182343c6af93c722da1acc1a88d691ae6359442d8ab0818301042bc857f06b606f40c0403380865c52017cd7d030600bc6608263154900be019818304a200bc6be8f131e1a1a8c78382170c0616b411583150f5a1ecc45687b71ade199c7aa8257037e10c46a98043018108ae30185ad0286051c3334183830600ce0198e4a830735f47898f0d1e0e) (q (ReplayFast.packedGroup 6 0x4edc14c901091830c4c00588af0fad2206440829d05523e5a440cf7905323dda3ebd62128fa0a6480d46c3886e10e428480348a03140436182990562401a361d015054a3ffa280c2a9056e570a0d4c2832bfd002e8dc800b062622bc0d497250f76469474d41a9915e002c415886c80171cbc39a84f90352088c18988af0a020e4c91a841b0d86212c8e682912382470c3e6918d0016474c3e082d322ae1b9e19288c08017088c27c87cd258a0a4445791cd109648d4104800b03520e2c18981450f4e44ac5bd897f049a31ca361c313235622bc39a84c7001e48da280c39f09f21cbc39a822324320e2c18988af246a106c36185010dce1e44372869111024b443e887d7066522062d885c50b6e16f433782e901de03dc54146c3844648d4104800b0352158c599839f16f62e445ea80790d851f5e91a841b03fe0e7c27c872f0e6a088c90c838b062622bc28092170c02180c93586e70f2220d437285c93026057c0d0806305d11b9e005839f044648d410484f90e5e1cd490c92f716f654b418988af0f820b5416d86e7026e25fa373d2350446082400581a90626053c0378b9116661b0e55a8bf317c223c45ea450190561f8c95544f9886e10e401a85512775130e05991ab097f5f5c4384433873e08e2063d5f30c3901663b086e70f81002e06381a9062622bc596800b10921cbc38c8d470f76158c2a886db16562cbc43688710fa618d45558b30801710cc91a84330e6a1c841c580c7164a366459c880903522cb44fb8223062622bc0ff8b1f031a0fb455a8b310b9a016400587e31e1a145c4698b2e8867031c0d48b2d13ee0c4c4578d470ac615445958b2f0a021d2491c87ba86572a9c14a41e38166411a0d4c313115e53542ae873922d61efca999254818f18ec111838b115e17548dc81ff296e491c39c87350e5e366468f87d3098606a45158b5d17ce0fb44048ab524322f7c97b857324ce2f742a880c683530e2c8dc81ff248e347c26187d30e5e366439a8721296e175411188af0c4647e45aa81e314922fe4219864f1302260c4c29165126623cc9e98bbd1096485c30281a917e21544195914327762f6c96285c3268235f4b7c41a9894e12fc2c181a8886714a428b8bdb06562fc20f1c6230e5e1cd42ea822300b228dc90c92f7251214a43eb92a680b320241f6872f0e6a1c8431d8223115e15cc00585130a5201641958a292432031e673886f0c0a450c9628c9f062e4eec23088cb125e0db202cc03514da486497b400b8ae6188c31d864f1a1226044c185fb0bfa07240e59165238a25cc49984c503c622042308433097e031c06d80590e921b0c27c843d132228b40054b558c461f4c1118a1124324bdc5ad85290fae0e7c5a844c38e7217541118b9f16aa130c6ce8ab51745130e6cc8bab0e722e7c3e98721062622bc4c08983130a459449988f327822e6490b8635174640d45d0855106562e74b498529087a130c15790a2a06b188c2ea8517094e12fc2c1929e9a3f491c39c85d504460e2c68f8b9f156a2e8c6ce8983228a16240b4839717053676c22951f173a0cac5d04d1fa37207fc1c594b7248e367436d8d1f1b321ce439085d504462ad4bf590350a2615448a3864f24ce129c4c18933097e1754327898511e62ad41cb9111035211f4b7c8b5b251250c45c45035a372088c0ff838b296e491c6ce86db1a3e366439c85d5062622bc3e09115073e0e5ca9690350ece4922858c5b1318140d685882a920694926536926717b9445645783130f821cd411187e32319347e39787350e72088c2b18ab51a3e179c90c92f7132611acc2a80330931367692391b9062644549248d9ca55746343e052498e5e1cd411188af0dfa347c2f387c1243220dc16d841b0fc6474a6ced2471b321ce48dc81ff044636745ae8be7156a2f7ca188397171536766cc91b903fe088c6ce852916b62f6c9449431249136761118ab51b3a2f4c99492489b3b1754311864f130645143eb8d9d254f0e7c5bc52678c762f3c5f38ab50a3a499a88ad2471b321ce41c591b903fe52dc2ea863b0446144c2b18551228e44545e78be7156a499e23188092fd62f7c32785732e31445611185d52372491c39c85130ac615448a38d99071607fca5b863b2a3e2604933928908c62ad48b28b61222a2fe2944cab517a5499e9948aab24930e5c5c4514797ba2f4455a8623228e2fa2923d1b90baa0e2c18988af10da1f4c6a385130aba158c2a8813f006a3a6c8d287bb0db648e442488710c3e18d43278983228a491c93393290b0a4a2421e924917a14a266ca8b8aa4cf2f4c3eb86ff16f149269948aab1b2a2e22923cb9f173a2e845558ba2a47322bc43682231e194696457886d0fc622bc43686b72349351e457886d06261efc3e182db1a8e053c1428e9a9a8f1c641118d471e1946e691a88af10da0c4c2169239016646e45a75239915e21b41898e9b06ba633c1418a8b0f760b6c0a55235915e0c4c216872f197a2d3c05c81510ac60e7c91a5237847255c28e1c84b238531cea7c898f18e548d65a78cbd0836005c00780b9014a052a8fcc22315694706425835f06a647023e6c84b064e1fac3e687d0a3a71a448c682e90d9a1f028e1c35d06a24706935886ea3731c6441587baa353189c6ce51a5844646328cdd18d0f751fa631a88470fd221ba83ac43720ea) (ReplayFast.packedGroup 6 0xda65f98b310baa2ed40358bdf06d228dc5d18e1717ea546c1fd898125862fe251bcbb506fe5fa21b4cbf316622ed45b0836926e928ce302861710dd2266a33889916c24f4c5d143eb8206543a1ddc1cd10860fac1dd48838a8644c47f88ce680d7220c0358d7082472fa43a798ca80d7220c1048adf040e12d40358b31024662246b08bd311eb4dcc5f44883896a01ac5f94389966224c45d1412397e6080c5b0406b97be220c0358389074201ae6ca8b3111ea048c5d18b6100d60da46cc8bf691eb365403583fb87f64cb2091c38b1b2901ae0358b3102460e265e2839d2651048e03583a1166101ae1c48bf9108601ac5fa8a33146e192c2ea9389033a471c56f853b222626044c2898d130e10248e292cd11ce26a4408838f16f20bfc0398ea50246036c06181f70c12185430c92eb17d21d3c91a878b17a61c842f380a911ea1c5a975d13f27864bac5e951c7a71217545fc884300d62fd49c88bc507be4e6c43e89cd23da29948e38654a7371d243a7973d17d14e46c958388a7132fe45d183c712622f1491cc397171d0e265fc938924720e246ca523996c20fac0358bf516625d846a889cd130248e48898a6517d22b7c8f08bd2a6e34dc45b0538996c22fe49b8d3a917454ca61e28b8e80d701ac6cac3c7178901ae1d0838b166201ac5fb8ba31b2a385e45a8e1707f64ca270bcba30baa0e9c5fc95dd29a13656598806b17ee0da45b0406ba6e201ac70b8b3080d70e2c2ea937128ce2fe41d38ba32bba20246ce8adf0e7236545c7911d125e01ac95353719b3a4dc41c48b6117464ea49c3cd9917f14dc656f8b61166217549b8937587162e8a9b8d3d311fe23cc953d8d5254d4dae303861709d14cee1ce831891470c644514e1783f622bcb0143f987f24cb2441cbdf11062ed470b83911745471e2918bd323c22fa270bd33b16c2385c0e9819131f2100c5e281f715be036c0818be90a4a471c5fa9361225a2fe29b0c52510120f8cbb394bf0e9e26044e597a32e95471e9728bf91e522fdc60791c72f414cee1d08bc507c24cec56f936117ea14ec9f38be926d64e04bc58bf8a6d714ec4718981134a5e0ca3b8bd326cf187c9b5536187c24b945fc93812c6226045f497830952556c5e9533b87422f1499d8bf526c22fe4202880d280e5da4940874917d2201c5fb5361978a2fd41f09381126a4a841d18b78a6774c741d08bc5146628dc972855d24ae0c3c5fc8be926764e045c7898102de3ca49348bf70c4a20ecac4937117a6036c37e947130aa03348d3533b87a63ca45fb53398eca0e7418c8d00a667157403f532d913e4ca61cb8da6a63b032c25681d701d25d7a988c73126654bde288803491074bdc44152ff87aa2fda97bc38b070a4bfa66dc5232fa5220e97b931116620e5c4418bb4917b203444848839746175432588bd03a62fdc5e296ab1302261c8e289a9181e2fe420389891106171c9d08be923fe2fd42918cdaa56f03cca38917981964ada45ec18b0baa0cec5188a3517ee2f145b096ab07c223bc4c0929f035a45e48b2802d0392072cb80816d00a622f298cc5c526f14c4e8938ccd17f14c4697b8b31171e2fdc5da931107a62f12988cba30baa5aac4c288f3199a2fe48938b6103a652ec56f98d7254d4bde5ef863725ee4c445988bc5176a2e8c98c931317f14c667948bf505ee0f8c2ea92f4a627224c94a5311a5ee4bfe5c783d117894bde5ef8397176a0fcc5fc92f707e2212c0e983bd2eda0efc32486371156485c6a09591231246dc89282c12ae14bde5988ba3224e2d82969c5d523664b4c0c589c9139a23cc8f681ad0236195297ad2d3082e17bca0652cf8e4e3fa295ec76731354aae318987ca5134a2415b82bb1d454a2677a82b52071499e5448708a4ab0204b1945f3a77217cc9de52478412458a91cc3eb327d48d62eb80792af507162f281fd032207128e1c8b70bc61992888ca1f14820f24511507599d6135c4e24a2da39a2e1a3afc649066a0cc4bb687cf2f1906e62a880f5145a4af483a91c322220c440dc92352472491ca738767062203d42a8875f145a5154a7b850d0c0a185c25792550d221d1493387cb10c65fd2933c8a710dd495633c87230d5e0ddc924c3351ea1491e1889247026e1bfca8a52478446525a91cc55101ea4444188907503fe1bfc3b387c1114e2e1c89591cca46b087ca7294e7029d444683a92bd222207fc1d241b982f606e4022814e8ebf1d7cb91511181ea15442049110a387470c1879234a46f011cbf252358ece15448fcc8310f7d474e2a89804a387470c83a51cdad462e528e1c5512386050cb3451c38aa2470c09e9668a38703d42a89736924b249459451c18a5256128dcc99310d946960a9803d02a1455e516831129ce054a8a3d7eb0ca144ae2019110a22b03c42548d08a2231d9ca7b50758ece03d42a8850d13221864bc85047a1ae54aa81ac84b242e401e30483c09fff3d3c1a6901891974edc14e88ca9b3b0e8400548c18e6a1ce49d99219009a4bdca0c400b915e002c46080471ac651d41c982389ac75224a47886c9a8f582c1c994e49a3f0a748374d09801a005c06b4c73853a3e5a5d5c29d1c3d2e8614e82a906923d5a5aac5b10b661b62553c84b078128b621c907491e33b34151906e801722bc189800b11a7234c6b1907a91a70a641578ec69197))) (q (ReplayFast.packedGroup 6 0x4ede03a8077167921e628b8878a3bb555411a51cd91364eda3aac6c50ea91f7601c87dc9ff71b0c7fd407f978a01fa468c0cb11a11c7e42a871ea257040c8954d7dad424732246c0310919327e093940898531a646144b1b8b762c6a5e2c43723b9163e44b858e90a7214c6be4a2f9016327a092c125145d19ce20486728bbf002c5e241758bbe05d24bdc04912f54ee63ae87570ec600d43485383a7ca1d5c3ae97d1006a264a463d6f5270501f62ad88c6806f00dc03e53b78d8661229dac1d32eb9063e2e0818e91bf02b446f469b8d365672490c92110d94ebe03798509cc33984c1e810f32254e8e8d384a0a737443cb5c4b43a2922d0cb56424583aa263ca74824505d107960f291ca8217042c6f1539786325aa29b1d31f11f9114e207884e87874cfc1e1417982f2114a724ce49000949865069386a2e315540b8984c91a315748b84171895a2344223855502e2021a8e5c4a726c524360c881f9239624328eec67b0d164772917c40f0eca03cc4d748c1886e10e497b484f909e4982435c7f1244e18d4453922f109623044354d6faeb235ba9c8c20b2a514e2e04d9160949b0f8452653638a2a4d8a0bac17508a54e261dc94bd077d43be877938791fe5df2687cff11a1d4dd62a6810328b64d1a9b8c80d114948ee29c923aa633100c08193190a1547268e498a2a6b317743fc98708787074c20183c2a653480c47f53138ec634021e1c3c301fd4bae8a49822a58705c40ba80f8a55f203c90c914926b148a61f193c481c3148c85940a981c21fe40e985790c92212c054863524514a9e0fc97928153212c0e98ccf0c9218d40e985791096187491393b3009a1fc42ee913302e650648c7893d243202a401380bf06a62a9a928c04f093948e64498845249948d628580348b3b1c942ce42e18442088c1705229a766468489952118aae548a904d18f0e7d481e2b292ae89fb173c28a84fca3ff00d4a7451f58a9a5ff28eed18d0872519401a51cf8c2a07da8a6c5b50b8e20da8a3c739304d33be37e85e719dd133626680d4a2731b448a6511d87c6105a752c84b10160c9c64f4e4b8c6e47d271dc4eb09da11249c54e178a4e1d3cbb38e4a9a6f44e4b454ce7820661a2537c409303928d60e98403131128c63f590ee9387074c203885105860efa4aec95d23fd26be447888d0b8e601a4b0c40f05cd257620385c726f125567c68faf04ba37ba4a7c4cd09b618724a6c1a11505241e18c977891ff1dbc01a91dc91f3481c9f148f5901a2af2467c14709d5228647b861b276920f607a973a8e9b03d4908474b8a3e48d2315c55b323d17fe31893e5112621143f98a9b10d60e6c885459d8a5e1e2a2bbc89d0ede228430b93e28aeb0dac3048906887f0f8cb3743f3880e27521b4d5e50515067e0ce867301e6067cc2b87168357615c4c74123a46a01e406fc8f912a901aea0993971a6d002e1d0806b17be0da4005820301be22e4c148bd302462a7c71d922917ee036c2da866d0a2615942a68adf12c22fa2091cbb506d2002c10180df30522f4c45c920917f22cc40358bdf07ee3a94a4c8be92d76036c253936312c624b41c58397174657745c788092239037e1b4800b0406037c4938bf681bf0da4005920917f2037cc648ba31012074c5fa806b17be1c9441d862b04066184a538adf17d203144ae40df86d22fd406f8123116e0da4005920907ee080ca3d91cf2bba3f2a091c369116e01ac5ef8bf515be14cc1b4800b04063a942b58fde81bf0da4005920917f201ac5ef8875297662845f48609174657748ac93c517a5002e5b080df0246002c56f806b17be0da49488bd30a5a22c418685768247037c1b4863111622fd421f8bb51a82485c35783f317f201ac5ef81ab15be14cc5b08b3107de0e7cb3c8b79038e186403982ff0aea5a2c091457583562b7c17f8b3100e601ac5ef853316c206245e985750bae1b7492896d1119e036c4d7443f81be4e1c5b081ab15be0da406f863111622cc40c493c111fe29bc4798be92d1610fa0d5c3691c2e037e5b080df176a06ac91c8adf06d222e40358bdf0b3a49642af86052ab62fa406a851b018a3bca2cec369061a48e456f88b900d62f7c5e9852d0aef2b7c5988bd300ea4dcc5f4854d28c25e6400241ab83560da445b806b15be2fdc5ef80c519cd15d65e98b6111ea2cc20d5c0df176a451c1b440df97ee037c0d5443fa4a22f4a0d5cadf035622dc1b441ab80d62f7c5b081cd107a18ac598859d17d25e9c5fc838b26e1037e1b4818506d208245b098f117ea2f4c5fb83690412037c5f4854f238d037e231806b17be129c2958b310bae1c940e6883d0c56062451a8a31073e2de403c92350dba25340d5894f12be50442ff8039087e4d8c2ba85770e961d3406f4961894e4d8c4b08933138548e61b488b9041252e28e3c8b73095451e104830b07de22dc2164ea584060fdc08194989c2f18c4c2d4d958a5a001267ec80d2b1633f2673cbdf0e8603543958f0086d301ac5988bf30baa0da467381d307162e8c8a3898511e63652673cb3117e60da45b0838b19cd3656a5d92a715bd339e9898ba2946f579c2b6489991e663521fdc149027a3bca1c4c6170c320ef21b4cbb506d22fdc1fd946717f20e2c1c4923887f70da45fb8bf3166217540358bdf0c462ed45b09147285626045fc91651131) (q (ReplayFast.packedGroup 6 0x4694b8d48fb87ca23ea15cd345257d016e2b1830f1a9a016a159c2b30571581636987c0ac0315743df87c10dca4c426a6c563324523ee49a88fb22ca47142f885ef1a9957e60818adcabdb083c7e54b11962201e457955eb85de2df2af4cf5d214e160c85e50ef901a4e1c3f390eeabcb160c7d555dd80f22efa63cc5370a6231e2aedc0f50e9a17140fa48018c662002a5ac0b32969576683482551cb5570e0848d02ab7f2d6c5d793d31739255e21e862712ad45fe5c9917f171956d6a7d946500ee2caa4ddc9bb2d261f0aad9c1691ed1037e03c80deab5f05949138924ab530e3c5b555a781ba4cac47195a6a5cf173c03b92e6ab4f0314ba655a5818a3742acec54d19fe178c37e81bf22e5037e2eb80df2dc947c62eb91f0a6bf38fc9af90ca8217042c6e8559584ae3872a7dc1a300e65192a09c83b10862eea4abc46312ad47c63138169087a47c4c74536f9e9a63147f645a988c6504cb4089650b52272c99e4c1192a64dba52bcc1114ad533e36e8b20994f329c5e4500d80be029215cc2b920193e663b694fa9bfb156c27549b18a4e26c20d9cdfd036531a67cc8e8e98cf45e427549518dba25443a54c2182d23dc20d3c079034d307e6f78faf04c63de252bca57184231a260bcc1f07da319a52bca57182d306e2938bc28947533c2514c179836305aac2c3d315a156061e98b22aaf30bf41808aceaadf19fc3408856aab7149cbf644658a661ca4232555581e60532973c62725cd54f66f78fab08fa3eba9cec63f10124e746074e2d9d96045c7164dbd822604646de5533822e399a6efd5330a1d37566ea8dde9baf2f0c56b851b178137566eb82571ba954ce28685b10c0a199aa97c4dd1b4154962988aecaa4700440229248aa3f19d4a8f4c85922e2c7263ecc7d1909547e33f8744aa3b017c2f5983aa34705cc8d14c7d98fa14a428b8c7aaa2b07ac1074c29806230a2a88c5b10b86562aa83c6d10941529e3b780350446529a654cca9195632c428a8cb4aa0b057c1984c9daa0a036259fcc9d167d5416a82861ca64b029c99285e72a07010c24c4061814e4bcc2f38061093153fe0cb97faa46b10dc21c9234a8df005ca3745078a0e2a22a7cc6a70e26088c37f86e5243254b411c869123b6003c42984c6a9e71c24174526581664992a1ac00f08b9221e284888708de50d263ecc7d0a2a322aa48d4910db124863f18920a62f55cc89180d4a5df4bbc98b54f18a6230caa76c00d002e033a181c3032b4d5206059946ca25f017489740558c125202015c055005553ae9d68870a9d317742f39176a33b181c8ce49d7901a275c9f153ad8c0e4eb29f9c60927e5538e0c881f6a9bf4f941669280a99308540f954c184225ee28ccc6ad233152d616182bf2c2e52d297bc68b087223fc97b4d6d8a7235b2a5ec13d2f7152ee2d99858954b15e455254b5afae223234dc47d0d3552c609f86070cc9529e16c884e8383160c00541b3838206cc2e454a3802e003c05254a1872e08d2a4cc649311d524e99f81f696131f3c19c4aef808e013c2774a9d906e20441d240678172018e082806300cd22262dc8613111127be4f78a9c805700ac03d4aab97822efc5e18aab0bbd2b265778ac900f22c22031c063020952462d88836988f01d4623548b83da084aa2fc6cd106a517a051c05f007a04ec05152f7886e4bda22dc47708b50dee23e837aa90f088c8a497d6836f00f409c81b6892f1a9401d825500aa11ecbef95ae837b06f4ab2427980be09e424b547da4d613a2a38c13b01a93a660df82149b43050406a4b17959e14c45ba4b0faaee546a24ac70d0f81122e3ca93ca86f700c434c8e99299256ca051c1b70146122c24a837a892f00f409d8496897312e44e9c5311b41245e4e98b168eab569c48b8754960f0dcc93540c98d66357a055c0ab021a032225ccb070a5e2c3a064c47909721a640644b07962e14d458353bf8d624efaa32cacf164201d45b9545f9046604aa2acadb16ea01dc5e74c998ba263a2635c09b1e861c04a714c6398d632641f68c62a89f103c3b289ae994f5c745e64b4d969a54bc5de83e317312d365d68bcd07d22e6a59fd491194e14ac6564af98a562c524c8d61b01ee1d9c4c886050b624ac2574caf900f22ba2563cac7169a01dc59f54498d661f5aa1fc43d175d50f69d48ba689e313c430e543995ce03145f3472ba8722f8c3958c00a8731c9c3948be4a86f39c474485831d2550be33c86850e7d509638d8856a84744cc43997d70a0105ee0bd97c32c795086255916b169e0e229b6c03d26da033aa06d3630bb218b44e295290c56159409f81492819507e12c8ffca83719e4c5452538a8a12a4b749252a82b1ca4780415d82ba54aaa06ce9b292e24f48ba517182ea45c29f7c3ed2eb54e6e2bc939aa7cf1b743ec8aaa95fb4f9c575807915f94f9e03a8073186117ce28f85d710121d3c23185f2a7c3012427341cf832e073c4c44a31860e049c09f82e504de1ef238fca31102e18dc89191332cc61c7cb48443183a610c20b5c03902d54ef600793bca3f747ec8bd53d58aba1ce43de53d18aa244aa66dc74f19b54f261f18fcaa78b22b42a68682a7870f8ca5f53c1a1c24fd477941c5a6be11640e253bd895a4faa9ddc66309354e9698884e6a62b259498a469fa74a1a7a52dc5d90c5a53c4068844d14b5) (ReplayFast.packedGroup 6 0x29244068a910ca228f2510c1dd124e28e44f18859006a19146868015004a008400d99471436288452441dd806a19146868015004a008400d81dd328e07f40fd89e31472286c5128a4920f62886c9e85cd0572339c510507b802a008400d80350c8a34340128a1b328e29241f1843529a20f4c2e68a19318e55720eec03503ba550cbd4907aaa875c140ee8207147210d49d9800b006a19146868015004a008400d8a1b14222884aa19938ae0b077410389e3006a19146868435002a0094010801b199a41ec9d99706a0f70774103907b002a1a1c33d9709047a5c142a1970b8e7e5b02b84c9e3006a19146868435002a0094010801b318e5c1e0058a491472173450d945714215c1633d86870e8a005411e96c083bb077410856c194fa4bdc74d41dda0f65be401a86870cf65c142a686590cc61d0483d8015004a008400d81dd25ee29f41d1839d2d81077683d80211c2a5c1c6ac887103ba5f5ab83c0352e0a153428996f91afe27bcae35705adf200d4343867b246a1b0c9a6876705b60b3c39e8e14adf300d421a8439310141ee00a8021019d27be4f782f905ee279a248c49120f60a9485f49ed93d62b7c4f6934113d1150e01a85430ece1b0ab75c4dd323d475e1fe91d6add3158cb5956dd8dfa6152328c5cd0c4219444c6893b2db70c0420b49598b9a1884328898d1276260493183e303165f1c20b825925f90eee4218809031a07344ac83baadb3134cbea5617ac2e507ab68c3a102fd5b3e4d592a0ad930eac7cb56c7842a07d21e1c29107853c7e1768f1f0ef1124614c82b1212d122624484910b9158861e98b92a2072fec3948be0a017440c82182a52015440e14e82b7212d31fe293852118fd43f672b825520cd418e83182551ca543d6b868bc8a1770f2c1e88bac98571dd43bb90f2895b032c2568c2aa16f5f8c86091030f0e43ea857cb6b16e20f145b747858efe42ac85a8777216d1dfe3bf87810ef642ea3bfd0af21591de63bc877f0f0a43f278fc77d0f0e43d26f0c1490cc6378263ed62118f93a5e12e8e969e37374475482631df539b61528f1a9cc739b473182bb1e3d39b615b82b51cd95aeeb5d82b7056a3a3ab5dce7f05763e12785ce9b0a023c2c2614f559b3a3d52739c2991ce6160c75d56b9855e0a8c7ab858320dd5ad6b9e8bee8b4f169c14c8fa0ad5b109c21496a9ad520aa415b8fb0ad533de41588f84ad470aec85f4ec19ea63b02b4fc2a320d95a66c5d8e94ad0b3a141548e7ead072be4173550987ae5422b13c3d716d51bd698f855d2d8a1f0c37a86faab073a6c8a78500a8e351c424f51fb86b247eaa9cd16d06dd54261e78b84a8f70b0cbdc4f73a63e3dca9c5d8bb2a714bde16182c111814bbe3938ff6a55717542e98b2aa3ff189497c4e6f87162ea26ddcb27224e2e626d5c5d52a11121603c84849adb1464977874f134a1e2258ec4470aae4e2a586c7f91af52be607b91fe905f20bcc3149d38d1e4bda25cc9d309722c3457c8b1c8ad718c4955947b0ad532ae309860d0d924b4262dc5ef27dd274e4e98d6d195614b4658410bad32042c08781151cdd313662d8c4d224e304a68acdbb1b56160c68a53e797060fb45a953078112589a8a0d1410b8a11c438b5141a282144430c9492a2ff179c9834c11ab060ba22c3c851131e0efa0d3c61325a21b44a4c40eda38e144c1d083971ae2249c1c5800b2d064f9cb4281a718022f645ca8bef0dba118c07641a78ba25a7c03c843d22fe161c0d38c1112e145fe0b4917f2df15a7e5ed8b9d12622e22b42cbe5079a2e2a9f3cb35165a2c8c59b8b2b27ce2cbab41c3a1072e0e2c0058b85164e2e645d78bb102d2062c0d34899a57e22644e456738baa635c90d96aaa13b0cfc84e4c1fa0c20974879425f983e097c6f482651f055986b308b7aacd70d6cb8b541face659acbfc941eacf311ac237856aace759ac70782531c3959ae71b97f92035599e33c8334988f006419a4af3988e2bcab31cc0516ce2cdc8938ba8acc32e045908b51224e2db2b1ec25b1bd558ee3e184d70d75097e60f826104be37d2a70c5230a762b7297cc5d503124be4a7051fb86ae47ec2c952f7806a03dc97b56338e1a1dc2b14c39f2a594bde33d92f6ac4723d41f9557b80ee55ea9d2c0d51db105c62aa8633088e47dc0b887e527495886ba09746ac2f20c44bf560d81ea642aad3c3f7094542be3ba90aea60f203c98354fb9bf63edc08a8e94a9431f5c2619570a8e3051424c545f8dfa5a7aa10c8ab2841270e4e1977ca84f1094ab8542187ee07fcc2f53bf820e53ea977c51932194b4e28d95a6a56f225497752af895a5082051c275014549ee13b945e98d70c446355211808e52820b8c43902e1220e44191bc99530f8c969416b868e05aa4abc51512ad2cfe59f8ca89adb041c6b6437b84ca0dea894c4dd28e144562f392109f734454a7641b7850e06da58dc5911f7117062e08b1a978b138c9df4a2f8d1e2f12171c847145d09161718244a0b716e49574f49978a4ada71dd27b1c75048e2eb8122950b0fdc82d4175803a3d220b8c17502e1220e5428882833f10240cf4dc39b8644a2999cbc52665328665093dc8daf097436b40f9820600d407c485590aa509a9a2d497098e3a6a92bc5cd0baa2cc28d2cf531f8d3536187864524ae4fa42a8961b01ee16dc302861702a2)))) (q (q (ReplayFast.packedGroup 6 0x49c2548c01524bd2a3600a91488e2f005438b4a73802a452a529c01522451a4600a8690804f005401340ed8616491c1cf8209030a471c45b8397124e153c2b0842d14a60fbc0764a5dad362f92529d62716fd294633e96d2949f293c81c829d211d293e15b82a52009292615d8eea8b0f00542c349db93b60adc15d8ea0948b13bc0a084e6919f04e44674a3da75a563a51cca3905520adc85a4a39a0720ac48094a2f853237fa515c2a520e528a685a82bb1da1289600a8c6694430a948374a1d854a0ac48384a1ba7ce2e5a50cd0410562406250bc9d1086928562e285b5250528461eb83d1179527de53e89f385863a6a4f8c4770e0927b61eb83d1187527ae892926f2b2127a65818c971601279e6c192e91a2119c67828ee90b0639f2278c67109e1279600a96d70e7e1a2438688f893c7402415a8ec293c3277475482bb2085277615b89dc93bf3e2c14e8fa493bb0ad478049dba0620ad477649d385763a2a48bc2d302950aae81182ad0556427a473cbbd1b762d5a460c8e71182245c28d85251961245e64288e79632239c29185271629239e58c8b130a7632b2460ccb5122e14c465747c78b66170c24f84d509411b3e83982af1d7d1a3e7a98fd88a87150c3478a228d87445c90d8c988d1f0f4450b468b8f5e29f2343c0d114f90d0e1a189de8cf75fd44148f508b3b088c10f94968a87150c20c8223043e10743eb4543844608941dc8a1f0796285a071c0e3139113e600a870d0d9e4b4434887c710dd120649b88f3126a47148b292d9270a4a7a21cc60729b510de00a822328d510d6a968235008e3852217c2b5200910ae0c683e10b9a5b3a14bcb65166a300c89381dd870a2e9a08ecbb907962e4a01ac7ab2ae1009626e938a80432c3c2ce401ba016140421597b8802b0084343867b002a1d04aa596c11436009200ac01b002a00d2012c01b006a047400ac5450d1e00540128296823b047451c81dd144a28ac0108a3d0a5e2164c9e9447130e26a400d852f006a005421c80250d1e10dc57c85110e925a3214bcaf92469077608e8a3913c6008400d8035086a1a1c33d873d03ba22ec5128297147a28ac52282ed0e4a4c14874854b028e28a4bb28e5a852f047401081dd117619ec343873d1472278c00d8035147a28ac5248a450a5e1c94982883b217e152c17e8a29142a174c6b2838f143907764e9801a823b2a3400d402189f2006e00d8a3913b6008450c8035246615344598a29145614b4539401b804227dc14b84810036279c3618a2f13b9006e14b8a2509020a5c32581dd002a006c0108a19014227dc361811d145e084cb288a4e823b27dc2ea842f09025aac361898d11ce008450c829703ba28bc01a8439086e2d0406d864b002a006c05084350426293c03a85370a8648f408e8df114a21eac25e8df6890310bc2408625004228644fb8aaf13e601d451792f914b91206217864b03ba005400d8021143202844fb8297006a1a2c347867b11364c4c9dc885111822c2ca4584812ca228a2240c9e707922792217c021006a10bc24089f32fa227c2240c42f0c96008424081dd002a006c50c80a113ee00d421a89e127665f444538d0718be2aba4f0c1dd002a006c0108a19014227dc14b868b0d1e19ec5608aad11364ee4b2888c129162c2a240c035086a10dc8989445158110be0108035086a10bc8988a44885f10bc2c0993c885f192c0ee80150036008450c80a113ee10d450889e913e227ac56f89ed087a229c0b48e4713c212041cd842e942328ac5088021144228bc5294a2193ee192c0ee80150036008450c80a1052e10d45108075087a37c45178212944300845148a19806a10d46774a1193ee0a5c51286c38baa0f94bb08cd5139a21f43a486c31182144c06d8d750ca927de0ee89f6940311e472049ef82d206922bdc83b25a9008614b81dd002a009401089ef0af6033c0be8a01042a28645088e711e824bdc1518f3e943327dc4ed89ef002a006c04f83152ca62852508c1dd13ee009400d8015004215ecaae816907362862500c0150042033c343867b2df21d0450896c104f60c52328c2b7203515ee343867b086a4ecc39f829713de077400a8021019e64bca6582151afe3ec497b98ac852f280400a8021019e10e4343857b004a19ec00d82970ca2583c50d8a211b5e1d04b604a218d0e19ecb854a1193b628f4b218a2a8ca3005433d843314021a1c33d82970ca21cfc00a8741142215ec21c8daf0042033c212934494232804343867b0ca21cfc00a88ab0042033c1cb823d2d31194600a8021019e19ec3284297802a0084067867b14220a5c328ce15060a194214bca111402005401080cf03ba10d4343868b004a19ec39f874127665be431b800b02fa083414b830504720e5c54883ef14412a4601a8645086a634c43098bb286d28861c5884b27110a5e00a867b072e08f414b4a119402005401080cf03ba00d432284390d0e15ec012867b00362d3cb0792f71436284439f87411156212c31b842d2df2327250dc0150cf610ca508c0150042033cb604a01802a008406781dd006a1a1c33d8543061a1d9c51786c30a9a0834c55832b072e1d1411e8a008ca308e4b6041dd874207743288a2507a62912328c39d143107760ee8927144228e442c80350c8a343400a80250042006c4ed8a1b144a2844c9e83e128b2) (q (ReplayFast.packedGroup 6 0x17439c8637087248fe439835d1e0d307631b916d047210e460e521b8c6e1ce42ae831122da13ac21c962f10e5017618780f30aba087c91f81ff29fe05440a9805d0aba03cc91a821f243607bc8b6954500a948fe87a855d01e648d410f81d308064c74720405d80ba344a90dc55d02a2032c90d523d8dfe1ef291ac0470082053a90dd4ff22ad47ee04d9176a3bb1b6434851dba63e139a87aca9f175a0f3c5e54e7b8c92638c601c21f004e344c6014c4d8c2e181c0238c03809e13a2556c21f155a47ec9934b4986b60d449934a9f87aa24e61e38bba8f3f1e7c1724931927a1d1214fd0871dd20a7c8164899989a2d221ddc94b08c20eea15cc0e307420ae46008297153d0ae607182b9072e2e4a15cc0e3023a300c59a838b174e449c4988b65177222aca568ae3073e486a14bc39701c5077606c82ea81c72f24601889923e2476c14b8bb9073a2cd42ea80e305720772071c5d50c4218945fa8c01244e05941c28ba701c64afa14bcc0323ba2e9c44c8ae323b647c473d8939166a0a5c0548bf512b20e6c5be49398b222fd431089389cf7300c404889915c639ec8ed91f1180260b487a523187fa57b28eec38523b539ee1ef83e307ca2ee45d3922b16c924e62e6945731f22d9244cce7b174e2264601864b020e24e41ef83e517722d9493e9184927348c449a8939238a47b48ee9911180148c620b82fb071e2df273dd1db1806226473d90f5873a2cd273dc3e3101260b460091dd131a24ec17a841691332fec44c92470b1b22a42c6489997f6300c5fa83d5180239ec5d3923d17724ea41e2923517262cd42e888989cf739ec1c290f49cf70f546008c0324622a8473d523197ea48c459a523d9542476a918c5d123b62266550838507362ee45d3889916f91a4ea9486930376082a90ac63f1012062c90a92308b1b271431692270fe24ecc8f1886d009a212426a858d2831343e3f88d0f276547c65fd8ae3247a48fc6018ae3166a47c4923c3d5180147c62f1863111526424c01862b16ca2f5c5f191f117262a841c2943d177147c61e291f117725ec45fa523f823a2f2291ecbfb023a2f24c368c01073a588291acb6523924ad208ecbfb023a0e5c6008a9f87ae2e4a08ec0ed15c6300c92d88b10c622cd41cb8b93023a2a7c90b8b650fa6486c1c38ba728622a3c5fa521b883a2df417882292edd04761cb811ca4330c1420e492b92560f8ca664e7b87422e4c1e88bc88567164c73d42ada9da033c4c780b3077d0aae15682b3055547268e483a1179147268e48c0316ca104c4498e5518022274b1196bca39347245b2839d0826483487a51dfac6a009a8e4c87708262d940fe88bb16ca47241e883991725477688b97c52f062fd45f1979717ad47260fc8ae303fa2fec5be91c923b70f445c951c98b220e145fa8ba7222e0f8c8e451c7805e0a6414e8d3ea373508c0598500a2f304e40d75171a5fe177a8a5c35b06ba164a1b7c36f1ee541ae15782b11de931ceb5496851ef246ac6394fa3989646da75bc0c3083a22acab84dc59d0a0ac47474b4b96963b2414c8eb696970abc151906a967b3e8c15782991b892b165628b3d00ee2d2a85ace2b05463742836cdd11dd23acc55c8efaa06b3a5415d8fe8897f131c25f4fa39b8e0a8c70f4f9b854a41b2515cf9b145642d27cdc2990562423a73dc5950015334e7f398c31e8d165666982af05623b9c77f85831cf510768b698cd232a1074a96953522e110768ca83511f36165411c91dd0d6610748a54595b19a45b48ca85951f36002c1a88859008e45c47d183ef24d6485c213842928e650dc25a82af1f6a3eacc528f409f473e6c1a89195237240d27cdd8cd22da46542ca9179001e011c8b884c7001639cc2128f3fa86e0a8c7cd8f3f0b063e8a739ce731d5d46e6c66916d232a165421384291d5e002cb5c9436a2e316544368427085245c28bcd8cd22da46542ca823923ba19dc35984270852169c6829171801650dc1578cd3abd20aec6694e73ad7239cc669514ba4d644ca51ed16d2a5a54d451e40e7819a039a8a4c2d504ee1eea351c6a32ac90f0e38c8690802b00541e14cab802a32aa8a0c0152c31448e00a9140834f00540d3507b802a569a0b8c01502e1016e00a805aa0e70054b0044a3802a128a837c01529f1416e00a9316910f00544435019802a4b2a809c015256d401600a95209f4b0054a434f0d802a494a782c0152931390600a949291f3005447c471f802a1c7a6f8c01522e136ee00a92ea88a70054229486b802a21aa122c0150489243600a890c968700545a14d7f802a4b0a6bac01526b1359600a905a835700540d5419f802a067a689c01522f1343600a91b89a0f00547864cdf802a4c4266ac015243132d600a8d1281ff005407f4431802a10c2409c0151025213e00a884e902b005440a4cb1802a4b12657c01529cd32b600a943a993b00548ef4c99802a5a4264bc015267d321600a988c831f00540c74abf802a2afa4d0c0151341231e00a88c698cf0054c194abb802a2aea043c015010d1bce00a86f298bf0054bd24c3b802a4ffa540c01515012d0600a923e96330054b954b15802a5b5253fc01514fd2c4e00a8cde961f00549ca498f802a263a073c01501cd119e00a8466960700549e64b01802a4b42560c01523b52abe00a9268932700544c94aad802a) (ReplayFast.packedGroup 6 0x501a4dfc72f203124363898744877720240c689c70776272246fc5d52635236e88b8b8e907b17342ea8b468f1b3b7473481091d9d1d3635698370df6385235ec6bd213e0a6483e46bd85623e6a0d3c1a70529161606580cd1a0a069e0e98e4081cf44845e340e197fa5b0c5e3405d81c201740d38749107a039c1ea8ca6834f017415c858514be039c0d38bc70d7a14d42918bbf23c22f0a35ec0e101ce161452f81a7178e18945e6805d0572087c35e8b9b10124e4c4e691ed0c9a36aca238bbf16521f7c2ef46bd8b0a297c02e80e70572069c5e38bcd01c2189435e90fb043e067c1c78bbf16e2466436e90f28d7b15142ab8bc3177e19344c0898512be47149668a77173627ec1c78b290e962dc227cc3df07c62e945db429b8d66265a0d3c3d501c3017415c858514be039c0708bfd180a2f2c0d386090c662fdc14d86731752445c40483e32ca9069e070805d180a0ae40d3829b8e921d3cb5a41a78536161452f80e100ba039c5e582b905ee069cb5f86bd0e9a13e498e90f48e9b017415c858501c2039c5e582f7180a013c27584ef0c322a7c339986108062ea40a483e3214113e610f8c97047a13e411c46bd8cea19dc94786ad0d721dc45ec84eb2182051c72e429b8b0a297c070805d01ce2f2c15c821f0196033417b8c97034e0a6c35e86750cee1ae446d87708d7b1becafe84f9873228d487a429ba182456c09e8dad153d069e32486b3132e1cfc6dc918f03a62a7a070c58514be161431b80e1147a1e346b18047060e234a070c05d05720a6c17b874d0f1a18dc2c284f9121a1acc35e88d3019a069c26e83c701c22eca35ec5850f1a243435987210c6e13e402e82b905360bdc3a6821f078e2ef43f9886f14662c0435e88df175e26fc3108bb52a2627ae1838238937f3fdc1cd8b6e91bf041c0ed855723ee47f46268bb5176608e4291977504a209a484688df20c1243631b821f10e221b46ac8491121a2336af880cb019a325a3a6c29b0f1a18dc2c2874d09f244823a6d5bb0537039c14d8bc689f3212c0e98aa706b221ba1ffc1d3154e0efc1ff9590853723343c6863701ce161402e931f147a0a6c0668d6285372e1c15c8e4b194e2f0c29183a3276656bc0bf8e7d1eda3d6c153855705362ccc3c541a78e9a16c425491fd0a8a03c410f80cb034e344c5569176834f18dc10f854501ea5ce4254874d01e2236c27c85b1034e39ea4a8ce4b2c16236a466c78d01ce161402e821f0fe60e74490886d1652294c359839b22da2dc4b0595ef222a577485a478d81e618dc2c2878d119a212c4248d05097e003c486927110d9243630b863710c21ffc27798df22ed23362c2863701e61e3432488712ad221bc3998359104e341426380d9001e08e41838cf7055e364a413c1d30806530a3c6cd63001e12fc42581d3080621bc4f583bc81cf087c07344e989d613a435984ab0e7d161610f858501cf07fc1fb907b0616039c5424585a4a6011c02085850402156caaa458580ba49a492982b9119a013c9d980471c96366c3c685850bbe2f1c5e68bc3177e511c36e898116e2257c8e28a77071e2e6a2c2c78d00ba49a4929804f008e392c9d988cd00960ae45998d9b043e004448682f7104e16144df8951130226344af91c5127627bc5ff819d06a2105c1ec8b4d03a6530a5ffcbff16e62f6c5e989591a670e145ce4bff8dba2ddc5c084630e9e4cbcca5906501b64dec5b749efa99e2caa486c5eb121926fe1e8858997121b745b54585809e011c725805d05720e8c116858507a22e3a2c2cd9b0b0a16243a783d1171916261e88b968b0b511c4c288f3130645144c0895f0c6e1e2c39084ef275a129443987d30b1216144df96ed165526fe706847d165e27bc5c6482780ba494c15c878d119a2f5436e8b7b045a56ea3c6c05d24d2494c02780471c964ecc466804b05722ccc6cd8011043e1e3441382f7178d209e02780471c96017415c88271666366c31b82f70bbe2efc653944708c64f644df482785ee2f0a3c6d2690c6e0ae49d98e4b0f1e1e343909283275a21cc3e987f3104e24345ff874f171a2cbc8d68be897ff2e5c59c91ad17f12cce6cd89a512be47145998bc717fe2fac5ea994b08c65fb46998bb701b62e969378ba4966726b48f689a512be511c5fc8be917a61d3c32685ed1c1925466cd822d073a25445989447166525466cd925b1b362fac5ea8b7b250625426cdcd9b17d6147c5ea4d9b8a6a148c5e84a258f1e55dc32a48cd80ba49a4929804f2766011c72580410022003c0068637043e155c8ac8c4d144a39ec24e87210d66129436d86eb0e06622c529823708c20ae47528d9b078e44845d98bbd0a461d3c466528397fe1d3c5f5525380ba494c934527187365512934c0d31175497e41488729b370ae42ef8bad178e2f345e186211b35496e9558654a4a71e1410f921b24b6523c31b9252a4b718dc3f9925390e6489421c93ad025604fc0659235992e07ba90dc6b323f7522478fc39b04711e1698f8783873645b23bcc7851e3e1e0c3bc4aa599aa2a9260cc2d91c290176079855d00ba1ce490d8c19029e5b148ce931f22da49b48fd4c1980ba486c10f855d0e7203cc91a8c1d24a61ae460c884716021ba48c693d498330174929931f0aba1ce4079921b246a3074268821f095a325c31b8e7b24da30648bb52538aba))) (q (q (ReplayFast.packedGroup 6 0x489c5fe45ef98ca4bca2e5c59910f617e42f7887f267a17542e881a310ee52fc5ae8be90b962f542a58b628b971d242ea85d10b96068c053972f1966123c72f85930fe22ff272fcadf2ba62f7a659cb63014d2fa66599227196d2d8e3a48b6322764a0a5aec74916ba029c5f4934d16ce44ec5f74be9891e151c6758be896bb397c5ad990916b9397e2b0934d16bb2d9c43a8bee8b9f06241f28417123e24d449b85fd238a23ccc4a887a824326440b4810f1cbe3d24919810f179e2f7c2e78463132214840b48107200a2f9495a8b5d07ca03742fb932b173e238c090838f28a940161e9839d17153d260b485e51322043c9198e5f17ba153447083d517c9397e919810701aa104c0628ed907aa0f1cb65831b256a1a0c6edc63132011a363468dda8bef06342fb4d6f901e5242664c5dd1add0056111801482e333240b84d9f8a3e55ea4adc04712b516fe1c885be9acb54e47b94d0f8f9e397a1e1c223078533261ce8542965f08943e5869093eb211444a9383253125c61878f4892b70ceca914887910e40122dfc2752a3909161838244890716fc6b241238a3e048a0bac57f02e90c6ea1f8bb485f75a4c9ee93f51d3505a60878991116648cc0b48b31165a27d45958483166e2cb44b6839b2b0105a60878991116648cc0b482fb12da0e3c184895b00ea14b421f8e3721662e8c18d98fe92db041c92980a701aa56924adc991020e22cc209838f06122e747db83e325aa082c850884308062eba17dc2f5132105a64c889530bc6043c4599233179e2f7c5ee84630bae15cc4ad82fb16ea0e3c1cd8b9f171605a490a495b979e01d42908107087e2e7c408838f014e2dd47288e370f5e1ed472d883701aa0e1415d953b1e35254e4c881071166104c67f862704150b7e9e090e101865a4c16f46278a9a040c96142dfa7ba29f2087c3d511664964a54855f252226449198be517ee189c5f7851b05be60d459b85d1021e43541ef83e3082a42cc5dd8ba92a020b04937410f83da3cdc204840317522eeca09818b257e4b544e4810f25ad0b7e5f78b6707ca037486a8f37059642cc16f82fb0e022dfa313c8b3257913062f1923311c21fcc974886d01aa1ebc2ce44838b9e10f42f1852d2466190c31888e12c9e249c974854d0fa61f8c3f791a9129625c4407895309825b942418b2f08c206fc66481c2898301dc2608b2f07462dda260c97112b625b44af843d0c4e130408491ca9323264497f855f15b227649198adb11664c445618d9f15ca343cb2792e915be1fcc21e8ad102fe56ca6cfc99125fe157c56c93111586175c2a68add08c6367c56f857307a64e74568838515a5367e4c893111586104c97f855f15b2153456e88b32376367c56983852b09367e2eb846307c64e741e48d9f08062b52988c99125fe153456e855f15b2118c4599233073a0e445688ad326220f4c572531195b24ad46878acd15be06342e785f6a5ff26449a68ae510760f4c568838507362b4c56782ef25a94be61c88ad293772b941ce9584932322cc209923331d6159490389c5269a26441ea89baa5ef0f245d74515887a14524ddc30f17de26ec37e945f0f82332c386874493772f944dd8bd92d961452975c6b30d5a1ee2974c5e323c621b494592d1908e32c24a5ccb1160221c22fac5f5236517de4a585f70bea4fba4a5c63f1012252ca1650078c0e401a965cedd1c294b1633e821f0d121d1428052c38ece0a3a95bc3d515c94a7e90790f4a51f01240674bab97563802934c02f05320a946c6526185b207da929c1072b6947f670a946d0a01427e84f916aa35b0f545ca5197a92e1eb453e4f659eca38ba8acc291004d45160368026a24359f487a50fba21e51b286dd1912a6a54b42754afd8d9a5812563cafd158d397e1db94249b170b643de4d499b1634fc1588d489b170aa415b8d8c9983397c42d8e5a8f1b33047d68f0f021e37ca089c78d0002362c08950c997822efc56b97db16e1190633286410cd5376e56088528227044c6ed4edd8a9a1d9c76e88b3051d427e19083889b2b2b5c5e08bbf16e201dc6ca501f96ce30145f28b7f2d962f6457283e50a5a01dc9af4db98f1a00140898db91bb53e6ea0e8a94989b3e6c856478d8f1a313280cd01905620adc70050199c6a0aa47054f9b856e40427b6cc310a5a30ca58cc4a90e6e2c6276ec54d0ece0b0476e4f67855240a27b2c2a91c093d6e15490269e8b3d1415796849e8b5a1415a8f789dbb22cc9a692330f7e1f0438986a70e8939ee6f58def04a637a2734c3c916fd1c2e77682b11d9d0a3e287850d0b62516a056c70b015a0a3a6dec98f0781362e6dc8edd000133166628cc30c3936266c48d8b0c390df62d9837c9b733b746de43c38d8e0f0a28ac51521c136ae85d8b85078e2e1a69dcd3b0c6a411a6acce8b056a3e024d8c9b111c645944af93a6814b11dc0524c9d97be2b7c298851b1965204e44d88128227044c0868dc68f1b04443c64c4d9cd2046ca99434fa0363d7c1a790c291ef0c6447b4bff89b2465a5d2c34f1e89297e52f82e6955b08447c5434386862ab25a3c57f004d2ab680f8aad21912cce86d9025069e3d9a1a2cfbb068a3f72556c34f1ec92a46548977c950b14bc2918bdc94ef3e1c7bf8f091bd212347c04a5f86ee0b924fdc8192d2a327493049efa31e1ac43a249c7901a) (ReplayFast.packedGroup 6 0x2e32069c07f16a62e5c1f2841301a62e4491989911716041c07193c525a62e32071c991021e2e249198b8b0a5a01fc5a988b307ca2e542d48b8d1dba15344e28b8f1a720b7a069cb9700fe034c5918b5307ca150c0718981222e2e3c0b880f101b60aac55a8b9485575aacc88859b26a105c688b8b8f0e921d9c3b08b8d03722e54312883b2b1221e45c48171171506e62a18ab481e3038c4c080d3164603c4155807f222e2e3c5a985432d565e842e98b8924ee2e34bcf851715a21f7c5c540f180fe038c4c09117171e2d4c2a1886b172a5aacbd085d30a262e2493b86fd171a1f04bcf830f15a1038e03f8b5311f60f949c0945d313a2e0c06d87492d2e29a45b540d381a6229c8d640d380fe2d4c0d180d31722449c5c1841307ca48c2069c07f082622cc8dd816880ff038c5c180d3172601fc4598b9103722e5c40483e301e22c8cc1682ab914e2e520dcc0d31726226c03fc4131b5606e45c8854301a62e4c03f8ab5171e03c45919117131a24ec4c189331302471493180e31706062c97e85cd0ae618ec79493a117162e5c40483e32f8e46cc43f8973082e0ac4420875509e60abca0040f181e263e40b3c3c7170901fe0dc8b9101e2034c5c980e31706150c5ca862505562c8c03f922f01e6059cc3485130ac62e5c1ec8b85171220242e994dc8557034c5c980e317060f24baa8b8513024e848e28c0f172d06e607880d331d62e4a078d1ad15a206e45c8843f1716034c5c980e31706104c96387390c6e2e5c07883e3170a100c413913310962754c32959123120b0478982aa887f0bd40698b9301c62e0cbe283d5131a2e5449d928d223a2e5a0dccad105ea034c5c992331716035406281b906123b641ea88ad172906e60698b9324662e2c0dc967d24162e5c459810f12d906e62098daa81e3038c5c192bf139a47b442180d31726150c65497c52f06445c5918b8b171237c45c740d381c62e0c20980f11646034c5c885d5033e19544c6893b03722b4410a8301082e0f6c1f18b85248a2e5a0dcc41301e22c8c0698b9101c62e0c2ea819f0caa263449d8987135203cc0dc8b8b05ee56e420b874907c636ac4ae8b96837303c459180d31722038c5c185d5033e19544c091c503722e340f88b970632103c940880d172a2244124c749100d07c640493c2837303c459180d31722038c5c185d5033e19544c091c50a8a12a4bb49319172e4afc5c2419f8a5e14ec29a85231716067c56840d38372144c0718b8303e20924568887501a62e3428c8b8a84930c0421f41f18bc6144cc25991f04022e2c2998ad0837306e45c6887515a20c0407880e316462e0c12481f11712151c21fc89d269a2e5c2bd8b9484930c045918b830492151c5c4843f2cde2e5c1ec8da68493104c59190b3074a0a2414395d51ca201d45c441f1860210fc44e8b968373038c5c181b915a2640c5cb91ad0632150c31888972f9221c4357845283736424c838d7c833f2e249208b8c81e3038c5c1819f170a06e45cb92bf1396273447289a923da07c45c680f115a209245c881fd0792249c5ca42498a765f14bc1947717164d9c5c440f1832207e443a960d172203c45c441f183722e5c3a7819f170a038c5c192bf139a47b442181f1172235f443c8a65222e2e2c5c49797171d07c60fe8927033e35f20dcc19f081e4a046be419f81c62e0cc3498f90806339c90580db15a22e345c89361225a2e5a071c0e31726123c5cb81b9033e2b441808391164649bc06d9593071e2e345b585272ab659da0dcc1b9082607c40cf927d03e207f45918b85172e210c1ef80e31726067c56883010812067412481f70c2a247420b874f126a24dc5c691c511e620441c792ed10f64efcc4b4249970a2e5c42183df01c62e4c0cf8ad10602040c5c6874f123907c60cf8ad101c62e4c204819d230a07d45c280db02062e3429381f1172e0f7cc9f874f2fda272c4c0896509fe4cbca6285ed17122e2ca3b92a5172107c60ce840903e2186c8c28b8503ea038c5c9819f15a20c049d596fd05b65b247d4419fb12609245cb922b170a210c1ef80e3172610240ce820103f22e4459185d501e607dc30a819f130226148e292cd329621f443d8b8d0e9220142d292ed29ee0e3c5c485890a2612145b5419f8a862994a8d819e891f49cc0dc4249a45606e647b8413112628b2071c0e3272e2e5a071c40901c62e440879233116626445c48b8b0aea041c59181690d3e296c03a95a481c70674209864b0722038c51a8b8481c706e45c68391091e2b442a180e30a2e14740cfcb8b033e2e22071c84307be06e45c68391091e2b4459185d50c9610240ed8543082619544c08983130a471449988f310fa168c43d87490b3e03cc1878673039e0e3c17481c716d609249fe80e312e22e2a247cb230baa192c20981070a4a085432a9185130226145c291c511e60f7c42185a3252e56a20dcc409091e2e5c2cc81b917211666459857512a5123e18c8763275506e60ce84090372192c20983912dfd06e607a81f7224a07440dc41ad8c4660aa087c8b322ce043a078d4170a865e0c8e08ad1171603d42a284a903de53fc0788d6b004d038e03781a502ca09440d18877035a4b242cc85d10baa4cf42e585f901c6029c083899123e1038e071810f17e9038e43b841319d6123c4e288b301c517e62ea85d117e6)) (q (ReplayFast.packedGroup 6 0xcac0078735086622bc2b48e87861a55c26b5cd6b0ad23a1c3d787ab11a53a1e743839f0d6657bc6b585691d4e0c4c0aa4ea7861a62aa751cea3179e14dc56d4ea38a6214a456c4e878ad24e2a4f1c9e305460a747534d6b8e8615a49c58b07873e10722b4c56903c630f42b480d503c604e444ccd470fad15a62b48f55113203546a386af0e8a1c4c1898d38913315a47aa941b1a8e0e8486b838b072e48146b54569873e22643a180d5160e04fc7438cbd0ad13a1e44c8d4701aa2c1c736c13f11012c1e44c8d4701aa39b45838e87085a20fc3eb81270e26142ca8887409d0f10a49a44b079cda22643a188ab160d39b644c8d47083632f44404b078e864a046518d471a12035421681270fae1c4c8d587410ee2212c35782e910de2c1c1274e5f861a1d0a5d5c185066e3d42458c8b911621d0a517cbab055228ba6f8cd4f0552364a6f6c3732b9135ae92481849aa30d8c7a881849a7330f43eb4a2f945e380269bc02f05323612677c8350b920dd4a824cb3a912476a654c2af05323ae2126c24d0db131ceab68c538f0e1dec6294c5798a2463c904874110be46da629d077053a405a61ec397084e30f2628c86709ca1d0a61ec4290d3d309e45a838b115650bc19a4c2590960ab2611cd31056e345a607d023056a3b7a603c09d08b92fa63c0877b10852e3e23f847b1dc92e2e70c82a51c212e2672982a51c492b4656894e1170f149c5f54b639f8e0aec7434b5d8a2623048a884b8967744bc9794b239646147c29a8c569647314c2918c5095a353845704a77af9a0ad4a1b4a75883a518a534cf9d053a3e0252dcf83056a3a32516d12f013d25c67c082b71fb124debeb861c923b16ec2db857f2289236e79282b711b523de47b82a5056e400a47bd08b053a40c2472cdff054a382a46dce6d1e49228e77682a32115226618580d4910f035406784e50162443c43fc85f241121ee359964c9083210475f82bb211d210615282a31de910be21782a310810826104949f01d921e60628ae490eb424c14e903e90873bf415a903e90830a74751483f8e861c4451986af0e81201e03c8cc0900b29f4280831301a91a2e34594968fe31c4c35987448ec70e7c8ca475985323b423aac2a51e011b2eaaf8ec68b4b18bc2f1987324460c52217c42f1d7d15ee3898b4e830b13fc2bd9233030a041c36585a5073e03542f18e9b263e54ecb8182b28d9713fc18684ff0af60614083923301aa22e4b1495708d3f169c34f82af05520a647bb94e51d051a7e7cb82a3053a3a14a728f788bf308d411b80112ccd17b61528fee8a1314243eb45a5861a13fa2cdc29d20fd16662cc82a5053a408a2ccd001056e41f22bdc57b074213fa2c4c4dd01a915ee27f839f0b1215ec27f830d030a16642f682f10b3617e47a28e852a5a16922fcc599187a06122cdc18509fe16242cc857b0bda0bc41868107018654d42cd820d18e5166e27f8599030a041c2cd820d297117b66128c23180e309c59d45cbad463b622d4ca771f09169615d8fb08b475ee4c5d8c730f5a277a2cfcded053a37a22ccc59909fe166cb0145998b320e7c27f459b916a13fa2ccc4ff116a13fc0fd8589030a16642cd94d517222c8c5b58b832ce62e522cdcb9109fe16642cd81fb0b1206140838b2316d62e0c2ea98d711e62614b558b950e720c34785459b8b1213fc20e931f2a6a08dca9682350cf24eb4008833529b213ca2ccc4ff03f6166221ac435292d16662c4818517222e2c5918b6b15522e0a2c4c38b09fd15eeb0884fe8aeb33bc37e85490bce45cc0218ab511065bc2019c8b30a9a27142f192331a6e567437e846922e633bca8c9325050e4f740198e9a89ff01ac5c3418580d62e1c56884ff114606146ce81ff07422e441c58899164618942ea856796a62e5ca2b8b828a131244a7288d289ff2b4445a8d9d297213cea848b94894b35042618e9a891f21bc968886c890b0f8c97a44578d9646ca21fcfe9056e3e2a16fd2fb0eb22c62155ca8929ea14020b8c5e328a5059e989861711361d8c8e685092a22221a03fc56322f901ae035807f120e2e4a03fc06b00fe2e440b38b952f92150c581416780d6216403f8b9108266094516407f80d620341e38b8502ce01ac03f87490ede201c5c6416794ea2e5203fc07f02cd03c618c808b913a4f8a03fd78f00d701fc5a98b9700d62e4c07881711712174c29a8a65107e022c4c087490e9e2e149c0945d171a2e0c06d82ab2e7a2e2c17b8729144a159c2c442ab80fe03c45a98b9700d62e4c47d83e52db62b420b8c07f01e201ac5c98b9716a605c4568979f171a11a4155898113065174c4e893301b61d2489f85111716129431195d285570f94a3f417181e205c44c088db00d62e4c0788171130206b45c59797235905c603f806b17262e5c5a9945d2f02627406d92ad171903c68d680e3972201ac5c98b9700fe2d4c0718b8d31ea1d3c5689781134a178c454934d0c56144cb468b8a81c72e440358b9300fe2d4c5cb83e501c62b4418080f1170a354493f40f1909601ac03f8b530c622e5c20985e3124e22a42c6820b2d16514c8f18b8f17120e445c587d31706115c8d440e39722034e2a7934c80d72e5c03f8b530a86034c5c281cd00d62e44a1590530c422e5455a8b8e80d701fc5a984132466264408780e31716041c5c493c500d6) (ReplayFast.packedGroup 6 0x2fdc5e9880716f11b3e16c8cac88370e6c14182890dda1be46d3850105b223e2198ca9b2f9217fc260889d101a178c32386cf0f36106c1cd82830dda1be41c78cad11f2246c58998250afa480c1988cef003211d416c94531009246e38c870d0a01201667e850088371e6c3678a9b08364cec4fa441b8f361b3c54d89f50f361b3c54d84c1113a181c309861b10a2201430397ad0836246a4fac4c1113a222c045910b233226e616c8500900b2c2c88591991d3658b4280479b9536130444e828913ae181cbd6842506291bde57493b718591b3e54d85ff113a317c4eb84c115361bdc37585ff113a32b447c82d90e06178cbe4913519fa140470a868794aa0d4499445ff898222742f1821f0446150c2ff91350d9e33f453e85010d0e04f4a5746cf8fe65f22343c223043e004c00f8cfd0d0d17fe2a185ff0d9e609488846cf872e150a301caed181a037462044c1920e48cc4dc879b09821b3cbe486028f37088c10f832b10091b3e3f986ce8c071e6c30144c1898263ac4ec49b98bc627d41cb86cf8d9e1e6e44e880d0aca26e49a7476397862f042ef8515177d0f3e1e78ad48d9f64c430144c18d9e64c42608859020e203448393d70c0722742f187630c0634023b1c75d0eae2a543b1879b26aa32861ce820a8ec748cc3b18a9a952b1d5c919889d101a178cac5874494ab596c91b8a9a8983241c083889d09820e5c5e5476386ba2b0400f801304461a1a367c413113a178cbbc9931120e180e303839d25610ace2f1839f084a3a6c3b1916d319a0aca25ec55f084a29521d6c7190f750216042802684e30eb413d953506a212f4b0586130c0658bc43998cd0af2085c8bb86cf04e2002c87a46cf875a09ec02382390cee54d41a884bd1a0a0a9401744bd8c2a184c65f43ad84f60eb4a9685790afe1b3cb8784bc8d9f184c30186b72f8220a443844bd84f60eb4a9684bc875b09ec1ad835106ba12f436783ad005d1b3e3598239001e185430984c7057e0ef21d6c6150af2085c8bb8613051a0f042bc82a319da335c67a8ce90b060eb225ec579042e45dc69843ad875a2ed210bc4bd042e0a0c8b64217897a013c35c84330af24f742db85ad263e45b41cc8281152a085c25086cf0aa6085254ac5b70b5a155cb2e44bd99f20d6c25e49e793ce33cc1588ce493cf0abc15d8d8c897b33e41ae8ca1152a12f44f3802f05323642650c4bd197216dc2d68d1b093e04e406a4a95897a279c65c84771a5a34446c18a950072252446b926901aa582c0838ca104a2026c0958cc32b7a340a696c4bd13ce0a6401749e799724f7a25eccf9197211dc2db85ad1d86127c24d89e7097a36a46c08d2d0f4e55fc66e4d818af20abc2ef8d811d7536a667a82af1b2112f665c857913ce2f7c2d685b71d86127c356849b0f6a397c6d48cf5097a3b2c6db4e5f93ce33e42d685b71d86126c24f87b519720cec23b8e5f1a621ab47654e5f99ae33b4696874310b226d2696c5790c06184c4398cf310b62fda4f3c5ad0b6e3b0c24f86ad093632e472f89e70f6a3b7c6968cb90b5a16dc761849f0d5a126c72f89e70f6a3b4276fccf51da334c4765d175054600ba72fc2ed1cbd3b0e75c8d309cbf397c1578cf49d770f1c5da4eb98d66349a6c0c3a71b2234446c18a95127e467c18f83511b01397e4f382af1a5934c6309860310e6397c1388d31057633d272fc57922e134c613882bb1a5b335c2c18cec99f3060c2d685b7093e1c0c9164cb9994215542ab86110b6e180c2d68cf909de1acc65c849f1a4f0a04af74cb9997209fc18a842714ea00bc1518cf6997332e401786eb048133e6650855709ba33e4aff827f1a4d33e665084dd0aaa155c2db85ad093e33e4693d48124d133e602385b90b5a09f418a8427257133760178cb985460a646724979ad4225e45e54ca18b6e16b424d88b1850a1262367c5790b6e16b466c82bb05460abc698802f1a421acc6508d5f058232e467c81090d9e09fcaef46cf9972349c2db85ad1a5a127c23e8ad88ad70b04c344569853a337210ec56920020ad4458421b85461b3a10cc219043608748244569854622c2195c32b1cbe0cac2b4856b084e4864ab04eb78a5e14ec56d48f1855e23c2654cca92d3d3a9e7538eaa9d5b23c414c8eba9d3f3a7c76147598eb23afa195c56b065615a421488d29d4f0a647564e9f85323b52743c2991d861df475f4d9d99523b2a5aec6890e8922c675c829d1d3915ae2b487131d0e22c43a18745061a15aa502d39f098e02e4a2748b19b3a0cac7438e9f1466281445881ff040615a418682c116b93a7e38986af0e820c3438986af0e8a36765838d9d1d0f22ac45a8742940b28143a188b50e2628143a286b3065615a4a134a0586560e7c2128eb690f321e45f248b1940a0cac74f88b10ad23a1c38986b3160e1d1274fc8b10ad255fca134d9d8ad255c26cccce505523372502c32b1b3228125aec2c3146e2d747794d998e263664359832b0ad236743a18313116a55c26cec6b31156509a6ccc7411b3a1d126b5c2b5202115ae3599570865735ac389832b0e8a1acc2b48f451cbe0cae6b5832b1d4e15a4abf8ed1085a15ac160883f05860c2c74f456b858220fc6cc924301da15ac2d882c30a213b4615f95709d4f35ac195957f0ad2109c7a24e9f96ba28dc6ac48af85523a7a195cd6b0e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412c12a8e2492f3098c12b8e1092df42441318e2a921b089c15e82152b45122615b829d061e0c2405385e70dfa12243cb8061121a088c15e871319aa25b641b961515812436113956080c317bc271806089131ee41619096836f0ad415b8227061e0c243d687b311f2029c42a85e7036e095c6ad8eb110422cea0dbc0a7251236c44108061036e122247cc2b711f20af483188fd84c6095c70c48f9856e0a741138a4f04c6389a42ac2bd04e635121aac56b11f20d52403d233061e0c245ba896d159d0d56186830916e215ac40385e3246615d4187830d073a0d543d785590e8a1c4c9a7820b12f243d21aac39d1166178c919830f061a0c2414e82b7056a0d5456380a71b9e389c2ff82bd0f6a386412b8e528aeb15ac187830d061215d491988b3100e2b241aa885522da57f4af788fd073a2b1c1ae8351121a33045828c87018a32046e4490da4661ebc3a2871313ad2156184830d061e0d5440392331372215415d82a3073a2b1c0538e0b121a37fa42ac30f061a0c241ce8355158e029c6e04355873a201c45985e3061e0c344b792590c0e182487a820b199e607c2018355064e21549458690937348cc4dc4aed8abe5aca564c5750ad623e61ea88070116301440388b324660c244c8810f17ca0e744b6480791664d343d78d8e8aeb15ac2ba82ed0612284c44783c707aa2db45bd8b6f16fe4a6c435839d1702495c24245ed8f5a1ecc2f687b715921e8447c86cf1e320a9427a81111fde0afc40345ed85820b1c52786cf04ba17b2564c8f7057a392247ccd25207e0af41529008900f1e74187830d0612201c10988f8900f53dcb638ac90b8a5b723cec2c90f3a201a575c3c7158d2ba63899560958b0afc16096c68aeb15ac187830d061215d410f916d2bfa57bc11c804b073a085418f87f3114e451c55a835110da488417187a90f2e1ebc658849d1ade432415e83c7154e3cfc5da431f861e0c341ce8215061245b419d90f5074e0d441ae8ac51faa3d347e08fed26de1a843e29181063d2b161a8830d21ea4b94184916d061e1edc3d687b3106613acc56849d22960afc864952707aa407a2bac575073a0c3ca76830d061208549798f8b1bd21eb43d988f9af723e0c15e888984ba3dd22bac30f061a0e7410a888913c915ae187830d0612061411b83a50aea2a641148a9b07a2284485d8ad7178e3ca406a8bc111f21ebc4fa856b14f92a6e0c2830f061a48cc45980d515362b5c5e080c51d4228446ed90ba95370f440c24a9987a2223e186830916e116662cc90211efa0af40df8ff304ba380a441c30f061a0c2461c8aeb0a4a14dc4478c352e6230c22bac513061a06142a1830f07a20f2c54a934d178e2b5c45385310a4a220c641857518f1220e8df888318d92a561868a1094ab0a4c87a4a3d981e0aec15b8e9c93ff100c87a49f584225aea4f2c2152d75275e9a7900721e927067b68aea93730c3c06a499b808e30724ccd16d09d525e620195009283029c563800491ff31e462448f9818a14c475048d5a07a3ff412e8e0e913b3d8c29b9744911f53c461c488d9ea631a2445c21127f122263d68f8a909f18dc51e87b721b5201e4bf879705861e6e527879b04c6095c5c5479b8d9e17b412e88e48d9f3fe481c825d1c1500ae23e89991336250446a97b5018a00aa2ffc66d027a0352260c0b3057e223489b97d688a715943e1441b858629f21fcc0470865082626e957081e3399c14c8e6481170fe40458209063a17fc44e89d70c0e0c64bd687f708a61302045c31d0bfe03c4303808b0f362274078841b0c0e022c44586cf1831201608986591cc11b3e078862d08361a1c18e86cf2f2a181c30483f9041252041e0876392f213fa367c41b01e2181c045889d1372222a078c41b063a17fc44e80f10a021b3c3b1879b8fce1fdc47f476385b2369a37bcc5915ea59d460946cfaf5a22741fc8209101a223c045840f09811b26b3c86d88983328418c40f1863a0d74078831d113a0d7435b97ad08360fe410485ff0d923854b2d83a309811b2635b94a68aef1bdc56244c188a6082a20dc89d0bc62034ac5831d0bfe130458189e48663366415782b51a7d082644e841b0aee08241984577913a0c743fc940c8663178c260889d0c561b2467e841b06623a6c28085770c0e222c16c808a8aef22742f197ad027e1992198c89d063a17fc35b884f06620b64045835d06310cc618e889d0bc6130431586c919fa106c70a835d113a0c640458749304a15dc36485e30c56130436785611afa0cc2367c89d063a596c2f1862b27ba60942bb86c9309604dc8b08d7d0ec51b2618e85ff16051a1e3188d68883722742f1868708361992343c89d0292106cbd64331977e2f045e58bc90bbe27045e1431d913a0c74198841b8c0e275a198c31d066222742f18f152f590c7644e85ff15360cc42f184c12f9218ac67e841b101a191c34397bd011622243038c5f26760c64bd6866530b64c0c0a2813f0a9e0c7474d86ad2c9a1c1436481870d9e2efc5e48b2916e2048c5e146cf8d9e2ee437cc3c918011b3e36786f90f362dbc5d7812317651e6e4ff82fd1cd11b3eb5b8b368d0f22742ff8a9b0662178c26097c90c5633f420d86cf0a02385435686868d9f2a6c44e85ff0f361ab4367479b8bc6130444e97c9066218ac67e8e9b05b22a64a58888a8df3) (q (ReplayFast.packedGroup 6 0x27843d4836a88b348cc53e87970f5e355c1478dd688370ab4919830f061a106c22c855995ae03145e04459861e0ab4919841b058229f43d789c505da0604a1c829f821e5a4c090829e83035a240c0441b85821b2a165c2112715066e186819a855b27843d787a9061e0c34ab082bf05820af415682c506d60ad41658f21078e0f540868ad515ca3e2c4ea8d3486d73bec75482571d650b2e15a8f21021a2b5a162d037056a3bca156c309061a0c3c4f087af2ac20b0415f8b71078e0f545bd8b6f16fe27548df8d35162e35620cdd6652dc625e487a4181815a25e41869120815b02b40cd818103fa07bc304836b0f6e5aba0c0c19b058a1edc18482ad00c21ab435b80ad12f219f418683a5169208cc2f188370b8e0602162c061055a1ab435b819b015a0c3418488b30bc64d3c97588370c120b342e382ca855b01841878309055a1eb43d782c51996029a162c061055a1ac43d787a9093a066c3d6830f246625e41868309100e127406a890d10f23c6a156c0610de2066c919830f01aa0ab445982c4855b48cc18780d50f6e27820cdc0ad12f2018433e8677061e0c3418482ad152a19643d087b70f5a1ecc20d82bf05820af4562912529ee17140cd83a50fee1aec985985508b2069c2ac80b310aa276a22cc0610f661eb43fb86bb0f6e012422a928913b61a4c22c86cf0bda0aec6e0441b861a0c241d287ad0f6e23dc3d98a4f1c9a29f4324897900c219d418783090fee1aec0248833104228b4c09845911ca106c2f6c25d0bd91a4e4bc830f061a0c244eb89c1128119663498a95015a25e4187830d0cb11a4e54a82ad015a1a4c18485bb0c92018433a85b50b8e604c0cd867d061e1dcc4f0900b25e602cc1608c9700921bc434d46938b8e16d4ac580608cb3085494f455983a6100c07c96e11c810ab6056897900c219f418682ad142243d40c2986902de08cc07c431f857e1c5a156c2ad061a4b7a165c67d074a2d2411980fe855b0c24186806112f202b433e82ad074a08cc4ff84a2855b0c344bc82ad015907be0c881ef05964c3a156d20d21e9060621890f4815b01842ac86b3061206040568979061e0c3454a8213074a0ab43db8351206a43d4a4083b8855b0c24186830f00c219dc05685590d66060454a821322da19f4119831f0cb2035421c82ac863f15640308233061a0c3c3598181152a084c3568979315a0b0c3dc8693054209c4184830f104220cc516831e8d270d6c2ac465994ae34148d245598ab20604187830d13ea15640c0830f061a1eb4108856b155915662ac8599959201822acc0610cfa19dc33a8559158201842ac86a9061a0c240c283a5015a25e4186830913da08a42cc83d107ae305c64d455983020c3c18694c103020184187830d0166084406780490d761ecc21f445980c21bc44bc88f90837275c441418183020c34187897926aa082c1ce8aa6858b106c3dc41818f6e1ed43d78513015a25e4030830f061a06041628aa7246603542f1839d06a2082c9588b6324d6295a162c5e3106e16e435d854d0abe48cc321869301aa43d422c8a7d1aa22a2468783b50c3a1964b5d418180c219f433b86750d6e2b040c28a9b04522a62056c30f061a2a5405685e30302082c2ac418186120c3454a830f074a02b44599391246601843fb86f1059a0afc3dc855f03024fdc53e4181952a0c24056830d11660e942f18411057e0d4480392b0815b0184184830d152a0e943fb8411074e0b3416582bf061e084c7a982c52f723e847f28f111fce63341a880ad1e8e06047de42c5859a0b2c16282bf12f20184187830d06121eb43d786b30e6e332ca888a69271617bc2878c7d2b46275a564c30f0e6e035254ac979073a2a540c24aa7942206124eed1972ac125e603088a70cea19e433e8cb10cee34324b7c22305262a424b6c2a320d924361ea8d94911f3fd415b905c90ab215444e8ad690ab0f1c1ea8afb18ea149463b469b90aa0adc72d8f3b20d2440434d90e890ab40f48168ffd1c1e460c821479da04a0adc86c459b8422277a2bad1ab0822295c2cd90248ad70ad474a4489a9860afc55343559932214a164c2a3211a34f484341b7a4660352030c30f061215ac150857506aa122444781b70f3a243403087a90dfa029c4b74061856e0a7411380610f2e0b2452782572099018615a829d061e0c341848061058e19bc42a88f90f5e143cc2a8ac7128238a46ec84f513b921561878309014e215402f85e70f5e540c04f406192f2029c4b685ef0aaa01843dc496d844e10bc12b8eaa921b089c187830d0612088c16182c1057a24343d487af0e2633544b68ac7014e25046ea8d2509ea2774b9c93470e8a1fcc51949dd913a2bfa4b6c5e712d9243615e82c3056a0adc113830f061a0c2448687b911f2029c2aa85ef2512095c758490d8dfa2b1c0538e5a836f15ac1ce87b7111e15d42b582a1036d223e447848986aa15d42b58489121a229c4ebc3091b6924361ce8227121a0c3c186830907aa2dfc10a914701aa4e2a486c30f061a0c2416182bf16162e045b6821527911226244879d0f6e1ed43d78575061e0c2447c80a70aaa17bc4ee479d873a15aa244c56b073a0d542ba82270ad60a8415b81b709121e7448687b912de0af4aec496f856e0a741138e4d1c4e49ec12a904c921b0a74187830d0f5224344b7497992f2) (ReplayFast.packedGroup 6 0xcac5d880d52c8526f63d98289062926e600b80192f6e0a524bcd32912dd0056c3581cf002925762f485db02fd25062b7990f0ae124360c28b9291e30abc1588f0091cb26445734515a40e27140b48edd05f62fe45ed8be70a2a2fc2445c371185d220e16188bc86330e1418c487983a6100c3738015077d21d641d87251ad9215e50884fe90ab0bdcaf5484f992e03fa403c28324591b8e1b9826b0bf1084e36b83a3042500ae23e86c100561b8a3facf071c291f9655c90548f7311f487947a980c2466a3d1d3210f751b5e03083148d97463c3a0469b8c561d02349c39d0c07089400980232aa517be38788568bdb46bc83a45a38ff2150c3f287f5154a11cc3484599a26a4b742a089c527e1161617c82f715ad14f610f82230a01106eb43861c87eb13743a1438384da57221becbc9178214645e1431d9d36560c9f080d4861f313415882a92061061e1cd808b061e3774406977d2e521014b7a90ef0fee4b9494088510dce191c18e89c330a62af416a801505220fccc349379001a08cc0c385bb0b8a0e0c1be8e9b1a26012402289bc86fb074c3a18c51122a2ffcb38863306f90e0e4068abd26f217142dd818701160fccc2982d503a619dc94096f510a2191c6ba915f0b0a27dc48a8bff2ce20df61be89fd06462dc417b8b7c86fb366c5fd8b3516fa2fd46378bd6864735ac767431d81165682187c5b50bd628d4107430d95ee31842938ba6861331fc646853918f50b26412849c849714dc2988525177e2f048ae8bc2833723c4756419580824942030c19b061201c405687af0f521eb43598061043e54b43cb82c9064632c412588e103290b260cd80ad00e21acc03087450e2617ba0cdc0ad00e21acc03083092c1654b43d7916d061a1ce42f790f5057e427c190947c832b0c2403880ad0d6608e4007916d0f5e1ea4064849d00c2582ca9687970f5a0c3c0ca819b1de6438487982c908fa0afc16082bd098e427c2868f37183e49bc301419b861e01c4184916d015a1eb43d487af2c1603240ca849d0d66018443d952d03363bec5c783f504ba0e0c75982bd0835066e1648d3d022e0af482c90e50dae3da20cac001216a391c72b8dd1058202ac6f140ad863a066c1848071015a27441c185a2815b0c740cd82c300e2087c0ca8061015a1adc642419583360b0418e9869061201c4187830d032a0e0cc6681851e0608d41be821101262844c67884f0f6e0f44864437d80e20c24a9d8185061a1664508431d83360af416082bf061e0c3429e831d0d260df445685ec86fb49bc1058a11030a0c841be926b0cd21edc333431d80e214f403080ad0d6e0c72349c19b00e20c244e8853d061a0d7487a8599915a21b229ec19b00e20c3c18685a30b32084c29e9481206914f62d1830f061a066c2cc8213057a0b0415f82c3061201c48b687b70f661a4c34d849d290219640008df91bd637dc6e9853d1b7d1a6e8b68041278e029c04f832108da0df424c4693a2da520407384eb0d26357caab867705291a4e24e86591d4600022d1c19b057e0b0c056889b161516660ce8ac483371a4c2cc819b0eca02b43d18071061e0c3418482150bde168cc56469383361d9405687610f420c24038821f0bde18c4c67832328ea252a2ccc19b0eca166232cd25315862b6403c94648bdf0c342f7419b82420c340cd80ad0bda17be50890f523ae06122f6c071061216a6436835d319d168e4cd80d48b3f45047fd4121861a229c553889b015a229c18691d721e901c60388121113616661c880ac853f21d415282b7201104862cf829f0b32048214fc29f20150dae1568870853f0dac09080b305820b0c038829f061e0c349c6859f00c202b433b8d0512ba222cbbe459f872201c21b5d81102410ab642597d680e30a7c187830d055a01c4109843f061e048406a812106d6604415e87a9055a0c3414f830f00e2084c25a84e309f33f547f18dfb15723e521b5c79706d60c3414f830f00e2084c09082ed09f209ccacd82eb07fa168a27cc12109f2138c3d787a906d60c3414f830f00e2084c2cf849d083513e618780d50241106e187830d06122b1c1e883c7030a475c2bb436b855a0c3414f830f00e2084c090830900c202b43b296e309825ee43d487af0e6e1ac42f7859f093a2bac2bb4071855a0a7c186836b015a476420791e70c3601c21b5c2ad02420c3c186836b0c36074c06a91bd21e90dae186829f14dd0ab614f8121061e0c3418487a10f6e1eb43d9836b05590fd66229525187d0dae03782152f720b048a78049093a16a492988f9159d0ab63d6829f02420c3c186830929da08549798de9056e37da14fc9b90241092e2d985b1049506063db87ad13b5043678b810d1d290446088810d1b9e0adc6e04121861e0c3409087a10f6e1eb48cb89db057e0b0451e818113ca27d40c8986903ee53dc0e893f3052a19dc03083f51bae17b427c83df2ddd06064598121855a0604056839105da0c3c156836b053e3b740c08121061a106c10596bb0f5e356220dc2ad053e106c15f8181015a0c340ce930926f218240e884bf21e9048628989c5246617b408789e102425a4c81682b51dd10a7e1b5841b055a48cc18782ed14fa06043cb87af138a355c147829f0bdb2fc4573851b17cd116630d80d886d7106c1569233061e0c341848b7115ae2f040628459057a))) (q (ReplayFast.packedGroup 6 0x4c7c9b1808b01da0e2c2f1839f2422002c2fc97030b2a0acc20c8d710cd249ac4e8888c823b0fd408e8d7106550fd608e832b0a8619d433c893f0e7622dc37b83f5284d1bde08e832b0c5e470a08ec08b01da047421380070cc6287c32d84230a020e2418e411d811603b44f080d51ae2022c07689e101aa44d4a768675023a1aac96e847520163c4c3548d79001654ac68a98e70c5e19e4321820307160cd40d092af09ce197c41185c8823b19dc33a808b01da192c5528203040e2a9c35a89e101863c4c06a91af0c5e48cc89a8599023a4db43b8900b1a0a35041c591c32b22144cbfa8aad2fde1bdc72d90e9220e2e5c23e8c548def1c9c3ba86f6955b440415b903c954f1aec4f0808b01da01248a7900a954b278404580ed1ae2035254ad06d056a23522e5c8f10b9528061578efa93e742a41578ee89147228c15d82a51d792716724814327b524fe66f832a926f2f345cd83ed16b1242e68289f29187052436b4887910e38fc865847d21a1221e4438e3d08fe4332443c47b1401200611192c48eb33e4c1588f8c8e5b1c2449b46a385761a8a1c4c38922d51a761318265202915ee1578dce88830ac415d8dc6870f0a94838423585620a947ab421b846a086a1b0c2991c4d0d7e7ac82991eb90d5e2de849e8437086c85e423585620a6484a421b854a41e2078c0f105463c8a0e0d07105463b3a0b9c2af1d0d058610d87588077011c3598886800f109c54a8aa5044602cc40081c1008a05cc06b938d096a0e841ab816109c646ac26e87131a8e3e9c7d58fad1ef200ec352833d073e001c42583970469001e1d384b51f5201140bd835f0dce5b7c57c858123ee054c222900d127e3e348c9919f06ce001a1abc42703822adcb5442358d4a00ec0c2890d23e63ebc23c877b08823ecc4a382d512163e3412b980882e7109c4008aa5152a02cc2bd96a903822acc1ab8fa706c23ed43e28fb10d3a216c5a787191f660cec38e871b0e0e01146908d2304464f7ca3684b507420e1c0b996df02b6253c7d68d5311861cb20e0ca95154a02cc2138397038215ec5a789c52d5107061cb8427154a2a5411a96a90e260e5c2138a95100208d450f8e43030a2a94b548d0524d60704431935a83830cac2718fab1e823ed457881c0846b011c1cf823490032a5455288010656058427184e50e26351c55d8aa71c860e5c0c28aac9577109c54a8aa510020cac65e84e30742462c1cb8d7b02fd200621396a9156e20020b9c63302e61c24aa44ab7873e6332400ca95154a109cb5493df008e0e7c1fc916d046a4654400800b0562334a559c57b169e4434b544aad91561cfa553c6af2c56002c15497cc954b109c2d38a951a8e220254ac427152a075e0eb82af05463e5a54ac42715323d145838a94953733641578d20942f02f4007861d03c2085c2b78a1695332a647d882af1d1d2a6615d8dc4922f4c7c2ca804728da035405a8cb28bef0d5cb884387957601720b0ca1f1a8e22ac0b0422588c617da0f0c4cf09aa4684867821727d5075e74182991d09058650f81e122da0e3c50f8387084e07848b6804f0656135426f8357044a22d43ed942f28c61c3c6718cdd122e058419c81d7131e013ca74988522ee022438193a28f9732a46ce41e1943e0cac1c381e106ae1f2c213800b1ce62a5645a946283c318cc0f04387870e22d4a174387943e52240088335070e54b23e5d1d10f960d644319777263e52ca51ed1ab076e46da516cb231219287e21496ad1156227c2138397184e30f46878f45181205d250cc61b0c1e185430483b501b1285e059936493df27bcb2249ff90a25f5a278d16b09e234124f7c2b71431275e0209488938b19dc37d49c39fba2e947c042a79c420a9c6e4402b8d3200aa4e0c5d5243926c62db857d23b9245e8d089ee91cf3bb477587751ddd12c62588026868f3b2476b83471ce91e8e13890fa8d471dd476a45f1857a245a2bbc2870dad0c6e18d87810ef640fa18dd0310eea40ca019c03317760c4e1cb950880670c4c5dc88ab072e2e141cf8b6f083a08a4019946706360cac5d88729208500ce1d08033176e0c4c1cb8b85073e2dbc1148bb905e610741c588e7265a50a420c8f7886871ce41954313916a0e5c1cf831300c2142450b9571016646ac3d14313873e2dbc1cb8b85045200cc5db838b17320e84593818b116a201c37e882b175e01e455b8e0f15aa1a8c189834306661f5a019c08b006512f662185f118b50c6e18d8ad500662edc1c58b9907422c9c889898511e6635c1cf8b6e86370c6c5d78033176e0e2c50f83a111ce07fc83d830b15650c6e5de8033176e0e2c5cc831b07422c9c47384bd176617cca109412897b07fc1fb95da86372b540198bb707162e641d08b2703162ada019c0ed15aa00cc9198bb905f235c4c448d610406081c5d78bb316ae2c9c0c48075136100ce0198bb301da54dc5d8832b15aa22dc18d84bd175e15dca94839f00164b9c5b745778406081c5ab9373164d12f625e9828863722dc0198bb301da0354a9b8bb106562b545de8bb905f22704394874f30623bf45dd82c3072e0c14c678a7c806703b406a8bb106562b5418d80330a8e11945dc431b81da270c45b80d52a6e2ec41958ad5175e0c6c29689c50572153467f839f31da081c2bb49c5a82a2ec24e1c0d506560acc8b149c195aa) (q (ReplayFast.packedGroup 6 0x11437f95ff0a021b9437880b31f4a208c4189583075215743df891b07864c84346815d0fa101c60388e9a8d1738540568a7d0e9a1a2c4188d8e8d171a2c53e86ad0e9a43d453e821f21de22ec362468b94fa385413f86d722da37f4418886d0e561a2c84b46c58d161a6e84b82bb1d8d1a2e15187548cbf06ec10a465b895629122f6d557035d16666488c890a2e2f7a2c6c5330a622fea252d3d92381125609c86d688a706449304423a2d64c7c57784ef016657021d8c20f00ba08521b5c0610f7d0c7e33e86890e7a14f218ecf5d056e3d3a18ac4d700925892118cadf2c862f7a103c9e10407198cb5d41c3836e03b42a186310b1a249c4548921269a070c1188871040e21b44258849001e02cc3f789931ac6335474d890b02921b5c15e8b130db21b2423582028463070c45481b70bc61c4c118836b062a1fbc34d431583861c4c18e934d1152249c0db80ed06d61fbc3a084cb063e0e8c11b83152ae10c7e076820b10c20c7c6b19189001e209c263431f8c6203b42a1831f068e074c198976d09110c7e3898643052a036400b800f017216ec18f8330875b212c6d5436b9152478c42580ed1b550c760e1934d1152249c0db85430bc603b4408831d10da478c1c888370e26562c6558741033a4b6a18ec543036e070c408831d269a22a449380ed06d6081c007838f1ac6230c74d436b8fde150c0db81c310220c749a689270c6203b4321871310c21d042ad84cb071e0c5411b833101b20e441a3cdaf04150c769a688a901660c741b587ef0e2613743a04231a69a08c4493431da69a22a42f1886d23c61374ac58ca3160108c626e991c838703b46d581b701da249c9a681c302921b5c454892110960e3c9c484030746082a0e1c8a90a1106de0db934d0462070c34585e31166150c9748631319e09ec1d18d630022003c2b280ed23fa4ac443083ff1b55070e1188543116606dc97487ef0c621f8c4a586e50bc6203c9a6854d0aca4aec91980ed0c862a243d487af10c21e5418e83310c3a036405e81d30762082c03183910746070c33782e8863b06dc2f188b30a864ba43f187ef0c62252c37287a901da358cc67800f00220e8c1c784c7256256444134231836e4d342f192bb246664720dbc061000501b60b48bf916725a9c5b44003800622ccab8831d000622cc91980ed00da1a14a0d8d05046206dc4158a0d074a481c06a41b79166114c0db406d91660c7403685810006061491983ad1a9247d41a388030de2114c06a434791660864024803d15da011400685e30c864a2c1a38d5108ea2044b3f43ad863a01b42c088b3030a48cc2f187132ee21d141a388112b150c760368581000648cca4b850108be506cbb883ac80db000c45992330a8601b4a0d951f063a1ac43488713292e117c8b38bc4863b48cc036941b000622cc18e9497075a5dc4a0680d4875b0dd49198d79208e22cc2f18d51066a62f45d583710f4e54049a74375a466435a18ed23300da061407687130e8a1abc6bc831c868f256c10c406d8006140474d8219008a01b210cc0b32466035a036c00311660864036882b08a508c674d8501116648cc11842199d36140445992331aa20864118c6ff2292114c932828a84333a6c6a488b32466178c076864300da1594c6c84532ffa0e94684882306ea2a0a036c1b71d35000e45981850bc603b49b1931f000648b4b81952d2a6a54ec41b8811074a481c1fa85950639000e45986ff04f6000c3598453036e22cc2f1936304f61bfc1d1842300061acc3dd8453046220dc2e390b104d6060c2a18e1505b60b64036871702fe086218ec3d107ae324a10cd31f26c603b42ca8adf100a4ac2001c8b30bc61bfc9b1827b0746108c41b826b04a24c7c0c2923301da150cbb9823d0df63354008831d0e0e62f41d687131d5e058473982190d2e2b7c5ef80c5068e3a9c5a582f50f8a2a5c001870d1d3d000e362897500050eb61d68e1488474d8c91980ed0c8627e4bca9777291e1adcbe08f070e8a1f240078e150f861eec14a854d05b249ac20d81d325610fd613d86d6863b22cc91985e301da159418e8311306e54ec54e431d8306053c18e90eb1c290c76359952d0e8a1bfc24a420791520daa08ec6af056503b604580ed023a35c42cc80d506565aea0d0c00706561374317866a823b081c08e858d0341081e0d09363117248cc10383f4823b06849b1862d023a0c7410384a5034204743169363063a2784103c1a1040e022c0768f130bda035218ec08b01da109c3318423063906860d08599823a0e7c11b436b8c620daa0d0c42503411296574873e87eb0cac4f04209856a353a101ca7d10e20ab4a1a93ac834322dcab881a1065622dc2f196ea8343068445b82070406047404580ed0c863524ac18e9b0a02003400880d50c5e166489a84a510061a0440585e307165dfa0d0c8b7023a022c076854304123a6c06a862f2386022c0768e9b01aa18bcac18011001e14046a482030c86197c26681a10e36187414981d88343022c0768e9b01aa44d49199583002200346a482070406190c1cf838b19aa0684c318836841322dc08e832b04120cac91991350c5e1f5c19587130e7e485c8d593bd098d0c7661e8a1f07120c74159c7130e7d047604580ed023a4d8c35986b70566109c00386630cb6081c005817f122d0ace08e86b70d66) (ReplayFast.packedGroup 6 0x90c145834f82764992121c277034e55c43eb80b30e26061416383a923560ebc121824707262cbc1a78b32872719e486b8334869f0614a25832b01aa6474c3083d1126d09de3eb82772a16061416387d70e2655c40d38393165e55c43eb91ab030a0b1c0d383930e261d1405983a9076e0ebc128832b0ee60d3c8f18a3301aa078cb0d8c6b05161e4420a439383c61c8a0d3d5710fae312c6f884dd113a170413b81a7058e061213bc2d504ee1f020d3d5710fae46ac2698c4b09ca48cc2e083930e6e1cc411184dd2a162d040e981a709c612d414583990f22083c44582a91f1517060d395710fae312c6f8889d0b820dfa0d3d5710fae312c6f8889d2356088c05984e509ba134c39b8731111a0dfc1cb9571007a1f5c1118c4b246637c438480b3111a01645a0898f00be06bc40981a7213101663b0805915fa304244eca1914792236a858b4103aa32bc0d7481398961f5c9198df10e1255c401e87d7016606bc0d388128b830e5c39c85c11045222e8548e37203642cc82a8497218110561548e0f204a411481b8ffd082a227418148239b6a2dc2409d6f716e11706ab887d723560e5c26e87312466507c1698afd0b820b449bc8813019a0844b4e48138fae55c405980cf02a6069e3eb82232ae202cc09381a72b411a66ba790b286ff0614a9682c7a43e1bc4bfa426b858e09ac146806111a509ae359826b04d21074a9682392dae00341bf824e84d7234c1358a74858f0cac25a82bd216a3b1c843880b08fa1a641638f2702125d2234dc30510260af434d4813883a10944098b7d259e2dfa409c81305763bec6e8825d1d65204e72d910104ba41a2408cee90546421a405d09105463bea402c7ed0fdf1fbc23d8e2b053238da401c7ed0fde11e485c829921211fbe8548299210d1fb6859829921191d563da808b0ea91eee56b87b5872e03b2042c16f01091d564728ad68dc70d44371474d95220a521c1c041070609b433a82388e7b4f7cb5444fb90a218c444b91e32c3a1abc55f4413999a2b0c10a8ddd11362b8c56b8ae11bba4914566841315a65a543a48851102e5a943b48add15a213ec4ec977b2d1a0f445728adb150201aa209c1890baa0f844d584171136224c5718ae52af20f4c1cd806a879f377456a83cf15ca21145708ac3078a01ac9278adf08262b34a2191e88827104c10a88a115a60f6c209821514b11cae1e284fe8d83482c0fe8927047f0f3c57240578d82015c1b38943047d1c1eaeb8f448def380415a8dc68de347440438639905255c2191c32305520abc750417b84223d12043d1d10d5e011431c817b10c221a40438ca30e8215f43898cc72e35021e0bd886123a2021c354938c8d93331c8e395308d5302cc0588cc7238e46da043c17b0e6621a443088630c72474435787d70446341455f87d70446032c26e84e3010e15fc0ad8fa2810f0ae402280c30d1a009c57c97ff010e2abc7dc81531b365d3ca86468da35e493cb6f417ba3a205ec34646398c724744346c8290fad18e6022817b0e7223a22bec57d238e088c389869082f71abc389811d0e8a134c272882904463414059938d0c722d0c7d2817b15820614b688a1082f715f48e887ed030a312c02287090e5605ea31cc2230d021d8483945938c6a433c2d784211ee6331a278c5b913610d0e39c804701ae02c41a194e508420354b05821f0e6a085c3808f430136158caba8a0311d611ac58044dba06e0a74846447591761f5a214c21111010f0e3548fa5165e0ef21bac39d166d0dc610896a886d7410c15490be843310a40034003843201c4030850100061f0c45a821900c201c428080030f7a0b643e188b301664c8416d98910665000e059938d00050cce03096a880071bf43788003106a164c0248cc8865f0e841d186d68433144c10c8e9b0302278210cc061043108a61cb839b0dad08661148501062a1aec0598d49182a14f49c680d51e2613346a884db065e46e44098d0f0c3a0ed410c838509e108a63da800312f620d42808d7b0b2602cc88440ad80061bfcaff8835015a05044bd855d0a02164c05983a8815b1bfc41886e52bfe208c378900b016602b40ae82c312360f0c99089ef0d1a06141a5901b0562410a056c74906d5000e056800282bb411415b910680071bfcaff86fd0a0202cc00181af203205741c8865882bb1bfcaff8501016605746a880031e261bc40d7901901aa1b947d28d4913de3054418886d104620d437e981304320ed44a787bf12360f0c34681850d9208a2197c371075e086619c86850529000e37f95ff02ba354428080b31a92305429e883110da208c41a847500060cbc1b883af05b20a5419982d713421efc34286f7027e53fc19c400380060864c6c98eb06ea0e14006894c865f20c437f95ff08ea05746a886e51a9230544368823106a0cbc3df812b0aba342454185c105d10cbe41886ff2bfe140405984750dca1bc47d28d49182a208c48d83c326421a341da832f0c7111d62a897fc865f1bfcaff8501182a352423a81850de202cc29e8823106a20c437e855d019a1efc1e1832f004e44bc80c87070e570e84508470787ae2cdc5ec807916fd18e631c841a88eb208c37e86e522d633bc4dc961b08e91bde2808397070a222c52b954684532b2c3ec86f704523ffc1788b1115851bde5798b448d930e84b0b89ec82bb)))) (q (q (ReplayFast.packedGroup 6 0x25b44058ab9209d10ceab08bd9133a11f440543958a4a0e542548bee87ff42341518ef2875b137426984e51e262b941ca84db218e2c243d143958a76149429b8c0117de2f643cb98d0865f0c2410c821d065612d438991ab098e0af4030830506160acc3ed91f30d620c4c5ca8b7f152a0e54aab430984320c248d584c72ae2003c3598432861308643eb88d306561374197821d06120a6c85b831318010cbe10c832f1132234a197c6a7043208748d584c7056655c405c87a7050a053c089831315c90c2635982190f8210cc1fc800f2642234a10ec8ab065618dc10e94a10612358c284800f098d0c261958637043a52841cd841c843b0cac2128b07003646acaac41798c6e2c0401287eb10dd00965808a5324f1006e00d8025000e277a012c01b0432006c21287d6804710944ef401b80361fcc197863700464a544379221108a009427193b30fae0e741c282290c0623342ba4025aac2008e00d87f3065e1cec39983090c6e217c45481790032007401180110afe0eb46ba8cd510660e740128329075e1a442358f0482f30ffc20f94970612224c15c832f10be1ccc00d8cbb10620e6c1ce8385045210bc2738179004a155c8f08d570ef6278c16687710da2087488a9855169a468404181aa804b006c184889305720e6c1ce8831085e139ca4b8229070a22a40128e4b1b36067a012d4970612224c15c88a9065e1cec00d84d508ba01346ab8d9b2e7a03dc01282cd14a608743e68b4c82f3006c184889305720e6c1ce83ff106210bc2739497045220cc454832f10be1fcc39d8733310a5e5c9d9817906a6135457c93fb1aae1a440128d9a89cf1fcc3018a132f2e1b7451343ff80361fcc19784e327661a4c19784dd0612224c15c88a900360ffc1ce84e70452085444044e79a263ee46cd88cb082b04f453443ff89c6137441885e7073a127424c839b007a17b406591a6875b32ec2bf83ad18ad0f2e844829d205d0ebe107938a875b32ec0ad817506c50e4e0e98403077d0cde331938a865f0cbc00d82290a010cbe1c9850086131ce41bf41218bce1bac8da40258952520a00dc121004a105400d82b90e72465ca5e85008037070c09080250612525c00d819f9aae05249c5401b82420c24a4b801b004a067c418883307a22f1c29a8523177e2f0c980812f227d0c2600d83ad061218dc92f4309804a1dcc0cf85430e76218c42f84dd09c60c2466391c71196315c1d78d131f72366c41895e08613006c26984dd10be00940cf85430c6e04f41e890bb178e0c245e1852314d10c2606695510b6e3c32090c025033e006c20a900b2ac21f5c39c8141025204f426984db057252ac1e88bc70a6a148c5df93691785009620a8025061246f415c81c3004a0c2431b886f033e006cab081211e260ffc2cd4309804a067c425884720165584430921f1e260cda090c3d107962b5c638853b09b6402c26e9560804b067c00d84150c6e048439c886310be0094184832f0b0a0ae2197cba11ffd009600d819f004a048443184e709c61ce40e193b3137a15dc197817f093a08544e183d113d1139e00d8569003626f42bb81210e661ce4012819f082a10bc6ab82b90ef6278c273961f0bc2541c3b844e787a22b5c29c8bbe86131b24a4b41218036140409089bd149d048628081210a02006c01288f7033e0c24b0f84e7082a0ae2273c3d118362b5a184c01b004a23dc53e819f082a150c31b83090952139c024850114fa0ae43bd829f059a0f441e58c2517590c261e8830915ad009627886632f7213c433180248b83525c26e850089e3006c2e084dd0a0213c4bdc45c18036525c2b4d38b09e30cbc10a441f805e0a8c2b443bb88de3e620cfc4ff0037006c45583bb10c2067c3eb838b083e61920cfc01b115613c420a87392ac2137427184db2766067a1ddc8ab2ac218dc4559217146613c400d841509ba170426d84e309ba1ce40768637033e2bc48fb9921008a28b42d8915b0a15067e15c80ed001615cc5cb8b85172218fc1c5819f0c42148c2e68b8316a62e341dd92be8b8318dc4559217294113c62788515879600ca278cc3d0c6e485c42583ef0716619220fc41f13bd1056a6f88930fad0ebe0ba815b1ea10e4ea5e8a7c80d311cc2e480690db10dfe0308500862b20ac8d84243870a42ba0d3c991170100de0d3832b0e4255c43eb80b32356512c12180370146035406b83a903c60124a0f83150aca33ac76e87c1093a1d2428a8c31186630dc4ab8c34862b00dcab881a70fae078ca0f80d50146090c18a813f02560dfa18acb7b2ae21f5c05980d70092078c3e08699093a1d9c18a437faae2069c3eb81e30166035c02480d50146054c3ca837b1f6d0cb6278861c81471e9c34c81a70fae1c4c35387450f2200dc12195712356088c059832b01aa0ea40f1941f1a0e028a18aca6d16e9028e42591e314663544b0d83af2b3e0ba409396f6806f090cab887d723561c4c11180b31896069c01b86a70d9a15f413b869106fe0cb493d40378fae0b54ab887c1006e2f142b18314806f069cab887d705aa1f041a782d306f61f5c16982d52ae202cc62581a70ee61c8485495ab1b26406c79690c10d4a028c35f8e3704c611f402986e1006e0ea47af42438736090a1bdc2a9205a383c81e904506f63c8213bc7450d220ea43e642438fae55c40d382770f4e) (q (ReplayFast.packedGroup 6 0xe8c59241a7873606e2069c00701a62db40d3824281a7069c5b785851702034c5bd92bf1392273447991ed06da2c842ea9117290a15dc9518b7886db069c5b7858901a62dec2c28b81257e27348f683c5222e01ac5bc85911cd1069e2c4836d073a069a1b6c5890b0a2e042f68b6d10120f8c0698b7b164259842ea818b305a100c0e98b7f29860c5c1b6892f125a47b44e484568bdb16242e4c3d1070a01aa2cdc007223d16162c485850b36244c6da459bac0e16222c2c5ed16a216242c28b2101a6166c5bd8b6d07c221542e445ed800e161406985ed16de074c5379245030e0e922f6c3a7266e15da2c2c5890bda2dfc1ce85848bdb001c940839d080a42ba2e4c18d0baa584a2cdd2c116fe034ca2692e5326235ca2c4c00716e105c644b88e081a7001c0698b7524662df42c48b710c96022c2f188a9269a249c0b88b810c5644d45bb8acf2af263d448492f10cb21b5c71b40d38b1222a406941a787a22daa069c0d301162e02069c0070b122dc40d380d3020e166c2a68953306a4f122cdc00701a62dc45be83010b35034e2c481a701a62b3a0d3c00710ee16243188b710c962ddc2e481a7159e47c4bff98030e9e2c845b993ed245225a44b28b6d120a272cca58b6f313e2d441f292d90bfa21f22e4c00716e20bd42cdc007020e12d436b80c52749162600388228b0b0f4c5b54577800e2dbc7348b708aeb3ed4af28f408ad700f40208e9a8ad3001c5e54567800e2f222a1c60903a60362278ce9b006e001c30d86170c0e525c74d83312be6229c44d87930f56343c28a86f110662084278936b23de547caa7817f0e5a0e6c1c298131e8a237410a44f1914e525c44d8d0f09e214564148d5089e3001c87a83b30446186c0268291039e213a25fc007097d139e01b8e9a897f083c7a24497800e3a6c39b8223246621349dc889b20e628140bd44938f9e1f246a844738736241a21fc0071786149c5e44433919655b423f8a2e885b049c44044279d363414280424d88e60932212c0072bf509d6a8b827505c90fe61fc8061034110761b98c47049d01b64c8806d18091066833847d20b10fe603081850a860fe4a9694e52c920eb455a83a3000e0f444928f5f055e39f21fcc0610a12172c9ef94810dea54d2056ce9b015a000a1fbc5090fe200da1f8cd1d0eba1d5c56040ed906203b21f7c3e511f6105a1f4c00717810a7e46d88f709ea0a7a1f3c67d16b9064e0c9899e875b001c42b43a18a5e14d45e740e7800e039a1cfcd9b17ae2fb428e8bfa8433001c39541ff872e1adc0ff839f11a6385443180070432234a1cfc3970d6e07fc11b839f0b961fcc08e439f872e07fc35b82370fe6001c1cb86b703fe086611b88bb000e167410c4397aae2525c74d886302390e5600390f48717001c1c54211800e08440eb438b841e075a1b0c32b05623bf43be8ef4865728a43518ed2858f001c60083d51791086687790f483ff0d748e8931f03fe086431b948f001e20a425f859d0082172c49082c6861727cc83682af1c6e1f9485c42c7800e1adc55f8733096a294c1d18b13048e0ec427c4219a8c6083641485ca83ff142470a8863285e52ccbb840eda8d220ac3758b0110dd00964e289fc80473bfc1588ed6800f03b4003400b85aa1de2003c7b500460c2c0128007072e002a003c02307e207fc003400b804a0fbc0128ccd001608643eb832f1be2312cab882c7113a0caa003c0070859068601b832e80170e2c1d08b910342002c41e86210acd06861c58185004a2a3c2ee820d065618cc0d08d38841b286caa341a1927a0aca011c2190046068421280ed006e068421280ed065d008e0d0842501da55c40d0842501da0cbc0d0802301664e3419587b5004a0e7c1c583a1072e134c272842501da3c4ca7681af041a4ed43af96d72fea093cb0b8b6a834303b41b0843f1f1606842b54361804600941f7842d057a0b0c076843f1f163e547f5832b056a12d474a980f0b12138c6fd8fdf092e3f52011c0ed00461f5a1afc6772f750c26184964081db0e7c1cb80ec860b45b4c6691950b2903b6076953506090c4eb0585a683f715b40fd430586260e2c1af83050bf10d7e189835f060a54b21afc313084e4f1cc1b802508320ee414680610d350c4eb1482190b950a8684e8f5e84d709ac1b08e3484d70a941588e1e846b08d41af421d888238d20fdc8c1006700cc15d870a806742b41578eec804b0e2c135821d004a001c1898c0117fa00cc44f8c0480672ea401996cd257e2d9c4e681ff03f647b45729113166d09ae45a8024843b22ac012c21d04d614f42e584911a0a19dc33f8685054200941b5d3df065f0dac184c2b10ca10a8618982a1043a09ac24885cb1a0a1c6c38c9441006630141c58ba907d24afcaa389cd07ee240c9e98b668543087413584910b96341433b83f884d709ac182821d0542484436242a184d60b0416182a1060a0afc20e821d062600cc1c58ba906120fa41f38c05135e2d9a184d0d905763b82150c30b290109ae10e900b13c202cc15f94b52fae1e7418580d5062649e4602803307d239ba10ec51506561c8410e821906120bb41978313172a2ff401982a107160c2c57283ad2ac2032485a839507fe1ebc26a84d92dae3004408843304d61b6c13f84930f1e35944d697e7001509ae4089561019242d419584b504d6) (ReplayFast.packedGroup 6 0x343c33d83a3106633543d2833109aa57cc3c984df16322a341d9806908ba05648bf97cb05160ba49bb80f3097d11760e78d0f0cf601342ce915888a3001c98f87230842468216fc07105be018401b444796aa46d2038c07105bf4c7c1cd806680e302240384067800e02248b680670aba135436b8e9a80cf02248b6806700c2073a126d289049a0adc47e424da5121b3c15d8e971b81073eaf98e9b06624682033c06100cd06f6bfa81848367179cc1c4067800e06cc044916d037a525c2ce919d0d62185c30686130c0e48cc22393450e5a3e9416f83b709061d84273824d0a2a0134419802702b21b548bf82e908ba019c6bf81ce888f525c8ce873924660a4405c84970bde124c003817b0cbe60fc27841b3811245b40d981bda33a028e3d280a2836745b4044859d233a184c3068607231e185cb0d81bd001e00740748c3b02a206cc3c98036836745b4a4b82910b3a4674bce87390d621834309916d113633542f7956f0366124ca5184472a9d06f6003916d0112525c2ce919d0d62185c30686130c0e48cc9a2872d1f4a0edc241876109ce093428a804d1066009c0ac86d511ba1c1a044c4e109ae138c044871911a211448b681bd00c214047d287610af106f68b684e109c6234426b86b50d56112403080e30c1a184c280830f284628e4b1d89ff1a1e11fc6a89019104220cc89781bc88a31c6404484e306221c6c33b86b90d6a11442138501076e35441d1839b02fd1c6e38c831109c2138c468808909ae1cac280871b1f491cae1cd931e8e331e1438c471b8ec248f238cc08909c6135c00186b500c2000c3e4853d0a0202cc7d2918d0af31b943de4089800e138c26884d7009213842d787190b6e15fc2bc87231a92393438d82230166000c36b802727e20224a7e471b8e321c6c391c579042e45da38dc4e31a9204f4611471989c61344270861d000e108498f806118291c5638a8f89069a3cf238ac34b06923d2a015ce8f1f2637dc7e8802b1fc11c2e37e85e70fe6363ca3a928b137d1bd604c80e2886710cc378c49d01c51af60038a5708221af2370c6050c2e21c2368c09d01c51b2695280e28d7f50cc0d646a585e6034a351c6a307f70feca8646a39f6e3f7c0a08e948d3712a4a0180e2880f326424743cd8a5e56e4abb81ac81c3022c0ce800701c24cdc2b486250d362e6c1e680d30246038c99c8b290316523456b91d30e2a1a4a070c007080e0e9c99b80e0879b001c99b8407073613fc35183cd0ad11a8e003839b09fe0f1420343d399be0352091c19d000e4cdc20383a702460e743b14123800e1a6c5cd93710d264cdc2b38407074e2ca40c583d3000e2ca4071812301a51a6e0039337080e0e9c1c287628cfb001ca7194c88c530f440354407833a18a4203867c8d27001c5e14407880e4a042b4467d800e2eb2314c6290116193600383d5178d18a6003869b0d2619f40ce8407138e1d2431280e30ace14d4326898112be1a8c93786288d47001c06d80f5265e2f0a314c00701c6159c31292e116522e6c351862901a51a8e42c839b07591a4e003864b2c461a4a34dc007274219f2349c0070cfb06745d6440db23a5aa21e9c39b0ec509261c28d7c833b0f540ce808b266e2ff20cec19d000e4cdc5dd9245030e0eb20cec0e30ba62034c989337114a30045f78a65130a4b340ce80d3073608620cec74b1b3e2cdc72a8ae481c710340ce824901c610345eb8bdb2cfa0f4a319d25d266917b61ee88de8b130e34069424981c610345ed808b17aa16245ec85ed101a5ca4bbe824917a117b633e858981c62f6c40688930b1247945ad458981c62f6c0458bd524722f4c449884503b6445c4c091650b124dfcadf458981c64a1c5ed40e3881a038c0cec3c7175d038e00380e3081a0f4427f40e38b122cac0718b5b033a2f548938d32833b17b434940e38d26038c2068589165606748c28b9d17aa0f4c2ea863317ad16260ce920d0d2616440ce892716b62f4c5ea85cd0c42515c2c44693881a0f545ec467d881a4bdc5ec46518c5a455231fc8392425180e1c281c28b0b0e6c069419d833a10342c28baf07aa0f445ec8aa100d517f617e8214833b10342c28baf07a62f5c5ea819d173a17f430192ab0c670bdc2424603881a0f4c5eb8bd519ce63e4c348bd115b2036c9b045fd800e10340ce8b9d07c616145d783d317ae2f545ad820f11f617e695083a301a50676003840d0b0a2ebc1e98bd717aa06745ad820f071a034c17e83ee833b10341e99593033917b62c280e3175d16261c88b9c8b0b0f1c20640e3881a192c43b85851542038a2c2c3d108190c5e18b82428aef1fcc0e14457881e22f2206c007177d0f4e2068bd517b2115c44d8bdb07a615dc5ce880907c6492c1ce92aa8aef0e141e9c00709fe10341e98bd888af0fe46ee840d17b22f545ed839d070a4aacc7e8b9c881b2f54513886b114e2f4c1b6839d0fe60e6c6c7838528ea2cac069872f173a33544ac8a7f17b50db645383f884870f8c0c5892a833b06745e88bd717aa0db44c0824317b6103422b8baf03a626549bc445797a22f5c5ea836d1302090c5ed83c9326a2f621b6cbd5073e0e4492d4243a38a336cca580db24de2eba10ac38f01a506e60038214834f0f9443b81a7057206e453297890a763adcbcb8ad88373489c0b28981130a4e044798a63071e))) (q (q (ReplayFast.packedGroup 6 0x2b4c1c8820a847f02a456992b723aa18a2054c23f15ce01ac3aa81cd062e1b0456192b70152209a18bc23f15ce0f8c0d3806b0eaa0734566820b270224d42fc423f93b201ac27d92b6834f0f54572892700d502a617b831680d7104495b8411082602a40e688a700d60fe40308403073a06e4b7b406b93b202a40e68ab500d62b7a054c23f08222b8457380a9159a01ac56f81a72af20fba035cacd047e10445738ae10c421734a2b8ad307220e1456186c300d502a6209823f08222b9c57086f900d602a456f84030bde036cbba95f88df30f44208441395aa0f1c208423f847e104420983c9878e2b5211fc41115c208fc56692f90df22b541e4939915ca48e456f46f9880a4a044dd423f847e2b5447a83f2847f08fc20883cf873a086211fc23f0822224c1e7423f874e08fa2fdcabd07e516862f080e28a9b600407144f7a14a11ec855440b8a2e57d20e6c2c705724a0415c840507b20a3c5fd82b9058e21145dc840f08162d945d381cd1ef62fd4449924c86ff038c96480d2839f073c147c08b0571073e2b382b9039e2d941478bb9266e1be2147c1cf16ca0ae49429246839f073c5dc82b9101a4b8c44982c6839f2fec0e78bf527320a3c5d341cf839e0f14538890c851f28ec15c83c918022114b3687690ed62a041e2890c839f073c5d38bfb0572048c5b280e30ba613dc4c0837f177215345fa828f03121b0c637890d0702034a2a6ca3b05722a1c4fd44f797f60ae488b96ab17ea48e4600437f839e2e9c15c81230ace2d948b291e9051f0e4459a41cf8ace0ae40e7976917f60ae40918b6501c6174c5f6839f0caa26048b2895f223217ec70641cf8ace1d241478bfb01c6174c15c812316ca19544c09165039e2e9c9e9978f1771073e3a48bfb22ca073c15c9695177245a42d082b90e925a545dc966d2ed221145f68c0109ee1894a0841cf85725c04bd581ce851f0ae4bb4839e839f2e9cb4a8bb881fb2b8c2968be281a33b7406881cf06fd034606881cf00c24b2a068d2330a9a0a3c3028047268e03f4068474b80c259a2153c8a3108211e423f82a71c8916663de82db1c29001e003859887eb001c1fa4495800e125239bc00711fd0ebe00383ae88eb001c23a4371800e0dc21d8c00707611a2e003868a82f7001c0bd42cb800e0b2a2c9c0070b2510a60038428868f001c1a34015800e0052395c0072a291c8e00389368e37001c5554187800e061a1bec00706f9156600385588497001c1254719800e2792186c0070619084e00382128e0f001c4fa44ff800e13fa320c0070c811b5e0038daa8d07001caeb467b800e42ea336c007194d19960038a568cbf001c74c4657800e318a31cc00714690fce00383f28c4f001c341460f800e34622f7c00713a9168e00391ba8af3001cb7f44f1800e2622210c0070841139e0038a2289bf001c36b420f800e083a1d2c0070749082e003820a892f001c6444493800e313a241c007191511760038c9488ab001c647444d800e2f1a213c007173510460038ad68767001c5944333800e2f32188c00711750b7e0038b58853f001c208428f8a9a4d3a068c0f701a1073e00381cf0f2215343d2829f051e0b7c0f680f704160e7418842df800e0ccc2a681cf0f4a1e4414f82df0cae18149ba961b04150cce1ce800705be181c3048edd077e18c43b14311839e1e941fc42df800e15340e787a50cca16c431393e90c81073e45981ce853f19b433585b11a850a2e110821f0379073e0309460837b25fc14580d2831f0c9c6de4069967a11f40cd4067aace098c444404dab46034a009c0072466019c30486150c1e186c009806100d2138c26a8785292e02f42a18a1901b207540bd84bf155e30ec02686391aa101a603080692466063c74d931f000e3a6c1ce83b11531063e03080672466135c038818f037a47e43de4089800e02220dec0070a0202c499081d30111063e03381cf037a034c03080710a02004c14f82db031d0a7e0308071039e004c0249333053e327cb54418f8c12186c024818f0a0202c4307891b26420b540ea898f155e25fcac680ad0b46606a14fc00700c201c403384d7039e004c0589233053e056c55795d702a50a7e3df8501053e0ed428a429f9ec214520dec067039e018403885010162135c0349233053e049c16f923d000e07e409b80b124664c8416a83b505160e64aeb879903790b7e0038501041e54540e9954726424c8c5a6429f80e20cca0e7c06701624a3a038c06701620124067800722da4c7c03380b109ae01840098069246648f43ad81cf1a0a0b6c0ea807122ad073e003916d263e018403492330b4e01c61cc83b0803f62d474a4013843e088c0e78071043e088c0e78013003e0884033861914fa135c80587b30f4255cc8ad91790622143414f879b14cd01c627187ad2ac101a60308067039e01c48b682df1d36140426b8069000e4b1c52a406980d21d94ba942df839e01c48b6806709c61ac43988069292d073e29e84e30b3901c6038875700ce186c6804089841e5aa2038c06700e21cdc35c86b50d561154213800324aa263a038c06700d2226c46984e3092101a605e87650e99019e033872b00ce01c439c82df01121eb40e791970736061444d8d0f0cf60e8c034844d098d01a616f923300ce01c435887310e7202243d6859d039e465c1cd81851136) (ReplayFast.packedGroup 6 0x146486a4045808a056c0fe80ac84eb1a24092813705ce48d414f41fd8a02525c02284e521ad021e07982010825011633b867f0d121a1448d85010e1e0224a4b804500f22be417280872d0610141ca8647292e0114280901314a615f46848d3b0d86093c1cc868c810f525c02285010d0a1a2433f80870e5e294c0bec6c30fad021e03c81fd292e011428084e302b2021c6bc959702f907f61ca85010e1e246ca4b80450d1201e457c82e501121a1433f8d09049e36f40d7c39b06690566280873108e901e604485010e1e1a1433f949720b60a3c0d78e4f18ca05641c9833904ea0b1c022807902fa4c340fe983e858f525c28082c706c60e741cd882b049e4bcc0de42c7aee23d4427942758bb20b1a0acd497035e319433f80891236056409282e504ea093a0acc1590a02525c044828f035e0c74190839b2d3a034a190d497035e3194044867f073620c412781bc863b393c342870f066a13fc3218e4f1c863efca9585dd0b164e6a0acd497035e319433f8089041605640de83a3049d0566a4b85010e1e0a3c0d7820b0bca0b1c22f8158858f190c316939a82b3525c0d78c650112246c0ac80af2ba20b920acd4970a02056410581af18ca0a3c044891b2ba20b94082967b07460d7a0d7c28f0a02525c342867f20b61c3c27185c109ca1aa40d78433072a0e4c4188640851f1404a4b81590d0a19fc82d870f123610a422b847482b31a14344867f07a502b6280870f0e2219fc33b857d198e1872044c91b0d2a0e1436b4079808a1a240578af9271901ce74d850100e64064059887f035d002e280800b037901ce74d80730a0202cc02480d709ae0c3c2068013058e0e6c069807914721e0434e407990620cba039c40d072a14042aa807300f2000c1b885fb10fa022440f939e80f315542068079065e20c4044c06f10d628e404483c880f301bc43580ad2dd22222039c40d00e60564163807905e616120acc06f10d65ba437c407980e615546bc89ef00de21ac6a485011d3602cc4458159063a01e42c18b3082b3178c21083a92dbe55343158159070a0e6c4189659037901e62aa806f081a0e5474d836306420e6c06996a92c2e01e409f866f3116038a039c5551af227bc43585011d3602cc035938d00060a3c18e839d0736160c598807301a5222e10296a88aab01bc435888b081a15540448825065d17ee43e85fb06e10fce0e9837081130e5428081bd2936127404485530aae0b4c43e83f306e102262808e9b016603541d480d7323a04ac2b080931b5a02222aac06f10d6222c74d86fd093a158c2aa80d49117038c23e882b14711be6071888b034110362808e9b01660ab4936840d01c61be4435847d062a28e237cc6f927e249d2206ce9b081a01242808e9b01660ab444680d6881b01bc44f840d062a1272206c40d1d35227e2808e9b01662266156888d8fe649d2445c47d08f628e43d8830e9113038c23e8a38910f1c9cae3487f826e5aa2435d599056221aa43ec311065d21de2db82171b2d21aeacc82a92055218623e86c105320ac484248579c460a9462e90dc891b123423f84791c0a0adc722448d90aa0adc814903b1c12123478e48559ca611ec871485388fe11e472282a51c41213e44386f0909b004c9b5483d8a3a145c07183e90026127241cc49d054e038a411c5c50b6a45b445843e7aa3e0f9c3a2871314e5024668580e2810b0244042441988323872409d0a308fa42aa36fd4971d3603648b5871310be1b7a408cf9b30191eb623b84b50f591ece05987b280fb134403e480b82925aea3f2c77b085d1f3e183916c8f9b01d403c806b060e034a30dc6130c1a186c43f45938e86328c58085928f93127c071424589a6033438991ab04461a9c44e91b70e123c344bc9293048914665428be10a322faa3dfc91d29e51eee31588e10e850a3e03582f9051d182e305842119651ed69ef84908df301248bd86f88f6727fc15683108f5b328c38246078c0e1c3c58089308f4716748d081bd009e263a3d0c6b30e260a5406c800f084208f23ced57f2ae11e6e0a782db0f811a963898741046e1c7c35282968f2f1a9c3d385570e811e4614180d28efb18dc15688728ee31554071476b820e03523b4c1b91531111e0a785990d6208ac3c980b90e261d1407b82ad10c6219c5448769029e166405c84c70e2616743a984470d22214c3e88c6b046e0ed40634769a2f606f23b1c35d2cd51d7e3d583108ebb16cc2e196568eaf22f4188414b82961d5a2f8c5f105a61d5e730806a8eab19849dd4313862622023a6c7a50d4e45d237cc8e90a011b0e47480d718a21d0c66391c710be443a360ca21214d18862b180e28bf31ba43484413a9fe477a208c6930a3e0df429180e3254a1132146c4df22da0a340a08139027a12740718411082611ec7e7441389be0a340a0813d1fad104626f828d027204f46fa428d89be0a346e681431d190a361468ebf09be45b42098e6b1dca104477a82c31dee12343104411851a3afc8b68ee50d6654b443d8e7900c20accabf8859096a0d741a88ef913463b6a146d16d051a21040648dcd0bf23bac24e84108bf317e426f46219dd617e60a48e8c882704d40978eeb093a3734208cb8f01c50f2623e80e2862f45bc071423f9d3658e4a4b41a78a460bdc31940a988d2038a035c06b0f760f240d3823f0152)) (q (ReplayFast.packedGroup 6 0x6345209339120e226c59b839b00fe23bc1bf40e5805a069c03581a517520394c498b6681cb03945f78c01023e30143a7856903e2034c17e989883e306941c78ba8834b069c03580e517de300408f8c050e9e00b42b483e303e2272c8e289a9034a2ff49a98be514ba5a320d6c02d30c224e20d3c11f180a03945f78c010ad2069cc818ba8834f03945f78c010ad2047c60298f516ce0c043a7802d230a2eec1ef84092a1e3f241678fa8823f15a40d38b6701ca2fbc600811f00d6149c180802d035a2ea40458bfd0ad200b49228bbb04320f6c3198374835b461412441a781ca2fbc08f806b0ad2069c5d4881901162ff4b18850307ba1d24bbe8bba834f15a41f09631053d047e2b48c01005a022c5fe811f16ce06745d483e1034a45949e991191776071c4288405077e220c17b8fa8833b17242b4411f805a047cc498ba8823f00b42b4811f07b649145dd411f8ad206740728bef1802022c5fe8523005a047c5f28557081e3f0a08fc56901162ff460080e517de06b44c6893b2542034c1d181a7166d0396600827500d603940458bfd26e22d9c08f8ba906325a92072cc0504ea01ac600856905ce2ea41f182c705ce09d40358c01005a15a45fe80e516ce63cc54f40e5975230140ed84bd01ca598a173cc0504ea01ac600802d0ad20fac5b383e5058e0c447e583fd04910b1e07b802d0a9e4d4c2f187470cce377c5f286052a7e038cb65852b1f9a3f0c16682fa84eb30042b4830104ea2ff41638c0505ce0c8418e8b36864300b41f58b670ad20c040c485e32d622f9429983212b9a2eea190c3e507fa3f0c2e78547071e4efa18ec569058e3004180839105cf3014016856917520b9c5b398f328264b52173c56931ee2ea2163c275053f022c5fe428f8a8e038a13acc0104ea038cbc1898d1276174c32585690602041c20b82c7180a0a3c14f42c78ad203845b38a4d07ba2ea42008bba84eb300429d8569060200b413a853f2c3e3eb213acc0117ca09d41638c05035a263449d853b0ad20c0420b82e717520f849b88b6685cf2cdc32581070ad220642bc972916ce17b45dd42c7966e17543258c010ad20c04083829f890a2ea41f7857916cd09d66008be5035a263449d8569060209d4602828f805a15a420b83ef07b20f7c5b3890f177509d64c6893b0ad2206c3b78b67082e0f641ee89c717750816102806a84870e7427f41cb879e2eea016c02d03930e741d641a58ad224d44c092a1222e06b453280d317ee2f9458e80e2823f2034bb4972917ca1afc5dd40e58ad2290429a852f01c62f943ef934317ee10ac069402d8ad22a7c0728b6703a6100c0168ba9166e15a408f8bfd037213c42da85c5034a30140c383ac834b175431d818b0ad2202424282f705de300406993d114c22fbc07184630a3a19544c091c50bea25ca08fc1d3040201ac17a808b180a4b5431f824281cb00b45d4856903b6083c1058107011630144c88c0105ee63da016cb37051e0a7c08f8b67041600b40458c04805b15a408382751802290c51f83e5034a5d5c96c81c903960bdcc4c85cf082e1d3c029848101ca00b445f41a58ad20f948b289350bfa105a08fc29f051e15a4100926f03a601ac06d9593132a2fbc60281a518021d3caad852711c62694180878b0576047a0d2cb370ad248cc087816917ca038c2ec862d0a3601d48e581a512c50a7e147820f245606e2147c56917760f141c284fe84eb264470d8c04834b23cc67093b1034907f615782b5201d07960d087f10b9506be3a189e0814f229c05387f307f1029e453886d0e7206bc06a8061035e229c2ce83f907360e7438580a6835f229c436873500c206840cb88d320de349c3cd879507f20e6c05688a710da1cbc39a821f20de488463383511ade0b44a614197a9ca063e1cd960a814f029c26f806b01a606e432c901c82b7118c0f241598502582a03fc061120e0fc403f40adb016131a043c21f0d5a021a044c6a7010f1b9463340798d222a340c74045a8f237ea00cd497003210b403c40198a0219dc33f857d008a191c044870f1236525c17282e712c21014043808b0fae314462b910f03b2006412783a30736083c34f4087808a246c17384050a021cbc1ca404580f21404388891b0d0a1a2433f9497010e02b402281cd02b258fc689934b0e864d340ba415980f201140e680ad0a021c4434286890cfe19dc0ac815b0e0a54fc0bac50108ea232c529851882b7246c0ad4159808a0734056891b02b2056e63988ca82b30114056867f0cee1c149a685e3008a02b404380790a021c3c48d8689292e1d0c35487bb09c6344c06692a5234e573c3aa404580f2022448d86850d1219fca4b850119be3424022824f085a0b92022c0ad010e0114044891b0d0a1bfc3e081af0a2902b603c8e6d292d021e34480190022021c4c780ad0a021c3c043801900221a246de94970c0205d2043c501292e19fc344868503fa0a3c03c81cd00220074044891b02b218242728275010e0a7c33282e70256049c07b815b0c5a117c42788313095021e0e680110032065c0798413010e0b9409f83112ba242da0acc57f01121404387871102b20a7c32494c682b31404a4b828f0cfe1a2434281fd00f2022448d82e70256049c07b80f30cca0562147c6850d1219fc66f90d683fb294c86b4159839a35dc0ac815b8622) (ReplayFast.packedGroup 6 0x18dc30280230186011406e802b13c23a6c53e880b0f6e0712015c04502ce00ac0a483f48057008c15d80dd005621947f4402b8046059c15d80dd00561ab413f98370472012c31a863727ba21641a881ca805701140b380dd0046072415d86350c6e030c01580d303e21b8c6fb8fe104ba3e4a0f8c6370c6a008c06180dd02ce01140e482bb00564f74c66885903973f9c7e88f4715623ef2015d3dd04a209a401541c9828e09f426f41678046030c06e85cb10ca18d431b93dd10b2059c0d6c2af057642f48538f5d069a2ac427f83512135059e01180c301ba172c43282af057642f431a85f721360d041ad84fe81bb011401180c30c6218dc302886701ba3ae4ab895610f5e051c0e240dd80460ad4433804501860374ab895611c1e0b04790810900d60524aac40dd8046219c06186310c6e0374087c16b11a50376359802310ce011406186370f5e45d413d84df0292007a022c023018618dc0228867055e0b141ff90b300c255fa022c023018618d431b88590066276c9ee8045278e09f46af82850676034c3fe8061039a0aec86e90ed21ee1b741ad89b51ed5011631a86370046030c4ed93dd00020aec86e8315093a0f2487640238c6e008c06a863501ba038c9fa810f02ce04fc6d0813b008a069e1b58490808b18dc31a93f501c6069c9ef871303421d04a348044834f1f5c0c7850882cf43840b381a709b61fb41138d1b01921ee470341a782ce03540f193df0e26394434c9037060e0af400493af01a5059e87c9609056e4f7c81b410f8c6e008c06a8867021e04e409d8180821f219c31b802301ba03540878181027a059a0cec13d0d1d043e433863701aa18d409f8da10b4e36849fa80e327be4064435847d106228e206ec6370046035406e810f10ce060409f873d0b4d060618793df0339043e01180dd0c6e03540c0810f0276078c3f641818c6a18dcb79410f8046037431b80e5008e4f7c6b1818f0921039606a8699065e1f5c09587130f2e06f416a837b0d45037631b80d50c6a01840a0813901ba219c22f849d1a361a9c8ba84da81bb035409c8141027a037424e8d1b12e1037606a814127ba012447488f6804718c401180e509be03745038e9510ce09ec38340dd81ba18dc31883e901ca008c304860500c2159c087856d0206579c166867c821f03940358ef310ce1192072c02305da037431886350c6e187c3028061039a177c1f4844d288e1ca44c18987126626a426290510f16129c0718749280a1a4a011c0dd0c6e060408781cd00463b4c39483e88047008c0c086350c6e00cc06e86310c3e0ac42ef83e9089a0394a2380e31306152c49992b30d25068e76682b11dcd0606318863710ce0602011c6310c6e008c2e5818191a655c40b5c0a72afd008e03580dd0c6218d431b886710ca3a6c019876900464f740d1810f0ae206041588ecd034e06b40b58f02835b0ac476685e903464f3c0b5922c834f17a404e8283279d06064338ed305f2159a06ec631014e03720b5c35106b63b240b58e7481bb18dc06e80d50c62060403582f51db2219c3b48ed31c2a187c304860503f6440ca698e8501b6281c22995e6830318dc06e80d50c62181426f818110ce3bcc3d7856d035a09ecab041818c6e037406a86310c0a069c4f0818113b629f40e2c56d035b0b0416195e6834f03741fa41699dc6372c775815b893a0f2206ec63701ba05a409e814102b6059e4b893df0d1d056e06e815b039a0bdc0b341a584f6582a0b4c0dd02b6073417b8167034a056c0e682f70c6e4f7c0b4818d870e361a0adc63700c206340d0815b27be21a4248418d80c218dc433818d27be06960398628831b01840c6819d943a361a0c6c06102d304fc2d3415b80c218d431b81a110da4f749ef834301c61fb409f9129023f1e9c02240dd8c62029c06e40e5a6822a8c0b287d301c903763188637039a0bdc06e910302d20fec4338ed302923bb206ec1cd05ee18d431b80dd023e2f7c0ad872902d33a3c0b3c8670d4503760e68609254e037417b86370c121a8c7458e8510ce04d474781f30e520f643198b2c823f047c17b86350c6e1a8c433886507a25aec27f93dd06b650da08fc631041e0f4412140dd82b6511c4c288f30b9a03740b286370c1207e408781cd023e2cb4a428673173d056e06e81650c6218d430f860917e6194c4c288f302b607e45989257290a19cc5d1415b8c621a0c06e411f8c3e194c4c389a90e520bdcb46811f1449037631a863701ba2f7c318861f17e6177c32989871352043c0e6872905ee5a343c7811f8d461d2436d886711ce0524195410f8c62029a06ec0dd01ca0bb40a486a31de239dc433858313b662cc77140e58c6a18dc07288671d364f742ca40e5aae24f7433840dd8c6e21a443283fb05da0c243da88f080ff18f498a85aa805b03940168c0500fe64c45b3402d80fe2d9c072802d0ad203745fe9233021e22cca948169038a5b2c7ea40dd8ad206745d480dd166e1754242811f05ea01aa08fc56900fe06b45b340dd8ad201fc5b3802d241a072a03fc19d03b601fc06e8bfd0392598a06ec19d175201fc60288090ad20f840c680e501a248cc4c8810f17de2f9406e968101c6165c0ad407f853e06745d4856907c2039403f806b2c622fbc2b48a4125ca4ce40b38bbb166e144c2f6407f81ca06745d4856907c2))))) (q (q (q (ReplayFast.packedGroup 6 0x143c00186452e36378452d4203915225020eec07d020202743a6957f0006191430b86112e360afc1c4916b04460b0416191230b8611c428284691122231c07182b9064a001c31481c90dba034c183934d0426156474541c9a05e0ad4775410185820afc15e82c3044601f432280030a2216c42e185b708e20404b2591750d4e072442f88368393077430e410180fa0a7c6d082c105860404405807d1b42579c2bb820310d9040616182c10a2211a423785b100fa0a7c001917b133a0dbc080854f07e905c6001887322662c0411786d68203038c17680030ae2073418380d304721b7435b828d22660aec07397eb1fed01f63228003043212a4b0f81710a82151403e82c3057a0afc16081010a22170c2db846f0392453c8918275058a62cc4b542c584321cec5808b0f03bb263c0ee427584321c1c39d8b0104ea2c3a0e4c5450a8212a43228003001e0ab4c8781c904ea0a9e92f887084eb0864a978a531432150c3e88a0710c655620e4c00f055a137c10c84b50006072413f8aef009e294c50c85430fa2281c43184f880fb05c42a2807c84bb09ec00d41718952000c14f801b02e20c1c8b6895082e312a414f807d87ea006a003c513000e038c03e806b0a72148412e827524662fb415c876f02e237942c7429f85860b042864275800e038c03e806b0a7214dc0308bfa81fb01ac290852d0a7203f40688bdc80fb01f412ec061000e144c0e6934d00550926aff98370fe61a2a098c8531712215423d82a521050306001813080fb01840038513018212b4124825d0efa0b0c13a807d25122fa40e7407d80c2038c289813d027204a40669739091a0e7c35a807c84eb144c06084ad04ba1df40038003043a1adc275865b00aa1bec68283590911097612485130182001c071801b04ba09f413a813d31663b0213ac01b01c6000c153919d043a21ca12ec01b22da266c46788388493144c06084ad0492006c13f8d1b1331092600181f78efa04c6156882510e10306060813100c2212c00380e304920732098c0c100061cec030861b0a26647ca5585b10262454c0fb42498a6a039a10ed1770ffe4c7a0fbc061000e61e41cf41a5b21e12a4bb540c1834a01840038513039a0714c3c839f321e12a42d685bb0b7216dc060850a83df249c1cf41a58c3201840038513034a006c161934b269a0e7a0d2c1a50c32144c3e78976838b190c322842103ed001e0e28307000e07bc10e846b222a1bac407916d00360b0c69741ef800e587c0e28061039e144c9a681ef1d4a07da10ec513269a001cb0f81c5060e086403081cf0006294c2568e3b1336006c44c81f68433087c111801a83ef18a40f8c6930a4611320f7c0e70a462ecc1e38692838b001c28980612c3e537c9a68ad10571053623491512796179cb3840dd85820b0c8a840078a264d34003806101b9043e1f4853108990376035858d17c23adc5f140078a264d3400340238fca278a003c061039a144c001851908d2001c09e81310286008c8a8409d907e1b82011d87f311661548b691eb13ed001e03081cd0a32144c003936922a2186416182cd03e6008c09c8099075e0324c564023a6d2186430b861108d219140a688eb3115001e03081cd01ee1462001c6050c6e18c4011809d000601840e685192a7e00aa001c0dd0c6a18dc00193dd0046001c0e2810f01c6072c23c81a2839741ac514410f8c6e008c001863527ba0374003810f013a181431881c5153204b470a85130c12026c04c8823041e4da40fb85191b1607320e2c0dd0c6e008c001863527ba001c087809d27be04dc2d3410f8a26127407181c527be214c5154007813a037431a863700064f740118631050a1ab400380e3005607340e2810f2bf907160d1847b034f0874220857a8347068c15782bb214d043e1428513008e4f7c0d380d70f3228c4b73400780060a1431a863727ba008c289916100060a14356809d01ba18d431b93dd0046144c318885901a657fc11c85cb029e012c43280f70b2a06b40038bdf03460bbc25b8ed2813b037431a863700064f7401185130c6201ac06a810f01c6059c2e5876910ca17a404e82850d5a126c2348c9d0e0659342ca409d80d6043c07180d50a264f740b38769093a02741ce8f0282cf137c13e827f0939043e29b852d17c1037600186b310ce18dc01186310c0a0374087851300c238e40e68519280600aa06ec0030d66219c31a863727ba008c3188605008e4f7c9ab80450686038c03085130fde0a1440140458a2607349e5850d0a31000e01186310c6e182430280dd0006219c02281c5027a049c01b8166838b5584ab882c100c2059e0e6851926d200aa022c0d5140e5584ab882c1057e19f2001c0230c6218dc3028003065e278402280d48007008c318863710ca059c03580d50e0e1c64001858d03b6472475b8be082cf037401186310c6e18140228e9b0a7a140486b8d09024e04dc059802720320124435847b01c64da428c810d814e073206ec0dd2d52037401185130c6218dc43380372ae21f5c06a81e3039a4d2428c40dd8046144c31886370c0a0374433810d00c2073428c802b28064da471c91eb025e3fc424e410d80d60354ab082c10219037601186310c6e1824302804501aa1c1c0f78718808b144c03081cd0a3200aca019369025227da015c0e3074214ac5f040238c62) (q (ReplayFast.packedGroup 6 0x2400380ed033a228a076c01f00120504049c149315900964518d1b11ed007e0048007004a006c39d80c90126007c076855701f609fc68d916d04724d3450a985702460e740fa412381e64d7402e40fb803e009407685570012006c39d819513d5007e0768307003d0376091805c803f007c0e680dd01c60024012801b01a6582c36e98ae803f037400480250036346c418801e81bb024c2108009004a006c06482710e76000c0768149027a03ec13f919922da4f949b5934d01ba21bc1d881b5105d03ee071800731660252076c4df0736024e0048025316e006a012c025316e000c01282712c8e328c3598b01013a0324004800701f6013c11684df01a6073404980e324021b7404a82690519024e01280fb045a137c025804f001a1acc3a08271000610848c7964719462c0404e93cb01921c84227819f040604d40a487f301da526c04981cd038e002403e800705da537c1c28d0b049e118417583d9040e0e4c79f8b61166206240ef891f1202241422e849712ca273c832420781ce5fac92b864f131a261c49d89a90f16105c33640edac8e000c0764203804a032407d804f0006591c076849c83eb083c7ce82a31d15067e2b0934c81f7009435980fa828f07a40f5871681f709ec11c409d808e5394210971a804b002403e8007004a027407d952f082903ee003807d001200940cf809d81aa15b46ab40259152002400395612a5e136a004c009004a137c04e871305820afc15e82c3044601f400394df053e03ec2b7856d0e7633544d8961504461cec26a85e714a62c041718a19050e0d5c5ff40fb8006019c50380fb0cea19e4359905b1ab1019e32485ef0cfa019c22c40fb8e26088c0018cd5136203ec32485ef08b219f207dca071fb60e6c0f94009804a137c04e871305820afc111807d000e000c13f80090d4e0a7c3768b130e062c04171856f143219f450396d91ab1019e2dd91ce809b082467b4025809a03ec18380d3057a001c012804d01f60c1c06982bd000e051c0338004828f051c4189036828f0954418906080cf04e40a18d58809b02740a48147028203ec18380d30e260af4026800900ce36fc15a8de883e718a4336404d8292051c07d8307057a01340e6830701a6155c07186dd0292050407d883114b503ee18380d3039a027439082bf0586001c1768003044e55fc359952d015a212c4b7805d01f605242ab855b01c61b743c789ad134e47b448c98b904ce21bc3e68831070a0e7458f8a650cae3f1207dc09d060e45b4a96960b2afe0afc4bb80c186a20e2204ec09d018252049ef83070282266a060c09d07ea02741618007000621640e6830701a645b406081f311ce03ec15d86dd21ba4654c66913321ee3dac33d89b483e7000c3568239001e0ab467d887081f7292487640c1813a0c1c13882c1057e0b0c0a485a90006030406e9225226607cc4e883850cca2d8a06ec7f32a75030600188452e42224443991890b66171c2e186b7071207d44b3823912de02f4c8d409d857a001c04e89db01820c1c0a380d3062a0932060c007013a276c16082bf09be081c38387190bde0e6436b409d800602cc15682a6812b09240b482a31c4501f607d8095060e034c04e800f00fa001c09c8141008e080c15e80dd01823922101c09d008e02540a0830701a6073403e800711ee328c114920101c61b7410940fb812a0c1c06981cd00fa03ec1018ca30452480404a81cd060e034c07d8203000e01f411480e30dba10bc146824904d30a8c0a48f9e845303dc2a5814c8407001c451854b01c61b7408040fb812a0c1c04e800f00fa000c15680fb2afe465443940fb80fa02740078095060e03dc161965f0182073406980e30dba0af400381c9028e03ea060c2ad00060d7c00480c110e503ee0a49566812b027403e800709be035414f820308d20254134822905860afc16080fb146e5fc430c83890cfa1c1c8ba80090d62127c028835312b909a626f8095009e09fc685422980fa0a7c06a8a7d2ac20b2c42f839304521b5a101c0d509be15c407d8d5722f609f411686290ab209fc0b440fb81aa0b0c15f82c129ee281c4e98d592afe3f6204ec07d013a03ec10180d5000e09a46ab8571053f08a40e1426981f601f404e820307e9092677582a32111080e0718007039a0c1c06986dd0406328c90082132a8a10ba109d52f2c160f2a101c0070202030c0a088f704920a32080ca7d0492210207dc09d00fa001c07d80f70a9603ac0a680d7114503ee04e807d000e0354080964707ea355c20f85470596558407d8c9710424bb2080c07d01aa137c04e800714fa228c10f826904fa09fc2a38101316605c4bfb876d16a9040653e80c58fe6523a04ec07d0c8a001c001822305860afc16091230202184430b809d07125c6c062887303ba276c101854b227a1c1a101c00700065c6c43981dd13b63784b5d41dd86b2523a062c0030c8a040430b807d0c225c6c15f8389095e027430c822305820b0c891957f2c9645d43a686b103ba143c10980c501c6080c13ac1cd060e1b7406940c58a1e11dc2a5913d14f601ac26f8a0704a2446c6788a7717be031473f8e931d122044738421385820b0c0ee850f00fa040404e874d2afe000c32286170c225c6c11182bf2246084c2a5913d140e296a109c07d05860b0408086110c2e0274abf874d03ba) (ReplayFast.packedGroup 6 0x57bc04080dd0716051c8c788a70e81051e0f3814681bb002c0038739115203741c541df833e06d40e8800719c6002c42f80e300b6000c0a78b3d08fe007c027917b03c207a4454820e83a3038c00586b3000e2c6c07d917700d1025604a8479033506d6453800b2afe22a40da419f9152067a0d6d0ab035a38ca0e3c169171e37320cfc1b5033d07164b7866c836b016c005873901ba083c1d1839d2a59067e001805b0016001c2ce885f02c2067c071917b2afe1eac44a814f05a60b5c079884f041e06d4069838d073218a439141b59b860abc27b92a8835b11ec852419f8e261acc4eb804101f62a4c210820f01c201740cf88790529067e0e880be833b280485c40ff9c6e0abc6e840bf8d661c4cabf80bf0f260cb2015c60f0dd62c02005c0070016083401540e592de45aa015c0e5000e002c70a8e9b0a7a016c0018873055a003c0ce81a30056038c07f81cb0d5a2c04376823881ff11e423e8033028a069a015c007001638540018873055a003c423884922663a6c29e80eb00561b5a075c6ad08ce08e2015c00700b6002c70a9225000621cc42282ad0bce14f474d80e5033a183442c947108d62c04117819f28e2171474d80eb13ce00ac2b181cd227263340d683608057385405c801d001e14f4019814f005602640e6820f0f7a0b6407f419d80064f743b1931e81cb001c0058e151d36016c00180e510e644cc30b8845275a467421198df00ba156c8bb8591041d03960038e151d3614f4072871d0dc20674b628dfd03fd067602d800709920874009931f22da07fc3f58c990136198423391b481cb001c74d800309de637c10e400b800e002c28080e506ba1fd2072c05b027e0394003800b0a02266c00188732266211436b805d07021af2005c0e501961df400587f31e0d002e072805b026e04fc003819d037a002c16a93d50399067600180e5019607da072c05b026e04fc00380030302039405982ad27be035c438887320320124435847b01c6016c09f81370591039602d813f269a001c280804700b6035c09f81810056043205ac6ad0bf257fa02dc007016a016c2d3402b805603ac28c405b816a016c07280070e79039605a80e500b6032c44c80b5000e169a072c05b000e033405a80cb033a03943be419d816a001c00185010fea047e89986d681cb523cb5440b580b6001c0018135016a039406587390e66047c26382ad033a06d40e2857f03aa30248db41c5839e032c092813b026a001c6578d13155e034c7dc808300be038c36e83a507fa180c48982e9073e4a4c0b341b58006016c09a80b501ca047c06582ad033a131c26987390276001c0da8caf1a263ee4041805f038a20c494a41c581a607bc4fe41b5884215fc0ea872d0dcd067606584c709a600f409d960b29ca182c0408caf0dce263c2bf872c823f047c072c05b016a00f406b88e902b2001c0018cc7238e443c42f87d6816b02d4b7d80a6816b016c05a81b527be1c4c0728bc501c6001c3a086a7033906d602d8135016a02cc15684c7000e137439c81cf019a054c57c82d70afe075437391b7291205f60e28c0a826b086476240b5816a047e00d819700b502d605a805b000e035c0238880816b016c003800f0196047c0be805b0196047c00396e7016202bc05a800329ca1acc210957d0916463c4938876823f001cb73805b01ca2f1407187ab023d039602d800701ca138c22f80490d623b1406b88e9016a02c4b7385630b250396001805b000e03943538135044602cc38984c70f2e054ca5d82d301de06d438180d3283e35543a684d3222a06ac5a041b5ac165394377835508cd04d6072805b035204d2072c05b093a13742b18ca30a96001c14580e5036a217ca248b00836b016c26e8003026a085c04e40e5893a137428980c3000e000c9ef80b30e260ab454483a901ca20a438a8c09036a28641b184fe836b16bc25985b7093d0676a9e819d055237a423e8f7e833b3e0c1548fae82cf40bc15490aa82833e041548fac826b001c4404123919655b423c8d1f201d016e003805b153103b604d95ee80b7001c0768a9b00b6075a07dc0972bdd03b600395e280b703b4003800301f6212c091815500b6034c35980070be2212c2ce8003232a21bcba886a51062255202dc0fb01da1acc00380031096048c0a582db12de0b5c2f881550b3a041c12881350022013c116804b0c520a0c0a085072afe4df43b9805b0f56061407184191cba0a841818de6828303b4003859d109604d4116804f029603dc0aa87390aae038ca9e82af03e63a4209ad4890dce2c52091c2910d66167402095ef13ae53bc657898f064a1b9cafb815117fe55fc6a6926681f703b435984c7015a003c1cd948881db001c7a240938be206f203ec4d52e29007e24e809501c5002626b89b2800f01840038009003e01f4049801b1b4223da049c0070012007c07d8093020203b4071827507e9040684482a521d9024e03e814107e901f600f8009000e228c076807d0202024c2b7410191521b1207dc01f0012001c36d802501f629f413f810081f7346c00d8da081db007c00480ed09be03ec13f801b01aa29f207dc0ed09be002400f80fb04f629f207dc0fb01da137c004825d1b4103ee07684df003e00240038003114623dc0b381952ae60354067827104fa1ae430584d10162048458740ed803e))) (q (ReplayFast.packedGroup 6 0x6141e88d49001601ac06a867b06e2113400991311b5e1a4c2668525061d00de003853d108e212405a8a2b0c2e01c4535886101c5005600680071c2a3a6c29e8003114e21c44368847055a1adc4a5800f04721ba43d4400d801601ac0038739001a06843d287ab0052525c03e8db8801b0db40068739001601ac003801510be22b43d5803702260254027917b27ba45b42ed8b1b260e06e407681d6812b01ac24e809905ea0abc39b8168806f1ce4014c00b01a9005639c800b01aa00a4006821f0006005401b8cb080b702e40854045800e000c15680b6806f002c03580070006234c085824701720ab41b44029843e000c00a8cb1001a1cd439c800b00d6001c8b68029093a1d74235848b0db2234c169810a80531cd411c800f01c61fcc014400d843e1cbc39a800b00d6001c00187a50f4e201c022960b0472044c006800f002a32c437980e300520d6446982d7015a209c1c49143020900a6005806b000e000c43782ad01a601dc59e40158d021fac247400b802a002c01487a700064d3c0538029806e002c00a86a7000e2164065805b292e10d411c916d10f60cec014819b11a6218c7578e730d421f844db894708861eb4222405d81b2217cab8405b806e001c04a800b002a1a9c38987410196001c01b859d00b6000c1428239245a02b4006800f00221c7c02e80f102660b5c0608c0281e3053c2ad839d041d032e00a8283019503b638980b9086e0b5c373829481c3263c8c78078819700dc0038095aae220c400a4037802a06a401b40458e5e1e943748406806f011402d8127027e00540058007012a03b40658643198e302c3a68037073d032e003800b002a025406580a31945032e09a80070016005402d813f024e025407686a7000615f458080cb221e0734070872f0f4a123c64c86d681db47ac353850d0e22028c3a040e1826a0254022800b002a1a9c36d80030196073439787a5091e32c43f482770fa618a438d40cb826a002c00a809523d6016c09f86a7000e1dcc3a094a50e264d349f28174812b011402d8137024e04fc00580150d4e001c001821901961ce426980cd00360ab40e791ab02fa0254382857d14a61f8c12240958d9a1b1c3df4045802a1bac00a81a9008a016c0058739039e0054353821914a6001c04a813f003605f444e82e2808b001c00580150d4e0254070804508425394663874d1895025610b857c808b016c093800b002a47acb2f813f0d4e001c001910f012a53d402380450e9a1e9400c8740808b600c0d080450d31038600580150d4e001c424885f16021d0410f81a0812b000cb8d40158016016c00a813f026e02545e284e308be01243588a03045616f42358ec50bb6000c303971a81bb388c23c847f1c4102ee844908308f6389205bc24706d1026624e80e3013202dc4098e30816f11e423f8e2e813312740d680e2812b002c02d8015026e04fc003819700971274071804b02ce025423d8e330552382204acf672149012e24e80e300623d9423f8f5b102500c623c847d00090056005805b000e00c4a4b956b0e26012c0719571002a05143d5805100f7014c23e807b0ded014635884d50e81005600580070062525caf9800306620144ab8885f01b2012c071956b064611e40298015029e0b4c07b80ef0f46111c59f407b85520abc6e0405383fa22bc7664015800e00c4028804b2ad6002c00394972be6000c198957110be0364071805b037e12fc00a80e10b36023406983a5114e1b7414b4051800e00c44549570809702542b08031000e012c198800b292e57cc001957110be036404a85570522152c15581bd0c3a0754389807b0d62499c2b1805b00a6384c0fc85e90326231c3418050812b012c0038031292e053c03ec2d3037901ee2ab85630e81014e02580070062525c001800b2be60cc4ab8885f01b2016c39a873b0d6208a424e949b24ce04cc9bc84be8097001c0188003001655c442f805b028a023c04c934d292e57cc19880d9002b525c25f8403002900c600586b3012a03b404a800b000e00c4469804b0aae158cabf404b80160254359819523f500c605b8095042e002c35980070b3a016c001885f00621ce42b18195093a053ca44823927ba108406e91a30bb6187405d93a28063002c43180b7012a1acc02d800710b203ec0998557091655fc59e807d033600c40b08eaf0d2e11dc08381cd02e603c4029921b009639cc61489451292231446b807b04a210d419d87e080fb002c00385572afe338c10b80030d661d048c7848b0b3a016c027807d263e468c2c8872b2d0503ee005885f016e025410b86b3000e016c0018195093a053ca4482390842037422886ca81bb07a41cc820e816f025400586b3000e167402d80030c8608042b085e13006065442f8863291208e404d9307093a1d4c0a791b501ba078452980b7065206ac0ec40dda9121d8c9ee40958016001c07180dd01f603fc0a385650e721e6c8bd809502c1051e07f80fb0016001c9a6855b2afe051c0b040ff81f6016c0a2934c81f703ec06e800b000e016c10788d3266e01740b540fb81ba038c00586b3000e2c6c07d9177033a27cc23e80fe81bb038c005800700b6067c45480dd028a1eac0e686dd01a6224c0a383a30761051e071917b2afe01a206ec19f1152002c35980070b3a016c00181b519c633740e881df0082) (q (ReplayFast.packedGroup 6 0x1c00a80290646525c00182912be60cc4425800b0e7200ac0178543080644ac20d402ba52203f40714029802a001c01a8015000e525c001800b005200ac2b6802f0806040c033402f802a001c005817a8057212c0018015000e525c38980290e821abc01b886e8053005400380030662212c00584cb1b5e05ec454857710dd006e00380150b3a002400580030d4e0a1419895f3292e1c4c00d87a70e82132c01482910e1236bc0bd80090016001c2a084fb292a4a4c17486032b9500a60048015000e0a14a4b95f30662000c02e401b800e002414280a3002a001c0048285072e006c4258015000e002414294970e261a9c3a08323000657cc198800b10de4d340bd81db0a86643c7a28ad1239206e200dc015000e002414295f30662000c36f9570802b0024005980f001200a40ac801a801b0a1410b802f01c60a6430a86131b06361423c8d888013003445480150012001c001802b10e2140405982ac8057002400380032942003400a800b0006035426e84d32dd619ac32098350b5a0d1a006c01500120034005806b000e000c01587d709860cbc6f88223109621bc35780d5157e134c6d78a07293a0ae2015c00700120054015800b01aa13742718831009500ae015884b0012002c00380031a92140460a803b0e3a0fcc30e403b802a00240038501016600ac001913310960034005803b0a020dc40de81d308060b4c33e403b8a02183c40b840507e60f0a015c0150012002c003802b2356006c06a402b80e61b5a00ac009001a002c0038e9b292e1c4c00a87410d4e1ac402597f3000e002474d94970e26003400a87410d4e1ac4025802b0cc6024a00ac00700123a6ca4b95f30662000c00a80d910be528200ac00700123a6c00a84cb0662002c6d7817b005600de3318f44805700240039570802b001c0048e9b292e0054267804b269a20c40224015800e002474d873b292e002c0358db901724d1416d896f05ae0c8c38995f3066216740068daf057205ec17c862700fa1984031400980e2002400a800d001601ac00382b905f2014470a8b3d10be00dc01d802b022601f40e0809503da149c08b83bf0f962ecc1d58eb4805700dc00a8009000e014470a8cdd00e200ac2658daf03ae1b5c331839d076100ee01b80150012001c0288e1510be00ac66e800b00d601c400682b905f212a4c878daf0dae02542a0839d0075025608981e900f900de028800700120054005803680c70ae403585390a4e038cb97806317e22d7c3e388151c5a0f941f6830c80a30054454805080fb37bc65281171d0901460158009043e00340058007000607fc028807d10e61da442493ad233a2c6c0c885eb0d7245dc2438cd5324d01f60288649001601ac038800d05720be40158009002a001c001885f00fa044c7308067099607ac30e8cc52b86339203ec01510be1acc0288649001a01c415c802b0012002c03580070172131c08181d315a201f41d8839d074608da03eca9b17fe3292028c00d00e20024003802b03fe002c03582b905f212d410f800310b2281c0a58a9b1bde348c7428a991f6a02e41698117194a1ccc2638f8d00a2132c9be8fab05c63e9c4d18ab914a63d047d786ed10f501c64498014807706e40eb402b807600ac00686b30e821c449e5800b00fa01c42b68103146d01c60158009000e0034abf803b00e2005203ec02b0012001c006957f002a002c10880718cc6075a01dc02b0012001c006957f19c6337400186b30e82463c00a800b00d6044cc5581e9006f22a4108402b80120034005806b000e38540d3802b05b600dc01d8033022e046c7698ed50eee0ae201dc009000e005401d805b8cc62a6201dc037000600240038e15005602e41568873002a0034005860f0fe64c7cbf940378012001c015800d00161a1c0fd81031532002c503402b80120054006800b00d6001c0898e610cc600ac35686b92fe500ae004800b000e003400a806b0226398433181fb006e186451b876f005500de004800b00d6001c089800d002a398433181fb0c8a279c70a8003005621143b780e50c3900ae004800b00d6001c089800d002a39843318571043e000c01597f3263e0e740dc4009801603540238015001a002c0358007006e016c210800910be13740679409007602c40d282171a6e038c1cf8539112e0ae2004c05b084200dc00a800b000e000c934800910ba43ea004c00d001601ac0018873108a002417c82b88013000c4398007006e086c02d833b10b201c407191f700121b044da835b04690026023821f0d7200240908b0080e300dc003826b001a002c035847700ea01c48bb84d71636063429c8b3480e3000c4398847109200dc003826b043e1b0423e8a2b162657fa02dc21f29ca1beca9a8f070cea05c201bc00b29010056005801529020054006800b00d6001c00180372afe21c402d82ac806f005402281c3002a0114001803722da53ac3598aa101590116006800b00d6001c00181ff021621bc05c82ac806f087c117817904a20054005806b000e042c05c87910089005600388d3002a582c0238d63043e002c003822f0922035426e84e30e6605e4402868101c603ac24e4015800e1242006c0070006003400a803710e221244258d05092100de00a800b00e20354a408071002a001c006800304d600dc91f4071915a0054006800700e6) (ReplayFast.packedGroup 6 0x2ccad8406580ca011484c88310021016689780a4808b004402286ad04a2024402c95fd02950166022825105a60b7402c81ea81230114032c2850021011600880450242019404895cb06e60ddc0f540658022011412886cd05ba01941b981ea82430044022949704f220c4b4e40918f1a054a022c0112d521c4c051810280230114b548011008a0504c6e8251012204820a0c25b04a63e0a048c04504be00441288c091e8a0bbc17882f305520b4c16a813b039a3e047848d171f0e0b4427a80911bda2274065409187124d1c349404584a20114048960b0d6604841698d2702950246022801104a20bc4179812105aa2a640e680b303da011c0c280d6808b004402282b10eb2096c7f040459d72011202cc35106e6016411d4045808a0994b1e40598cf219d420e40459f2209646fa40119f5e00444aa8f8d04ae3de475c801112aa3ebc7c682571ef22a2c7da8fb110b600a201cc17b039900466908d2304a2004401c837306a219bc8c883a50b7e17aca9e87c8807303940a0801104a200e4337838322da54f40484039874e3d047d38157067e09441b2897d125245b48ca88c91f5615d401c816c80230504110825f00be00441b9837703d603941488f45007a263c02280268023017c6908d2304a257243408059033e0ce4008815f11b21b520cfcd211a4604841da83b71e8a5aa48db80ca80b30944ae480e5033e07a47a296a9018e145402c4141844234846918251319a097c02f803f0282572446c86d50362128c0cfc2d10241050612898cd04be3de47d7837306ee3e9c0f5833d05aa03947d981e902821dec0cf41ed8ef21ef40e641eb877203920f4c3b9057a3d14b5484dd069d06e6294852f01420732049c0930371079e00d854c83cb168400d866683c3023c041871683bf12a40d241d9a46607320eac0a9015a143a0cac1950de107460ca81cc82eb07340ba9354839f189497741c3a67207320e0c061039906e603180bc836b05f407b800a835f000c0d6c3d5005906ae02e80a9017d06a6897809e834b02a4285419f870a2432083c107314d033e08380ce813f041c04f419d820e281a0cdc10703710666083820a82ab041c26f406b82aa01aa0a8c15100d5054e0a9806a816b02d403540ad815a01aa047c08f00d50656310806a8137026c0354083810601aa0c9c6f500d50336066806a830b157403541818ab601aa0bec54500d505ee2a8806a82f3153c035412b825601aa09fc13f00d505260a4806a827b04f40354127824e01aa094c12900d5050e0a1806a82eb15940354145828a01aa09cc13900d504ee09d806a811b023403540f781ee01aa079c0f300d505ce100806a810302040354171860e01aa077c0ef00d503d607a806a826f04dc03540e981d201aa096c12d00d504be097806a82d7000c0f24167800613a20b1c1810065056600181ae829f000c1f3414db23e17fa0a3c2c3098104d691985a48267180430541218626075a08fd6f50b0d0476001811c822f000c159411580060a6a089c0030fb5041600189968207000c8f940ff80064d6a07ec0030e8903ee001873e81e3000c1d640eb80062002072c0030729038e001874281b3000ca0d40d580062942065c0032a3d031e00196d6818b000ca1740c18006245205fc4a101c502f624c80e28173152407140b78896038a05ac55701c502b62a580e2811f023c07140a78e02038a050c6fd01c5026e04d80e2812f1bbc07140958892038a049c6eb01c5020e04180e280e3176c071406788da038a031c46b01c501762f380e280a3235487e82632b2901160cc81628077038c2b0806a806f157c0714035812e01aa017c83b0053000c016401b8aa6038a004c0091f650056089800b829e01aa004cdf9022a3a42003c31b04ae41743ba905e8007001c0058015003600a40178007002a00a474d800322da1ae4004856b1636301a017c8a90ed1000e00a80070052385474d80090ad614f40058003005e4eb4277940f10e645aca4786b710f208e4042820b153100be003801500523a6c004802f0ad63c7c11e402f802a001c0148e151d36002400580030d6e21cc156802f0ff62c6ca37402f802a001c01480031d361adc4398845003600bc1178035052e22b405340358016005400380291d360c14118402f802a000c08f40298012001c00a856b0016560c00d88a9000600546b488a7000e0024005802910e644cc3d9802f07221af40c8865f1fa500be00d88a9114e000c00a802910e61ecc00580070372169a014c009000e00542b580c48037001c00a800310e2212c00d84c30921006e00a80070b9500560048007002a00a40178713052a003c00d957124e2275a00dc035005e00a43898295017a003c8b5801b000e00542ce80090016000c42f803b13ae1acc11c87a1084200dc2dc82410e720eec50b403b8662031a01bc0bd001e275c11c826d084202fa01ac8a900160024014802f0e260a5401a800f002e001c00a88e1006e028494885530f3900de001800b001200a40178713052a00d40df8668806b17842f2946e805f005400394970d66349c004402980123ae4014402b83820abc14c8ebc805300ac014934c805700a400a8007064600ac0178035003655ac19895f31096525c2a191a100a611e407180090016179c24c85c50cbe483a01ac00b09722304081814c8057)))) (q (q (ReplayFast.packedGroup 6 0x31406484d5023201a2064c0c5034e11f43c281a2818b058408c81ca81831b6c002818102fa061405a85130006073401680e50e4e19341ea9587130e26a43c487492f1e19b205dc003005a034c0e7864c811b1ac408c804f263e03840724081837e083a013c21d041e06c4069400b81320a6405d4005800a000c016800b05da01840b881cd01a61c9c013813d027204d4078864d039e0e1402e86f1017e45b4271866f11f21b3a013c00b02e2034c03081cd000a009c8b6808101e20e1406086dd25121ac404640c1a2da017405f80950cde02341264081801605c4013916d00c207340698005028604bc09a8081012a5aec046c1050419009e005817101a601840e68003000a13ac9b580d5004e050c09780c9026a02041218083033e064c20983af05860afc3ab816c81030bb4001802d0dba073c0e4842f0a3e0b0cb9c8bea804f4dac27581cd000600b41ea86f10dba071c15182b501760b0416182bf02325ce481d88bd0cd9002e001802d000a002c9198013004e02040ca83d5036a0302040c0e50016009c4269779002613ac919800500a6026c01a824707620502029c0d303ea55ac191805308f2067c0c986390439009e0058013246600140668027087203940f687650e96000c0168081032a03c41ea809902020e1443c872304560ac416c90d2804f065c0058013000a0232005c00501e2002c01384e3031e02360258081826e0502013c00b019a000c01683d501e203940e6800503da01cc0138b0d087201542ef808105b2086a040c003005a1c9c5158d8707821e1c0ee85f72bd1009e078878300e5002e07880e5000a009c0f684eb233a01cc70a82db05b245b400586e70101009e078800500de009c358810507360832037c323023200aa013c003005a0f540e6802702ce04543178128804f4dac0788b0d01ca000c01683d509ce0e140e68005009655aca4b805300de1dec14884790486020c0c980ed10f2009c1d981510dce52dc0c383d9042d0206040808d118d030604c822b055e05a2043c40303a60b847204005800a1a9c043806102e2031c4f880c10c5e20c40f340c1800a0304353808700c2031c0b889f10d36045c06280d5000600b407480ef0622207c9c380e481df01840e684db07aa07c2074c6a7022e03540e680c1000600b4a968d1b01ca0f54877812906220ffa043c0050d4e006407280f101d2021c07d40e9800a000c016801907aa03c4072821f01821a9c33f86850e621c4c0e2862f01d2011c027816681d3108410f80c10d4e08e413782e501de03a45a380e0838b073409487ed0622207c9c34129889a14d434d81f080331a9c05180fb022e0062002c00502e200941418005838a57fc0028025027a51ea002c1c52bfe034c002802580e603c2002c003005a04a409e806102725ce40e683d50e4e104400280252062095415e888e838b000c01684eb002645b435581cd1d3629f439382c10586210c07283d52e720712106c1cd0d6245b408b820c848f0c8c02984792ad5024e02e8092848b045c4694243811e02dc3784107a25e041a120c19d00ad027e8978243013d001e00390ed10b620a4878423f8bc620c4c8f42298f8208a211ec09b001508ee1f4869330620cca11ac235047d08de8c280e4846b0af453e42318be2525a048ce9b0a0201240484097812e018a115c44d0a3a1a4a114d0b7039902e605c81cc844f03940b781f88447401c072422187d2146c349421d841e011210dc351077908660cd8044842f0ccc16f83b30bbe17446a59762842714ec5c340bb81761bc206ec061023100de01b81cc8177037405d42118d6203ea106c9e3085e1dec6ab40a1814202e40d5420b80ba02f2104cf351e621dd47994207833605b2101c19b00ad08060cd806a83ff118405e41fd81162da20fdc8b3039904c64598130823f101408f40d181a207320fcc191086107de87780e483eb1accaf740f381e6056eaa080e482630fe403085e3006e02843e187c10e1a1d8456088372162056c66a410182620402073c53b21de039a080c8570201018e03180be83e70f540f7c52703be1a4a0f5c13d0242055208dc11b07aa0f5c249411b800611541e88c5880fb04f40598047019d01ae54c811b00fa01aa08dcf451532075c08cc6b3022d01f63d594fa80d7015c08c807d023601aa0f4c7670b3d067e2da85c5017905b602b984b00060504016864d033e612c001802d07aa19340a0816d00ae01840e684110e4e14bc0548fe907d2077c9988129022a55620d8c09b00d5067e29d81c082db612c02b816d039a14d4001864d005905ee07a815282b71ac405e405780ae29a402b8f9d0282000c34782a301923a2c68d815b09c6502c3a1415b9fae37cc0ad8fcc80af015c0af81cd02db01840a0405780ae35620afc77300ae000c4e994631fb1015e0a082c11e1e050415e82c31fb634a46958f8f02be1c4c8d58061057e0e9c0718113020604747e1889d1f023f5c9ed8fdd068a3eec3e2805682bf3f644b88d1b1fae1dd40e041578166033a053c0a70399052e877831082830194090c39b01e101960698045808a00441288065024257fc0a08def055e36fa08ccdbf1bde01ac08c8df2828301941288011008a0484aff81411f1a0abc740414184b26054008407d80fa01aa090ce7b0242095412c8f7882430114c6d8f8c8123) (q (ReplayFast.packedGroup 6 0x4fcc15f8001029e1bc405b8133263e09c410f80950c5e168427680630712005c058401f800a00340e0853b0a4e002400082c103be2faa00cc0090002003416081df029e1bc40e08003000a01f427081e50032149c29d8148803300340e0800902bd000600681c1000a05540a780090a72006413e8001003e0b0416180dd0412042401888e6803f00340e0800502aa006413e814b0a72053c00180090082007c98f802d07aa0e741d9403180fa057a00cc00d0382001429c814f001200640e481eb1fad0066006800502aa002400c82870061006600681c1000a14e40098009003201044ed87130251010600681c1000a14e400481eb00ad00660068013057a0afc16081c1000a05541288009204e368c6d28f2f2196415c15b82b52b5a437477189110e260404070889d1246437c862834b06ce56da009c0091aae23dc2719027053a4202006c14f00820024006801300321bc40df801900120034009814f0de20104368806480830064014800d002607640a78009000a066c02b864d07aa0174125401981e200a400681d90026053c00480050082026432683d50a6e139c1208019044e080a020c00d03b2002400282f105ea034c226853700ae0e640cd4019808200f4191400d800a0be400c8539001201bc006830f008e055c0c6401980de001400c804902ae01bc00c8009001a001417c8003031a051c0248009000a02bc0ef40198012003400282f90872015405a818d0a02149c07180a902360d4400c40b5801a002400282f9029e02649c7815700dd00360378009000a0be40a784e3013200f40ab806f0012001417c814f09c6026401e84e5016a00343eb8123198e471c465956d18a6038c05480e5110a044a071c14f0012082a006c06f0012001417c814f09c6026401e84d309ca038c099800d0e1e044e88780ce80df053c0018009000a00b403781ed006638541ea853905b607ba037c003005a0024002806f0a72044c074949705b607ca089c0050a72000c01680090d36044a0a8c28902a9053e418814f001200141038009047d053e1ce80f08297002491d8004815f02bc0674149996e0f542414147805a044e1ea8112817b168405e40e58ee658ca060c0c1039902363b9808c80a7014c072406f8ee601ba0a1c773046904c609881cc828306dc0e640a18142073209ec1e9039904d63b9875682531dcc108407980f20392092c83d0399047e2cc81cc823b05ac0e641198ee6056208bc14f01c901b603681cc822b19440e6401380260732089c773087d042e0d081cc820f0fe40e6410587ee0732081d29d01c9028e05181cc82031dcc08e40ff8ee6045a07dc773063d03e64ee81cc81df1dcc1be40ed93220732074c7730229038e3b9811281c30e9c68240d58ee6038a066d8f301c903263b98104818f5ca407240c588e6073205dc7730cd902d63b980c6816336ec072409f99ce0392044c63901c9021e6ee80e4810b482c072407b81ca4b940e640778b460732035d77d01c901a63b9963680b72a34072404d8f56073201fc793039900763ad81cc80371e940e640198782039200bc32701c900463b98310801f42fc42d90c2801303c4210801709961364008804d000a003c07280090b8255c4198801900d21c4c3d5937d0cc6066c07f81bb06c5002600780170d66039407884d5009a00442ce8005096a43bc004810b11a60914169871301120c2a004c003005a0f5400b8011009a00143d5875f018a04542a0866d0011003e00b8eb901e2005c26584d90022013400285c12ae20cc438987ab01fe006c1988421001e00fc9a2937d06c5006e210833b07362084419809e802f03c402680170022001400d856b01ca38542ce8291153206740cd808702de03e200dc421009a004474d8017050a072c2b585cb13ce38542ce80052466006c32e81cd0dba034c072822f05260a4466a8085020d005e008804d0b96001407880e5002e016c2ce820100d605bc0fc819c802f004402681a701ca03c400185cb1d361674002822d0466034c03b87710036052a008c04d000a137400880b3019e03c402380728023000c01684dd09ae013428980050b8212440238011019e03941358017023e02ec36080b5039a221c03d4011800a013426e856b1416170429e8011019e02c400e8017024a282c0018663084a066c0c88717081e32d418883830f3d0136002815504f6032426e804d000a055406683a303364e2a066c0c909ba0134ab080c909ba013419b40c9809a018653e81eb2f710136072804d057e0b0c1608061039a00140aa82ed000600b4078872707020f544e381cd000a0c4419985410cc61a4ca6b87231c2d0136002815501921374072804d00c200140aa80c90e26040c08e84cb09b20afc16080cd01aa45349bc40d583320674321937d243e0e6427f40cd800a055406484dd2ab1032603081cd000600b439382bf0582278407890d903d6051c1c080e507aa535c39140c58cc61d7a060c1a70346172c23e87b1039501ee001807a8177385426b800505f20a6415881cd210a02d63b8847d09221ec4515407b86221242008c005019e02cc26e85a6800b00140c281cd016a0604090801105da02ea008c121002101a611881bc8023034c03480c1002101a60028149028a04fc06080b500d23a6cab584d500f501a6002813f030a05240a280c1016a) (ReplayFast.packedGroup 6 0x353c00c800b01a636cc6a7826104ae004c6c98d5d000a09cc01b8062803336cc668826301a5005681e9045005e410a001c01b0032005400182c303d63f92001c003002a01a400c801b003a210c873817122d90076161801580d2007400d8513008a429c16d80231d361ae4027916d002a000c02f809a80470124059802280d3007400d85130db610ec23c86f1008e01a402282db1e5602ac0208ed280d3000c36d843b0a2611e43789811008e006400d812f05863ce40558efc80cf1dbc05480bd0019019605480bc801320340634007800e0022000c009000208ea031c0090002050a030c0010121017e000845a80b7000408c800880af0f3400440558012000407d405390ea0022026c009000203ba025ca250011011e00080d5001100860108008808b1dfc004404381760022020c00103c500fe2f980088073262c0044037801200040344035a60a0022019c2ff001100c61798008805f1dd4004402b8e4e0022013c7250011008e00080d6803f14ac004401d8f0e002200dc781001100663bd8008802f14bc00440138dba0022008c00107d100360088008800700242998001000606b41f4400b80025142004c001001601ec0d783e90666004c00480170d260064213801b005e00dc00682df2d1e461a006c01b0382004c0048003003a198c006401d8002004c004801b006e002c0d783e9002e1a4c04283b300ea056c06d84fd022a177a00dc001035e0fa400580170d2611340018a4b0059006600c8385028100661c8800b0382086410a401781a2043401681af002e004c00480b9001600641d9807501a2066c226823723fe0b7a00bc0d1001600640cd81af002601ec06680168033034404f81c1035e004c03d800b033a01142c48016802700040d7800b021e0344110400980160704000876b00110036000991d2ae2172c3f888d2801706bc005800d01e60b7a006c01b0046113400680190026070c0ed80168037000401c8019004611341f4800b0382011402b80d30a5200d405380a9062d0066011844d0026109c0e083b300320b7c10e912701a6031419940198036002c00c812b02b500660008023089a0ecc2ea801b0186139c1f4800b0382007c00e869301ea0064a7f803d027900768e08985259a260c499898112be14a431184a7003a4fb426280db0e921c840a98a0f03d9007e011844d0016007c00d84e7001603d400c81a529fe00f404184b08047002c0ba401b8016070400d401f801a015a00ec4a52395006e00080031532075c3f88f448033002c0e0803902f5004e0058175046e07041c8821d0429003600080188017003400581c1004a002c00f801d0382006c013800100160744011804f0025009e00083e9002a00240dc811e8037000400581c10006007c00e813f00360fa40168163081614a40508692803700049ef400b800207040758003003a192c065800d00361fc4359802700b60d4400581170446234c30a809c8037000400681c1003e007408580a3009a00fc02586b101fa1c4c38894971196049c28681250d25002e00080270d66000c3f8804d0036002c9ee916d009e116c03880bf0b8a0e64044820e804f000400187f1020a4c7c026801b0015007e0d6801d0c96043200ec001003a007c0018173011608140fd807700da24340768bf903fa2ce40c480d117e22f9c5238131073610f406f80d2804707040a280c103a1007e00e810d0359007600e81730899007616f801d089a08141d9401d800201ec07881c101d60e1422680d102620ccc21386930bae089200cc3e90a2e1a4a00bc33305be113425e8426801b006409b81c1001a060c74d400d8002051409b812d001a070400b8831000600fc52f87f1003a010c123808e803b0704006812d002e00fc0fd801d05d21024040401d826e0704006812d028a005c1c781bf03f6167402f837706f2029438b802680330e140064017870a041a006c001002e070409b812d023a00040e080f91c2a0034359801d01f9005e09b81c1002e03e475c8e14802f000441881fb038204dc2ce8145000604b400b80cb01b21fc438986910d62091c11e8052802f070409b8145001216740968e9b0ad6072c0f68281002e0b648b6819f03c2020200bc0011d3611e40d180138d72116a006c1c101f20e0c17240098002000c01583230fe200ca002c66f2b921f22000c00d000a05541438001001a07040a7800300121bc404a80170032004c15f82c301fe007c05981eb1f4a1b2409a875102ba30ac3bd9100803f00340e080010012053c3788095002603fc1608017000a276c0888e628027005c0008009029e1bc404a843b001a0704009806109c603240114019800200240a786f1016e025400680050032055200bc0010012053c37880b7012a00340028155002e00660d98096802f0024000814f0de2005c27080b702660034138821f012a0014067805b0205005e00b80090002053c37880b702664c7c0068271043e02540e080190c5e168403180bf00ce007c27684ab00f1007e10f808c8033005c0048001029e1bc498f800d043e02540e08003003203a434d801f07fe07dc008401f801a070410980048033005c0048001029e1bc498f821f012a00340e08003000a1b1445180e70021005e00681c1029e000c00482bf0586037400c919d002e04d400f8750802f002400680dd0032))) (q (q (ReplayFast.packedGroup 4 0xe4199880d0042099497e402180421d240354001811600ec14780330001002e00595c4803743fc8718f6f0faa1f72004c047005a06b40088027000a0484069801b0b02002427f87d9208243fc13183491cb2558c7b84009808e06b4008802d004e0484069801b003e00141ce83850766109c00e800900662aa4226808b000202a414780bc803f004c6b3401d80ba20cc0099104801306b41c28427073a0ecc0c5801b0ba215cc0088047005a0024226808b066620ec404801d009a1a4c021803f00fe00ec0ff401d805a0044013817901ee002c87c90dd087a019c0ea4009803604840698005008e1aec01681ad0022009c325801d0d2600240068a0914f202b401a4009835a011c00286bb003a0024349401d802200b4273803903ee0cca00dc1ad002200142ef8d7911da11340b2801701e205dc1c283b3084e00660c589c0802b011c01681ad0022009c0028581002a16041d1839b02fe0ecc61084fe802b177c1cd87d909fd002e008801f002e0134032844c800b03c41ae8385073620a4415881d084220b4002800b01a60144c0980370da6282415b80148017001407887f70ff21f9c1ae839b105220ac40e839d084220b4005805b007a01640d4813902760154114809312361a42002c0f10fee1fe41ae8385073620a4415839d105a) (ReplayFast.packedGroup 3 0x17540254007808e0004078800322da20c4805802313c1000e141828900e5000609080090002011c01680d322da003407881af00e6002c00a80130076000c53e88f7092a06ac026400380060af41618006802b293c0119288801b45b40aa806080130004090916d005a011c09080d30012002e015900b13c201045044009808e2084006802505da06bc008844d00d61d2402b4001835a000406980090bbe00440028d79089a005c1d1838f11da0ecc213816500310026000801501a500060048047005a06b40088027000a0074078838506760d6c8a5839d084e177c1d9801f0ba2062c00d800b0002113455480ad0d26)) (q (ReplayFast.packedGroup 1 0x3a003c007008e0004078800301a600c4016802b035e004436d8151106220d41ce808707660ccc0298693001205e40a684ba8013004436d844d0372) (ReplayFast.packedGroup 0 0xa442c8001008e00b400280f10006034c01880071062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42319 : (runProg 6 (evenMask 217) (s42319,get4 s42319 0) p42319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s42319 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2992,Z7415,(R u1 Z5 1)⟩,⟨Z812,Z4084,Z812,Z812⟩,⟨Z1611,(R (R Z5188 u14 14) u78 78),Z1611,Z1611⟩,⟨(R u109 Z2313 109),Z6781,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z173,Z3237,Z7612,Z173⟩,⟨(R u92 Z1029 92),Z4508,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1858,Z5759,Z1858,Z1858⟩,⟨(R u113 Z2512 113),(R Z6918 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3464,(R Z7845 u64 64),(R u87 Z345 87)⟩,⟨Z1221,Z4863,Z1221,Z1221⟩,⟨Z2021,Z6120,Z2021,Z2021⟩,⟨Z2673,(R Z7033 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z509,Z3758,Z509,Z509⟩,⟨(R u92 Z1441 92),(R (R Z5087 u14 14) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2155,Z6450,Z2155,Z2155⟩,⟨Z2852,(R Z7301 u16 16),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 (R u92 Z3085 92) 124),Z7463,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4148 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,Z5276,Z1660,Z1660⟩,⟨(R u45 Z2330 45),Z6811,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3298,(R Z7666 u64 64),Z189⟩,⟨(R u22 Z1102 22),Z4588,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨(R u49 Z2530 49),Z6940,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3553,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1281,(R (R Z4905 u14 14) u78 78),Z1281,Z1281⟩,⟨Z2056,(R Z6246 u16 16),Z2056,Z2056⟩,⟨Z2734,(R Z7081 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z559,Z3823,Z559,Z559⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5131 u14 14) u78 78),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u43 Z2218 43),(R Z6628 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2875,(R Z7328 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3119 45),Z7484,(R u65 Z64 65)⟩,⟨(R Z962 u23 23),(R (R Z4182 u14 14) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1754,Z5383,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6858,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3319,(R Z7686 u64 64),Z244⟩,⟨(R u87 Z1177 87),Z4732,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨(R u49 Z2579 49),Z6967,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,Z3633,Z395,Z395⟩,⟨(R u30 Z1314 30),Z4946,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2077,Z6304,Z2077,Z2077⟩,⟨(R Z2783 u86 86),(R Z7176 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,⟨(R Z1517 u94 94),(R (R Z5149 u14 14) u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2237 107),Z6716,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,(R (R Z7352 u16 16) u64 64),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3189,(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1002,Z4276,Z1002,Z1002⟩,⟨Z1784,Z5665,Z1784,Z1784⟩,⟨Z2480,(R Z6885 u16 16),Z2480,Z2480⟩⟩,⟨⟨Z318,Z3390,(R Z7822 u64 64),Z318⟩,⟨(R u87 Z1195 87),(R (R Z4763 u14 14) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1987,Z6050,Z1987,Z1987⟩,⟨Z2651,(R Z7015 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z449 65),Z3682,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R (R Z5067 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2093,Z6402,Z2093,Z2093⟩,⟨(R u87 Z2820 87),Z7240,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z748 u16 16),Z4000,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(R (R Z5167 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u107 Z2273 107),Z6745,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2972 u60 60),(R Z7388 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u43 Z3018 43),Z7420,(R u1 Z16 1)⟩,⟨Z823,Z4104,Z823,Z823⟩,⟨(R u87 Z1615 87),Z5197,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3258,Z7618,Z177⟩,⟨(R u92 Z1033 92),Z4524,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1867,Z5768,Z1867,Z1867⟩,⟨(R u113 Z2517 113),(R Z6925 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3489,Z354,Z354⟩,⟨(R u87 Z1234 87),Z4869,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2043,Z6156,Z2043,Z2043⟩,⟨(R u49 Z2682 49),(R Z7053 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3762,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1445 92),(R (R Z5118 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2178,Z6474,Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z7305 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u124 (R u92 Z3091 92) 124),Z7469,Z35⟩,⟨(R u22 Z894 22),(R (R Z4156 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u92 Z1670 92),Z5359,(R u92 Z1670 92),(R u92 Z1670 92)⟩,⟨(R u45 Z2335 45),Z6815,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z193,(R u124 Z3302 124),(R Z7672 u64 64),Z193⟩,⟨(R u30 (R u22 Z1106 22) 30),Z4604,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u109 Z1918 109),Z5798,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2550 113),(R Z6945 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z382,Z3560,Z382,Z382⟩,⟨Z1290,(R (R Z4911 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2060,(R Z6270 u16 16),Z2060,Z2060⟩,⟨(R u22 Z2750 22),Z7112,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3829,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1467 30),(R (R Z5136 u14 14) u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2224 43),Z6646,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R Z7335 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3139 109),Z7490,(R u65 Z68 65)⟩,⟨(R u87 Z979 87),(R (R Z4188 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1769,Z5408,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6869,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3326,(R Z7732 u64 64),(R Z269 u14 14)⟩,⟨(R u87 Z1181 87),Z4744,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1970,Z6002,Z1970,Z1970⟩,⟨(R u113 Z2603 113),Z6971,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z399,Z3641,Z399,Z399⟩,⟨(R u30 Z1324 30),Z4989,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2081,Z6334,Z2081,Z2081⟩,⟨Z2787,(R Z7185 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u45 Z631 45),Z3883,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1523 30),(R (R Z5153 u14 14) u78 78),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2241 107),Z6724,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2924 113),(R Z7374 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3201,(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨Z1016,Z4292,Z1016,Z1016⟩,⟨(R u107 Z1815 107),Z5671,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2484,Z6895,Z2484,Z2484⟩⟩,⟨⟨(R u87 Z329 87),Z3412,(R Z7829 u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1199 87),Z4788,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1991,Z6058,Z1991,Z1991⟩,⟨Z2661,(R Z7021 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z475,Z3688,Z475,Z475⟩,⟨(R Z1381 u28 28),(R (R Z5072 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2097,Z6422,Z2097,Z2097⟩,⟨(R u87 Z2828 87),(R Z7277 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z752,Z4016,Z752,Z752⟩,⟨Z1585,(R (R Z5172 u14 14) u78 78),Z1585,Z1585⟩,⟨(R u107 Z2277 107),(R Z6764 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R (R Z7394 u16 16) u64 64),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u107 Z3035 107) 124),Z7428,(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R (R Z4124 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1621,Z5207,Z1621,Z1621⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z181,Z3263,(R Z7626 u64 64),Z181⟩,⟨(R u87 Z1082 87),Z4552,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1878,Z5774,Z1878,Z1878⟩,⟨(R u113 Z2521 113),(R Z6929 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3500,Z360,Z360⟩,⟨Z1246,Z4874,Z1246,Z1246⟩,⟨Z2048,Z6186,Z2048,Z2048⟩,⟨(R u113 Z2713 113),(R Z7064 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3767,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5122 u14 14) u78 78),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2204,Z6486,Z2204,Z2204⟩,⟨Z2867,(R Z7315 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u92 Z3096 92) 124),Z7475,(R u1 Z39 1)⟩,⟨Z925,(R (R Z4165 u14 14) u78 78),Z925,Z925⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5373,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),Z6823,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3306,Z7676,(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z4624,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u109 Z1931 109),Z5828,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2554 113),Z6955,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z387,Z3579,Z387,Z387⟩,⟨Z1301,(R (R Z4915 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2064,(R Z6278 u16 16),Z2064,Z2064⟩,⟨Z2763,Z7158,Z2763,Z2763⟩⟩,⟨⟨Z593,Z3842,Z593,Z593⟩,⟨Z1506,(R (R Z5140 u14 14) u78 78),Z1506,Z1506⟩,⟨(R u107 Z2228 107),Z6674,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,(R Z7339 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3147 109),Z7506,Z87⟩,⟨Z989,Z4224,Z989,Z989⟩,⟨Z1774,Z5618,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3351,Z7803,(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R (R Z4755 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1976,(R Z6026 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z403,Z3654,Z403,Z403⟩,⟨(R u92 Z1335 92),(R (R Z5057 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2085,(R Z6348 u64 64),Z2085,Z2085⟩,⟨Z2801,Z7191,Z2801,Z2801⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z3902 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R (R Z5158 u14 14) u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u43 Z2246 43),(R Z6730 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,(R Z7379 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z156,(R Z3208 u94 94),Z7572,Z156⟩,⟨(R u92 Z1020 92),Z4432,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u107 Z1828 107),Z5712,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2496 49),(R Z6901 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z3433,Z7835,Z333⟩,⟨(R u22 Z1213 22),Z4793,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1995,Z6084,Z1995,Z1995⟩,⟨(R u124 Z2665 124),Z7025,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z489,Z3712,Z489,Z489⟩,⟨(R u92 Z1387 92),(R (R Z5078 u14 14) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2101,Z6432,Z2101,Z2101⟩,⟨Z2834,Z7288,Z2834,Z2834⟩⟩,⟨⟨Z773,Z4044,Z773,Z773⟩,⟨Z1601,(R (R Z5177 u14 14) u78 78),Z1601,Z1601⟩,⟨(R u45 Z2301 45),(R Z6772 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2984 124),Z7399,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3044 107),Z7432,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4140 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1656 92),Z5257,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2326 109),Z6802,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z185,Z3294,Z7635,Z185⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4568,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1884,Z5782,Z1884,Z1884⟩,⟨(R u49 Z2525 49),Z6933,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,Z3510,Z369,Z369⟩,⟨Z1255,Z4884,Z1255,Z1255⟩,⟨Z2052,(R Z6236 u16 16),Z2052,Z2052⟩,⟨(R u113 Z2720 113),Z7068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3794,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1453 92),(R (R Z5127 u14 14) u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2213 43),Z6612,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,(R Z7321 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,Z7479,(R u1 Z44 1)⟩,⟨(R Z932 u86 86),(R (R Z4172 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5377,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2381 u78 78),Z6833,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z232 65),Z3310,(R Z7681 u64 64),(R u65 Z232 65)⟩,⟨(R u22 Z1114 22),Z4648,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1956,(R Z5966 u16 16),Z1956,Z1956⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z3618,Z391,Z391⟩,⟨Z1306,(R (R Z4920 u14 14) u78 78),Z1306,Z1306⟩,⟨Z2068,Z6296,Z2068,Z2068⟩,⟨Z2774,Z7167,Z2774,Z2774⟩⟩,⟨⟨Z602,Z3854,Z602,Z602⟩,⟨(R Z1513 u94 94),(R (R Z5144 u14 14) u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6706 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2887,(R Z7345 u16 16),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3158,(R Z7551 u64 64),(R u1 Z101 1)⟩,⟨Z995,Z4246,Z995,Z995⟩,⟨Z1779,Z5636,Z1779,Z1779⟩,⟨Z2476,Z6879,Z2476,Z2476⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3375,(R Z7814 u64 64),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1189 87),(R (R Z4759 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1983,(R Z6038 u16 16),Z1983,Z1983⟩,⟨Z2626,(R Z6981 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R (R Z5063 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2089,Z6384,Z2089,Z2089⟩,⟨Z2816,Z7223,Z2816,Z2816⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z3978 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(R (R Z5163 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u107 Z2269 107),Z6735,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2965,(R Z7384 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z161,(R Z3232 u64 64),Z7576,Z161⟩,⟨Z1025,Z4480,Z1025,Z1025⟩,⟨Z1849,Z5753,Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6912,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3439,(R Z7839 u64 64),(R u87 Z340 87)⟩,⟨(R u22 Z1217 22),Z4850,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2015,(R Z6106 u16 16),Z2015,Z2015⟩,⟨(R u124 Z2669 124),Z7029,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z505,Z3722,Z505,Z505⟩,⟨(R u92 Z1394 92),(R (R Z5082 u14 14) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6440,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R Z7295 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z808,Z4060,Z808,Z808⟩,⟨(R u87 Z1607 87),(R (R Z5182 u14 14) u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2309 45),(R Z6776 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2988 124),Z7407,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2997,Z7417,(R u1 Z6 1)⟩,⟨Z813,Z4088,Z813,Z813⟩,⟨(R u87 Z1612 87),(R (R Z5189 u14 14) u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2314 109),Z6785,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z174,Z3238,Z7613,Z174⟩,⟨(R u92 Z1030 92),Z4512,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z6919 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3465,(R Z7847 u64 64),(R u87 Z346 87)⟩,⟨(R Z1226 u23 23),Z4864,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2022,Z6122,Z2022,Z2022⟩,⟨(R u124 Z2674 124),(R Z7035 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z510 u78 78),Z3759,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1442 92),(R (R Z5115 u14 14) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨Z2853,(R Z7302 u16 16),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u92 Z3087 92) 124),Z7464,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4150 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1661,Z5340,Z1661,Z1661⟩,⟨(R u45 Z2331 45),Z6812,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z190,Z3299,Z7667,Z190⟩,⟨(R u30 (R u22 Z1103 22) 30),Z4592,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1889,Z5792,Z1889,Z1889⟩,⟨(R u49 Z2531 49),Z6941,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3555,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1284,(R (R Z4908 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2057,(R Z6248 u16 16),Z2057,Z2057⟩,⟨(R u22 Z2743 22),Z7095,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5132 u14 14) u78 78),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u43 Z2221 43),Z6630,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2876,(R Z7330 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3121 45),(R Z7485 u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z967 87),(R (R Z4183 u14 14) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1755,Z5384,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6863,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z247,Z3322,(R Z7687 u64 64),Z247⟩,⟨(R u87 Z1178 87),(R (R Z4733 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1966,Z5982,Z1966,Z1966⟩,⟨(R u49 Z2587 49),Z6968,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z396,Z3635,Z396,Z396⟩,⟨Z1315,Z4948,Z1315,Z1315⟩,⟨Z2078,Z6320,Z2078,Z2078⟩,⟨(R Z2784 u86 86),(R Z7177 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u92 Z610 92),Z3880,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1518,(R (R Z5150 u14 14) u78 78),Z1518,Z1518⟩,⟨(R u107 Z2238 107),Z6717,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,(R Z7371 u16 16),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3195,Z7557,(R u65 Z125 65)⟩,⟨Z1005,Z4280,Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z5667,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2481,Z6886,Z2481,Z2481⟩⟩,⟨⟨(R Z321 u23 23),Z3392,Z7823,(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),(R (R Z4764 u14 14) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1988,Z6052,Z1988,Z1988⟩,⟨(R Z2652 u60 60),Z7016,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z3683,Z455,Z455⟩,⟨(R Z1358 u94 94),(R (R Z5068 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2094,Z6404,Z2094,Z2094⟩,⟨Z2821,Z7246,Z2821,Z2821⟩⟩,⟨⟨(R Z749 u16 16),Z4004,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R (R Z5168 u14 14) u78 78),Z1579,Z1579⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6747 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2973 124),(R (R Z7391 u16 16) u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u107 Z3028 107) 124),(R Z7422 u64 64),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),Z4108,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1616 87),Z5198,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2319 109),Z6789,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z178,Z3260,Z7619,Z178⟩,⟨Z1038,Z4532,Z1038,Z1038⟩,⟨Z1870,Z5769,Z1870,Z1870⟩,⟨(R u113 Z2518 113),(R Z6926 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z3495,Z356,Z356⟩,⟨(R u87 Z1235 87),Z4870,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2044,Z6160,Z2044,Z2044⟩,⟨(R u49 Z2694 49),(R Z7056 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3763,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5119 u14 14) u78 78),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2200,Z6476,Z2200,Z2200⟩,⟨(R Z2864 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 (R u92 Z3093 92) 124),Z7470,(R u1 Z36 1)⟩,⟨Z907,(R (R Z4160 u14 14) u78 78),Z907,Z907⟩,⟨Z1671,Z5363,Z1671,Z1671⟩,⟨(R u45 Z2337 45),(R Z6817 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3303 124),Z7673,(R u1 Z195 1)⟩,⟨(R u22 Z1107 22),Z4608,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1924 109),Z5807,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z383,Z3572,Z383,Z383⟩,⟨Z1292,(R (R Z4912 u14 14) u78 78),Z1292,Z1292⟩,⟨Z2061,(R Z6272 u16 16),Z2061,Z2061⟩,⟨(R u22 Z2754 22),Z7114,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z589 u28 28),Z3830,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1468 30),(R (R Z5137 u14 14) u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2225 43),(R Z6650 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,(R Z7336 u16 16),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3141 109),Z7496,(R u65 Z69 65)⟩,⟨(R u87 Z980 87),Z4212,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨Z2435,Z6870,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3327,Z7797,Z277⟩,⟨(R u87 Z1182 87),Z4745,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1972,Z6006,Z1972,Z1972⟩,⟨(R u113 Z2604 113),Z6974,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z400,Z3651,Z400,Z400⟩,⟨(R u30 Z1325 30),Z5003,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2082,Z6336,Z2082,Z2082⟩,⟨Z2790,(R Z7186 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u45 Z633 45),Z3884,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R (R Z5155 u14 14) u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3205,Z7567,(R u65 Z130 65)⟩,⟨(R u92 Z1017 92),Z4308,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u107 Z1818 107),Z5701,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2485,Z6896,Z2485,Z2485⟩⟩,⟨⟨Z330,Z3417,(R Z7831 u64 64),Z330⟩,⟨(R u87 Z1200 87),Z4789,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1992,Z6072,Z1992,Z1992⟩,⟨(R u124 Z2662 124),Z7022,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z3691,Z483,Z483⟩,⟨(R Z1382 u28 28),(R (R Z5075 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2098,Z6426,Z2098,Z2098⟩,⟨(R u87 Z2831 87),Z7279,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z753,Z4020,Z753,Z753⟩,⟨Z1588,(R (R Z5173 u14 14) u78 78),Z1588,Z1588⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6765 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2979,(R (R Z7396 u16 16) u64 64),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3037 107),Z7429,(R u65 Z22 65)⟩,⟨Z828,(R (R Z4126 u14 14) u78 78),Z828,Z828⟩,⟨Z1625,Z5245,Z1625,Z1625⟩,⟨(R u109 Z2323 109),Z6794,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z182,(R u124 Z3291 124),Z7627,Z182⟩,⟨(R u87 Z1083 87),Z4556,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1880,Z5777,Z1880,Z1880⟩,⟨Z2522,(R Z6930 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z363,Z3503,Z363,Z363⟩,⟨Z1247,Z4876,Z1247,Z1247⟩,⟨Z2049,Z6218,Z2049,Z2049⟩,⟨(R u113 Z2714 113),(R Z7065 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3769,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1450 92),(R (R Z5123 u14 14) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2205,(R Z6490 u64 64),Z2205,Z2205⟩,⟨Z2868,(R Z7316 u16 16),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R u92 Z3097 92) 124),Z7476,(R u1 Z41 1)⟩,⟨Z929,(R (R Z4166 u14 14) u78 78),Z929,Z929⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5374,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),Z6824,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3307 124),(R Z7677 u64 64),(R u65 Z226 65)⟩,⟨(R u22 Z1111 22),Z4628,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,Z5838,Z1939,Z1939⟩,⟨(R u113 Z2555 113),(R Z6958 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z388,Z3613,Z388,Z388⟩,⟨Z1302,(R (R Z4916 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2065,(R Z6280 u16 16),Z2065,Z2065⟩,⟨Z2768,Z7159,Z2768,Z2768⟩⟩,⟨⟨Z596,Z3845,Z596,Z596⟩,⟨Z1507,(R (R Z5141 u14 14) u78 78),Z1507,Z1507⟩,⟨(R u107 Z2229 107),(R Z6686 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2884,(R Z7340 u16 16),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3150 109),Z7507,(R u1 Z89 1)⟩,⟨Z990,Z4232,Z990,Z990⟩,⟨Z1775,Z5620,Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),Z6874,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z3352,Z7804,(R Z296 u86 86)⟩,⟨(R u87 Z1186 87),(R (R Z4756 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1979,(R Z6028 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2614 113),Z6978,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z404,Z3656,Z404,Z404⟩,⟨(R u92 Z1336 92),(R (R Z5060 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2086,Z6350,Z2086,Z2086⟩,⟨Z2804,Z7200,Z2804,Z2804⟩⟩,⟨⟨(R u109 Z660 109),Z3910,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1532 30),(R (R Z5159 u14 14) u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u43 Z2247 43),(R Z6732 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,(R Z7380 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z158,(R Z3209 u94 94),Z7573,Z158⟩,⟨Z1021,Z4456,Z1021,Z1021⟩,⟨(R u107 Z1830 107),Z5716,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3434,(R Z7836 u64 64),(R u87 Z334 87)⟩,⟨(R u22 Z1214 22),Z4797,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2002,Z6086,Z2002,Z2002⟩,⟨Z2666,(R Z7026 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R u92 Z1388 92),(R (R Z5079 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7292 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z774,Z4048,Z774,Z774⟩,⟨Z1602,(R (R Z5178 u14 14) u78 78),Z1602,Z1602⟩,⟨(R u45 Z2306 45),(R Z6773 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2985 124),Z7403,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3079 124),(R Z7433 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4142 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1657 92),Z5258,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2327 109),Z6803,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z186,(R u124 Z3295 124),Z7639,Z186⟩,⟨(R u22 Z1098 22),Z4572,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1885,Z5788,Z1885,Z1885⟩,⟨(R u49 Z2526 49),Z6934,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z372,Z3521,Z372,Z372⟩,⟨Z1275,Z4885,Z1275,Z1275⟩,⟨Z2053,(R Z6240 u16 16),Z2053,Z2053⟩,⟨(R u113 Z2725 113),Z7069,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3799,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z5128 u14 14) u78 78),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u43 Z2214 43),Z6616,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R Z7325 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3108 45),Z7480,(R u1 Z45 1)⟩,⟨Z933,(R (R Z4174 u14 14) u78 78),Z933,Z933⟩,⟨Z1731,Z5380,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6838 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3314,Z7682,(R u65 Z233 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z4680,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1959,(R Z5968 u16 16),Z1959,Z1959⟩,⟨Z2574,Z6964,Z2574,Z2574⟩⟩,⟨⟨Z392,Z3619,Z392,Z392⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨Z2069,Z6298,Z2069,Z2069⟩,⟨Z2777,(R Z7169 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u92 Z603 92),Z3861,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1514 u94 94),(R (R Z5146 u14 14) u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2234 107),(R Z6710 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R Z7347 u16 16),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u30 Z3176 30),Z7552,(R u65 Z115 65)⟩,⟨Z996,Z4248,Z996,Z996⟩,⟨Z1780,Z5652,Z1780,Z1780⟩,⟨Z2477,(R Z6880 u64 64),Z2477,Z2477⟩⟩,⟨⟨Z300,Z3384,(R Z7817 u64 64),Z300⟩,⟨(R u87 Z1190 87),(R (R Z4760 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1984,(R Z6040 u16 16),Z1984,Z1984⟩,⟨Z2628,Z6987,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3675,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1347 92),(R (R Z5064 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2090,Z6386,Z2090,Z2090⟩,⟨(R u87 Z2817 87),(R Z7226 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z724,(R (R Z3980 u14 14) u78 78),Z724,Z724⟩,⟨Z1573,(R (R Z5164 u14 14) u78 78),Z1573,Z1573⟩,⟨(R u107 Z2270 107),Z6736,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2968 u60 60),(R Z7385 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z164,(R Z3234 u64 64),(R Z7577 u64 64),Z164⟩,⟨(R u92 Z1026 92),Z4484,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6913,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3460,(R Z7841 u64 64),Z341⟩,⟨Z1218,Z4857,Z1218,Z1218⟩,⟨Z2017,(R Z6108 u16 16),Z2017,Z2017⟩,⟨Z2670,(R Z7030 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z506 u78 78),Z3733,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1395 92),(R (R Z5083 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z7296 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z809,Z4072,Z809,Z809⟩,⟨Z1608,(R (R Z5183 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,Z7408,Z2989,Z2989⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2999,Z7418,(R u1 Z8 1)⟩,⟨Z821,Z4092,Z821,Z821⟩,⟨(R u87 Z1613 87),(R (R Z5192 u14 14) u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2315 109),Z6786,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z175,Z3239,Z7614,Z175⟩,⟨Z1031,Z4516,Z1031,Z1031⟩,⟨Z1862,Z5763,Z1862,Z1862⟩,⟨(R u113 Z2515 113),(R Z6920 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3467,(R Z7848 u64 64),Z348⟩,⟨(R u87 Z1232 87),Z4866,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2023,Z6140,Z2023,Z2023⟩,⟨Z2677,(R Z7036 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R Z511 u78 78),Z3760,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5116 u14 14) u78 78),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨Z2176,Z6470,Z2176,Z2176⟩,⟨Z2856,(R Z7303 u16 16),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3089 124),(R Z7467 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4152 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1668 92),Z5347,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 Z2332 45),Z6813,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z191,Z3300,Z7668,Z191⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4596,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1890,Z5794,Z1890,Z1890⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z380,Z3557,Z380,Z380⟩,⟨Z1286,(R (R Z4909 u14 14) u78 78),Z1286,Z1286⟩,⟨Z2058,(R Z6264 u16 16),Z2058,Z2058⟩,⟨Z2748,Z7103,Z2748,Z2748⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3826,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1460 92),(R (R Z5133 u14 14) u78 78),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u43 Z2222 43),Z6632,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,(R (R Z7331 u16 16) u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3134 109),(R Z7487 u64 64),(R u65 Z66 65)⟩,⟨(R u87 Z968 87),(R (R Z4184 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1756,Z5385,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6865,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u22 Z263 22),Z3324,Z7712,(R u22 Z263 22)⟩,⟨(R u87 Z1179 87),Z4740,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1967,Z5984,Z1967,Z1967⟩,⟨(R u49 Z2588 49),Z6969,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z397,Z3637,Z397,Z397⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨Z2079,Z6328,Z2079,Z2079⟩,⟨(R Z2785 u86 86),(R Z7182 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,⟨(R u30 Z1520 30),(R (R Z5151 u14 14) u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2239 107),Z6718,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2902 49),(R Z7372 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3196,Z7558,(R u65 Z126 65)⟩,⟨Z1008,Z4284,Z1008,Z1008⟩,⟨(R u43 Z1802 43),Z5668,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2482,Z6888,Z2482,Z2482⟩⟩,⟨⟨(R Z323 u23 23),Z3395,(R Z7826 u64 64),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),(R (R Z4766 u14 14) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1989,Z6054,Z1989,Z1989⟩,⟨(R u124 Z2659 124),Z7017,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3684,Z459,Z459⟩,⟨Z1360,(R (R Z5069 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2095,Z6406,Z2095,Z2095⟩,⟨(R u87 Z2822 87),(R Z7247 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z750,Z4008,Z750,Z750⟩,⟨Z1582,(R (R Z5170 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u107 Z2275 107),Z6758,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2975 124),(R Z7392 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u107 Z3031 107) 124),Z7426,(R u65 Z19 65)⟩,⟨(R Z825 u78 78),Z4116,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1617,Z5199,Z1617,Z1617⟩,⟨(R u109 Z2320 109),Z6790,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z179,Z3261,(R Z7622 u64 64),Z179⟩,⟨Z1042,Z4540,Z1042,Z1042⟩,⟨Z1875,Z5770,Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R Z6927 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z3496,Z357,Z357⟩,⟨(R u87 Z1236 87),Z4871,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2046,(R Z6168 u64 64),Z2046,Z2046⟩,⟨(R u113 Z2708 113),(R Z7061 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3764,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1447 92),(R (R Z5120 u14 14) u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2202,Z6478,Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7308 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R u92 Z3094 92) 124),(R Z7473 u64 64),(R u1 Z37 1)⟩,⟨Z923,(R (R Z4161 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1675 u94 94),Z5364,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u109 Z2356 109),Z6821,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3304,Z7674,(R u1 Z206 1)⟩,⟨(R u22 Z1108 22),Z4616,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1925 109),Z5818,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2552 113),Z6947,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z384,Z3575,Z384,Z384⟩,⟨Z1293,(R (R Z4913 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2062,(R Z6274 u16 16),Z2062,Z2062⟩,⟨Z2755,(R Z7117 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3831,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1471 30),(R (R Z5138 u14 14) u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2226 107),Z6660,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,(R Z7337 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3143 109),Z7497,(R u65 Z70 65)⟩,⟨(R u87 Z981 87),Z4216,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1771,Z5596,Z1771,Z1771⟩,⟨(R Z2456 u64 64),Z6871,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z286,Z3337,Z7798,Z286⟩,⟨(R u87 Z1183 87),(R (R Z4751 u14 14) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨(R u113 Z2605 113),Z6975,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z401,Z3652,Z401,Z401⟩,⟨(R u30 Z1326 30),Z5012,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨Z2793,(R (R Z7187 u16 16) u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u45 Z634 45),Z3885,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1526 30),(R (R Z5156 u14 14) u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2243 43),Z6726,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),(R Z7377 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,(R Z3206 u94 94),Z7570,Z139⟩,⟨Z1018,Z4312,Z1018,Z1018⟩,⟨(R u107 Z1819 107),Z5710,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2486,Z6897,Z2486,Z2486⟩⟩,⟨⟨Z331,Z3418,Z7833,Z331⟩,⟨Z1201,Z4790,Z1201,Z1201⟩,⟨Z1993,Z6074,Z1993,Z1993⟩,⟨(R u124 Z2663 124),Z7023,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z484 u14 14),Z3707,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1383 u28 28),(R (R Z5076 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2099,Z6428,Z2099,Z2099⟩,⟨(R u87 Z2832 87),(R Z7282 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,⟨Z1591,(R (R Z5174 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z6766 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2982,(R (R Z7397 u16 16) u64 64),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3041 107),Z7430,(R u65 Z23 65)⟩,⟨(R Z829 u78 78),(R (R Z4128 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1627 30),Z5247,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2324 109),Z6800,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3292,Z7628,Z183⟩,⟨(R Z1093 u86 86),Z4560,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1881,Z5778,Z1881,Z1881⟩,⟨(R u49 Z2523 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z365,Z3505,Z365,Z365⟩,⟨(R Z1253 u86 86),Z4878,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2050,(R Z6230 u64 64),Z2050,Z2050⟩,⟨(R u113 Z2718 113),(R Z7066 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3773,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1451 92),(R (R Z5125 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2206,(R Z6492 u64 64),Z2206,Z2206⟩,⟨Z2869,(R (R Z7319 u16 16) u64 64),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u92 Z3098 92) 124),Z7477,(R u1 Z42 1)⟩,⟨(R Z930 u86 86),(R (R Z4167 u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5375,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),Z6825,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3308 124),Z7678,(R u65 Z227 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z4636,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1943,Z5843,Z1943,Z1943⟩,⟨(R u113 Z2556 113),Z6959,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3614,Z389,Z389⟩,⟨Z1304,(R (R Z4917 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2066,(R Z6284 u16 16),Z2066,Z2066⟩,⟨Z2771,Z7160,Z2771,Z2771⟩⟩,⟨⟨(R u92 Z597 92),Z3847,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1509,(R (R Z5142 u14 14) u78 78),Z1509,Z1509⟩,⟨(R u107 Z2230 107),(R Z6688 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,(R Z7341 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3151 109),(R Z7511 u64 64),(R u1 Z91 1)⟩,⟨Z992,Z4236,Z992,Z992⟩,⟨Z1776,Z5621,Z1776,Z1776⟩,⟨(R (R Z2460 u16 16) u64 64),Z6875,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3357,(R Z7807 u64 64),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1187 87),(R (R Z4757 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,Z6032,Z1981,Z1981⟩,⟨(R u113 Z2616 113),Z6979,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z405,Z3660,Z405,Z405⟩,⟨(R u92 Z1337 92),(R (R Z5061 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2087,Z6356,Z2087,Z2087⟩,⟨(R Z2810 u23 23),(R Z7201 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 Z663 109),Z3966,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R (R Z5160 u14 14) u78 78),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R u43 Z2249 43),Z6733,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2952,(R (R Z7382 u16 16) u64 64),Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z159,(R Z3210 u94 94),Z7574,Z159⟩,⟨(R u92 Z1023 92),Z4472,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1833,Z5736,Z1833,Z1833⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3436,Z7837,Z335⟩,⟨(R u22 Z1215 22),Z4836,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2006,Z6094,Z2006,Z2006⟩,⟨Z2667,Z7027,Z2667,Z2667⟩⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨(R u92 Z1389 92),(R (R Z5080 u14 14) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6436,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z7293 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z775,(R (R Z4050 u14 14) u78 78),Z775,Z775⟩,⟨Z1605,(R (R Z5179 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u45 Z2307 45),(R Z6774 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2986 124),Z7405,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 (R u92 Z3082 92) 124),Z7442,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4144 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1658 92),Z5267,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u109 Z2328 109),(R Z6805 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z187,(R u124 Z3296 124),(R Z7642 u64 64),Z187⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4576,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1886,Z5789,Z1886,Z1886⟩,⟨(R u49 Z2527 49),Z6938,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3522,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1276,Z4894,Z1276,Z1276⟩,⟨Z2054,(R Z6242 u16 16),Z2054,Z2054⟩,⟨(R u113 Z2726 113),Z7077,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3800,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5129 u14 14) u78 78),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u43 Z2216 43),Z6620,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,(R Z7326 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 Z3115 45),(R Z7482 u64 64),(R u65 Z62 65)⟩,⟨(R Z934 u86 86),(R (R Z4176 u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1742,Z5381,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6856,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3317,Z7683,(R u65 Z237 65)⟩,⟨(R u87 Z1175 87),Z4692,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1962,Z5972,Z1962,Z1962⟩,⟨Z2575,Z6965,Z2575,Z2575⟩⟩,⟨⟨Z393,Z3620,Z393,Z393⟩,⟨(R u30 Z1312 30),Z4941,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2072,Z6300,Z2072,Z2072⟩,⟨Z2781,(R Z7173 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u92 Z605 92),Z3866,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1515 u94 94),(R (R Z5147 u14 14) u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2235 107),Z6713,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R Z7349 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3185,Z7553,(R u65 Z116 65)⟩,⟨Z999,Z4252,Z999,Z999⟩,⟨Z1781,Z5653,Z1781,Z1781⟩,⟨Z2478,(R Z6882 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z309,Z3385,Z7819,Z309⟩,⟨(R u87 Z1191 87),(R (R Z4761 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1985,Z6042,Z1985,Z1985⟩,⟨Z2647,Z7010,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3677,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1348 92),(R (R Z5065 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2091,(R Z6398 u64 64),Z2091,Z2091⟩,⟨Z2818,Z7234,Z2818,Z2818⟩⟩,⟨⟨(R Z746 u16 16),Z3984,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,(R (R Z5165 u14 14) u78 78),Z1575,Z1575⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6742,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z2970 u60 60),(R Z7386 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z165,(R Z3235 u64 64),Z7608,Z165⟩,⟨Z1027,Z4492,Z1027,Z1027⟩,⟨Z1853,Z5756,Z1853,Z1853⟩,⟨(R u113 Z2510 113),(R Z6916 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3462,Z7843,(R u87 Z342 87)⟩,⟨Z1219,Z4859,Z1219,Z1219⟩,⟨Z2018,Z6112,Z2018,Z2018⟩,⟨(R u124 Z2671 124),Z7031,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3735,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,(R (R Z5084 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6446 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z7299 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z810,Z4076,Z810,Z810⟩,⟨(R u87 Z1609 87),(R (R Z5185 u14 14) u78 78),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,(R Z7410 u64 64),Z2990,Z2990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3011 43),Z7419,(R u1 Z9 1)⟩,⟨Z822,Z4100,Z822,Z822⟩,⟨Z1614,Z5195,Z1614,Z1614⟩,⟨(R u109 Z2316 109),Z6787,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3255,(R Z7617 u64 64),Z176⟩,⟨(R u92 Z1032 92),Z4520,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1864,Z5766,Z1864,Z1864⟩,⟨(R u113 Z2516 113),(R Z6924 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3488,(R Z7850 u64 64),Z353⟩,⟨(R u87 Z1233 87),Z4868,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2026,Z6148,Z2026,Z2026⟩,⟨Z2681,(R Z7037 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨(R u92 Z1444 92),(R (R Z5117 u14 14) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2177,Z6472,Z2177,Z2177⟩,⟨Z2859,(R Z7304 u16 16),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3090 124),Z7468,(R u65 Z34 65)⟩,⟨Z883,(R (R Z4154 u14 14) u78 78),Z883,Z883⟩,⟨(R u92 Z1669 92),Z5351,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u45 Z2334 45),Z6814,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z192,(R u124 Z3301 124),Z7669,Z192⟩,⟨(R u22 Z1105 22),Z4600,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 Z1892 45),Z5797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z6943,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z381,Z3559,Z381,Z381⟩,⟨Z1287,(R (R Z4910 u14 14) u78 78),Z1287,Z1287⟩,⟨Z2059,(R Z6266 u16 16),Z2059,Z2059⟩,⟨(R u22 Z2749 22),(R Z7106 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z587 u16 16),Z3828,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z5134 u14 14) u78 78),Z1466,Z1466⟩,⟨(R u43 Z2223 43),Z6638,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,(R Z7332 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3137 109),(R Z7488 u64 64),(R u65 Z67 65)⟩,⟨(R u87 Z969 87),(R (R Z4186 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1768,Z5388,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u22 Z266 22),Z3325,(R Z7722 u64 64),(R u22 Z266 22)⟩,⟨(R u87 Z1180 87),Z4741,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R u113 Z2602 113),(R Z6970 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z398,Z3639,Z398,Z398⟩,⟨Z1317,Z4985,Z1317,Z1317⟩,⟨Z2080,Z6332,Z2080,Z2080⟩,⟨(R Z2786 u86 86),(R Z7184 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R u30 (R u22 Z1521 22) 30),(R (R Z5152 u14 14) u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u107 Z2240 107),Z6719,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2921 113),(R Z7373 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3198,(R Z7560 u64 64),(R u65 Z127 65)⟩,⟨(R Z1015 u28 28),Z4286,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1807,Z5670,Z1807,Z1807⟩,⟨Z2483,Z6889,Z2483,Z2483⟩⟩,⟨⟨Z328,Z3399,Z7827,Z328⟩,⟨(R u87 Z1198 87),(R (R Z4767 u14 14) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1990,Z6056,Z1990,Z1990⟩,⟨Z2660,Z7018,Z2660,Z2660⟩⟩,⟨⟨Z463,Z3686,Z463,Z463⟩,⟨Z1371,(R (R Z5071 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2096,Z6420,Z2096,Z2096⟩,⟨(R u87 Z2823 87),(R Z7271 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z751,Z4012,Z751,Z751⟩,⟨Z1584,(R (R Z5171 u14 14) u78 78),Z1584,Z1584⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6763 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2976 124),(R Z7393 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u107 Z3033 107) 124),Z7427,(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z4120,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1618 87),Z5204,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2321 109),(R Z6792 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z180,Z3262,Z7623,Z180⟩,⟨(R Z1068 u23 23),Z4548,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R Z6928 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z359,Z3498,Z359,Z359⟩,⟨(R u87 Z1237 87),Z4872,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u113 Z2712 113),(R Z7062 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3765,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5121 u14 14) u78 78),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2203,Z6480,Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R Z7314 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3095 124),Z7474,(R u1 Z38 1)⟩,⟨Z924,(R (R Z4164 u14 14) u78 78),Z924,Z924⟩,⟨Z1678,Z5372,Z1678,Z1678⟩,⟨(R u109 Z2357 109),Z6822,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3305,Z7675,(R u65 Z221 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z4620,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u109 Z1930 109),Z5819,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2553 113),Z6954,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3578,Z385,Z385⟩,⟨Z1299,(R (R Z4914 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2063,(R Z6276 u16 16),Z2063,Z2063⟩,⟨Z2762,Z7152,Z2762,Z2762⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3832,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1503,(R (R Z5139 u14 14) u78 78),Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z6664,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,(R Z7338 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3145 109),(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨Z986,Z4220,Z986,Z986⟩,⟨Z1772,Z5610,Z1772,Z1772⟩,⟨(R Z2457 u16 16),Z6872,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3339,(R Z7802 u64 64),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),(R (R Z4752 u14 14) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨(R u113 Z2612 113),Z6976,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z402,Z3653,Z402,Z402⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨Z2084,(R Z6346 u64 64),Z2084,Z2084⟩,⟨Z2795,Z7190,Z2795,Z2795⟩⟩,⟨⟨(R u109 Z657 109),Z3886,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R (R Z5157 u14 14) u78 78),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u43 Z2244 43),Z6727,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),(R Z7378 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,(R Z3207 u94 94),Z7571,Z141⟩,⟨Z1019,Z4424,Z1019,Z1019⟩,⟨(R u107 Z1827 107),Z5711,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2495 49),(R Z6900 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3432,Z7834,(R u87 Z332 87)⟩,⟨(R u22 Z1212 22),Z4792,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1994,Z6080,Z1994,Z1994⟩,⟨Z2664,Z7024,Z2664,Z2664⟩⟩,⟨⟨Z488,Z3708,Z488,Z488⟩,⟨(R Z1385 u28 28),(R (R Z5077 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2100,Z6430,Z2100,Z2100⟩,⟨(R u87 Z2833 87),Z7283,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,⟨(R u87 Z1600 87),(R (R Z5176 u14 14) u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2300 45),(R Z6767 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2983 124),Z7398,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3042 107),Z7431,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4138 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5248,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z6801,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z184,Z3293,(R Z7629 u64 64),Z184⟩,⟨(R u22 Z1096 22),Z4567,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1882,Z5779,Z1882,Z1882⟩,⟨(R u49 Z2524 49),Z6932,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z366,Z3506,Z366,Z366⟩,⟨Z1254,Z4879,Z1254,Z1254⟩,⟨Z2051,(R Z6234 u16 16),Z2051,Z2051⟩,⟨(R u113 Z2719 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3793,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5126 u14 14) u78 78),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u43 Z2212 43),Z6608,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R Z7320 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3099 124),(R Z7478 u64 64),(R u1 Z43 1)⟩,⟨(R Z931 u86 86),(R (R Z4168 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5376,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6828 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u124 Z3309 124),Z7679,(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z4644,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1955,Z5845,Z1955,Z1955⟩,⟨(R u113 Z2557 113),Z6960,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z390,Z3616,Z390,Z390⟩,⟨Z1305,(R (R Z4919 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2067,(R (R Z6292 u16 16) u64 64),Z2067,Z2067⟩,⟨Z2772,(R Z7162 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u92 Z599 92),Z3848,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1510,(R (R Z5143 u14 14) u78 78),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6694,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2886,(R (R Z7342 u16 16) u64 64),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3153,Z7546,(R u1 Z100 1)⟩,⟨Z993,Z4240,Z993,Z993⟩,⟨Z1778,Z5633,Z1778,Z1778⟩,⟨Z2474,(R Z6877 u64 64),Z2474,Z2474⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3359,(R Z7811 u64 64),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1188 87),(R (R Z4758 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1982,Z6034,Z1982,Z1982⟩,⟨(R u113 Z2617 113),Z6980,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3671,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5062 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2088,Z6372,Z2088,Z2088⟩,⟨Z2815,Z7215,Z2815,Z2815⟩⟩,⟨⟨(R u109 Z664 109),Z3976,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R (R Z5161 u14 14) u78 78),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u43 Z2251 43),Z6734,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2963,(R Z7383 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z160,Z3211,Z7575,Z160⟩,⟨(R u92 Z1024 92),Z4476,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1837,Z5745,Z1837,Z1837⟩,⟨(R u113 Z2507 113),Z6911,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3437,Z7838,(R u87 Z336 87)⟩,⟨(R u22 Z1216 22),Z4839,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2012,(R Z6098 u64 64),Z2012,Z2012⟩,⟨(R u124 Z2668 124),Z7028,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨(R u92 Z1391 92),(R (R Z5081 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6438,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z7294 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z776,(R (R Z4052 u14 14) u78 78),Z776,Z776⟩,⟨(R u87 Z1606 87),(R (R Z5181 u14 14) u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2308 45),(R Z6775 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z2987 124),Z7406,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3083 124),(R Z7443 u64 64),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4146 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨Z2329,Z6806,Z2329,Z2329⟩⟩,⟨⟨Z188,(R u124 Z3297 124),Z7663,Z188⟩,⟨(R u22 Z1101 22),Z4584,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1887,Z5790,Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z6939,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3545,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1279,(R (R Z4904 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2055,(R Z6244 u16 16),Z2055,Z2055⟩,⟨Z2731,Z7078,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z558 107),Z3813,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R (R Z5130 u14 14) u78 78),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u43 Z2217 43),(R Z6625 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2874,(R Z7327 u16 16),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3117 45),Z7483,(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R (R Z4181 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1743,Z5382,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6857,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3318,(R Z7684 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1176 87),Z4716,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1964,Z5976,Z1964,Z1964⟩,⟨(R u49 Z2576 49),Z6966,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z394,Z3632,Z394,Z394⟩,⟨(R u30 Z1313 30),Z4942,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2076,Z6302,Z2076,Z2076⟩,⟨(R Z2782 u86 86),(R Z7175 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u92 Z608 92),Z3868,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1516 u94 94),(R (R Z5148 u14 14) u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6715 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,(R Z7351 u16 16),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3186,Z7554,(R u65 Z117 65)⟩,⟨Z1001,Z4264,Z1001,Z1001⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨Z2479,(R Z6883 u64 64),Z2479,Z2479⟩⟩,⟨⟨Z315,Z3388,Z7821,Z315⟩,⟨(R u87 Z1194 87),(R (R Z4762 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,Z6044,Z1986,Z1986⟩,⟨(R Z2650 u60 60),Z7012,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1349 92),(R (R Z5066 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2092,(R Z6400 u64 64),Z2092,Z2092⟩,⟨Z2819,(R Z7237 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R Z747 u16 16),Z3988,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R (R Z5166 u14 14) u78 78),Z1576,Z1576⟩,⟨(R u107 Z2272 107),Z6743,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2971,(R (R Z7387 u16 16) u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z172,(R Z3236 u64 64),(R Z7611 u64 64),Z172⟩,⟨Z1028,Z4496,Z1028,Z1028⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R Z6917 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3463,Z7844,(R u87 Z343 87)⟩,⟨Z1220,Z4861,Z1220,Z1220⟩,⟨Z2020,Z6118,Z2020,Z2020⟩,⟨(R u124 Z2672 124),Z7032,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z508 u78 78),Z3756,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1440 92),(R (R Z5086 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R Z7300 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z811,Z4080,Z811,Z811⟩,⟨Z1610,(R (R Z5186 u14 14) u78 78),Z1610,Z1610⟩,⟨(R u45 Z2312 45),Z6780,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z7411,Z2991,Z2991⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42319 ok42319)
