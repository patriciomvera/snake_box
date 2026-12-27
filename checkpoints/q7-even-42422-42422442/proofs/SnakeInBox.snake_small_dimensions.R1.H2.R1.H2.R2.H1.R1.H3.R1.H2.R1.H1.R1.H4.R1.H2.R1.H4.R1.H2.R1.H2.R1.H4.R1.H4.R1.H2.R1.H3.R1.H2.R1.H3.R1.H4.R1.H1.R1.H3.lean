import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s18233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264825971336519286800) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 116556688949306) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377215173) (lf 7674638246268285353998) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574799)) (node (node (lf 92918464454791) (lf 1080947480969248792) (lf 92918464454791) (lf 92918464454791)) (node (lf 95668988559498) (lf 950373879711924232) (lf 95668988559498) (lf 95668988559498)) (node (lf 100949364644900102929432590) (lf 828760198708920370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3293443)) (node (node (lf 26939175837705) (lf 900806794946347038) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 950367285326413872) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 8560172060188781084734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3350935)) (node (node (lf 101715631349897) (lf 927837185984954414) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136309) (lf 7674485122781442850828) (lf 66524279136309) (lf 66524279136309)) (lf 106994141370981130044981282) (lf 3416479))) (node (node (node (lf 1597575) (lf 79172890689552) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 112158239719488) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 7674584206371291693076) (lf 40136939708425) (lf 40136939708425)) (lf 7584161873)) (node (node (lf 9597722763) (lf 900803496411463704) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1004392886386851854) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 6494019616045590200356) (lf 53331750412305) (lf 53331750412305)) (lf 3293461)) (node (node (lf 97317584773257) (lf 819747499211669544) (lf 97317584773257) (lf 97317584773257)) (node (lf 92484965266054652776169490) (lf 720654014831771656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6510288969) (lf 3391821)) (node (node (lf 1269909) (lf 109955995140148) (lf 1269909) (lf 1269909)) (node (lf 12416630936) (lf 792721504743063564) (lf 12416630936) (lf 12416630936)) (lf 7852597349) (lf 1080971123556745246))) (node (node (node (lf 10000343173) (lf 900799098767605776) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 7822338331533634011208) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 936830094138802196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13724904574675183108148)) (node (node (lf 918813498284261508) (lf 756691602709479454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221931) (lf 122607358967856) (lf 131403519221931) (lf 131403519221931)) (node (lf 132505178595473) (lf 7674674287159932289060) (lf 132505178595473) (lf 132505178595473)) (lf 3326245)) (node (node (lf 29138736029701) (lf 4295393324) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339638464533) (lf 87970057977864) (lf 31339638464533) (lf 31339638464533)) (lf 761883) (lf 3375457)) (node (node (lf 8191210140627843072142) (lf 116556688949300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356146207) (lf 6789149493632830849036) (lf 35738356146207) (lf 35738356146207)) (lf 16040927463) (lf 123156241842240))) (node (node (node (lf 11208417415) (lf 756688303771942936) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289417) (lf 112158642733132) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052440094493458444) (lf 91270203473958) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8523735103)) (node (node (lf 96217938911371) (lf 86869874737182) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 122606553301028) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 792727000690589738) (lf 1744981) (lf 1744981)) (lf 3162419)) (node (node (lf 12282175639) (lf 112158239719468) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 7010564463514253410312) (lf 135802102669491) (lf 135802102669491)) (lf 1827023) (lf 3285391)) (node (node (lf 1368227) (lf 1008906380545622070) (lf 1368227) (lf 1368227)) (node (lf 105015575691422) (lf 6789203536828359393292) (lf 105015575691422) (lf 105015575691422)) (lf 1080992019110461608) (lf 116561319755860)))) (node (node (node (node (lf 155655) (lf 711647908914774032) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 131949851967546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 801728704534691860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110621361578709332567638062)) (node (node (lf 110511187435657) (lf 819738703118647320) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 116009215295500) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 1044936279357980728) (lf 131405532717199) (lf 131405532717199)) (lf 3547567)) (node (node (lf 10035389090457605750796) (lf 8265096195010743402526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524493969) (lf 116010423058482) (lf 97318524493969) (lf 97318524493969)) (lf 2023641) (lf 3473729)) (node (node (lf 7969822190145161576596) (lf 95665967857710) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953542169) (lf 6272559594774731063308) (lf 35737953542169) (lf 35737953542169)) (lf 1876163) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 79173293391888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 113257751363648) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 7010528441314304147476) (lf 57729259970569) (lf 57729259970569)) (lf 16175194289)) (node (node (lf 10403045515) (lf 918817895323631640) (lf 10403045515) (lf 10403045515)) (node (lf 61027123601455) (lf 116009215361044) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535388905489) (lf 765702104391434276) (lf 44535388905489) (lf 44535388905489)) (lf 3522841)) (node (node (lf 7674638256168252850316) (lf 92367030321192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133602945163411) (lf 6051198663690790535176) (lf 133602945163411) (lf 133602945163411)) (lf 5973286937) (lf 3440975)) (node (node (lf 1319053) (lf 123151745286196) (lf 1319053) (lf 1319053)) (node (lf 11584834533905444192282) (lf 882793497290637324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7852564517) (lf 4496719916))) (node (node (node (lf 13221601413) (lf 927820696531877904) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 1008916275747618888) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 801730904363253796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121147447)) (node (node (lf 43432789811215) (lf 86865713922078) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 1004393987374891044) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579089) (lf 7231979450987862016036) (lf 132505178579089) (lf 132505178579089)) (lf 3260711)) (node (node (lf 83418980840614172431630340) (lf 109955995140140) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 6789140484234552836104) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 104576584825608356753915930) (lf 3490145)) (node (node (lf 15100813471) (lf 131949851967540) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705591) (lf 6789167508031340363788) (lf 69823216705591) (lf 69823216705591)) (lf 1908841) (lf 13087211584))) (node (node (node (lf 40133852209159) (lf 756688308335345688) (lf 40133852209159) (lf 40133852209159)) (node (lf 8560118005452542083208) (lf 1080977168723214414) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980293) (lf 855777398426681386) (lf 13758980293) (lf 13758980293)) (lf 8523817025)) (node (node (lf 113811198828687) (lf 86865714036766) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 950356289807319082) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632852) (lf 6789203556619568693296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3506485)) (node (node (lf 12282224791) (lf 116556286296108) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 7674674271766769500168) (lf 101717107859607) (lf 101717107859607)) (lf 123709958062288) (lf 3178869)) (node (node (lf 29140078370853) (lf 113254932676666) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543153) (lf 8560117989505461846028) (lf 4362543153) (lf 4362543153)) (lf 7449960491) (lf 123153356161091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756683905188560912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1008916274136809536) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912811079) (lf 936836693356052500) (lf 6912811079) (lf 6912811079)) (lf 132507191861423)) (node (node (lf 7379382255801213173892) (lf 918817891968090136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 950352989259120652) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 107762877890628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3293453)) (node (node (lf 97316511015053) (lf 1080950780041494558) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457376912) (lf 5239505895649074839560) (lf 97318457376912) (lf 97318457376912)) (lf 1728663) (lf 3195205)) (node (node (lf 3959676955) (lf 1008901982499110958) (lf 3959676955) (lf 3959676955)) (node (lf 66524279119897) (lf 7010429357724455305228) (lf 66524279119897) (lf 66524279119897)) (lf 1990891) (lf 107212048367632))) (node (node (node (lf 2483101701) (lf 954842291477413904) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 116556286296128) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 6789194534027151147028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1085498367650955440)) (node (node (lf 13624500363) (lf 8855392002071987912728) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 1004399483859370004) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858317001) (lf 7231916400593078714404) (lf 114912858317001) (lf 114912858317001)) (lf 3473695)) (node (node (lf 3422724115) (lf 1008898683561574440) (lf 3422724115) (lf 3422724115)) (node (lf 133052920774802) (lf 666607519426314248) (lf 133052920774802) (lf 133052920774802)) (lf 14564368537) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 109959216431156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 87970326413324) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 13086752826))) (node (node (node (lf 1105927) (lf 1008885489824694288) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 109959619477576) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 936838893184614436) (lf 15772278987) (lf 15772278987)) (lf 8121131113)) (node (node (lf 81605370723245044590043146) (lf 1080950779504066590) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 96218744414351) (lf 1004399484933111844) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353681) (lf 7674728330355460833316) (lf 132506252353681) (lf 132506252353681)) (lf 3162411)) (node (node (lf 14295441557) (lf 123151745286188) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930791) (lf 738665113464373256) (lf 34638441930791) (lf 34638441930791)) (lf 6510321749) (lf 3228003)) (node (node (lf 15100813465) (lf 100064014319670) (lf 15100813465) (lf 15100813465)) (node (lf 34638307647519) (lf 765688910251900940) (lf 34638307647519) (lf 34638307647519)) (lf 108807751488355205487820840) (lf 109964249989192))) (node (node (node (lf 40134926016521) (lf 1080947480969183256) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 1080980466855444564) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 93469226729514) (lf 114912724033677) (lf 114912724033677)) (lf 8121098337)) (node (node (lf 7600842271574514024582) (lf 900806791725056030) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 950363986388828202) (lf 35737416622125) (lf 35737416622125)) (node (lf 118761551708308) (lf 7231952435987167510576) (lf 118761551708308) (lf 118761551708308)) (lf 3424567)) (node (node (lf 10330428896601853558792) (lf 131949449314348) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 855758703776219144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1013431976446263456) (lf 3342709)) (node (node (lf 88253503491431971867082756) (lf 8053588026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 8781587004781436207116) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 123158389571680)))) (node (node (node (node (lf 1597573) (lf 79169132527632) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 927853678659469376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 6272631656766815633428) (lf 15503843527) (lf 15503843527)) (lf 7584211049)) (node (node (lf 1138699) (lf 83570937298968) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 950357387305697292) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 6789149506826970382372) (lf 53331750412365) (lf 53331750412365)) (lf 3457297)) (node (node (lf 97316510998665) (lf 92363272126504) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 6789032397843495747592) (lf 1466419) (lf 1466419)) (lf 6510288981) (lf 3424585)) (node (node (lf 10671579283) (lf 100063611633716) (lf 10671579283) (lf 10671579283)) (node (lf 66524279021593) (lf 8781316788803793485836) (lf 66524279021593) (lf 66524279021593)) (lf 1990819) (lf 107212585238552))) (node (node (node (lf 2483200005) (lf 79173293441040) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 123153758814272) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 7010564470111323176980) (lf 114912455598217) (lf 114912455598217)) (lf 135256239390898)) (node (node (lf 9887797121270128132100) (lf 1008889887871205400) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 91270203203622) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 7010564478907416199204) (lf 123709085573321) (lf 123709085573321)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 92367433433128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 828750301493657608) (lf 64325255864371) (lf 64325255864371)) (lf 1008925627771322520) (lf 3359063)) (node (node (lf 105014166282383) (lf 112158642372660) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 7010501415318493364236) (lf 69823350956091) (lf 69823350956091)) (lf 1892455) (lf 109964249595968))) (node (node (node (lf 9597689991) (lf 711652307498156056) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 1008918474770874444) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 765703206855852070) (lf 44535388872717) (lf 44535388872717)) (lf 113643491687329514818043960)) (node (node (lf 87420906365063) (lf 783713200876404766) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 1004403882979688484) (lf 131403384971407) (lf 131403384971407)) (node (lf 1745107) (lf 8560145025396877279270) (lf 1745107) (lf 1745107)) (lf 3391789)) (node (node (lf 3691192343) (lf 954873077803057196) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 8560036922513145774088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778319) (lf 3260777)) (node (node (lf 319523) (lf 100063611715638) (lf 319523) (lf 319523)) (node (lf 105015575691422) (lf 7231916387398939181068) (lf 105015575691422) (lf 105015575691422)) (lf 108807751488355205353373736) (lf 112163273293900))) (node (node (node (lf 79791760605869319544422404) (lf 783709906502271000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622626) (lf 1080987064327864416) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028331806735) (lf 882802294725836848) (lf 61028331806735) (lf 61028331806735)) (lf 3162371)) (node (node (lf 44531361898509) (lf 1008893184392560670) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 1044951123436044330) (lf 26941055115281) (lf 26941055115281)) (node (lf 729111) (lf 855781793520402482) (lf 729111) (lf 729111)) (lf 3359035)) (node (node (lf 10330573028832560988168) (lf 1008901980485533742) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 8781587002582412951560) (lf 1515577) (lf 1515577)) (lf 876647) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 954875276826345530) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 765699907113009166) (lf 46734412161093) (lf 46734412161093)) (lf 1974501) (lf 13087260792))))) (node (node (node (node (node (lf 90117) (lf 8855121781696298680336) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 123153356161082) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 738678309751390228) (lf 117111478853765) (lf 117111478853765)) (lf 69826438094895)) (node (node (lf 84122371432581) (lf 83570937200664) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654538793122) (lf 1004417075240370184) (lf 128654538793122) (lf 128654538793122)) (node (lf 114912858300559) (lf 855781796473192498) (lf 114912858300559) (lf 114912858300559)) (lf 3318163)) (node (node (lf 44531361882121) (lf 900806795349000222) (lf 44531361882121) (lf 44531361882121)) (node (lf 91880723694654925561987088) (lf 1004410480854859824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777875) (lf 882809988354441278) (lf 1777875) (lf 1777875)) (lf 3375425)) (node (node (lf 119309428072601) (lf 1008901980485582894) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953558553) (lf 720657313635139596) (lf 35737953558553) (lf 35737953558553)) (lf 1892581) (lf 3359103))) (node (node (node (lf 1204363) (lf 79173293342736) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 112158642372672) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 6494019607249497178132) (lf 57729259986953) (lf 57729259986953)) (lf 7584161841)) (node (node (lf 10403029131) (lf 900803496814116888) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 950352989393338382) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 6567806592340562624548) (lf 62127843434513) (lf 62127843434513)) (lf 3375385)) (node (node (lf 114910844690577) (lf 92363272175656) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031319406406334308386) (lf 6493893499862860808200) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 8120967257) (lf 3457357)) (node (node (lf 1269901) (lf 112155286831156) (lf 1269901) (lf 1269901)) (node (lf 101717040758936) (lf 801728703997820940) (lf 101717040758936) (lf 101717040758936)) (lf 7047258181) (lf 107212987891742))) (node (node (node (lf 11074084997) (lf 918813496874467344) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 918844283200045128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 747687708834709540) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13724918087123332661300)) (node (node (lf 1171471) (lf 756691603112132638) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 116010423418930) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085556937) (lf 8560118002699601379364) (lf 123709085556937) (lf 123709085556937)) (lf 3162407)) (node (node (lf 46730922074117) (lf 8053489708) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864357) (lf 6125057697579801018376) (lf 64325255864357) (lf 64325255864357)) (lf 1007699) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 123153356161076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956079) (lf 7674593209172499939340) (lf 69823350956079) (lf 69823350956079)) (lf 15638257831) (lf 123158389325888))) (node (node (node (lf 13356032135) (lf 6715371531134182948888) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 1008919574282502222) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493409292) (lf 792727003643379754) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 115457101795695841518534718)) (node (node (lf 113810124955787) (lf 819741997492781086) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 950352991003951142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 6789203553321033809962) (lf 64327135043605) (lf 64327135043605)) (lf 3195187)) (node (node (lf 10671546515) (lf 112158642372652) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 7674647250169005228040) (lf 105015777091751) (lf 105015777091751)) (lf 1826975) (lf 3309935)) (node (node (lf 1400995) (lf 100064014827574) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 7010564465713276665868) (lf 35738356228145) (lf 35738356228145)) (lf 1049465172316979368) (lf 1080987068958376032)))) (node (node (node (node (lf 155659) (lf 711647910256951312) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 8456699962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 828750302298963988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110621361578709332299202606)) (node (node (lf 110512261177481) (lf 83570937249816) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 122606285062156) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 101165808123960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178761)) (node (node (lf 10035389090457605750792) (lf 954849990877544478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030849705) (lf 1004407182856798264) (lf 132503030849705) (lf 132503030849705)) (lf 1777815) (lf 3506497)) (node (node (lf 7969822186296669536392) (lf 918829989951537198) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023605) (lf 6493920523659648335884) (lf 66524816023605) (lf 66524816023605)) (lf 1925351) (lf 107212047908880))) (node (node (node (lf 1089541) (lf 900799095143661584) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 113258154016832) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 7231889370199221420052) (lf 57729796874249) (lf 57729796874249)) (lf 16175145169)) (node (node (lf 11476787339) (lf 7822347312344609701912) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 950349691261059092) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395921) (lf 6567833613938326896676) (lf 53331750395921) (lf 53331750395921)) (lf 3359007)) (node (node (lf 7674638256168252850312) (lf 92367432974376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 100067571941522) (lf 6567707497755597504520) (lf 100067571941522) (lf 100067571941522)) (lf 8120901657) (lf 3457359)) (node (node (lf 1220749) (lf 131948912050228) (lf 1220749) (lf 1220749)) (node (lf 11585104751532957909034) (lf 936836692819181580) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6778560549) (lf 8053424163))) (node (node (node (lf 11074183301) (lf 954842293893496848) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222823) (lf 1008916276150272072) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663051) (lf 828752502127525924) (lf 1663051) (lf 1663051)) (lf 8523800631)) (node (node (lf 43433863553039) (lf 900806791724892190) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458762415) (lf 950352990869733412) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353737) (lf 7674701308757696561188) (lf 132506252353737) (lf 132506252353737)) (lf 3309863)) (node (node (lf 10182981059645083369476) (lf 112155286831148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11363716797751741415444) (lf 7010501413119470108680) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1728715) (lf 3514795)) (node (node (lf 123705863954585) (lf 8456699956) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576082975) (lf 7010528436916257636364) (lf 34638576082975) (lf 34638576082975)) (lf 66528037642313) (lf 10939777088))) (node (node (node (lf 40133852209157) (lf 83566373732376) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560118009301034123400) (lf 113258154360910) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 112713566560397) (lf 882798996190953514) (lf 112713566560397) (lf 112713566560397)) (lf 8523751521)) (node (node (lf 6420178585566483398790) (lf 1080950779504181278) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 1004399485335765034) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974708232082422267924) (lf 7010564485504485965872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522869)) (node (node (lf 12282159239) (lf 116556688949292) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 7231979435594699227144) (lf 105015642841255) (lf 105015642841255)) (lf 1013431976446263456) (lf 3195253)) (node (node (lf 24741763391493) (lf 116553870213178) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047669808) (lf 828739305035202572) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1958123) (lf 123158389522528)))) (node (node (node (node (lf 1106053) (lf 7822176171160722800656) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1080973869248479296) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528711) (lf 1044923084413141012) (lf 4899528711) (lf 4899528711)) (lf 1080995317913796814)) (node (node (lf 7379454313395251101828) (lf 954846689523925016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1351106279510458404) (lf 1004396184787566604) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8781650092016033906830) (lf 127554087190632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293455)) (node (node (lf 114908697059469) (lf 1080950780444147742) (lf 114908697059469) (lf 114908697059469)) (node (lf 131953275027624) (lf 5460866824533992112136) (lf 131953275027624) (lf 131953275027624)) (lf 2023623) (lf 3342661)) (node (node (lf 1302683) (lf 1080959576134516782) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 7231790286609372577804) (lf 35737953443865) (lf 35737953443865)) (lf 1925315) (lf 107212048416784))) (node (node (node (lf 4630585349) (lf 1008885487811166224) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 116556688949312) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 7010555462912068419604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990771)) (node (node (lf 1155085) (lf 954846691940007960) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 1004403881905946644) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573325) (lf 8560081973902582349860) (lf 123709085573325) (lf 123709085573325)) (lf 3490079)) (node (node (lf 12013707411) (lf 1008898683964227624) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 738678308946083848) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15101272265) (lf 3473749)) (node (node (lf 10551960982613777399830) (lf 109959619084340) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244535) (lf 6493992581253686394892) (lf 35738356244535) (lf 35738356244535)) (lf 1876165) (lf 131954482479162))) (node (node (node (lf 1006706695) (lf 1080943083460100112) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 927853681880711244) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 1044925284241702948) (lf 13893197963) (lf 13893197963)) (lf 8121131065)) (node (node (lf 87420906365067) (lf 86869472018462) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 950357388916310052) (lf 131403384971431) (lf 131403384971431)) (node (lf 8265082710607389065360) (lf 936838890231824420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195179)) (node (node (lf 14295408773) (lf 131948912050220) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 6494001586253917896712) (lf 34638307680295) (lf 34638307680295)) (lf 6510321741) (lf 3342691)) (node (node (lf 15100813457) (lf 900819985864589366) (lf 15100813457) (lf 15100813457)) (node (lf 69823216672799) (lf 6567833600744187363340) (lf 69823216672799) (lf 69823216672799)) (lf 108807456308923179341512744) (lf 109964250038344))) (node (node (node (lf 40134926082057) (lf 83570937135128) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438613270539) (lf 1080980467258097748) (lf 32438613270539) (lf 32438613270539)) (node (lf 13758931085) (lf 801737501433020464) (lf 13758931085) (lf 13758931085)) (lf 8121098305)) (node (node (lf 1187857) (lf 918821190502973470) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 1004407181917274154) (lf 26941189365777) (lf 26941189365777)) (node (lf 117112082825364) (lf 828759096244502576) (lf 117112082825364) (lf 117112082825364)) (lf 3506487)) (node (node (lf 10330573011789929414664) (lf 131949851967532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 7674728314962298044424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 843877) (lf 3252619)) (node (node (lf 88255274414894044227608610) (lf 8456241210) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 936825696092291084) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 131954482544752)))) (node (node (node (node (lf 1138823) (lf 79172890624016) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 954875276826345536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 6493992585651732906004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856913489)) (node (node (lf 1006739467) (lf 83571339952152) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 1004400582834143244) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523155985) (lf 7010510435711887654948) (lf 44535523155985) (lf 44535523155985)) (lf 3178773)) (node (node (lf 114908697043081) (lf 954855485616848936) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 7231754255613330292744) (lf 32439284441139) (lf 32439284441139)) (lf 5973385289) (lf 3457353)) (node (node (lf 10671579275) (lf 4295442484) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481776877608) (lf 666609718449569804) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1597603) (lf 107212585287704))) (node (node (node (lf 4630683653) (lf 7527172381168909221904) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 131949449314368) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 7674647256766074994708) (lf 128107668906181) (lf 128107668906181)) (lf 66528305913909)) (node (node (lf 9731940491) (lf 1080947481506611224) (lf 9731940491) (lf 9731940491)) (node (lf 97318524510375) (lf 116009886548010) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595529) (lf 7674647265562168016932) (lf 132505178595529) (lf 132505178595529)) (lf 3227941)) (node (node (lf 1220629) (lf 95661001654316) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 882793497022201864) (lf 29140480991253) (lf 29140480991253)) (lf 778333) (lf 3539287)) (node (node (lf 8191075032088930599054) (lf 113257751363636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211759) (lf 7674584201973245181964) (lf 35738356211759) (lf 35738356211759)) (lf 7449944167) (lf 112163272884288))) (node (node (node (lf 11208302727) (lf 8264852997332330070040) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 1008918475173527628) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458500) (lf 792724804620124198) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8523833403)) (node (node (lf 96216999387271) (lf 783713205037154334) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 1004407181514620964) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 6567833617236861780010) (lf 1728707) (lf 1728707)) (lf 3457325)) (node (node (lf 3691241495) (lf 109959216431148) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091763) (lf 7674611221371986198536) (lf 105015777091763) (lf 105015777091763)) (lf 1040479) (lf 3309929)) (node (node (lf 352291) (lf 100064014368822) (lf 352291) (lf 352291)) (node (lf 12819284142) (lf 7674638245168773726220) (lf 12819284142) (lf 12819284142)) (lf 132506789404841) (lf 113262784872526))) (node (node (node (lf 79791760605869320014209030) (lf 83567179104280) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 123153759010912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 936845490254381104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3187075)) (node (node (lf 26939175854089) (lf 1080950779504230430) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 1071972721200316458) (lf 35737416605713) (lf 35737416605713)) (node (lf 974919) (lf 936846586813218866) (lf 974919) (lf 974919)) (lf 3391803)) (node (node (lf 10330573028832560971784) (lf 95665967808558) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558581) (lf 936823497069035528) (lf 35737953558581) (lf 35737953558581)) (lf 942183) (lf 3539321)) (node (node (lf 92370051022980) (lf 112158239719482) (lf 92370051022980) (lf 92370051022980)) (node (lf 97926681079912863791333380) (lf 792721504877281294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974477) (lf 684626312492679184))))) (node (node (node (node (node (lf 548869) (lf 684626316250775568) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 123153758814266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 765699907515662356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110621361578709332567834670)) (node (node (lf 92918464454789) (lf 83571339853848) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053937981793255562) (lf 950340894631034892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967695) (lf 97867273240626) (lf 131405666967695) (lf 131405666967695)) (lf 3326211)) (node (node (lf 44533509398541) (lf 918821193455861790) (lf 44533509398541) (lf 44533509398541)) (node (lf 91882494649641645491191848) (lf 122607358607408) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1827033) (lf 8560226103384309628990) (lf 1827033) (lf 1827033)) (lf 3408193)) (node (node (lf 6789122479188201341064) (lf 1080959575597252654) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136297) (lf 6051198665889813790732) (lf 66524279136297) (lf 66524279136297)) (lf 1925349) (lf 3383707))) (node (node (node (lf 1597579) (lf 79169132642320) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1008919572671742016) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 6567806583544469602324) (lf 57729796874309) (lf 57729796874309)) (lf 16175194345)) (node (node (lf 11476770955) (lf 7822338305145354944536) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 1004396184921784334) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 6789167521225479897124) (lf 53331750395977) (lf 53331750395977)) (lf 3408153)) (node (node (lf 6493974569610265067656) (lf 918826688061112360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92487031301390908245950482) (lf 7674485120582419595272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6510288921) (lf 3359055)) (node (node (lf 10805747853) (lf 113254932676660) (lf 10805747853) (lf 10805747853)) (node (lf 12416516248) (lf 828750301762093068) (lf 12416516248) (lf 12416516248)) (lf 7047258149) (lf 107212987940894))) (node (node (node (lf 13221568645) (lf 918813497277120528) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 918844283602698312) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 765702107344224292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523817079)) (node (node (lf 17043571204107) (lf 7379454321087469649950) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524477583) (lf 116010826072120) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353741) (lf 8781478931584518651940) (lf 132506252353741) (lf 132506252353741)) (lf 3211559)) (node (node (lf 46732801155093) (lf 8456142892) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 6493992579054663139336) (lf 64325255864341) (lf 64325255864341)) (lf 614427) (lf 3440993)) (node (node (lf 10805829785) (lf 123153758814260) (lf 10805829785) (lf 10805829785)) (node (lf 69823350956063) (lf 747674511742386188) (lf 69823350956063) (lf 69823350956063)) (lf 16040911015) (lf 131954482479168))) (node (node (node (lf 1122313) (lf 756688304577249304) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1008919574685155406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082885) (lf 801734202898137130) (lf 114912724082885) (lf 114912724082885)) (lf 8523817073)) (node (node (lf 96217938911367) (lf 819741997895434270) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 1004396186532397094) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 801734199945347114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227955)) (node (node (lf 12282159251) (lf 113257751363628) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 801715508247674888) (lf 105015777091735) (lf 105015777091735)) (lf 1843297) (lf 3342703)) (node (node (lf 1466531) (lf 109955995140154) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 801717707270930444) (lf 4362592313) (lf 4362592313)) (lf 1080992019110232232) (lf 123153356161059)))) (node (node (node (node (lf 548875) (lf 711647914015047696) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 918844280247222336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 855771900063236116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090831)) (node (node (lf 110512261243017) (lf 83571339903000) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 950349690724188172) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 104464343007294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3293449)) (node (node (lf 10035389090457605734408) (lf 1008893186003435550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030849681) (lf 116010825711672) (lf 132503030849681) (lf 132503030849681)) (lf 1728711) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 8265069182209072152622) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638497305) (lf 6567707499954620760076) (lf 31339638497305) (lf 31339638497305)) (lf 1990887) (lf 918841536031588368))) (node (node (node (lf 872488965) (lf 918813493921579024) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 1008922871206674496) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877828) (lf 765693308298412052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175145137)) (node (node (lf 13624270987) (lf 927825094175735832) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 1004392886789505044) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 6789194542823244169252) (lf 53331750363153) (lf 53331750363153)) (lf 3408159)) (node (node (lf 7674638256168252833928) (lf 7822320299542938452008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133053122240674) (lf 7010429355525432049672) (lf 133053122240674) (lf 133053122240674)) (lf 15101272277) (lf 3539279)) (node (node (lf 87971266199692) (lf 8053588020) (lf 87971266199692) (lf 87971266199692)) (node (lf 11585104751532957909018) (lf 1044923083876270092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1908965) (lf 8053612588))) (node (node (node (lf 13221666949) (lf 954842294296150032) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 1080973869785677896) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302231115) (lf 855774099891798052) (lf 5302231115) (lf 5302231115)) (lf 16577880247)) (node (node (lf 43432789794827) (lf 918821190502809630) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403519221903) (lf 1004396186398179364) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085524113) (lf 8560145024297365651492) (lf 123709085524113) (lf 123709085524113)) (lf 3326247)) (node (node (lf 10268876947) (lf 113254932676652) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 7674584199774221926408) (lf 1499191) (lf 1499191)) (lf 1663131) (lf 3162467)) (node (node (lf 123705863954577) (lf 100059853570102) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705583) (lf 7231889365801174908940) (lf 69823216705583) (lf 69823216705583)) (lf 66527500509225) (lf 13087260736))) (node (node (node (lf 22541666230281) (lf 83567179038744) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 1008922872817385556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980237) (lf 936842191719497770) (lf 13758980237) (lf 13758980237)) (lf 8523751489)) (node (node (lf 7600770206283894702214) (lf 86869472133150) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 950357389318963242) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 801737498480230448) (lf 118761551708356) (lf 118761551708356)) (lf 3359031)) (node (node (lf 1253401) (lf 123153356161068) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 7674701293364533772296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709958062240) (lf 3277173)) (node (node (lf 55528357437477) (lf 123151745286202) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 855760902799474700) (lf 1597507) (lf 1597507)) (lf 1925323) (lf 123156242088032)))) (node (node (node (node (lf 1138821) (lf 756683910288834576) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 109959216431168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893181639) (lf 87970863284244) (lf 13893181639) (lf 13893181639)) (lf 1080995317913796782)) (node (node (lf 7379454317793767399558) (lf 1008889885857677336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1351106279510409228) (lf 950356287794053132) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 6494001601647080685604) (lf 1712209) (lf 1712209)) (lf 3326223)) (node (node (lf 88520417992841) (lf 86869875294238) (lf 88520417992841) (lf 88520417992841)) (node (lf 131953275027600) (lf 720652915320127496) (lf 131953275027600) (lf 131953275027600)) (lf 2023575) (lf 3375433)) (node (node (lf 1269907) (lf 95665968316462) (lf 1269907) (lf 1269907)) (node (lf 66524816023593) (lf 7674512144379207122956) (lf 66524816023593) (lf 66524816023593)) (lf 1925283) (lf 107212584779800))) (node (node (node (lf 1409392645) (lf 1080943082922835984) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1080987063388209216) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 7231916391796985692180) (lf 128106595147973) (lf 128106595147973)) (lf 7852679219)) (node (node (lf 42334217707533) (lf 954846692342661144) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 116009483894820) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595533) (lf 792723702155706404) (lf 132505178595533) (lf 132505178595533)) (lf 3522847)) (node (node (lf 12013723795) (lf 1080956277599633448) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 765699906710355976) (lf 31339638579237) (lf 31339638579237)) (lf 15101272217) (lf 3490133)) (node (node (lf 10551960982613777399822) (lf 954875276826345524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244527) (lf 6567779557548658819084) (lf 35738356244527) (lf 35738356244527)) (lf 1876133) (lf 13087211578))) (node (node (node (lf 2617319431) (lf 1080943083862753296) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222821) (lf 954875279242330188) (lf 101716705222821) (lf 101716705222821)) (node (lf 8634004080183119200394) (lf 1071946882005975076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 66528306077753)) (node (node (lf 96216999387275) (lf 86869874671646) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 1004400584444756004) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609772716176) (lf 1044925281288912932) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3244331)) (node (node (lf 954846693886673028) (lf 8053588012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 7010510420318724866056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241820749) (lf 3178857)) (node (node (lf 1008894837821472912) (lf 918834384642506806) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216607263) (lf 6789194529629104635916) (lf 69823216607263) (lf 69823216607263)) (lf 108807751456828358694338600) (lf 1080976073842098252))) (node (node (node (lf 79790579942186610048679940) (lf 83571339788312) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 116556689244244) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 828759099197292592) (lf 936861435992506508) (lf 936861435992506508)) (lf 8120967233)) (node (node (lf 9346855575561) (lf 927828389891932190) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 950367284923760682) (lf 35737416622097) (lf 35737416622097)) (node (lf 778329) (lf 7674701315354766327856) (lf 778329) (lf 778329)) (lf 3178809)) (node (node (lf 10330573028832560988180) (lf 8456699948) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651826838) (lf 8560172030501967134728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 876645) (lf 3375481)) (node (node (lf 88255274378863047984037892) (lf 109959216431162) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1044912087149379596) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 131954482593904)))) (node (node (node (node (lf 1204359) (lf 79173293277200) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008918473160097856) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 6789140490831622602772) (lf 1646665) (lf 1646665)) (lf 62129856913457)) (node (node (lf 2885787659) (lf 7822320290746845429784) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 116007872921612) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434569) (lf 8560036937906308562980) (lf 62127843434569) (lf 62127843434569)) (lf 3195157)) (node (node (lf 97317584773261) (lf 92367030222888) (lf 97317584773261) (lf 97317584773261)) (node (lf 32439150206995) (lf 7674476113383164837896) (lf 32439150206995) (lf 32439150206995)) (lf 8120901717) (lf 3539273)) (node (node (lf 1319067) (lf 8053538868) (lf 1319067) (lf 1319067)) (node (lf 101717107875993) (lf 738678309214519308) (lf 101717107875993) (lf 101717107875993)) (lf 8929278100447367282850) (lf 107212987432990))) (node (node (node (lf 4630814725) (lf 7822320286348798918672) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 131949851967552) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 7674674278363839266836) (lf 128106595131529) (lf 128106595131529)) (lf 13724918087124272316468)) (node (node (lf 9731940485) (lf 1080947481909264408) (lf 9731940485) (lf 9731940485)) (node (lf 105015240155307) (lf 122606956314666) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353743) (lf 7010591500505180471332) (lf 132506252353743) (lf 132506252353743)) (lf 3260709)) (node (node (lf 29138736029715) (lf 95665565057068) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987412517) (lf 936836692550746120) (lf 64324987412517) (lf 64324987412517)) (lf 761931) (lf 3391835)) (node (node (lf 8191210140627843104918) (lf 1008922871206674484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 8560027917512914272268) (lf 35738356211743) (lf 35738356211743)) (lf 7047274535) (lf 113262784528448))) (node (node (node (lf 11208351879) (lf 711652312061558808) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1080976068808933452) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344237589254090412032012) (lf 828753601639153702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8255266875)) (node (node (lf 96217938927759) (lf 819741997224329246) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 1044957720103157796) (lf 131404458746023) (lf 131404458746023)) (node (lf 1990867) (lf 6789194546121779052586) (lf 1990867) (lf 1990867)) (lf 3178801)) (node (node (lf 10268893331) (lf 109959619084332) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 7674638242969750470664) (lf 101717107957927) (lf 101717107957927)) (lf 778271) (lf 3342697)) (node (node (lf 417827) (lf 918834387998048310) (lf 417827) (lf 417827)) (node (lf 12819284126) (lf 8560081960708442816524) (lf 12819284126) (lf 12819284126)) (lf 132506789159081) (lf 113262784921678))) (node (node (node (lf 79791760605869320014209028) (lf 900803493190074392) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90068884532267569981440010) (lf 131949852033136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100948774286038799349235726) (lf 1071953479075741744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3195139)) (node (node (lf 44531361898505) (lf 86869472182302) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446957) (lf 116009886187562) (lf 62126769446957) (lf 62126769446957)) (node (lf 581655) (lf 936849885348102200) (lf 581655) (lf 581655)) (lf 3473723)) (node (node (lf 101715094446217) (lf 900815587818078254) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 720654015100207116) (lf 31339772813353) (lf 31339772813353)) (lf 843843) (lf 3187075)) (node (node (lf 125355601207458) (lf 112158642372666) (lf 125355601207458) (lf 125355601207458)) (node (lf 97926681115941660810297348) (lf 828750301896310798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131957100675276) (lf 7379382255796850196496))))) (node (node (node (node (node (lf 90119) (lf 684626316653428752) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553314) (lf 131949449314362) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 792721505279934484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110620845065368920025317422)) (node (node (lf 92919001391241) (lf 819738699360550936) (lf 92919001391241) (lf 92919001391241)) (node (lf 128654337392778) (lf 1004384090159480844) (lf 128654337392778) (lf 128654337392778)) (node (lf 113813078204559) (lf 882806692772347960) (lf 113813078204559) (lf 113813078204559)) (lf 3350935)) (node (node (lf 44533509398537) (lf 918821193858514974) (lf 44533509398537) (lf 44533509398537)) (node (lf 91882494582086001678942224) (lf 950360688390766642) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777863) (lf 936853183882985534) (lf 1777863) (lf 1777863)) (lf 3440961)) (node (node (lf 7969714099905612644488) (lf 95665565204526) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542185) (lf 6124985642184786214924) (lf 35737953542185) (lf 35737953542185)) (lf 1990885) (lf 3473791))) (node (node (node (lf 1597587) (lf 79172890738704) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1080977167783411776) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 6789167512429386874900) (lf 44535120437257) (lf 44535120437257)) (lf 16175194321)) (node (node (lf 13624254603) (lf 918817894920978456) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 1004407180038225934) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 7010528450110397169700) (lf 62127843418185) (lf 62127843418185)) (lf 3424537)) (node (node (lf 7674638247921714299016) (lf 1008898681950699560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031319405306755432466) (lf 720657313366704136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 8120901705) (lf 3408207)) (node (node (lf 1319061) (lf 116553870213172) (lf 1319061) (lf 1319061)) (node (lf 34638576115755) (lf 855771899526365196) (lf 34638576115755) (lf 34638576115755)) (lf 7852564549) (lf 107213658521640))) (node (node (node (lf 11074117765) (lf 927820696129224720) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 954873080621727816) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 792723705108496420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121147495)) (node (node (lf 25840603766799) (lf 756691607272882206) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 122607895838776) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556881) (lf 828752499174735908) (lf 123709085556881) (lf 123709085556881)) (lf 3227943)) (node (node (lf 10182836929063844724740) (lf 8456192044) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 6567779555349635563528) (lf 64324987297813) (lf 64324987297813)) (lf 1007643) (lf 3473761)) (node (node (lf 10805829777) (lf 131949449314356) (lf 10805829777) (lf 10805829777)) (node (lf 34638576148511) (lf 6567806579146423091212) (lf 34638576148511) (lf 34638576148511)) (lf 9076870068535266164902) (lf 10939727936))) (node (node (node (lf 13745036271623) (lf 7822176175558769311768) (lf 13745036271623) (lf 13745036271623)) (node (lf 8560081976655523119240) (lf 1080977168320561230) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432139) (lf 828755800662409258) (lf 14027432139) (lf 14027432139)) (lf 8523817057)) (node (node (lf 113810124955783) (lf 819742002056183838) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781442908838841073806) (lf 1004407181648838694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762089264516544363790356) (lf 828755797709619242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277107)) (node (node (lf 10671546503) (lf 113258154016812) (lf 10671546503) (lf 10671546503)) (node (lf 135802505339063) (lf 7010591485112017682440) (lf 135802505339063) (lf 135802505339063)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 1351717) (lf 112155286831162) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 7674674273965792755724) (lf 4362592305) (lf 4362592305)) (lf 1080992018976014504) (lf 123156242038880)))) (node (node (node (node (lf 548883) (lf 711647914417700880) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 954873077803057216) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302198343) (lf 882793497827508244) (lf 5302198343) (lf 5302198343)) (lf 132507192058063)) (node (node (lf 6198790635083801870468) (lf 900803493190172696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 1004392886252634124) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 1044942876427747396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244301)) (node (node (lf 79724190736521) (lf 1008893186406088734) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030800529) (lf 122608298131518) (lf 132503030800529) (lf 132503030800529)) (lf 2023635) (lf 3178821)) (node (node (lf 7969822190145161560200) (lf 1008901982096457774) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279119913) (lf 6789068428839538032652) (lf 66524279119913) (lf 66524279119913)) (lf 1892547) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 927820693310537744) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 1080980466318344256) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 6567833605142233874452) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16174948529)) (node (node (lf 11476885643) (lf 927825094578389016) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 950352989795991572) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 7010555471708161441828) (lf 62127843385361) (lf 62127843385361)) (lf 3440927)) (node (node (lf 1204243) (lf 8855446054063609479208) (lf 1204243) (lf 1204243)) (node (lf 1089971177395601554) (lf 7674512142180183867400) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564368585) (lf 3375445)) (node (node (lf 1302559) (lf 8456241204) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957843482) (lf 1071944681640542220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638241477) (lf 107214598553654))) (node (node (node (lf 13221798021) (lf 1008885489422041104) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 1080973870188331080) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893214411) (lf 882795697656070180) (lf 13893214411) (lf 13893214411)) (lf 16577781943)) (node (node (lf 81605370723237347941498886) (lf 954849988058644510) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 950356289404665892) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178546321) (lf 855774096939008036) (lf 132505178546321) (lf 132505178546321)) (lf 3457321)) (node (node (lf 10268876933) (lf 116553870213164) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 8560027915313891016712) (lf 31339772796967) (lf 31339772796967)) (lf 122059885199514) (lf 3195235)) (node (node (lf 10805780625) (lf 1008906378532044854) (lf 10805780625) (lf 10805780625)) (node (lf 69823216705567) (lf 7674611223571009454092) (lf 69823216705567) (lf 69823216705567)) (lf 108807751488355205487820872) (lf 1080973874818842696))) (node (node (node (lf 40133852274697) (lf 927825091356885016) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1008922873220038740) (lf 1400875) (lf 1400875)) (node (lf 14027432133) (lf 1044928582776586282) (lf 14027432133) (lf 14027432133)) (lf 8523620417)) (node (node (lf 7600842263877932630150) (lf 86869874786334) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 950360687853895722) (lf 26941189365801) (lf 26941189365801)) (node (lf 972894631594852500) (lf 7010591507102250238000) (lf 972894631594852500) (lf 972894631594852500)) (lf 3408183)) (node (node (lf 31337759285257) (lf 123153758814252) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 8560145008904202862600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709957996704) (lf 3309941)) (node (node (lf 55528894341157) (lf 131948912050234) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 7674728317161321299980) (lf 565315) (lf 565315)) (lf 1925291) (lf 123153758814275)))) (node (node (node (node (lf 1204357) (lf 79168327221264) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 109959619084352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512007) (lf 6125057704176870785044) (lf 13490512007) (lf 13490512007)) (lf 1974385)) (node (node (lf 7379454317793767399556) (lf 1080947480969347096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 1004399483322499084) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 6567788577942053109796) (lf 44535523156041) (lf 44535523156041)) (lf 3375377)) (node (node (lf 97317584773263) (lf 783718697629237288) (lf 97317584773263) (lf 97317584773263)) (node (lf 131953274978448) (lf 6493884492663606050824) (lf 131953274978448) (lf 131953274978448)) (lf 9076798002143725928598) (lf 3408201)) (node (node (lf 1269899) (lf 100059853537332) (lf 1269899) (lf 1269899)) (node (lf 66524816023577) (lf 8559955859918876213260) (lf 66524816023577) (lf 66524816023577)) (lf 1990851) (lf 1080971123154092056))) (node (node (node (lf 2483134469) (lf 79172890787856) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 123153356161088) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 792714906062684180) (lf 128107132035269) (lf 128107132035269)) (lf 16577880243)) (node (node (lf 81000834017446539126980612) (lf 1008889887468552216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61027123585063) (lf 122606553661476) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858316945) (lf 6789203550022498926628) (lf 114912858316945) (lf 114912858316945)) (lf 3178789)) (node (node (lf 12013756563) (lf 1080956278002286632) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 792721504474628104) (lf 31339638579221) (lf 31339638579221)) (lf 14564270233) (lf 3539285)) (node (node (lf 10551960982613777367054) (lf 112158239719476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 6789140486433576091660) (lf 35738356244511) (lf 35738356244511)) (lf 15369543845) (lf 13087260730))) (node (node (node (lf 2617368583) (lf 79173293899792) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 954875279644983372) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 90170691846180) (lf 1679437) (lf 1679437)) (lf 8121032761)) (node (node (lf 113809185431691) (lf 783713200473751582) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746027) (lf 950360687451242532) (lf 131404458746027) (lf 131404458746027)) (node (lf 696403) (lf 8560081975002093977638) (lf 696403) (lf 696403)) (lf 3260715)) (node (node (lf 2080579607) (lf 8456241196) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 7674593206973476683784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 794719) (lf 3211625)) (node (node (lf 303139) (lf 1008906378532094006) (lf 303139) (lf 303139)) (node (lf 105015642808479) (lf 7010555458514021908492) (lf 105015642808479) (lf 105015642808479)) (lf 108807751488355205487591464) (lf 112163273244748))) (node (node (node (lf 79791760605864921497911300) (lf 783709906099617816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 1080987063925211232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 855780696961564720) (lf 1695823) (lf 1695823)) (lf 7584096321)) (node (node (lf 26939175854093) (lf 954849988058808350) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 950373881993625642) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 855780694008774704) (lf 974937) (lf 974937)) (lf 3277113)) (node (node (lf 84628054252196339615170568) (lf 95661807058990) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653868811560468630) (lf 8560226073697495678984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 827459) (lf 3408249)) (node (node (lf 88255274414891845003001860) (lf 109959619084346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 738678309348737038) (lf 1613893) (lf 1613893)) (lf 1974507) (lf 10939777144)))) (node (node (node (node (lf 1335431) (lf 79169132593168) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1080976068271767616) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 7010501419716539875348) (lf 57729259987013) (lf 57729259987013)) (lf 7584210993)) (node (node (lf 2885804043) (lf 8265042148516679974936) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060971) (lf 122604942688268) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523123217) (lf 747687705881919524) (lf 44535523123217) (lf 44535523123217)) (lf 3277077)) (node (node (lf 114909770817677) (lf 819747495453573160) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284424723) (lf 630578722407284744) (lf 32439284424723) (lf 32439284424723)) (lf 5973385241) (lf 3375437)) (node (node (lf 10403094669) (lf 8456192052) (lf 10403094669) (lf 10403094669)) (node (lf 12416630952) (lf 765699906978791436) (lf 12416630952) (lf 12416630952)) (lf 1876069) (lf 918841536971112478))) (node (node (node (lf 9463472261) (lf 900799098364952592) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 8456699968) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 855765300845985812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 112434528969722038816768052)) (node (node (lf 13758505101) (lf 83571340410904) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510351) (lf 116010289201200) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573265) (lf 7231952429390097743908) (lf 123709085573265) (lf 123709085573265)) (lf 3309861)) (node (node (lf 46730922074131) (lf 95665967710252) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987412501) (lf 1044923083607834632) (lf 64324987412501) (lf 64324987412501)) (lf 1007709) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 116556286296116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 738667312487628812) (lf 69823350956087) (lf 69823350956087)) (lf 7449927719) (lf 116561319460928))) (node (node (node (lf 13355835527) (lf 711652312464211992) (lf 13355835527) (lf 13355835527)) (node (lf 128105521225897) (lf 1080976069211586636) (lf 128105521225897) (lf 128105521225897)) (node (lf 12248998395249496195084) (lf 1044926383753330726) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8523800687)) (node (node (lf 113811198713999) (lf 86869472083998) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384938639) (lf 116009483534372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 7010555475006696325162) (lf 1728659) (lf 1728659)) (lf 3211569)) (node (node (lf 10671562903) (lf 1080976068271767596) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957911) (lf 8560081958509419560968) (lf 101717107957911) (lf 101717107957911)) (lf 1843423) (lf 3211631)) (node (node (lf 1351843) (lf 1008906380142968886) (lf 1351843) (lf 1351843)) (node (lf 12819218590) (lf 792710508016173068) (lf 12819218590) (lf 12819218590)) (lf 1080992019110461640) (lf 1080980471888609364))) (node (node (node (lf 84122371432583) (lf 954846689523826712) (lf 84122371432583) (lf 84122371432583)) (node (lf 129204361715851) (lf 950352988990685192) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929465358) (lf 96767761612848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3219847)) (node (node (lf 44533509398543) (lf 86869874835486) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695672337) (lf 1004407182319927344) (lf 62125695672337) (lf 62125695672337)) (node (lf 974871) (lf 7674728344649111994430) (lf 974871) (lf 974871)) (lf 3506491)) (node (node (lf 119309428007061) (lf 918829986595995694) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 6493893502061884063756) (lf 31339772813337) (lf 31339772813337)) (lf 942187) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 113258154016826) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 6789140487533087719438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1957999) (lf 7822104113566684741648))))))
set_option maxRecDepth 524288 in
private def p18233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8745b180030da619fc36282071a760d4c5928b6d00a217a45bc82e11b0101465b18d55056e2d3c3708d5312762d5c6a4821d1aaa2d6c0ed82b7169e15f412d8b770b7a000c369867f0d8a081c1a98b6d1a762c9410480510ebe1b4433d86dd1aca1b845ae82e116f21874183860701e611dc6c180ec80072d5c6a4857d04b62ddc2de8d55056e2d3c5ad81db0dc208746a981df04f20e9c6c08b6d0b721b0c33d869b0f5209ec001800b013a2c7402381ab04022cbc2db814b1b222dca3d4cd5516b6077c2f48b790b6a205a2dccb571a9215f412d8b770b7a355415b8b4f16b6076c370821d041234ec0038b2504f60b846c5427983b609e413b857f000e002c1048d51064d15f66a4821d16d22d5c2dc8b6d06a2354c15b8b5d07c635545ad81db169e15f410386c30cf61b8436e83050c2e1b1433f86d30e1e09ac2d881df0f5224ec10082e50056011c027804b0b822c745b98b2f1a56027420e827b0aea364a2dccd49056e09ac2d88d55169e1b846a981df0b7224ec40bc20105c2011c40b45b996f20adc5ae8d55169e2da46a48d8f0dc208745ad8b570afa17a46cb867b0dba16e26cbc1db0d861b441048d95800e09ea6c7c2b707d22d722dcc61f060915f65ab85bf16f216e42be85790ae6352415b8b691aaa2d3c5ad81db0dc208746a98b5d1b1e00ac023804f00962c7440b8b73165e24ec04e82e104f62db436883e30cf61b7438783050c2e34ac20e8d9387fa36462718b7a9b1f352415b826b0b621a726c6cb7905c22c926c5c5e916f119e633c8010902f2c743708d53056e2d74592812701ee205a6c4c1d9069e0c8a6bec2971af6015c5b68d7d0411361e33e80109aab077c2da8d549b0b02ac16c82849b0706e459e4d818dc2354c49d4d7f83b20a5c103820906a6015c5b682d516491b862da86e09afb16fc16b8b789af70a5c0ec8351040e08142df805716f20b6459246e18dc235e658e8d7783522cf26bac3f108e610321ffc3ef0b4e138c1ff4d0983be3422370c2b716ba0a345ad81df0bde1b84100446988d2153a370c2b716ba0a345ad81df002a0a1a354c77d0dc11a2634486a88edf19040a586838d061dba6b9c3f1081935c63b68d6f8ca618f26b5c7610ed907ee0ef804703f5358e02e82169abb1dfc36f41fd83be07f26a9cd4903be354c5b48d6316c62dec1a28d6a9aab080400a86a09aa72dec6aa8d5316c535560ef833f1aa9354e6ae825b16ee077c5ad8d5316f60adc5ae8a81008e013c0258b1d16e62cbc279828d09c619444b44d5996b6087415b824704b62d5c5a78b770b7a081c6ac827a9adb1df43614d6b965e012c09982010b0e0cc26b4c20900ae2c926b3c1df1aa535960ef80151aa5358e19c8b7a9ac302ac1424d559aaa2cba6afc5ed0a9d18562f586149abb077c6ae85850b0e0cc401182869abb077c1008015002e0cc46a5c591050d0ade6a58b691aae2cbc15b834516f53566362877f0da50ade15b82451a9118fe15d8282856f18fc5bd42b585562d6c14b82b7056a34fa34ec1df040118fe5ab863f16c61a741a68d3d83be34f23b5c3f1009e16dc204476987e2013c2db840a8d4317bc143469d9aae2cbc0ef869d09c61a8234ecb5703be1a74350cb73009e16dc100469d8d4209645bb85bd1a962da432a85a1043a07646ab8b2f00761da430b85d10eaa1d5c33d867f0d861a74224800902951da6350825916ee16f46a58b690caa08740ec87690cf61b0c1038449052e015c5928d5916791da62d087690c851a866ab8b2f1a962da46a28b730b4e138c6ad8b770caa1dac32146838d061a823b5c22d0b7a07643b4876b0cf619fc3618757040e174414b86170625356e0ef85b103f91b8e3be86d08c7f07646ab8b2f1a962da40988635069e0c94370867b0ed21b8c6a28b730b4e138c329863e8dc7352c5b4834f03b218d46ab8b2f02620c94371867f0d8a1b8433d8755043a09645bb85a10caa16f422485d1040e015c59e8617052e2c946acc1170629355e0ef8d558096354e2da82009aa31b143bf86e29a9f2c740d28b3c8d231cfc3484d4d8a5e13c26a5c2551a93077c2da81fc9a8f077c0fd4d4583be013c2db81fe9a8717d405882869a830a9469fcb2516f202ac6894d3d86560cb400b8587040134ee0ed8057055a082269cc6971a6f1e143554d3583ca34ce0ca83309a632084441806f136134be02a85bd041134b650a88a1071226c2695c26b04ca16c42ef4d298a0a140c05480ad0a9d349e0558b518bde0a2238dc7670e352d3e5ab8b5d05322d6a2f3c55f0a6613342b545e581b234922c1c5e70b061792598c229043e2d3a594cb2916620cec5a84b29867e0cf45944d25832606ea68bc5611a2d10d621d84350a2d066e0cd8028889316f410544438892141c2214d238b4219442ea45f18be2153a690c5370315347e0ca81970051347629b818c9a371d0c2ecc7810e61175e2ec85730bad3466226845c897314cc2af84b90ad112c62b08415089e12c42464d17882a124268ac55f098615a2689c5f3051134460bc8d0f8d561e14351418f8c9e16720c2c18f0a160612686c0af050d342e2dd85e90c0d22261bd83b30a770c6c1ac44f589ae13d429d84e88707064c0de40a78706029c4ec837f13590e0e44c888906f6220a053c38907062662051c0a3014e153a684c04b0401) (ReplayFast.packedGroup 6 0xc163508b1c855310d40068b6900062d3409b8b5d04620aa2181c0a5050d0b7e13b8297001a2da409b8b5d07c610d40018b4d04620a2c0f886b90efe1b7c182830306660b7c59280f71af10cce2248b5c84ef00345b4813716ba0f8c21a8003169a08c413b8b5b05160a6c0f886b90efe1b7c18283330893187c5bc43338b8a04dc5ae827716b60a6c0068b6907c6000c5a6828b046210d40f886b90efe1b7c18286170c2909de0068b69026e2d741f1843500062d34118827706262c9419980a5163a0aa614880f703e20aa4181433383ca2d42189c1e51a4d0aa66ae86b884ef04dc5ae81e505520a9c69f421b8b86086a0f8c00d16d2000c5a6813716ba08c415a4137886a000c5a68d77163a00dc31b800d16d207940eb813702660cc45bd86330b5207dc35e87611ae102be057854e826f2cbc13b8003169a35dc58e80370c6e00345b481e503ae18fc5ad8b7b051e194c0f886b70d721aec35e877d0efe1dcc3b08b3d0da21d5c347876d00062d346bb8b1d03ca09dc31f8b5b051e04dc2d480370c6e003431e86430afe15ec2718b730b66112433d831506260ccc0798269016e0dac09a84570bf919ee30b862d0ba22dda31fc2bd0bde0a0a2c2c2cb1b161122235c1e50d0d11260018b4d03ae0a5c164827b013e2c9215ac003169a075c36e81f084ef09dc21a8b6d001a2da41f2894084ef000c5a681e50b0a00345b682b504d209dc1cdc5ef0c7d0ad610e8435001a2da40f28003169a093c5ab8351056a11241f2846b073516162c28637801a2da40018b4d04422d5c11c846d88da2dda2c2cb6d086a00345b483e51231086e02e821a88db18b42d685c3049e1782235c65316f511260eb86f50dee1df43b086c30d7a081c1028573000207da199c003169a075c18a8313022e093c592833316ad10d60068b6900062d341a18b7a833f17a40cf43a396f22c94195c5e90566027c13d42ad83ca0caa0f9c2c50b86093c6b1414780ae0ab40eb83a3041215cc2bc81f3028e0cca1d1c1d70d861b143be877f0d6e1b4c0f985750667027c156827a833f0abc2df8d9680c702ac031414b8af208320a3c6e30d6d04de04c809d01362d6c59285ef00c70afc142402b9ada1ada013c46d0a9d00365bd800d00062d341a38b2f034e2cf2006c14706ba2d5c1ad8b6d06c20d7c1a68281001a07940018b4d03ae2a0454180270662161c2cb8b7b0b52018c0fc81f3005600f401c8037044a2dcc5978b1d16ee10d40cf8409025f11ac2a740638b22000c5a681d70d6e1df4361806316ee16f41128449040e015c14b82ab164a35845ad40638b1a161c12f8062804f051c1ae8b5706b62db41b0835f069a0a040068017004e04bc0998329165e2dec0018b4d007207940eb85a903f21adc35e877d0ec21b0c34f814b09c2138c5b983330b0a16bc5bb85bd044a04dc10382ab16b50cce0018b4d03ae2a04541840b086a2ddc2de8225056a081a0a3c28103ca000c5a681d7065604bc0998b7b165e16a401c834703f21af43b0869f028e05b41d0428180062d340f2820104ef2d6c1478d7884032a045418d430bde34342a7413783ca000c5a681d7026e0a2401180ab06662c941a68057041504de0018b4d03ae0a5c15f8d6880c718b42f0406187de138c1fe400d96ba000c5a6800d043e2d5c10e835d03ca08d45bb85c304320184031801d15022a0c19785870c6e145c1d185370bc50036140835d03ca003409b858d0cf6086a09bc1e506ba0cb209ac1e50b16164410d801d06650036140835d03ca04d433d800c826b0a041ae81e50b1a0cb2006cb5d05020d7414f81e500062d340eb8a83043209445bb85a50dc22d6c145832d065618cc09b813502662dec5978039068e07c435b86b90efa1dfc368874d0dbe00345bc82dd05be2db40e18b25013e09dc10083b707662372006c5e90b760032370c2810dc20d740f28d4b06591b861ae81e500460caa14fc1e5052e0a7c343c01b0046086c2c68332853f0a5c0f2829f0436007402e8333164a164414e8686853f0a5c2c585c505122de414f8b5a85032d740f28b5705020a5c1518d41169d0a065ae8003169a075c140877d0d6e1b843af867f03e91d7e0018b4d0b522dea370c1e500062d34148828b163a2d6c350c0a50d411b760018b4d0cff00e401b8d4f165d0a065ab8b5d0dba1b4436181e500062d340eb834d0cfe08142bc85bf000e015c5bc8b25050209ec5ad85f31b090a060f28003169a0a441458b1d16b6029416c82808dbb079419581e500062d340eb8017004e04bc09b8133165e00e4196858716f616a41a381f70d7a1d8434f8003169a0d1c01c8a811506052c27084e316e611a4206469b80062d34145828716b509de0eb828b04ed1a1e1448b5a8cff000c5a681d7069a0d745ab821f040d19ee00e832a8b7314bc28b457d8b5a178215bc003169a09e619e8b7a80a31a1c3b840039a92000c1238b69056e2d741f486e11aa62502006c27b001a1602001cd49043a1b846aa8b5b16ae0adc5a7857d04b62ddc2de80511b2e19ec36e8b5d0006080631183048007000c2be820106b634f2100c57d1aaa1b846a9805116b6076c6a48b6d167a08046ac809d03522c72100c3bf128901466aa82b7169e1b846a98b5d12761ea45b683e71281000e5ab8d490afa096c5bb85bd1aaa0adc5a78b5b03b6)) (q (ReplayFast.packedGroup 6 0x136418f44f18112133c09544ed80da05e225bc74b0e6912b63c2872488db19a440e417b83c62d420b8c17b09f205c2193c55f03960c9a235c5cd0a4e01c4207849f08611126334896e887719bc4ba44358a9e17dc2fd8454881b199c4ab4401880213b21b7c4bb1a2d0db61b6851506dd0fb60a881610a6206221f3c55f064d0f8e0448d1c874f157c16f43a3810601fc014436989b235321acc35906a70eb437783498f021bea199c4d707f21392195c7850dd90c9e29a856c86471e1439c8500863f14c427843138abe132c2998568860f1e1c182c7670e550c0e037817885d319241c0853a85bf13442b742dd828a05ca16cc4c109210b5e2fb859c85a71484256856685a317fc17442cf8e1a1ad2166c7790de10b2e3a282c18ef21a9a13cc5570322159c3a0878502ae0f2c13c42bf8a4a155c0c8828103650ade26c84f0856b02fc25b844f08e90aa626c84ec853f1d2c3a4428983a615b2140cd0f02e909f60ab81f8812f071c1c14095812a004c04b427b80de10ba13cc6ab036509de0b385e484370e2410d419f8a3e135c0cf42518e92087e3a5870a8437135c28f8157028a05d435186a50f0a1e0435587310366150427442198f0a1e0a10ac14f029a00a2100c55f0ad907e62ae83b7032206ca0fac31b069107c621981ed8e6207ae3c08716833f13a40ba814b8e621e0435241478192042a09bc74b0d6504d635587850e0502de2928566813f14bc277400f872e14ac0bc400d8b221654699400583e200340078b5d000a2db41f3899a801b00145b6800d16c60e9c5ad809f05a2003c09a812716ba000c5a68b1d05222c9407b80b7043a08c45b4823516ee170c5b6800d16c60e9c5ad81e3150617bc6868287003608641b481c310120edc40c40b7801e2d740028b6d001a2d8c1d38b5b013e0b445928135163a03dc0018b4d006e0a4409381d7016e07d415a85a5066a2ddc5b48251102102de0078b5d000a2db40068b63074e2d6c04f82d1164a04d458e80f70136000c5a6803705220b4c5bc82970d721aec3bf87730dbe1a3c18380b70c2e187422b85ef16ee16b42fe4135800a2db40068b63074e2d6c052c1e30d41027e0028b6d001a2d8c1d38b5b03c6003c5ae829700062d340eb8b5706a6087c04f8b2505b22de42df82070d861df435b830500062d3410f800d16c60a4409a409f801e2d740018b4d16ae087c0068b63000a2db41a983a716b60a5c0eb80c300ae0bac10285f30d861b143be877f0d6e19f404f82b5063a029458e8037013607d42bb8010814b078c181409f83c6000c5a682910d36029458e400f800a2db40068b63001e0e9c5ad81e30401003e0068b6316f618d40018b4d0b520cf414b81d7033e2d6c09b8b57058e0b140a38b79164a027c13e86d50ee61b943a88327001e16042dd846c826f067c5ad800d16c62dec31a8003169a0cf40028b6d052e075c1a983230dce1d8436486d702962c941668b790bd216fc09b414b813e015c0a5827c833f00345b18b7b0c6a000c5a6833d000a2db414b81d7057e0aec1608b2516ae2de41a980570b7e0c8c6a8820c828f0aec1638d8b16b504de106800704f9001614b8003169a075c002821d033e2d6c09b828b16ba0b0c16482cb16ae2c945bc822100ae027c2f485bf16d207ac13e86d50ee61b1c0a341eb80062d340cf8b5b026e0a2c5ae800505862d5c1128b7705962de42df85e905922c9404f8057051e2c740f681eb052e00345b181d716f618d40fc85810ea61c043668685041a0c7c00841f98b5a2a041f683ef16e611cc0248409081a10ec0d584f0833f00140018b4d057a0b3c5ae821f16ad04de0028003169a075c09b87730daa16145ae821f16ae0b7416d83a2828f08341a6839e826f1d7c35d800d16c6000c5a681d716f60cf433f81f8800b00345b18003169a075c0028b5705860b3c16e82db16ba2d6c5bc8b2505160cac36a87730d7604d2002c00d16c6000c5a6800504f204dc5ad8003169a0ad40a386b7164a1df4170819f16f1001609b8b5b001a2d8c0018b4d03ae0a2c5ae82c905962c945bc85e90b7e34ec36186c50efa1dfc35b874f03e22dec2d4863503ee00142c041f1801a0adc5b14137801a2d8c0018b4d03c60af416b8b5d16f216fc6bf86c30efa1adc09b8291060904de0068b6300062d3409ac279056900360018b4d03ae00345b4813716ba08c421a828103e21adc3be86c3026a2d5c10a821b16da09dc5ad82d51afa2c9213bc21b16da085409a8b57086a0a040f886b70efa00345b48003169a04dc5ae8231033e051c6c6421b842a0a5c09a8b57086a0a040f886b70efa1b44361800d16d2000c5a6813716ba08c40eb83511af6081c1028b5b0af2365210ac00d16d2000c5a6813716ba08c409a8265042a2d3c21a8916842b08541898b24842b04d45ab8435050207c435b877d0d8600345b48003169a04dc5ae823103ca075c151814700ae2d6c10485bf16f2344c0528b1d07d20aa209ac435050207c435e87610eda1adc3be86d1026e2d740068b6903ca000c5a681d704ee2db41b5829f043604d4235821505122c945ad809f04f615d42bf8d6f16f5086e13b8b6d086a0a040f886b70efa1b440018b4d03ae0b3c16e82db07462d6a10ac05d043609b410a4277801a2da409b8b5d07c6079413b829705be2d6c1688b250552) (ReplayFast.packedGroup 6 0x65c0ca8085010200a23bdc0a101dd1de636e82668aaf04a409580bd0aad1d8604587608eef011c6b3477589860eb22e2c0bd0b891b96267812c89d3066437244b782c60e0a0fac4e9096e07d23b3c6810eb51bce3b386f30c651bb60b386ec86a70c6c1e383530ecd131e263856e8ecf056c3b347738b2217f23b8c4550a9d1db60ca82ac8de704dc37946f58aaa0fe437a4767878e0ba23b2cbdf051e33823b0c5dd099e110a351c5ef050d1966145829117a10076009801c89eb0054011815488470f3c15f441f89ae107c39787370bb20c8c344877702ee108c32c428182ae0a042ca44eb809a35ca22dc0df025510862aa844d08b5107e26b84f509d610840bb86a30d120c8c3bd841e8843108421483230eea19623afc55509d11d762fd80c089cf0fe427346e9897a15ba25bc4b70dd11d4e262856e8ea32df4590810117f5100e20a84bb088d054e2018153013d1d3e03681708e9b0054048474b8c5e15a23a4c17302f20cdc1d644b58c2212d4247441f883e196239ec3d50e791cfe2a8856687a30f4439ec0c7036d1cee1e581b48a8b011c34e447f8192151423f4719819206c22f2c1910e3110362f2840d0a6a080420681d10bc91bd627286f508c51b5636a81b08e732f9c1a18bba8e6b34dc0da47318092101a28ac51503111cae06481b48daf103c36b47258b66102a391c6790eaa1742390c08703091c7e2db8d728dc712ac2b346d989ce17643a185668dab13f423e46d187ee1b42319c3c7032219f22a2c5450361103620686d9103221b438f86330bca0c4c4aa8949040215bc037852d092a13144a7894b0aaa1b54371471f90da14ac4aa41f187f215540f884e68e330f3c2ca47178092102230ec0b30c390b2e16082ca8dc7131425e894b129a0fe420786e309c91c3625d870c8927132c2494615881e03241658449086115d62998200881b21b438b89490a521b6440c806f0c66185424a8955081a254425e81c9129a23244a0840f0192055c1c8857505951c5e3198615099617922e3c2110c9e171a367c3050d61067e0a2819e8c2b179431986df129e1c5c4a58555062625241fc86d910da206403789550a56072446481570c2a1b3a38bc5fb0c651c560a581708e27028c060460d88a218342454711808202420f6c1ed09c90b2e3578729059517c627e842e891317c424484548e1b1054246470182b20dfc0bc46fb881e11f20b5c045080d05960b581648df3141c2b446f78b6635ca23dc30708f5116e1fc84e708b61bd635387328ddf09dc08980bb017a1bba36cc6d90bca134431946f18a5a0802377c6390ddb058c01444938a66124a36cc6d90ade1792375c44d08f91b9e2a2847c8dcb058c09c46e383da10ba370c5af08111b7e29685688dbb013c36dc5b70d391b660e985e48daf113423d46d58c76250230ac615129d1b4e02684088da302cc22e46cf82e6052c27346c9841e0db2363c5af0809185630a886c82cb059401445f388b611ec256871e859715641654557838e17ca13cc52504f1086e2ae821a85b3158416c42d38aae0b4a144c55f05110e6e0f0839a8d87089c59846bb845e34ba0dac55d036908160ec8204864b0774192432183ba0c82104c1d9041108360ec820c840f076410343fb87de0fea1fec3ef07f913ae26b84ea88fb156423e44e989ae13a2272c4d709c906c62ae81b0836f15740db46638ab6198a240c559090111ee2ac847a88ff156423f41f783ae07da35cc70d0dd51ad63bf8d868d671dfc38846ab8efe1ae2353c7670e451a963b386da8d331d9c34c46a18ece1b3a2a4c7810a911a7e3c087208d371e0436c46938f0a1be2347c7010ec91a36380875c8d0f1c0438946858e7e1a4a340c73f0d1919e63be86788a931cf42a445018e761402008c685002119fe2de820b83b2082a33ec15b036715740d9467b8a4a159e2ab856687ff064c0e2815f0379027e26c809e83c700ec1ff406383c6018a13bc56304ed18e62b18d24880b0fc4202440b87e2102a2b8c4dd0c7107fe0f18d0c8273137c09c41df83be07fa2b7c55f0add15a62af8568842f078410b44f389b213ca277c4d909dd11561fa8454880f0fc4203440987e21022246c5610919124e2af857088370fcc20d428383c60a0a143c1e3050d0a160f18284891f1584247448b8ac2122a248c56109210cc62b0849283cb0794198432f83ca0cba196c1e5065907062b181c08707158c1c141bb8ac606ea0dec563037906fe2b181be83d714cc0f541f383c207ca324c1e31a8518fe2998d148c6f073c05e80bb005208540ae818685bf157c0e982de8c6725544a9866512ad187e02c8045011d187609d81ac838705a41eb85630385025e2b180968c2b05144a045f38ac609dc05d810f0052058c69242cb8362151423e401d803a055205bc5250aae05e416580b6857f055c15f440189b210022bfc1450afd17964a8840d881a25522e2c0bb005115ae2b084150a2d130e1a486ac83d7157c261856a81b3103c68c842f03d61c82069c0d301b200a22cac55d02ae06ca2bac2c102f115b62b6857512e911263bc871885af17e416b421f8d66087c1f5443b889210ec4b644498cea11222c2c55f039a0b7a2c0c4ad0e29139e26b84e68aff18ec0cf457780e204322bac67312e515b6334866d12e114ee008873f0d0114860ab8174863f))) (q (q (ReplayFast.packedGroup 6 0x26bc230877d089628cc2a7863b153902de33a866713e6064404f88390a4602dc0b2c4a10aa6159c3a08d37095a05920c7c5530dc50596226815381921b5206bc0c70e7502de2fd8a22813f027c333867513b626bc37989f2813f027c33386750ce2288c2fd8a3c813f073c33386751136055c33386750ce228f42a9852313e6064406b8989061a054c04f8a17094a159c3a08d37095a06cc0d883b1018626bc1c880b700e624ac10782eb0bfe184436b8a2a813f199c33a8671147a0c340ab85530a46133c0b28a2b135e113424c83910ace02dc3a087430e8a019469b869f058206c429080c30276049c368809e82a7199c33a8a3302a6285c25283f90a3205144d741538cea199c51981570ce228f42b2815282cb105416c40d78cea199c4f981570f9625443388a3d0aa6115c2b28279092a129449d8499142e28ac20a860d01ae28cc0a9c16516e6054a0b2ca3308ae09b41bc81538afe26ba06bc41501ae1364297840102a605942b5818f0b7109b6045830f0bba09b43b04bc782ae2ed61c8857e96fb03540924b7b8832145a5bccb7910ca0e3c43d4b7987220e6448c4b7387322da649386671255086e31d821a96c71a3c3664b5f8096351a1cac38b072a0e5c4304b5b82b60ef40db4447878a111a5acc22705310b6606f861105b12d5e2078497085d0f2e1e5898896a717bc0ff4af382ae34440d848e3806207da392c72508e9132657981b486e3238c1b84129899204a2395c1910e551b5e24b86d68f530e5c14047358e6a1c0a1e9c3d30f512d461fc80e6965f113459740e78a3a1554272408d811a039a367c0c9089a1b3a5a7c161073a062a5a6c161011a0e746904b45873a1c825a1c4bd0dbd2cf6308848e8d9f06dc3678b2e96630bd40844b2f893611f2592c4bd12cd0436254810c96431a5c0854af39a7204220f6c44d03d92b9e05d80bd02c92b960ea830f07492af61828732954f16242c785de954b004c0604a8386ea0db432681e48dcb022437247ff90ce01c43ff426d84da1c7e027871e950318ec0a2834a880b16cc20249d18266079229ec52d056d118e324854e88bf117c29e84628dc314242858372886f10dc37045b78b6e342238cc1570e312736282854e933716cc27949878bde0a0a4b7c1e9195d255e051875c8ed70da43b549558c22037c24749538c2212423fec0ab05d5166625284ab0ff915ae32685990ad51d7e0a2863b0ebd1b6e25d86da929716cc27548e781be0baa2b5c4150ad6035c0b2476b8ed613ca216c0c70369105e20b842c8ee7161c3b9481787160e5c43e4447877a0edc4e842a7854e111c47746f5889a03240d886cf08f90dde0f283768aff15542bf400f876e055c4368d0f001d15462be85ad102d0d2e1a5875e82bb2f7c2718b8a8273057409c45158a12145222dc30d0982116a253c50f09ba07941b94447876e1542216c447088216bc6b941ed89ae15542a4407d83da10b203dc07b000201f20f8c4a70b9607c2377c161010e0e740c644358a9e0fd421a46db8c22345a0e0c16907ae070236cc16907ae0e0a273c55509cd15461d983b911cd02162ee808b099e1d8413380850db50d4e0c88352823f047c37741f18a3607c214dc3bf05350f460ad83d088f7010c23d45198a32154436c46c38a5a13ba353c1d107cd1006297840084ef071c13b45b989b216e2244c54f015a12222f3c1d30bcd17ce22685f28bc312ac23186a70e7d13361f883f30b1e162429984cd087e110404585e0846b02d437a41df84ae077a119c23512961b0c64e823316b11d1e25486f48e570f3c39545ed8a6217b2353c6a70e8d25464a786750cde1fe24a7c7c90cce1f324a5c23516be32cc1118cd68b3b252c2ce85470b3a19ac3fc494d98120cf4601494b8b3a1fac2a3c6710cca1fc2229c7bb07f21efa06bc0d708a612321d5c4bf03a615ba1d4c3ab0a8e0ea24a4c0490b6635d24a0c4a9142124ee2b0855f147228ac24c8a22922f1f343e186670f91238e1ef820f06e523765198a2d0cce28c235dc66711f9170e4f989ed0cce27c210bc5c3048a16c40ef8013042d07660ec86ba91932adc560828b1579014602886c0918f19bc498486d8322165240cc6bf0d0201d240bc58b0bf920463168316901323dc1fc88f081e303c447f47a9879e27323c3c9831312199c4c343d587aa27ca3c2c4791a151e060208092879316a431a863c854f0f141df83b911c50a861e7892a853b0ee4463429b87a60f24474429980aa1e02078c3c713e501762b08563052e0f7c02e829b054e0a84078405d852e15842b18af3053a0a64553805d15cd1e0e02a820a81e32b94552805d80ba028407845c18b8215842f586250c251e062df82088e7f146439f43578d1a1b321aac35709fe0d52031c5ef00c51dfe1a08337195510f621e85af008a102a249c1d109251bd628d86f48efb054418f45ed82a213ba11ac5ed046a08a411f8b428bdb17b411d822516a517b62f68b448c4318842e94771896615a235cc28b051a32dc3bb8be086971cdc35c834a8bdb08bc64a447b84ae351a201c403176a0a2c5e94403851e0a3465541bf978e336c1488ca281cf177420140e381ce038c0144085810a099c023812c833703a43b841678bda115206dc603081e113423d866281a712dc06984b7038206fc0b3819a81ab035406d80288103) (ReplayFast.packedGroup 6 0x31aa12fc25f1021002e051800b18de18b412f8550801700440518c450b5200b411d865108520a643ab86ab0d66238c005833d08b2319463689d10c5e1dca14cc5d50bae16f430b8c5904960c5a0f1cc71014600446228c67068608dc32988e30d7a1afc3608d6b0d021a340f18c6f05321074214840518d50a662eb8d230e8a185c2de8bf918b20b1418a41e38c5a1dcc1e489d118c902762ea876700f1004605181cd00221c7c635809d18de16d40328d09107a30140c28c6718e2138c0b7865511650046051809d0b6a073438f8065002232446478d09107a303c0c28c8702de19540334011814607346ab809d0b6a1c7c0328011182a20f40c28c0b0ca6304c21481e30c5e110c60884591485078e69681db8aea050a04ec62d04b21542033c8a7016a2012008c3ef013a076c2da802d002220f4645816f10963524649821d048a10a463085bd00aa01e43458d6d0cf2082c098834d1a7a3212008c3ef013a076c016806509c616e405a81e30d0e20f40c288a500ce004409e89b48153194c3288c888147028c05480eb0b6a359c684804f00860a641468c0518d62cd40808c7109c61dac2dc429981462ec405180a901d6359c0218b15009e2ea42da8d091706138c6a4821d039a16e417d82ff020e2eac51786270c562ebc5d685bb0ca20ff20e6c5b51a121daa075c0eb173e0a2c5ce40eb85220a3462240a98146318c5d0828f188e16d468481ad032a065c0c98c07006a352434e821d0ed631fc009804f008631e459b84e30b4e16e40e680b501da040c63981e313f22fec63d82ad0e1e09c405480eb090a083c6b68c7d0532316a051c777119218d42c381ab03460ba43b78d5f0bfa028c06084350a9e11cc01f80490dd221142cf8c7f188e0d1c27189a7137a19bc4e0459f85161cec59985b901f6041c5fb848318a10ba61748587957e0a2c55a42e983561dbc2d988450b3e161c05180c1002e0794454828b18fe0ba463948a998ae0ba46244845989e0a2c63c476f980e0a2c60146358eee23246318c450356301455d80a3018231c42398049068e31ac27185b905f6269a174c4e3007607360988635067e1dba085cbd317ce2f8442286a7115227f408589070cea003c52d806f062629120e0c1cd0381042e33a8a5b03922f8442282e913160bd460088a9072e27f41da8575148a01bc3398a5f0dd215bc52984950196042c34c870907d50ba617481c917cd0ba64fe86d918022f8442289dd076622a40ac839713720ba4195870312c60bec1f54be18cea2f8452d4c01864e2f9e33a8a5a84ef09dc2e24be185be2f4e3398a5e93130edc0c88988918f231c49c47118e22024401f81ac96632cc424e41c181ba07020a8c1510a62062a5c0c40f093e12025b9c0a10eb9270e3378669138526a64d4866713592cc639784ad0dad15de17c857693e7010c0c24401885a34e4200442d878210b24e2c3eb026a09f24cdc06f06060fa40854989871225060a282808beb0f34301865b0cc5002e2d185f4800f002c003834f064a15ec10545d1838a18e21abc20906ae1742367c3c502ae1b3a49fc4a50e7d02be32485ef015e0a1a3c0c05b0f0124f617d878e81db2e8407a8b36815302a40c980ec9277311c631828f1741238e2d488e2925724f42068669127d2276037800e909b19cc206484b84b2356a1fec02f0b4210a427183fd0366175241ec25503f920c615286068b7316e441847ff841e0b9a38bc1c9040119f60b486e68cbf197c28045b9909619a442645af86f6087c33e4473933613cc15b84730a5e1c5a039c5af0b7201cc036883c8b5f1ffc44e440b8b5e102a409c33b067e315a338ca6b145619d453241438286204c49586710cca28e249bc9cb135e19d44e2457d8c5a15f249ac94110651c5600d8015012507de2d48347007207da2d2c5a503ed18761a7861c8c9708840fb43038a520c0a1acc64b02b6064432d831b06b1117634f85d908b91a0e0cc81ba8c831c5424e45838c5a160a0a4c13109c618d40a486830c8124be1ad82ac88a311441984143828624bc336867714f524be53b866f14f924ae4098a3d0cce28d2409c6690ce619d453c4143828628da335c813126a24c433589389027204c4998665125d204e3338671126d18766b686a90f0615ec192417b815605ea22ec3f9093a187422e4129817e04a23fec1d30de11d16029802d01ea01da141c2830ffa0a1a39dcc571806138c62746e783920e0a2fac42907f50a162fa82848dc706441db81b48943027c25046d586f60faa273c4e7079e0edc51544e793d20f144ff444793e618044f741b1895a34dc0d842a7888e0a9a24ec51b09cd107e294841e8843127421040db892e036a06cc49701b11b462fd88ba89f713ec33144ed871a13b2250c5fb028511fe250847e8c1b11fc38145b9902601bc496457f8b6234222b5cb81020230020b9c4df09ba0cba0a1ca3f0cd628ea035c06b028605ca25ac021004a0fcc075848c88ff12b469b80c9036e06d427e86e6887f0e2c1cb88848803031c59842eb82c20e741b842798bba10fa136c44f096906ce35987568363032423f84fd0901035e0c880d6813f19c433a8667013e28f205bc06f149d027e33a8667013e20e42fd8a23095619d433380b71456027c41c81af0aca075451185230aa6159c3a1869f0ac206740d4840d016a)) (q (ReplayFast.packedGroup 6 0x245c1f884c508a61bc436181cb02761e541cc8170811f023c2204327897e254418987c282cb1e740c884cd0f161f2426885930b2e166c2c78589064e1f0c2ce85230f8a059427d43278f9200943d384cd0f16134406483270a560e641f344cd92a21f0c3e487cd0cca0b7c3e24025804a1e2c26687c5129e0b7c3e144cd804a1e2c1f885930b2e166c2c785890c2e14d42ce84cd154e1ee40e987fd098e114c64745358c2e00943c587c90b961ee42668546804b009425fc7c50f9219943e640258f92134448b82790f72009424f8431064f1a9c3ca4025881a1ee407983f100320094010879d039208042fd83270a5a1eec06087950122114c05a84be84f30fc41f98533099609e2293c19102ae1bd227dc5fb0f751206064865b0946120209fc1910e31025e0e38097027e18e223bc477195e329c1468bb889cb06842a74481859e1e2435883050c020f3c27d848089ab05a401280210db203bc31c4269893209a2174c06f05d113463de87dd0cd21f6a25fc06f163511de23b8291051e337a23bcbd705162f2a236c991076a2812224c6090af2182a0cfc391033d10de1db8a08886707a4656441397d6195c5fa40618b4210a4030414b8a36052c24e40f781ee2c52208cbd5176e0a2c5e443fb81422a943bd43a78e6211c40d642e9881e0fe42268b570b0211f214cc0170eb909ee1eb867c818b01bc062426187f209ea0f8c15f0ba104fe06e83da805700ac0ec406b80d6104c130813f00d62574189884d12e504fe0f8813f00d6098420686690392104446a806f001e251a0f8c3a700d610cc03582610a6a15a420682e90cd22c9414c413f84c21bc41d3806b0d4e15bc1fd843712d6259c25f84b3097a207409f897300de07c40a28944886f104c03543fb80d6098443a886f0cca12f443843a780d6098435383fb074e10ce209887487f7098424a849f082215ba1d3c3fb08221034035826105d219a414c83a710391046035826103a611b420643fb80d60984218841103920fea218c06f0a4e055c30a865705951046037840f00d6149c2088729089210c421785cb086610dc14c840c886f0984100850b0c72064c28184770abe34a421a443384c21bc420e88cf0b3e0fe43a988cc8823103c03583fb04c208042858639018611f4226841100d609843a98963082719a420644118ada10321fdc40d0cd2235209fc3fb00d7098403581c9027d06de58e816b17dd04fe0358261064e01ac13086f112d221cc20682e912e216142ba87531036256c4b0806f128603161c4843680d709844ba88d300d625a436f80c512e20c4c26884bd098a256c40d896512c2168c2e9840c818b03144ba406b92ea01ac4b880c58cda1032035c2610d4e21cc26a8261081a0c4c4ad85cf103601bc0ab851b12ea0f1430b87ab0f5a15541fc84a90ba6259425e85690a0e06dc35686af0d62176422482c10d321274272843302f201ac4cd813f0b420e4c062842f0826104439141b7836e1cf406189531255174e20786ce8b9f0b7c130432386461cbc5a842cb8192127c207815705960c0a2d6cd0f0605168e35388728b3f234446985cb119501f628d83f9092e103c03e45878e722fca2a8cc5f0472310a26ac5fb12c103661fc80d8808301040aa4471809a101a21dc159060510de0a2864087f7258c332895e83631cd41f54177819206c4590414b829605da1f3c06d03222bca1b4c51f13110ba6339866d12e90a664b8866912e509461f582510e7d09a62a9856684c310ec20641b38b46109430d83fb0366173a0fec471086d077e2dd85d30eaa35b415781d883b71a3c34a412f809204bc389406180760182053c1310c3902560218d4680cf34c41fc8b3a809f012420483691ae5004612e817d0749002e051800b009e00441478b3518e2019c12e825f18de194414c83a5068e05f46024067809e00441478c7118ce194c174404f8016028c2da80671a1220f45938b3903fa09646b3804f16762d041a28b39167e195c5938b4109c61dac4df40678086077a008c00b01462ccc0088c5304c22042008c01118a218bc62b865103b618bc3b980b309aa08041f385090a16025412e824d1896029c1b989d11a6a06b2008c4950ade315c3288269016a288452c866f14c1002e051801100160a3c03341e38b4219442e7406783c6314c62b865100ce18bc628856f020609a642788370cde215a033c1e318a6315c32880650aa2312c1348c03030a05bc03345518ca2168418b8315043a092c14b8c430b7a015410483570d9a18643468c550baa17ac21485fd0b66313a134c77318a6315c3288c4b062e0c544e8826918920b0c1078339189a26644d683b31339078e55b8ab50c5a16b412f85fd1abe06846258c5700ca300c0c2816f068a1542005c011005a01940518c4500163014638834703c631bc316825f18ce06140b78551910a21ec336888083c716a41a3823b0ca2169435e86c11ad61a34321863d09c2138c2bd8c6b1a461074202405188b2040c41d400b814600446228c710b52078c270800b04be319c1a182370ca6190c02888e2801731c40088c4518de19440058c6705d30d0c14cc821016a26da005c0a3002231146388c6f0ca208ec0f185a9001631ac2d9804d0812107414c87551ada1df41d283a104960d3462c85bd0f05002e0058c7083c731c40f1894b0016) (q (ReplayFast.packedGroup 6 0x10a40178ae9047e13642718061125a256438782471ada283c57182f103b100b60008acb0dba29fc0168af900022b2c1bc8033155e05bc28185110316143457a8445085221f41a28afc805b29fc0008acb06f200cc5578031152200b412480011ab62b2a019c4d909be1444281804b02aa069c0c6402d95c60154016802f15d2040411e816f00ea1a2c0268aed066e029a018c001159616c42a2402f806200045658afd005e00dc10e824504aa09645718aef15f2168432a85b715f216f453f80550a1a140c57a8445006610a42ea87550eb635b4340820b00f20dfc4d8403780022d7c565402f80022b2c0178aef006e2be42d8883c806f2abc0008acb005e2bbc12a8d4515ea138c0188a7f0a1a144428185c90852111401b8187007207ec548403989b225642a580b30072290423a81230c5e0c5a01cc0b5039e16e201bc50d0a0600c42e4844514fe2bd4214854b09b201cc55d811d02462a4457b847508b22902017c03114fe2abc017800115961364288850306f205bc0c58037043a091412c8ae315f201542de85a10caa0ff457a8769083a027201bc03114fe05bc0008acb0a9613642868d4515ea138c433822b04822b8c57c821703e60b1c3168afb066222d44588601115500c6000847b159500a602286f680130a945ac400782fa0102000c00715fa00a40008aef0a96137426c850d0012185c31485fb0c5e18b457d8af709162be42dd865100561984578839515da0f246b5875903c61074212840515e900ae3388a61093229ea004c143000f00a428185690402048c57e800115de0024018825f062a0c5c57c8297043a09741258007005500c6281874a805729fc571802b0b4900a6574806b052200c4548400789ba137c19e81e515d90006003800115c6078426d84d909be01dc5578039006e29fc02d8abb007a2ba4118804915f2169435f869115fa19544df84e315ea06a40228a9100520a4404c80b908ae1bda024c4d904a610f448d8af509c62bf201ec03714fe001c0008ae3049a048401e8af904722be457e8655123900f61268810806f01dc557800700022b8c1bc84d90a22140c032823702de062c430887f15fa07dc27186bf15ea1a0401b824f15d200f4548829110d500f626c8049081607f420e8af7020e01ea01bcafd15f21954441403183522aea003c341065d00061bc820300020e640b94001834a088400080310d6e35b435486bf006e2bd401e81d715760fbc0d38aaf009a080c1bc850f0a220dcc576834f000e04c429d832500ae15ec551820703720a5c1ec404d89ba137c0f2403786422a4426c8037009a29fc21c846f02d501360008055009a12d4197caaf00ef069c55d404d81ea04045518abb090e2ba201bc321152200dc1108af700ee01140268a7f155e015408184b480ef2bdc54886c10d1a1afc340854b09b201dc57c85bd0c421074392840680ef136421e840b14fe107402a8076864313644a44031834a00c2000c001034b16a457e400180021b14355850f06f21444101837502e600c63258009807200dc5578a91034a2aea000c50f06f21444101837502e62bc41a8822109b2002435486b7000219fc1058af90ae6192c01e803115ea10f453f40018442136400080550c96169453f85ab15f210f457a4173866a05cc576400986422bc41a8850f06f214441018375044215ec1978aed064a36240048205076a265a197c50f06f21444101837502e50c8657883510a1e0de4288820306ea088426e84df040e082c0048321065e2bb2190caf106a2143c1bc851104060dd419083cd076a276a25fc503139912d61118031068205bc40c864a88a7114c51144a787262472249c4d90a9d0cce28d8332890f0b240dc83de88fb284450a809f11e10146213805088d7158428684870a9d114e0858a6080ef040c03b415d82ba2f62208c41108a632b41468ca488a70a441478cdc81d703ac49d43c780de2dd21acc3c706b101f62aa807c87930cf41e4439989be0e621cac35b06590a161fa8394816302c4142444185ea0bcc206443b8a561ea2210c1c70aad0f9e2a985e0810b0c3c04243d38a3610821ccc511094d0e5625a8024864f0e545bc4323878a0f4a183c3071701084e109837485a3030c13782d084f3308c1478b8a8397330c3288cc682e307a45a48cc3045e32620b2c599100212a444f4093971e2e6c19c8b8c811f147426b8559081e0c8a012c08f004a1ec433487b6811f1ed4012c1cb004a024c33a8093004a0594047817082cb024c0b8802509260592047c1650bce0fc400c83f3004214cc13c84cb011d024e049802502e20c4c16587f285d31fcc33a87e282e305c40e5c02503961fcc33487f4839700940e582cb8cda1fe20e5c673004905c6012817103960b7c2fd82cb0d4e0f9c3cc42cb89a20ba41cc83970596125c19342cb8f1a0b2c3cf4327864e103c29386690f490e6620787d70f221e8c24b852685d314a426881c909aa1c5c2b786f10a16125431c80c307321f5c3c882e90fc10e66207843b08fa11341cc443b872e1ca416086690f2610ec3d743e78cd21e6a1ccc6690fb10c9e334879283971f4401286690fa505c604980250cea059633487f0812725443f5402589a20fc400c858f0b1200843e480250f4e13343c58165064e1ee404985e3093e1734038846b16ee2dd438e8689097e) (ReplayFast.packedGroup 6 0x23f433288fe803b007405b83010ce619b4077c91514160c844e5401f8abe1b7c378852d033a069c249846509dd007638b850b032607240de81bb03d602dc1808617003a01bc00f8b36803b1c5c2858193039206f41d881bb018614b411084b3092a07ac180863f07660fac3848699021202cc0d6801d09ea03bc13d83a104610c860c88320816f0b7431f85fb086201ac251840b14fa244c05b800f1411128e50984d113de23ec233c1570b5a21b2205c66905f6244450389c705ab064416a42a786160e92078c2a701e1085e10b8a2a85bb088438b81930a06157c233854e82ef199444d40cb8c8a032a09fc13f081605da0a3c51f05b904fe09f8d39028d07ae0e481eb0025016632d83ae803f0b2418a401b952a0a3c56740138326004c01087108027064c388801b0026007c02c843c828f128c0a344dd93460e4451044db94520e444d244d58ff6207c1c8883689a328ec1c889aa879b0f3c1e688d88543204c642834718910a6e46182a1124508c611882c916722e9407a8bfc84632ce41188ba481e30a6c07889da896b12d441c44cf906e16e431d881e896b12d4405432391ee0f3c4f5429b86460a6c47244cd87720f92002c4af00de001418a8b5c816f215405b88bc899714ac3af436586ca0e82263c80f1052208c1b485b881b3155406c44b5879e2092253c27b07410ff61fe872689332af4154410581fe0414588410382062dfa246c837142a12a4510448583020e92240c661147d0fd650b866714290fce24d84ab1449058e0b1868285470fcc1fa82a288bb117422986690cde296200dc01b0e9911d600b82ac88af115c23a86690cea214223ac8570cde213a023c04716e511be255892488db0f3451c446382720e8a22eca23143a199c5104457906e20e4333883283e70c9c100838d113107b60f681f2858f0b1c30242e98b3a0ba2223c7f50cd21f120ffc1ff0f0d111627388f4887b1bb431c42e985d21f12201c9510fe21f0c33487ea841316fc10443ef83a6131a0efc40310a5033e49e87c480a7014c07e80ce829310ac0ef400980122d8c0a4428787de0a1a1d9c8171a59022e04587610bba1de212dc25b140a0ecc4f04439920619a44804089899e02243724437801a153a196ca03065a263a0a9c44d02a510c621c8431086e28f221cc8fb12260ee44754431878a0f3c4f7441d98e231fc1468bb0882f202447941538aba1524356872702a5012e04a8d4700960612109c64f0425036e4f78a13143e289c4c2865b01b5102e22389e8806f193c01b434f86ba0b8a17ac2f5069d101e4f086f3140908261048b630c090f661ec86b0880719a442a41498b7e20c201dc03b029103de30d80f687fb155422e41df845e077a12cc51f128105262d3814881f7096423640f785661e12076c75101da03ec07b43ef87160e5c42c43e5911a0edc42f43d9860a0aa21e4c8bb077f19b445f437f8cda24421bbc8530cda215a1abc30b0ffd0d4606182a8869f031c0d843398cde2452199c5610c9e2dea154c44d05510cbe13e899c865b09c44b64325877a16ba190c3b705a90c1e6468c4d067a320a16ac5950712087a163c53b0ec50aa624b86fa854b0e8c5be42a3891a0092143c8df0712217206ac02501a909261c3824884bf0ee41e288ec805717ec015408d8a6e023212dc3bf0772273a12cc3c3077225e212ac2f71265094e1eb81690379093e2078497095a1baa126c3e907ca31da0d9c5bb0365092617b83ea848f08ac536424191ba0904334822b14dd0906536866f14e908fe107839d010e0c24135423d8982255206dc3cd01b508e61c6874e846f120439540cb8bea180c06583068463040463a422d8cde242a115c22d0cde08aa116ca310cce28ca115ca330cea29d2110c1c90add085e24f84308417082c50d421180160422105ca550cd2295a100c20103ed081e103838906f6218a103c91f06fe2192100c32707120e1c43441ed83da231a0ffc1ff0cea19bc4ca41ff932219a44c741fd926e270c4d441fb8cde19d43fb41f7864e220c25389ac83e72da449441ed8cea19a449941e398e2315c1458c7e83c30d1c6764075970a01d460d41d995562b4c19f8ade83af2b54556833f15c1022605e80890a6e18dc3be8416837f100c0df402f8b421944017416f97162c5c0b78bd4834b0fcc1fa848b0049062e2aa8332830f15640f6417b868a315a0b9c58d0c9e0dda0b5c1fb1a8e010c09241558ae20b5a098c531026104ce0b086c9041e2a0c1ba81330a2904c636e82a88247282c138899481730a346178c37067230c2053c0a7184e339c19f8ce2814f029c616833719c9029e1a2833918490276242861281332efc1468ca880f7196c0c883cf0eea179203cc07900f630c419d8ce880f70d0419a8c2e80f332b43bf8c1a80ef0ce45694075851a3062039c34718620a2c613406187f2129428c405b865a0ab42c88023050d0156176810701f615aa024c0490aa23172024c049191208846294049844a08b4625404582be07140c3404185f60bdc40a403d83fe118a01cc28f156900de108837480671c9c36b402f80ae16f41518356805b0b540bd4001805a00042da8aca805b0004565802d00861a72016c001159600b4577802f0063096c6ad402f95f20004565850d0a061b742228d5715fa2abc53f8001159600b457786dd15ea))))) (q (q (q (ReplayFast.packedGroup 6 0x147401283f1003200841d586a70f1e02443cb84a900de2dd4328865701ce1ccc39b871b0d12031413041f38aca07020f5c42516dd077e178806a83a732ac65a833f1835033e06782ff05fa1e2a0e0c5930b2e166c2c7858905d106f60de88d712f60f144bb41bd837a0f041ea41bd91de0f0c47441b7876e0ed446d41b58c9e16344e88372833f162c1998454827f04fc605418b9712138c5e64177867a312a0a5c2ef195e32841558c9482930d0465a40d581be0352063c0c7109d051e49f8d1b031504fe1a18c02826b07a40f641339132199c44d411b8c360522089c21d03e5022e187808a821f0a8c210401d892e0072017c229005d00ee19f803a8217046c08782a3017a02ec0e3843c82130e740994073868601ca017c623005d026632c809881df129441540db879e196c69b8693043206d402c82d10cc503662618058819723fc04f8a3e816f1a8c075409787720f32047c3b705ee0e4c4e240678c76067a00fc01f07a100b61db89c4803b0fe42aa80668027007401686a70026179c16f82890756074c3fe850b0ade125406c808f08a629d44e580b714a1023e0478a310cda29c2047c0cb0bce025c04740d98792226204bc0cb0bce051404b866d042e0f4c5144097828a179c51d8a67149a281c59883690c060dfc4c981c1012d032e510866d14b9004e00e8013005a210c41b8377062620fc06582110b71032e1bb88210d4e2014270814502121274110871703921cbc25e850b095a211c1a88638816f051453e83d314d5023e2aa89b1138e26ec1fc860100cf103c2f9402d803a1a9c01680670bce0b7c1d587fd011e114c05b8a33147a285c44d8a2b135e05141e940b78ce607ac45e408f8c8a19a433288fb112e28bc50f8a131356289c0ab863b011d019e00e8013005a084435385b900ce203c414880710720da441140678b721a9c2ad86450cd2199440f880b0ff620b426784d501de055c0a2841f105500b6353801d04421c5c0e481930a1614b429981bb018600b416f83ab022603740d6813b00ce114c05b8673042e28cc1e98a2a816f29cc45e89c914d2293c24c84ca80cf1914334866501b500b60e487170a16064c0dd80c30a66007429682210d4e004c2dc802d08a6201c41c88231082132c39784ad05522124374867303bd00b62dc86690cca207c3fd882d105620d426584bd0e5e093c41740138d4e019c0098899147e27c432d802d142a01bc05b85290de2072447e8157032217941e786ad0d5e0d241608749135902de0338013113200b450a806f01e600742468a211462147c1fc89ad028a127439987370e361a2421784fd028d00b6299831309721c5c51d81351451004e0338013113600b444780b70422224a05bc01d112212a443d840d0c7608d2016c3130cca225a009c2110a56019c00e8013144628cc4d783910996051439987370e361a240168a1700de12a41fc85f1029500b629987170a4223fa009c067081a007433280cb016a03bc01680b7134e28bc1c889eb00de03cc00988f70646119a009c2210e2e07240c98013097a142c58a81bb1672129c1fd40b7803a019c33280cb01de00b4254806f081a02d429583f901b2019c079801d021604fc05b8431094504fe47a84db13d226942228176821707240c98013074e2cea016c52b1342283c4f28391099618ec0a285550e5e1ccc0fa8d370d32274c4f2840d0bca23c4016827b088225f2077c53306261c5c51789ab178e23ea065c6450ab6279c4d184dd0416287c31d81450626283420f815902ae2754479827b044225fc25e80cb1431031627e8302816f1ba425e81a9036d019e00e80b700ce222c45388bf077221cc17d80b5018a21740c8813f11760c4c45084a90802132443b80c30192086c45640c5914e088438b81c903261254285852d0a6606ec45988a1018604fc45d84bd115a113420783fd165d019e05b801d00d60bec03380ef05f619b412f840b0626042c05a81bd018a26c44fa82d5120106f634b86991a6e1c241f58389065e0a1a085c9b7120a0b544fd406781e61c5c0e48193037a14b42998013074e0e241d989bf00ce26da062c06f021902de00e80c500d619cc33488bd021610fc18980b5016e12a4446806b05f606f442f83e5032206c420080c3019221e4457821b8c2212f437c8490818b00741cb806b0ce619a408581bd018a084637881a70a7903160f58313018a242c500889d148d03160628157176a267c44e89b2818b2384062843883d7244c4e48a730862086a0dec2fb0e2e00b428586990dce1c241d883ea805b03cc11087170392125428586e70c72030c0168210803b1a9c00e413593e228fc11b88fc803f04d436a401d87de007400f87fb106e207c26a8839037a199441a41bd904a131436f82210b72202c25a81778322096200fc01d003e201433985fb1005007e00e82dd003e04262dc84c70cd2209c4068369104100760de8109003a05dc44c41bd821200742fd88968213042400e813f8ce60efa084c01d00d60bec09f863f016e042445f88af117a223421f849f098a0884266885f0c1a0faa084c6690da102de45186691141007631f80b7003a0b7409f840d05fe042410b413f8abe07aa084c4af00de042409f81bd0cca28a210bca170cca285209fc617027d07ae259844f0ee215bc281819d0a9d06f610b8a3e8213) (ReplayFast.packedGroup 6 0x50c0098019131e00ac138812301b6035c00f89df03220edc01986fd00b229ea019c1af0d4a0f7c019839d061e33ba019c1f3002624c40f482928033048c06d80c701ae004c00f89df005606441db806b14f6050c32d830d002600943be8a6d021200cc2fd808914b229241fc80190dba35241ce8cf08033004c012877d14da292452c83f9003206ac0a6814f08e201e41038b01160609fc01e401983e6004c5a2801912620d6c2194079804a06ac0a6814f082203541b182e68033004c012877d14da292452c83f903e62d1400c807912620d8c0f482330d8e32c2019c5ff0c22298c170812909e229645248187006504260f98013021224c46a4896e8247004c09181df131d048e009801f13be036c063806b05da004c17b8931021b0e7410a40db8026213c06d82fb00d5036e009802b076e064406b884f05ea263c06383eb03621c0c38480c301921a4c34c8a6314f601640a1826f04da1b6c035845d0146002c52484a9061615dc49840c780d6004c06382110cda29ea063c013018e263c01580d703220edc06d82ed061a0c2c1f581b1109e24c438480c301921a6453186db04da292422e8071016a0432063c02b01ae004c0c883b703e601bc17888b70362073c06340db8056004c0d480d70fca1fa400f89df03220edc0f9829714f6196c06d884f039e22dc0ab808f00f609f40168931063a1ab4357820f06920b0404583af149209cc146852902ea1d240a0833f00d214ec36582051789036e0158013003e277c53d865b01ae06a40c883b705f607e41f581b109fe1c0c06180c90d26036c53183af0c2209b4137845d05ce02d41b18bd481af004c00f89df005607cc1bc8389070e22dc4988a7b00d6048c0e781a70352067442782fb01ae050c4c7820f06160e640c4813114da1b74009814303fa05720c4c37903e601cc324854f15a20d045584123802600ac00f89df03e60e2445b8387126201ac53d816106f206bc0a183e90042213c06b898f0616048c0c481ab174207f605a815b8bf61172091c3e9002607cc1c38931028600ac1db801f13be0e2445b806b14f606bc010884f01ae263c1858ac106f2083c1cc865b0322141c3708319075a1bfc09b86e30e56030c531861108a200f4173402182c20de43778087168a0c3c2848021049a0dac1b8408d83e603ac0d5811c8057004c0158a050cd2280a015c66f0cea282a00fc06b003e07f433a81f306f6056c1de834d035e004c1ee866f0286282c18d819103f218cc35686af1a6e0d24166874107520eb444483550a7e13dc101856705da048c10d802a803f07f40f982210cde056c1bd81f9105208a40fe83bd03e6088436a87031a6e2d6c061870b053e0c942a0866f02b60dec0fc834d035e007c23f82d313fe085c4fb808d09761b6c258831107c2262c2558cf4845307f41de81f304421b543818d3716b6030c385829f0e0e0b0419285410cde08c410f801f08fe0b4c1148879115e1b6c451423183fa07cc110866f02b60dec0fc8677141108a6292867b01fa1c02110c2fb043f004c22b41fd83fa0d340f98013080e29ea10ec673042107f60f9837b0cd20d640098a0283e7004c0fe40d983e606b206bc3cf032209c406c80d68437184447340f580aa15ac07a8bda8433071c0d642178d4e050a10ac0870e42083c010401f8776007a108ca3514ee19a453c41f9876e087c0fc4005800a09da071c00501c5022600280888417001421e4207800a0a920aac00502a9080600282d68103001404041fb800a2b9a069c00501a5047e002811e83eb00141d141f3800a08520e4c5030a2206320e0c271194d05f6002817d08c506961be838f13b105ee103837d070e0e34443413f812e0f2c47f411d823a04fc1a0817a827f322c1a38c4a823b04fc60a4117864e0804494407780ee2b5c586833d160d01de08b807715bd045e19a8343161102e605c8a8e8123029c04880b081ef2ebc5cf82b1174d02e61468ad081230d1419f8090816302e40494063809a10da029c0530c5e33040588bff022e312a029c62f00c633045ff80b10c52331402982b907363262058cca500a60acc0e0405398960c3408e8121176e2d2404d80f7016218a406184950c2e331424784791302014c34a868f05be1124337898c81ef2edc04d8ca50c5a18a46618cc508f2069407b41c18c5233120d2c7630d0a014a03aca93159a0a445754073882201fc039834500e904e660c828d1709033e0268712818b07a466040999aae27cc6b340918d7233a2041c1e9183d01fe04c87651969009603f87c700fe009433387ca80ff07ec012406f83be0c82012c0130fda1f0433487e68033001403f80831a3e00640d6402184d615fc132401982721712002c403003200143f982cb0f910066201800503e6111a002c00516860092002c005004a100c37484bd05be07240d286110509001603780050faa07043d983f1004a0ad43c787f3096618fc35382210f9e1e5c3e2889d0f4100162c7859b0b2e16242c9859d004a12e400c802107561a9c04880c5096601ac06781f30fa21e44002879883e7199433987cc818b1f5c33987ba80df00942c985970b36163c2c4806f0b3a12e42ef83ab0d4e031433982ca818b0064010809107e21f243df87b90f2a1e2c2e583f9078d01be0f980250fc61f7c25c87cf07f216242c785df0fe6)) (q (ReplayFast.packedGroup 6 0x152c0cf40b78936054a057c60f01b902a61128b5480ab177412b86dd0885000e054800300aa02dc59140a9815e02a206bc0d703ed037620c85db0b8d036e615828d1725015606d80550005036e02a810481b319d4334890e81af044c08b40d58912153c0568167090618c2066c5310bda1b4c15b402989d610140148d20818f11640d940c582fe0e92061c193035902de07f80f9162d02be07e80f4815315ac0838102812f06f409f8097036d01e60e98079185e0cf461b407986760782039c07900e5023e1ca84b703c90236150894d1829022e0c9821880ef013403b4089991605dc640408580f607ca03ec35d06b60b9203dc07b1842334c1a28cc080f701ec6208343187901ee1a0834719f901e603c8ccf067e32e203cc347067633e2039cc39183e0cf461f406980d2334c65d833f184101a60348cfb06763102037c563009a0ab401181990336058a034c33d068e30ea032c19303e2071407280e101b1010649a84ab01dd00de06e810e8067013455a8aa906762b0a015c0130285008605d8111017a082a00fcc9f182e0cfc64b400f96522d1a005c00f0cde07cc015800b00d6003c33a801f132a22fc1788320803f003c33a800b132a00ac005801f035e0f7c10b806b03220edc0f9801304e200841d48319006607b46a4838703d2313417a81cf08ad00ce1ef8161004a0e7417580370c9a0802010c06b05e200ac00f81af042e06441db81f300261bfc1a481370e0a10b41f5824908ae07b40e780208017002c00fc00f003e19bc33a89e28017003c01583b703e6004c00580330a4a0e2413e832106d20afc33786751a6e04ec3a08143045601ac17d8457056e17ec283845305b209a4535400b842e01ac005830d039e043400581cf061a07cc0098041009601941c381ec80cb31d45638ac518960a2c0578c66808300ac0e7800f0cea06441db81f306f219bc49c81e905ee311c0d880c302d5002e007802b03220edc035800b06f20e7433780650082215c1f581f903621c2c27c80c301920a7c535818f04da114a032c675001d002e007806b001601bc1f680690bf619d4007802b0cde114c1db81f30026010422b893900ca29d2037c00f005606441db81f3013e069c5a68041043e19bc49c83870362030c06486db14d5002e007800b00d2027c035800f0bf61df4337845310ae294453a80b507f20f9a034c20f07320c2c03585fb0132028c05780a500b32adc56082911515002e0358161002601640d381ab16be002c38a8781016e06d42be804903d9002e035805916be06ac0d3800f02c207cc0c681c90a0a17ec057808d0016160c3378ba5176202a41c3893880b3003c035816100b206140a8809f0082003c01583b703e6004c2fd845d08ae07b4115806589560e1c128405980d6003c0f98013012a1c5402c81a90d4617ec039845d08ae07b431784ab070e031202cc11d03e500ce007802d8cde19d445f401d804a080200cc1011721003e03581f300320e2c0158191076e004c007801d00f20bd422b401d8032004c10e800f003a00ac0f98019071606441db81af0026087c17d8669080e00b41f581b100f622e438187090186032432486930d32299459e83a904da1c343088495063201645258331016a144c2bb82eb03d9003e01581f30032004c334807d010a01bc4c8802b003a0edc03e808504fa1ab41a483a903ba06441d7865d0a861ac41828013003207cc3398211001e019421d813d02820e2c01682ed059e01bc29581570cd2007c4f08255041e022c5258069011206a40ad87ef0422157401981270982299420782a90dae14040668647058d022603e80850056006400781f30716004c33982110cd200b412a801f13c2083c0458a4b00d200740c883b704fa1ab41a483af0bf210ec1d4833b0cba1ac4182806505da01bc04785fb08b6016453280330dae04941048545188501f601581f3003219a400e83b7003e06bc00981cf0ce60844063877d14de18ec03e864918e101f60f98013004a27843be8a6f0c760c340e7823d0bf6299402c8089149601f42e485cd047e07b2063c3df130e31a2042c0190cd2004c45c401d8032004c10e802b04e209bc00c8013003a01e403d82fb0cd2214203dc02b03e600641c58191076e007c009866910a227841f581b10e12030c064869914ca184413686db00b2292c05a84a90aee0d5c0f64079802619a44c8401d805609c400c80130cd22644186802b03e6006403c8669039e09bc1c5801f0026278445c802d051a0954107808b149600740ad4079805609c40f980190716007c01280130cd201e4016807b061a17ec02c89e1117202243be8a4b14de021408681ec810b07cc31d83f901ce1ccc350801303d21734121807d00ca116c532407b802607fa03cc02b04e209bc009828d03fe006417686690056007c00985fb00b2278412a820f010a007452540598026117200ec03305ce17fc3088a650dae007424b87270e5a29bc34f82cf08be09f41fb85ed117100ce06180df0dc60f645324019805606441db801f0aba07cc00989df0fd21f9406b80c7003222dc0ab827d005a1ab435786b1059e0d24160830500d60bec17882fd05ee213c4c782111262083c53d808500b201ec5248273063a14a414081790282019403485fb0d6a116c52c86c514c6081420786d71572197a00cc06b0026) (ReplayFast.packedGroup 6 0x16c51b85250bf6117405180b50aa612ac0c781a703521d0c34f84610896153c026809280b7004c02380d100d6115c00381f30bf6117405180b5034e06a402c807f00e219445de40598026117429581f303ce073454088dc808f01ac02c801308ae011c1ff81f100b60bcc17c81ff03da00bc07082db01fa1d72023c05903e2011c0e283ff032600bc0d683db073a2d7a02dc1c503e2064c0358563000e009402d801b035a17ec2a7814d029e02b4071816680b707c41ff81f30356028403c8299125d016602c81c5013101660c9856303e217ec03b80d4800f001c035402f804a01941eb83a0800f001c4c38023803a00aa003c0a503e619242f78b530d4600540558d67000e008c2a7805900b603ec0768aa115c22b44058835b06ba0a0c56485c1005e2b72076c29101d903ee5438a9f068e2a3a02cc07903ae0a44543833b1535008e0f9804d03b2024c1488078800f02943248b530d4602ac00a8d6701f6069c011800700ee01642a740fb897e0adc24981a700b101b612983a0800f069c003806c807b00f44cb8919070a26b2019c03303e5007e04b8048801f003c00f822700f1014631286a305c900ee01d80fb068e340c5f680511a0d03ee6648bb900a2332a01dcb4b068e2dc200cc019021200ec08080fa80772dac5b8803b16c104265f6833f17c500665968019186502160428c4c820b04145b68cff08523412082c10516d610ac6804105884e07aa081c103068a0d0c60d4103829230da07fca0f028a223a042cc0d068e3232038c0710109031e5c38347178900e600980c68003000401c8a8881fb00fc1334063839e018a07dccf7067e33aa07cc0fb130611b44f640ef89d20012076cab1068e2c12073c25d00a5037e14d800b053a2302068c133112903260f9808d0356039a02fc5dd0bb614e402f8516818f2254005885a816302c41a18347156502c6556834515b102260f9809707be0c1a007c00f16522d941a38b2a80bf017c04440a983e60f7c04b8adb16160d0c587407780ee07ca04fcbc5170e0d145e0408988d6106a042c34704f101c6148828b068e2e22037c07f00f206fc19e833f027101b609280ed043d006e000801b05160a3454640538622007418b404b803a0c440f480528093012c0244063906e07140e8880b013e20ca030cb1916260d1458f405788ba115c24d84ab07e6298c3348a648083115c25584a9008229243348a4a8097012c66c822316dd012e11d80a88093333464d822f169500f601e838707160dec490403d834a24a41c0891e803b015c01e81f30616007405886d902f50076185806b061a007401e804b08f6015c07e81f3071e07a41bc8a3f11fa012462683cf13e1012616188110091015e01e801d00260c2c06b806100ae249a030c1f3007a0e3c03581e900960c2c18680d7034e11ec00e821f016206a403080b5170a0d145df4061802628dc47e84a11441012e0f9803d01fa044c01e81f301fa0e3c03581e906f20c3400e821f061606940b080610096347450a8071166501860098a3706f207cc0588151034e23f45188d21094211f45108061068a051a02bc0b11186027c494403d80ae00f404280c700da07cc2fd85f700de022202bc03d0c5e018c042806d00d60c3400e821f061606a40f980130bf6015c22e81e9016a2eda063c1030079018e01e806d03e6004c035830b010a04d4660403d8c5207cc009806b061604d401e806d003a07cc009862f00c6237431d80c70352315a063c1f300da00f4317830d003a087c031801311ba18ec03585fb08ba02d45df4063803a28c406381a90356018a063c013003a28dc186821f00d6026c2fd8a20813702d42558bba812b199c053406392921cea02bc46f124d00f60f9801300d60c2c09a830b00d60c3400e806d013600f410f8013052e185c6628ca50bd2018c65e82c305920f7464c8bff069a16fc02b820d0d9a1a3c302860701920252031c81101de120201ec4d903e6004c15e82bb0c9207b40f48ad9197a03c41b680630079026e185877d0749025635d88f8806b237422e80b501bd007600e8035001619d419c403581620214036801d03e603f41c3806b03d2002c186830b052e185c40886290c5e330c6628cc10cde19d462581a9034e2edc60e8035018e32fc04a8bff08f203e404d80d103b6112204ac2c50c3e05c2042c0b1054d01b61858d48803b004c005801d121e004c005801d0cd2243200ec30d043e0c2c07f816d074a0c2c03581f301fa0e1c07f806d03d200741d882c904921c14383869b058208e409d82ed1a9218bc14a8bff01f2021200ec06b03e603f41c3819303d2004c185809504b605a40e18213058a007204accbd012a2d9a07fc0b101fe004c33488b681ff004c07f80b1117103fe185816d01fe0e94081c19303860b141eb8169042600760b483750c9a007207fc01313c2056407e81f3002601ac502825b04921c0c383832b0582222427b84ec81fb0c2c07ac01303d902c61ff82c903e1029e0658a3881272a1454e833f1531024604880a70162024c1468ced066e33ca049c09101262faa05cc1a701d501d603a80b9051e0a2c54b40938122024c19b8be4800709ac315800281df072c329865719a9039e5d88b9d067a2e8a072c08d03e5037e0c58bd0818303045fa865317d103063288412802f008c00b80c081bb))) (q (q (ReplayFast.packedGroup 6 0x2c06c808680030034059801b0192003c006802b000211cc05d81a3000a006c0088029000e0094009807b009a005c00f81fb06c20d741ce82670c560144095809703fe009c02f401f800a00ba00bc00500f601ac015801b00020044014800703e6004c1cf808306ba07a4119814b0c4a01f40ff400d802e00840ca802900261db4497835d001a050c002800f00360004008830f003a18b400f8082801b00840ca8029125e1db41ae835f02e60034002800f00360044003812d024a01ac23b809705ca189c04e4021803600040d640058042003c00d80010052009404580bd01de047c00280d3011e00dc19483da8043003c00d8001004a0084045402f81e200e200bc01b00020392007c013006601ac00d8001005207cc0098457005e003c0c98065012618e40d68017125e00f407481ff07b60bcc1ce805300f100f601480130036003c0328001032606b400b892f08ba00bc00880450a6e01040f984d300d1003e0178013028601ac0008011005207cc01e83dd00f60f7c1b1839d003a07b40f4800e807b004c0a1806b0036001c01d801d014500ee04b80398036000404281f2805f004c0a1802f00d6006c00080070076028c00e809707be3034016c02d007100ee01483a1074a004c0a1801b000200940c9806501261b6431c803d035900be00d800100520094009802f02861df41d283a10076064c0618065012601b431c803d86ce0d6c1fd80af02a900ee035802f0026050c00d8001000e07cc051801d012e0f7c042402f802600ca00dc06b0036004c01781430bf6117405a81c708ad00be000803b035200bc0f98b8503d207bc003800117122e140088b13005207cc009814303da18bc314862d0496031c5ca8b9902362e5a016c1f3002608ac0a2802d01a100ee01d81a9005e006c0f98013028617ec31781c708ba115c05a8041007900ee0d4802f003607cc00981c70286115c2fd801d0c5e18a422e80b5007a015c255836f01f2121c5f68347177100be000800703e606a403f807100de006c0148013028617ec22e81c7038a011c22b83a10c4a18ac04d80b506b601f407c8bb8803701ac00d802f035200a40008011000e07cc015801d012e0f7c31785fb0c5a00fc279807308860414050803b0092073c18788c5001603fa01fcc29183e0a3c5c8401b835200a4000800703e6004c0358075003601bc03d8477033a03c404b835d00fa0b8c24480338bf6050a017c1a90052000400381f3005e00cc0358075003601bc03d8477007e17ec37b8015033a10d407880970c2201f201fc5b3033a357c23485fc8067004c0a180290066073c0148013028600740c1802f000200440f98053012e0f7c5a785fb0dee11d4039402f805200040098143005e0c7c019c01315c900be0098001028606a400381f300d617e42fd807500de0c7c15b807b03aa141c2978477033a10242498097002a0b640b3402780ba2bfa000c1a7004e06ac00080290056007401780a1011100be000802b003a18a401780970c5a17ec035801100920074003801308ba07fc0f6830f08ae02d407b402f8056007400083de804f00cc03540018052009c0d381a10356158c0358007004a004c0a18093005e17dc2fd81bb07b60d9c1ad8155007e0004272403f815a115406e80af0189009e0d380650051004601381ab00d6009c0148011000e02e2019c007035603aa013c06b00ee013c02d8081007e001c0f9808d119200cc0134081800e03ac035405b81ce00a2027c06b00ee00a40278119010100e60f980130072051402d8a2c810707cc06f808480b7002c009822d1211013e052805b004a07cc00981430346042c05f80bb0bf211cc02780830016021c31d86751211021e005801306722432041c07700b600a41bc802503e6004c2e188dd0c7623f451b8a3f079e02a421180d1010e05f40f6807b010502a60f983470e75020601281ad032a02040cb81f50749029600380eb00ef00a400381f3035201dc090811500d601bc0e3807b08ee03c41a7809680ef00a40c0801303aa039c2428263008e050a02dc029000e016c0d4806b00fe0974090805280b700a403b80a504ba016a052c00703c601aa03dc02906b60f7203bc06b000e315c638828f1761012e0e281ac807b2eec1a38bf2805301ac0038029007a07cc0d581a9023900f60f98411007a001c01480b8807b01fc0818071068a04e2014c02b0bf60074314862f0c5a00a4187804b007a158c054404b80260c3c22b845d016a00740f980c10096069c2c384ab000e004c1968b9e8097004c22b845d016a007400381f300f6015c2558041082a122c07c832d06de15345e58487035900f603b80130bf611740f989570356068c097803f00f6110c02040298026050c317805303e603d402581e9070e0e3c05280d7039e004c01e81610bf217ec1f1845d019a0fd40148a31094a0fe466840a5802628da050c24b06ba0e7a049c15f06c901961c183ff02d20e82013c1a3004d016e08c8052804f009c0674047800e07cc009845700d6011c17d85fb08ba028c05a81a703522f745ef80710ca22ecc36e81cd02ba091a023c013008e01ac0c9856303e6034402d8379072228dc292801308ae001c0f985fb08ba028c05a85530956063c0d381a90e86024434f804d08c2112c2a7405b8026011c068806b0326115c2b1800703e6) (ReplayFast.packedGroup 4 0x15546a4800f01a2018c5a680b50e8e11f2007c15700cd002600580870cea0022005c5fb00261174000806b1ace010c6a48d570eee00140c9808b008e06b422b80310c5617740e280b5000605bc0b28bda8013002c00980010dba355c27982410bf611743bb81e703e60e2c31d851d0cd20d2c48781450326012c45c400381e617ec0358005000e028c009806b05e607fc17d85fb08ba02d407980010dba355c00284f31ace010c00a8d490eee001c0f98009001e02440308d3d020e083c13580030c5601442ee8bef0372105a007c001000a004c018804711f2025447e400980d617ec00086dd1aae001427980070eee004c17d80350b8609d422e88dd0aaa135c0798d67008607cc0d78191014e075432d83cf02da02dc0048d3d07ba0062004c01300d60bcc0ff85fb08ba02d407980011ace010c0028d491aae1ddc30b81f3073a083c5a6806104d6027c02086250c5600245f8400d800201ac36e8d570eee001400380db186900160028001002635241878142800b00040358053048a008c18a86290c5e01540008777000e004c22b81ff0bf6117405a804117862fc41578bce800307cc009800f00d6000400681e9000a0074184866a800b00141ef803a801b00040358005000e004c0a1800d003a170c1ef8097038207fa006c0050026)) (q (ReplayFast.packedGroup 2 0x40f9809900220de41ac89d8800f003c0048013000201ac36e8d57000a13cc1208777000e07cc333863b0016032c20e400f8012004c51b8a390bf600040f9800b0b8623e432d835313ae003c00880d107220162008c0011a920e7404c400f801607cc009800100d61b746ab84f3048218ec00485fb08ba) (q (ReplayFast.packedGroup 1 0x3c6a4800308ae1d841fa83f9001a001c51f800b0b8623f401680630021000e009800100d61b746ab800509e609042fd845d0eee02d4001815c8023) (ReplayFast.packedGroup 0 0x981430bf6004c22e80010dba355c27982410012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18233 : (runProg 6 (evenMask 217) (s18233,get4 s18233 0) p18233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h94 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u126 (R u118 (R u94 Z3193 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3199 94) 118) 126)
  have u122 := (R u126 (R u118 (R u94 Z3202 94) 118) 126)
  have good : Claims4 f s18233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z5742 u93 93) u127 127),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1771,Z7112,Z1771,Z1771⟩,Z2795⟩,⟨⟨Z173,(R Z4987 u90 90),Z173,Z173⟩,⟨(R (R Z1089 u86 86) u93 93),Z6006,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z2021,(R Z7343 u16 16),Z2021,Z2021⟩,Z3325⟩,⟨⟨Z365,(R Z5282 u124 124),Z365,Z365⟩,⟨Z1221,Z6466,Z1221,Z1221⟩,⟨(R u43 Z2225 43),Z7798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3613⟩,⟨⟨Z608,(R Z5544 u96 96),Z608,Z608⟩,⟨Z1417,Z6895,Z1417,Z1417⟩,(R u49 Z2505 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4835 u90 90) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R (R Z5765 u96 96) u124 124),Z991,Z991⟩,⟨Z1841,Z7196,Z1841,Z1841⟩,(R u64 Z2857 64)⟩,⟨⟨(R u65 Z221 65),(R Z5026 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,Z6112,Z1153,Z1153⟩,⟨Z2058,Z7411,Z2058,Z2058⟩,Z3418⟩,⟨⟨Z396,(R Z5360 u124 124),Z396,Z396⟩,⟨Z1275,(R Z6732 u16 16),Z1275,Z1275⟩,(R u43 Z2247 43),Z3672⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z5608 u90 90) u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z6920 u16 16),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,(R u49 Z2524 49),Z4240⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4875 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5790,Z1009,Z1009⟩,⟨Z1885,(R Z7281 u122 122),Z1885,Z1885⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z296 u86 86),(R Z5197 u93 93),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1178,(R Z6248 u16 16),Z1178,Z1178⟩,⟨Z2085,Z7447,Z2085,Z2085⟩,Z3496⟩,⟨⟨Z473,(R (R (R Z5433 u86 86) u90 90) u96 96),Z473,Z473⟩,⟨Z1321,(R (R Z6777 u16 16) u122 122),Z1321,Z1321⟩,(R u45 Z2301 45),Z3758⟩,⟨⟨Z775,(R (R Z5642 u90 90) u127 127),Z775,Z775⟩,⟨Z1580,Z6949,Z1580,Z1580⟩,(R u113 Z2602 113),(R Z4570 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4939 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1034,(R (R Z5836 u124 124) u127 127),Z1034,Z1034⟩,⟨(R Z1967 u54 54),(R (R Z7318 u16 16) u122 122),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u64 Z3220 64)⟩,⟨⟨Z340,(R (R Z5246 u90 90) u127 127),Z340,Z340⟩,⟨Z1194,(R Z6344 u122 122),Z1194,Z1194⟩,⟨Z2155,(R Z7576 u122 122),Z2155,Z2155⟩,Z3553⟩,⟨⟨(R u107 Z548 107),(R (R Z5485 u86 86) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1390,Z6831,Z1390,Z1390⟩,(R u109 (R u107 Z2419 107) 109),Z3823⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5701 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u96 96) u127 127),Z6982,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,(R Z2676 u124 124),(R Z4684 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4769 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z959,(R (R Z5749 u93 93) u127 127),Z959,Z959⟩,⟨Z1780,(R Z7177 u16 16),Z1780,Z1780⟩,Z2811⟩,⟨⟨Z185,(R Z4999 u124 124),Z185,Z185⟩,⟨(R Z1094 u93 93),(R Z6038 u16 16),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2038,(R Z7357 u16 16),Z2038,Z2038⟩,Z3339⟩,⟨⟨(R Z377 u16 16),Z5298,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1233,(R Z6526 u122 122),Z1233,Z1233⟩,(R u107 Z2229 107),Z3617⟩,⟨⟨Z614,(R (R Z5550 u96 96) u127 127),Z614,Z614⟩,⟨Z1425,Z6904,Z1425,Z1425⟩,(R u113 Z2509 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4858 u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R (R Z5771 u96 96) u124 124),Z996,Z996⟩,⟨Z1853,Z7219,Z1853,Z1853⟩,(R u118 Z2870 118)⟩,⟨⟨(R u65 Z231 65),(R Z5035 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1157,(R Z6170 u16 16),Z1157,Z1157⟩,⟨Z2062,(R Z7421 u122 122),Z2062,Z2062⟩,Z3439⟩,⟨⟨Z403,(R (R Z5379 u96 96) u124 124),Z403,Z403⟩,⟨Z1296,Z6749,Z1296,Z1296⟩,(R u43 Z2251 43),Z3683⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z5612 u90 90) u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R Z1487 u30 30),(R Z6925 u16 16),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2531 49),(R (R Z4319 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4888 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,(R Z5808 u124 124),Z1019,Z1019⟩,⟨Z1889,(R Z7296 u16 16),Z1889,Z1889⟩,(R u43 Z3009 43)⟩,⟨⟨Z309,(R (R Z5212 u86 86) u96 96),Z309,Z309⟩,⟨Z1182,Z6296,Z1182,Z1182⟩,⟨Z2091,Z7461,Z2091,Z2091⟩,Z3503⟩,⟨⟨Z483,(R (R Z5464 u86 86) u96 96),Z483,Z483⟩,⟨(R Z1330 u30 30),Z6783,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 Z2312 45),Z3762⟩,⟨⟨(R u78 Z807 78),(R (R Z5649 u90 90) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1585,Z6961,Z1585,Z1585⟩,Z2628,(R (R Z4580 u96 96) u124 124)⟩⟩,⟨⟨⟨Z150,(R Z4949 u124 124),Z150,Z150⟩,⟨Z1039,(R Z5849 u127 127),Z1039,Z1039⟩,⟨(R u118 Z1975 118),(R Z7324 u16 16),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u64 Z3271 64)⟩,⟨⟨Z346,(R (R Z5258 u93 93) u96 96),Z346,Z346⟩,⟨Z1198,Z6402,Z1198,Z1198⟩,⟨Z2178,Z7633,Z2178,Z2178⟩,Z3569⟩,⟨⟨(R u107 Z557 107),(R (R Z5496 u86 86) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1394,Z6842,Z1394,Z1394⟩,(R (R Z2482 u110 110) u128 128),Z3842⟩,⟨⟨Z894,(R (R Z5710 u93 93) u96 96),Z894,Z894⟩,⟨(R u64 Z1643 64),Z6996,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2694 49),(R Z4699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4784 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5756 u96 96),Z971,Z971⟩,⟨(R u43 Z1792 43),(R Z7182 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2823⟩,⟨⟨Z189,(R Z5013 u96 96),Z189,Z189⟩,⟨Z1107,Z6050,Z1107,Z1107⟩,⟨Z2047,(R (R Z7381 u16 16) u122 122),Z2047,Z2047⟩,Z3378⟩,⟨⟨Z382,(R Z5307 u124 124),Z382,Z382⟩,⟨(R (R Z1248 u86 86) u96 96),Z6713,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,(R u107 Z2234 107),Z3633⟩,⟨⟨(R u45 Z634 45),(R Z5580 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1429,Z6909,Z1429,Z1429⟩,(R u113 Z2515 113),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4862 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R (R Z5776 u96 96) u124 124),Z1000,Z1000⟩,⟨Z1862,Z7228,Z1862,Z1862⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z239 65),Z5043,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,Z6188,Z1163,Z1163⟩,⟨Z2076,Z7427,Z2076,Z2076⟩,Z3464⟩,⟨⟨(R u1 Z414 1),(R Z5409 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z6762 u122 122),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u107 Z2272 107),Z3708⟩,⟨⟨(R Z746 u16 16),(R (R Z5622 u90 90) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R (R Z6930 u16 16) u122 122),Z1572,Z1572⟩,(R u113 Z2552 113),(R (R Z4516 u93 93) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4897 u127 127),Z88,Z88⟩,⟨Z1024,(R (R Z5815 u124 124) u127 127),Z1024,Z1024⟩,⟨(R u109 Z1930 109),(R Z7301 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z324,(R Z5218 u86 86),Z324,Z324⟩,⟨Z1186,Z6304,Z1186,Z1186⟩,⟨Z2095,Z7468,Z2095,Z2095⟩,Z3517⟩,⟨⟨(R u78 Z498 78),(R (R Z5468 u86 86) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1365,(R Z6791 u122 122),Z1365,Z1365⟩,(R u45 Z2330 45),Z3769⟩,⟨⟨(R u78 Z816 78),(R (R Z5662 u93 93) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1589,(R Z6969 u122 122),Z1589,Z1589⟩,Z2650,(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4962 u86 86),Z160,Z160⟩,⟨Z1044,(R Z5857 u124 124),Z1044,Z1044⟩,⟨Z1982,(R (R Z7330 u16 16) u122 122),Z1982,Z1982⟩,(R u64 Z3281 64)⟩,⟨⟨Z352,(R Z5268 u96 96),Z352,Z352⟩,⟨Z1203,Z6418,Z1203,Z1203⟩,⟨(R (R Z2204 u110 110) u122 122),Z7645,(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,Z3575⟩,⟨⟨(R Z586 u16 16),(R (R Z5503 u86 86) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1409,(R Z6861 u122 122),Z1409,Z1409⟩,(R Z2486 u128 128),Z3849⟩,⟨⟨Z904,(R (R (R Z5714 u93 93) u96 96) u124 124),Z904,Z904⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2719 113),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4803 u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5761 u96 96),Z986,Z986⟩,⟨(R u107 Z1827 107),Z7189,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u64 Z2845 64)⟩,⟨⟨Z194,(R (R Z5018 u96 96) u124 124),Z194,Z194⟩,⟨Z1149,Z6058,Z1149,Z1149⟩,⟨Z2051,Z7401,Z2051,Z2051⟩,Z3395⟩,⟨⟨Z391,(R (R Z5342 u90 90) u96 96),Z391,Z391⟩,⟨Z1254,Z6721,Z1254,Z1254⟩,(R u43 Z2243 43),Z3654⟩,⟨⟨(R u109 Z657 109),(R (R Z5595 u90 90) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1433,Z6914,Z1433,Z1433⟩,(R u113 Z2519 113),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4867 u96 96) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z5782 u96 96) u127 127),Z1004,Z1004⟩,⟨Z1876,Z7240,Z1876,Z1876⟩,(R (R Z2942 u122 122) u125 125)⟩,⟨⟨(R Z272 u14 14),(R Z5050 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1167,(R Z6237 u16 16),Z1167,Z1167⟩,⟨Z2080,Z7436,Z2080,Z2080⟩,Z3489⟩,⟨⟨Z455,(R (R Z5416 u124 124) u127 127),Z455,Z455⟩,⟨Z1311,(R Z6769 u16 16),Z1311,Z1311⟩,(R Z2294 u124 124),Z3716⟩,⟨⟨Z758,(R (R Z5631 u90 90) u127 127),Z758,Z758⟩,⟨Z1576,Z6938,Z1576,Z1576⟩,Z2575,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4924 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R Z5829 u124 124),Z1028,Z1028⟩,⟨Z1956,(R Z7307 u16 16),Z1956,Z1956⟩,Z3076⟩,⟨⟨Z331,(R Z5225 u96 96),Z331,Z331⟩,⟨Z1190,Z6312,Z1190,Z1190⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7541,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3528⟩,⟨⟨(R u43 Z522 43),(R Z5475 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,Z6801,Z1383,Z1383⟩,(R u45 (R u43 Z2393 43) 45),Z3797⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5669 u96 96) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1619 u93 93) u96 96),Z6975,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,Z2654,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z165,(R Z4978 u127 127),Z165,Z165⟩,⟨Z1064,(R Z5865 u127 127),Z1064,Z1064⟩,⟨Z2006,(R Z7336 u16 16),Z2006,Z2006⟩,Z3317⟩,⟨⟨Z357,(R Z5272 u96 96),Z357,Z357⟩,⟨Z1213,Z6430,Z1213,Z1213⟩,⟨(R u43 Z2214 43),(R Z7710 u122 122),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3589⟩,⟨⟨(R Z590 u16 16),(R Z5537 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,Z6871,Z1413,Z1413⟩,(R u49 Z2495 49),Z3861⟩,⟨⟨Z908,(R Z5726 u93 93),Z908,Z908⟩,⟨Z1742,(R Z7055 u16 16),Z1742,Z1742⟩,(R u126 (R u118 Z2771 118) 126),(R (R Z4728 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4747,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,(R (R Z5744 u93 93) u124 124),Z936,Z936⟩,⟨Z1772,(R Z7173 u16 16),Z1772,Z1772⟩,Z2807⟩,⟨⟨Z178,(R (R Z4988 u90 90) u124 124),Z178,Z178⟩,⟨(R (R Z1090 u86 86) u93 93),Z6008,(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2026,(R Z7345 u16 16),Z2026,Z2026⟩,Z3326⟩,⟨⟨Z366,(R Z5284 u127 127),Z366,Z366⟩,⟨Z1222,Z6468,Z1222,Z1222⟩,⟨(R u107 Z2226 107),(R Z7801 u122 122),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3614⟩,⟨⟨Z610,(R Z5546 u96 96),Z610,Z610⟩,⟨Z1419,(R Z6901 u16 16),Z1419,Z1419⟩,(R u113 Z2506 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4837 u90 90) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5767 u96 96) u127 127),Z992,Z992⟩,⟨Z1847,Z7215,Z1847,Z1847⟩,(R u64 Z2858 64)⟩,⟨⟨(R u65 Z225 65),(R Z5028 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z6118,Z1154,Z1154⟩,⟨Z2059,Z7412,Z2059,Z2059⟩,Z3432⟩,⟨⟨Z399,(R (R Z5363 u93 93) u96 96),Z399,Z399⟩,⟨Z1276,Z6736,Z1276,Z1276⟩,(R u43 Z2248 43),Z3675⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z5609 u90 90) u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6921 u16 16),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u49 Z2525 49),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4880 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1015,(R Z5793 u124 124),Z1015,Z1015⟩,⟨Z1886,(R Z7293 u16 16),Z1886,Z1886⟩,(R Z2972 u62 62)⟩,⟨⟨Z300,(R Z5198 u96 96),Z300,Z300⟩,⟨Z1179,(R Z6250 u16 16),Z1179,Z1179⟩,⟨Z2086,Z7448,Z2086,Z2086⟩,Z3498⟩,⟨⟨Z474,(R (R (R Z5440 u86 86) u90 90) u124 124),Z474,Z474⟩,⟨Z1322,Z6779,Z1322,Z1322⟩,(R u45 Z2307 45),Z3759⟩,⟨⟨Z776,(R (R Z5644 u90 90) u124 124),Z776,Z776⟩,⟨Z1581,Z6953,Z1581,Z1581⟩,(R u113 Z2605 113),(R Z4572 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4940,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R Z5844 u124 124),Z1035,Z1035⟩,⟨(R Z1969 u54 54),(R Z7320 u16 16),(R Z1969 u54 54),(R Z1969 u54 54)⟩,Z3237⟩,⟨⟨Z341,(R Z5247 u93 93),Z341,Z341⟩,⟨Z1195,Z6350,Z1195,Z1195⟩,⟨Z2175,Z7578,Z2175,Z2175⟩,Z3555⟩,⟨⟨(R u107 Z551 107),(R (R Z5487 u86 86) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1391,Z6833,Z1391,Z1391⟩,(R u109 (R u107 Z2421 107) 109),Z3824⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5706 u124 124) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,Z6984,Z1630,Z1630⟩,(R Z2678 u124 124),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4774 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,(R (R (R Z5751 u93 93) u124 124) u127 127),Z960,Z960⟩,⟨Z1781,(R Z7178 u16 16),Z1781,Z1781⟩,Z2812⟩,⟨⟨Z186,(R (R Z5009 u93 93) u124 124),Z186,Z186⟩,⟨Z1096,(R Z6040 u16 16),Z1096,Z1096⟩,⟨Z2043,(R (R Z7360 u16 16) u122 122),Z2043,Z2043⟩,Z3351⟩,⟨⟨(R Z378 u16 16),(R Z5302 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1234,Z6540,Z1234,Z1234⟩,(R u107 Z2230 107),Z3618⟩,⟨⟨Z615,(R Z5565 u127 127),Z615,Z615⟩,⟨Z1426,Z6905,Z1426,Z1426⟩,(R u113 Z2511 113),(R Z4012 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4859 u96 96),Z35,Z35⟩,⟨Z997,(R (R Z5773 u96 96) u127 127),Z997,Z997⟩,⟨Z1856,Z7220,Z1856,Z1856⟩,(R u118 Z2878 118)⟩,⟨⟨(R u65 Z232 65),Z5036,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1159,Z6174,Z1159,Z1159⟩,⟨Z2064,Z7423,Z2064,Z2064⟩,Z3460⟩,⟨⟨Z404,(R (R Z5381 u96 96) u127 127),Z404,Z404⟩,⟨(R (R Z1301 u90 90) u93 93),Z6753,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,(R u43 Z2252 43),Z3684⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z5613 u90 90) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R Z1488 u30 30),(R Z6926 u16 16),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u49 Z2532 49),(R (R Z4357 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4891 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1020,(R Z5810 u127 127),Z1020,Z1020⟩,⟨Z1890,(R Z7297 u16 16),Z1890,Z1890⟩,(R u43 Z3018 43)⟩,⟨⟨Z310,(R Z5213 u86 86),Z310,Z310⟩,⟨Z1183,Z6298,Z1183,Z1183⟩,⟨Z2092,Z7462,Z2092,Z2092⟩,Z3505⟩,⟨⟨(R Z484 u14 14),(R (R Z5465 u86 86) u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1333 u30 30),Z6785,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u109 Z2322 109),Z3763⟩,⟨⟨Z810,(R (R (R Z5651 u90 90) u124 124) u127 127),Z810,Z810⟩,⟨Z1586,Z6963,Z1586,Z1586⟩,Z2645,(R (R Z4586 u96 96) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z4953 u86 86) u90 90),Z156,Z156⟩,⟨Z1040,(R (R Z5851 u124 124) u127 127),Z1040,Z1040⟩,⟨Z1976,(R Z7325 u16 16),Z1976,Z1976⟩,(R u64 Z3272 64)⟩,⟨⟨Z347,(R Z5264 u93 93),Z347,Z347⟩,⟨Z1199,Z6404,Z1199,Z1199⟩,⟨Z2179,Z7635,Z2179,Z2179⟩,Z3570⟩,⟨⟨(R u107 Z558 107),(R (R Z5498 u86 86) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,Z6856,Z1397,Z1397⟩,(R Z2483 u110 110),Z3843⟩,⟨⟨Z895,(R (R Z5711 u93 93) u96 96),Z895,Z895⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6999 u122 122),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u118 (R u113 Z2708 113) 118),(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5757 u96 96),Z980,Z980⟩,⟨(R u43 Z1793 43),(R Z7183 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2834 u127 127)⟩,⟨⟨Z190,(R Z5015 u96 96),Z190,Z190⟩,⟨(R (R Z1117 u30 30) u54 54),Z6052,(R (R Z1117 u30 30) u54 54),(R (R Z1117 u30 30) u54 54)⟩,⟨Z2048,(R (R Z7390 u16 16) u122 122),Z2048,Z2048⟩,Z3388⟩,⟨⟨Z383,(R Z5309 u127 127),Z383,Z383⟩,⟨(R (R Z1249 u86 86) u96 96),Z6714,(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,(R u107 Z2238 107),Z3641⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5581 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,Z6910,Z1430,Z1430⟩,(R u113 Z2516 113),(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4863 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R (R Z5778 u96 96) u127 127),Z1001,Z1001⟩,⟨Z1863,Z7230,Z1863,Z1863⟩,Z2893⟩,⟨⟨Z247,(R Z5044 u124 124),Z247,Z247⟩,⟨Z1164,Z6196,Z1164,Z1164⟩,⟨Z2077,Z7429,Z2077,Z2077⟩,Z3465⟩,⟨⟨(R u65 Z440 65),(R Z5411 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u93 93),(R Z6764 u16 16),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2273 107),Z3712⟩,⟨⟨(R Z747 u16 16),(R (R Z5624 u90 90) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,Z6934,Z1573,Z1573⟩,(R u118 (R u113 Z2554 113) 118),(R Z4540 u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4898 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R Z5822 u127 127),Z1025,Z1025⟩,⟨(R u109 Z1931 109),(R Z7302 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u64 Z3065 64)⟩,⟨⟨Z328,(R (R Z5219 u86 86) u124 124),Z328,Z328⟩,⟨Z1187,Z6306,Z1187,Z1187⟩,⟨Z2097,(R Z7477 u122 122),Z2097,Z2097⟩,Z3519⟩,⟨⟨(R u78 Z503 78),(R (R Z5469 u86 86) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,Z6794,Z1371,Z1371⟩,(R u45 Z2331 45),Z3774⟩,⟨⟨(R u78 Z818 78),(R Z5663 u96 96),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1591,Z6971,Z1591,Z1591⟩,Z2651,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z4963 u86 86) u124 124),Z161,Z161⟩,⟨Z1050,(R Z5859 u127 127),Z1050,Z1050⟩,⟨(R u118 Z1988 118),(R Z7332 u16 16),(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u64 Z3282 64)⟩,⟨⟨Z353,(R Z5269 u96 96),Z353,Z353⟩,⟨Z1204,Z6420,Z1204,Z1204⟩,⟨(R (R Z2206 u110 110) u122 122),(R Z7650 u122 122),(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,Z3578⟩,⟨⟨(R Z587 u16 16),(R (R Z5505 u86 86) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,Z6863,Z1410,Z1410⟩,(R u49 Z2490 49),Z3854⟩,⟨⟨Z905,(R (R (R Z5716 u93 93) u96 96) u127 127),Z905,Z905⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7025 u122 122),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2720 113),(R Z4712 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4810 u86 86) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R Z5762 u96 96),Z988,Z988⟩,⟨Z1833,Z7190,Z1833,Z1833⟩,Z2846⟩,⟨⟨(R u1 Z195 1),(R (R Z5020 u96 96) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1150,Z6060,Z1150,Z1150⟩,⟨Z2053,Z7403,Z2053,Z2053⟩,Z3412⟩,⟨⟨Z392,(R Z5346 u90 90),Z392,Z392⟩,⟨Z1255,Z6724,Z1255,Z1255⟩,(R u43 Z2244 43),Z3656⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5598 u90 90) u93 93) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1435,(R Z6915 u122 122),Z1435,Z1435⟩,(R u113 Z2520 113),(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z5783 u96 96) u124 124),Z1005,Z1005⟩,⟨Z1877,Z7242,Z1877,Z1877⟩,Z2962⟩,⟨⟨(R u78 Z275 78),(R Z5051 u124 124),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1175,(R Z6242 u16 16),Z1175,Z1175⟩,⟨Z2081,Z7438,Z2081,Z2081⟩,Z3491⟩,⟨⟨Z459,(R (R Z5418 u86 86) u90 90),Z459,Z459⟩,⟨Z1315,(R Z6772 u16 16),Z1315,Z1315⟩,(R u45 Z2297 45),Z3724⟩,⟨⟨Z772,(R (R Z5635 u90 90) u124 124),Z772,Z772⟩,⟨Z1577,Z6940,Z1577,Z1577⟩,(R u49 Z2576 49),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4932,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,(R Z5831 u127 127),Z1030,Z1030⟩,⟨(R Z1964 u54 54),(R Z7308 u16 16),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u45 Z3121 45)⟩,⟨⟨Z332,(R Z5234 u127 127),Z332,Z332⟩,⟨Z1191,Z6320,Z1191,Z1191⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7567,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3531⟩,⟨⟨(R u43 Z531 43),(R (R Z5478 u86 86) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1387,Z6812,Z1387,Z1387⟩,(R u45 (R u43 Z2394 43) 45),Z3799⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5671 u96 96) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),Z6976,(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,Z2661,(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z4981 u90 90) u96 96),Z166,Z166⟩,⟨Z1065,(R (R Z5867 u124 124) u127 127),Z1065,Z1065⟩,⟨Z2017,(R Z7337 u16 16),Z2017,Z2017⟩,Z3318⟩,⟨⟨Z359,(R Z5273 u96 96),Z359,Z359⟩,⟨Z1215,Z6438,Z1215,Z1215⟩,⟨(R u43 Z2222 43),(R Z7721 u122 122),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3591⟩,⟨⟨(R Z591 u16 16),(R (R Z5541 u93 93) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1414,(R Z6872 u122 122),Z1414,Z1414⟩,(R u49 Z2496 49),Z3864⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z5729 u93 93) u124 124),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1754,(R Z7056 u16 16),Z1754,Z1754⟩,(R u126 (R u118 Z2774 118) 126),(R Z4741 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4748 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z957,(R (R Z5746 u93 93) u127 127),Z957,Z957⟩,⟨Z1778,(R Z7175 u16 16),Z1778,Z1778⟩,Z2809⟩,⟨⟨Z179,(R (R Z4990 u90 90) u127 127),Z179,Z179⟩,⟨(R Z1091 u86 86),Z6034,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2032,(R (R Z7351 u16 16) u122 122),Z2032,Z2032⟩,Z3327⟩,⟨⟨Z369,(R Z5289 u124 124),Z369,Z369⟩,⟨Z1223,(R Z6488 u122 122),Z1223,Z1223⟩,⟨(R u107 Z2227 107),Z7803,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3615⟩,⟨⟨Z612,(R Z5547 u96 96),Z612,Z612⟩,⟨Z1422,Z6902,Z1422,Z1422⟩,(R u113 Z2507 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4849 u93 93) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z5769 u96 96),Z993,Z993⟩,⟨Z1849,Z7216,Z1849,Z1849⟩,(R u118 Z2867 118)⟩,⟨⟨(R u65 Z226 65),Z5030,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z6120,Z1155,Z1155⟩,⟨Z2060,Z7413,Z2060,Z2060⟩,Z3433⟩,⟨⟨Z400,(R Z5374 u96 96),Z400,Z400⟩,⟨Z1278,Z6742,Z1278,Z1278⟩,(R u43 Z2249 43),Z3680⟩,⟨⟨(R u78 Z708 78),(R (R Z5610 u90 90) u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z6922 u16 16),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,(R u49 Z2526 49),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4882 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,(R Z5795 u127 127),Z1016,Z1016⟩,⟨Z1887,(R Z7294 u16 16),Z1887,Z1887⟩,(R u43 Z3005 43)⟩,⟨⟨Z302,Z5199,Z302,Z302⟩,⟨Z1180,(R Z6254 u16 16),Z1180,Z1180⟩,⟨Z2089,Z7450,Z2089,Z2089⟩,Z3500⟩,⟨⟨Z475,(R (R (R Z5442 u86 86) u90 90) u127 127),Z475,Z475⟩,⟨Z1323,Z6781,Z1323,Z1323⟩,(R u45 Z2310 45),Z3760⟩,⟨⟨(R u78 Z804 78),(R (R Z5646 u90 90) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1582,(R Z6957 u122 122),Z1582,Z1582⟩,(R u113 Z2614 113),(R Z4576 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4942 u96 96),Z141,Z141⟩,⟨Z1036,(R Z5846 u127 127),Z1036,Z1036⟩,⟨Z1970,(R Z7321 u16 16),Z1970,Z1970⟩,(R u64 Z3269 64)⟩,⟨⟨Z343,(R Z5248 u96 96),Z343,Z343⟩,⟨Z1196,Z6352,Z1196,Z1196⟩,⟨Z2176,(R Z7586 u122 122),Z2176,Z2176⟩,Z3557⟩,⟨⟨(R u107 Z554 107),(R (R Z5491 u86 86) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1392,(R Z6837 u122 122),Z1392,Z1392⟩,Z2435,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5708 u93 93) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1632 64),(R Z6990 u122 122),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R Z2679 u124 124),(R Z4697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4781 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z962,(R Z5753 u96 96),Z962,Z962⟩,⟨Z1782,(R Z7180 u16 16),Z1782,Z1782⟩,Z2816⟩,⟨⟨Z187,(R (R Z5011 u93 93) u127 127),Z187,Z187⟩,⟨Z1098,Z6042,Z1098,Z1098⟩,⟨Z2044,(R (R Z7375 u16 16) u122 122),Z2044,Z2044⟩,Z3357⟩,⟨⟨(R Z379 u16 16),(R Z5304 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1237,(R Z6562 u122 122),Z1237,Z1237⟩,(R u107 Z2232 107),Z3620⟩,⟨⟨Z616,Z5567,Z616,Z616⟩,⟨Z1427,Z6906,Z1427,Z1427⟩,(R u113 Z2512 113),Z4020⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4860 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R Z5774 u96 96),Z998,Z998⟩,⟨Z1858,(R Z7225 u122 122),Z1858,Z1858⟩,(R u118 Z2879 118)⟩,⟨⟨(R u65 Z233 65),(R Z5039 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z6176,Z1160,Z1160⟩,⟨Z2067,Z7424,Z2067,Z2067⟩,Z3462⟩,⟨⟨Z405,Z5384,Z405,Z405⟩,⟨(R (R Z1302 u90 90) u93 93),Z6756,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,(R u107 Z2269 107),Z3688⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R (R Z5614 u90 90) u96 96) u124 124),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1489 u30 30),(R Z6927 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u118 (R u113 Z2549 113) 118),(R (R Z4359 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4893 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1021,(R Z5811 u124 124),Z1021,Z1021⟩,⟨(R u45 Z1892 45),(R Z7299 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z315,(R Z5214 u86 86),Z315,Z315⟩,⟨Z1184,Z6300,Z1184,Z1184⟩,⟨Z2093,Z7463,Z2093,Z2093⟩,Z3506⟩,⟨⟨(R u78 Z486 78),(R (R Z5466 u86 86) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1360,Z6787,Z1360,Z1360⟩,(R u109 Z2326 109),Z3765⟩,⟨⟨Z812,(R (R Z5653 u93 93) u96 96),Z812,Z812⟩,⟨Z1587,Z6964,Z1587,Z1587⟩,Z2648,(R (R Z4588 u96 96) u127 127)⟩⟩,⟨⟨⟨Z158,(R (R Z4956 u86 86) u96 96),Z158,Z158⟩,⟨Z1041,(R Z5854 u124 124),Z1041,Z1041⟩,⟨(R u118 Z1979 118),(R Z7326 u16 16),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u64 Z3273 64)⟩,⟨⟨Z348,(R (R Z5265 u93 93) u124 124),Z348,Z348⟩,⟨Z1201,Z6406,Z1201,Z1201⟩,⟨(R (R Z2202 u110 110) u122 122),(R Z7641 u122 122),(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,Z3572⟩,⟨⟨Z565,(R (R Z5500 u86 86) u124 124),Z565,Z565⟩,⟨Z1407,Z6857,Z1407,Z1407⟩,(R (R Z2484 u110 110) u128 128),Z3847⟩,⟨⟨Z896,(R (R Z5712 u93 93) u96 96),Z896,Z896⟩,⟨Z1678,(R Z7014 u122 122),Z1678,Z1678⟩,(R u118 (R u113 Z2713 113) 118),(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4796 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,(R (R Z5758 u96 96) u124 124),Z983,Z983⟩,⟨(R u107 Z1815 107),(R (R Z7186 u16 16) u122 122),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2835 u127 127)⟩,⟨⟨Z192,(R Z5016 u96 96),Z192,Z192⟩,⟨(R (R Z1121 u30 30) u54 54),Z6054,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z2049,Z7399,Z2049,Z2049⟩,Z3390⟩,⟨⟨Z384,(R (R Z5311 u124 124) u127 127),Z384,Z384⟩,⟨(R (R Z1251 u86 86) u96 96),(R Z6715 u16 16),(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,(R u107 Z2240 107),Z3652⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5585 u124 124) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1431,Z6911,Z1431,Z1431⟩,(R u113 Z2517 113),(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4864 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R Z5779 u96 96),Z1002,Z1002⟩,⟨Z1866,Z7231,Z1866,Z1866⟩,(R u49 Z2902 49)⟩,⟨⟨Z263,(R Z5046 u127 127),Z263,Z263⟩,⟨Z1165,(R Z6234 u16 16),Z1165,Z1165⟩,⟨Z2078,(R Z7432 u122 122),Z2078,Z2078⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R Z5412 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,(R Z6766 u16 16),Z1309,Z1309⟩,(R u107 Z2275 107),Z3713⟩,⟨⟨(R Z748 u16 16),(R Z5626 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1574,Z6935,Z1574,Z1574⟩,(R u118 (R u113 Z2555 113) 118),(R (R Z4544 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4900 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1026,(R Z5825 u124 124),Z1026,Z1026⟩,⟨Z1939,(R Z7304 u16 16),Z1939,Z1939⟩,Z3067⟩,⟨⟨Z329,(R (R Z5221 u86 86) u127 127),Z329,Z329⟩,⟨Z1188,Z6308,Z1188,Z1188⟩,⟨Z2101,(R Z7481 u122 122),Z2101,Z2101⟩,Z3521⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5470 u86 86) u96 96) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1381,Z6798,Z1381,Z1381⟩,(R u45 Z2334 45),Z3793⟩,⟨⟨(R Z828 u96 96),(R Z5664 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1592,Z6972,Z1592,Z1592⟩,Z2652,Z4636⟩⟩,⟨⟨⟨Z162,(R (R Z4965 u86 86) u127 127),Z162,Z162⟩,⟨Z1051,(R (R Z5861 u124 124) u127 127),Z1051,Z1051⟩,⟨(R Z1991 u110 110),(R Z7333 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u64 Z3283 64)⟩,⟨⟨Z354,(R Z5270 u96 96),Z354,Z354⟩,⟨Z1209,Z6422,Z1209,Z1209⟩,⟨(R u43 Z2211 43),Z7661,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3581⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5507 u86 86) u124 124) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1411,Z6864,Z1411,Z1411⟩,(R u49 Z2491 49),Z3858⟩,⟨⟨Z906,(R (R Z5722 u93 93) u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7029 u122 122),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2726 113),(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4812 u86 86) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5763 u96 96),Z989,Z989⟩,⟨Z1837,Z7192,Z1837,Z1837⟩,Z2847⟩,⟨⟨(R u1 Z200 1),Z5023,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1151,(R Z6094 u122 122),Z1151,Z1151⟩,⟨Z2055,Z7406,Z2055,Z2055⟩,Z3413⟩,⟨⟨Z393,(R (R Z5349 u90 90) u124 124),Z393,Z393⟩,⟨Z1260,Z6725,Z1260,Z1260⟩,(R u43 Z2245 43),Z3660⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R (R Z5605 u90 90) u93 93) u124 124),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1447,(R Z6917 u16 16),Z1447,Z1447⟩,(R u113 Z2521 113),(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4870,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R (R Z5785 u96 96) u127 127),Z1006,Z1006⟩,⟨Z1879,Z7251,Z1879,Z1879⟩,(R Z2968 u62 62)⟩,⟨⟨(R u78 Z284 78),(R Z5053 u127 127),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1176,(R Z6244 u16 16),Z1176,Z1176⟩,⟨Z2083,Z7445,Z2083,Z2083⟩,Z3493⟩,⟨⟨Z462,(R (R Z5428 u86 86) u124 124),Z462,Z462⟩,⟨Z1316,(R Z6773 u16 16),Z1316,Z1316⟩,(R u45 Z2299 45),Z3735⟩,⟨⟨Z773,(R Z5638 u90 90),Z773,Z773⟩,⟨Z1578,Z6941,Z1578,Z1578⟩,(R u49 Z2579 49),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4934 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R Z5832 u124 124),Z1032,Z1032⟩,⟨Z1965,(R Z7310 u16 16),Z1965,Z1965⟩,(R u45 Z3125 45)⟩,⟨⟨Z334,(R Z5235 u90 90),Z334,Z334⟩,⟨Z1192,Z6332,Z1192,Z1192⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7568,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3545⟩,⟨⟨(R u107 Z542 107),(R (R Z5480 u86 86) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1388,Z6823,Z1388,Z1388⟩,(R u45 (R u43 Z2395 43) 45),Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5686 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z6977,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,Z2673,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z167,(R Z4982 u90 90),Z167,Z167⟩,⟨Z1068,(R (R Z5870 u124 124) u127 127),Z1068,Z1068⟩,⟨Z2018,(R Z7340 u16 16),Z2018,Z2018⟩,Z3319⟩,⟨⟨Z360,(R (R Z5274 u96 96) u124 124),Z360,Z360⟩,⟨Z1216,(R Z6442 u122 122),Z1216,Z1216⟩,⟨(R u43 Z2223 43),(R Z7757 u122 122),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3594⟩,⟨⟨Z605,(R Z5542 u96 96),Z605,Z605⟩,⟨Z1415,(R Z6885 u16 16),Z1415,Z1415⟩,(R u49 Z2497 49),Z3866⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z5731 u93 93) u127 127),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1755,(R Z7058 u16 16),Z1755,Z1755⟩,(R u118 (R Z2783 u86 86) 118),Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4750 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z958,(R (R Z5747 u93 93) u124 124),Z958,Z958⟩,⟨Z1779,(R Z7176 u16 16),Z1779,Z1779⟩,Z2810⟩,⟨⟨Z184,(R Z4992 u96 96),Z184,Z184⟩,⟨(R (R Z1093 u86 86) u93 93),Z6036,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2035,(R Z7355 u16 16),Z2035,Z2035⟩,Z3328⟩,⟨⟨Z372,(R Z5291 u127 127),Z372,Z372⟩,⟨Z1224,Z6494,Z1224,Z1224⟩,⟨(R u107 Z2228 107),(R Z7806 u122 122),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3616⟩,⟨⟨Z613,(R (R Z5548 u96 96) u124 124),Z613,Z613⟩,⟨Z1424,Z6903,Z1424,Z1424⟩,(R u113 Z2508 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4856 u93 93) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z5770 u96 96),Z995,Z995⟩,⟨Z1850,Z7217,Z1850,Z1850⟩,(R u118 Z2869 118)⟩,⟨⟨(R u65 Z227 65),(R Z5033 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1156,Z6140,Z1156,Z1156⟩,⟨Z2061,Z7415,Z2061,Z2061⟩,Z3434⟩,⟨⟨Z402,(R Z5377 u96 96),Z402,Z402⟩,⟨Z1279,(R Z6748 u16 16),Z1279,Z1279⟩,(R u43 Z2250 43),Z3682⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z5611 u90 90) u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1477,(R Z6924 u16 16),Z1477,Z1477⟩,(R u49 Z2530 49),(R Z4276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4886 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,(R Z5806 u127 127),Z1017,Z1017⟩,⟨Z1888,(R Z7295 u16 16),Z1888,Z1888⟩,(R u43 Z3007 43)⟩,⟨⟨Z308,(R Z5207 u127 127),Z308,Z308⟩,⟨Z1181,(R Z6256 u16 16),Z1181,Z1181⟩,⟨Z2090,(R Z7451 u122 122),Z2090,Z2090⟩,Z3501⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5463 u86 86) u93 93) u127 127),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1327,Z6782,Z1327,Z1327⟩,(R u45 Z2311 45),Z3761⟩,⟨⟨(R u78 Z805 78),(R (R Z5647 u90 90) u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1584,Z6960,Z1584,Z1584⟩,Z2626,(R (R Z4578 u96 96) u124 124)⟩⟩,⟨⟨⟨Z146,Z4946,Z146,Z146⟩,⟨Z1038,(R Z5847 u124 124),Z1038,Z1038⟩,⟨(R u118 Z1972 118),(R Z7322 u16 16),(R u118 Z1972 118),(R u118 Z1972 118)⟩,(R u64 Z3270 64)⟩,⟨⟨Z344,(R Z5257 u127 127),Z344,Z344⟩,⟨Z1197,Z6372,Z1197,Z1197⟩,⟨Z2177,(R Z7595 u122 122),Z2177,Z2177⟩,Z3559⟩,⟨⟨(R u107 Z556 107),(R (R Z5493 u86 86) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1393,Z6840,Z1393,Z1393⟩,(R Z2457 u16 16),Z3830⟩,⟨⟨Z883,(R (R Z5709 u93 93) u96 96),Z883,Z883⟩,⟨(R u64 Z1634 64),Z6995,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R Z2680 u124 124),(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4783 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,(R Z5755 u96 96),Z967,Z967⟩,⟨(R u43 Z1789 43),(R Z7181 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2819⟩,⟨⟨Z188,(R Z5012 u96 96),Z188,Z188⟩,⟨Z1101,Z6044,Z1101,Z1101⟩,⟨Z2046,(R Z7378 u16 16),Z2046,Z2046⟩,Z3375⟩,⟨⟨Z380,(R Z5306 u127 127),Z380,Z380⟩,⟨Z1246,(R Z6624 u122 122),Z1246,Z1246⟩,(R u107 Z2233 107),Z3632⟩,⟨⟨Z617,(R Z5578 u124 124),Z617,Z617⟩,⟨Z1428,Z6907,Z1428,Z1428⟩,(R u113 Z2513 113),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4861 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R Z5775 u96 96),Z999,Z999⟩,⟨Z1859,Z7227,Z1859,Z1859⟩,(R u118 Z2882 118)⟩,⟨⟨(R u65 Z237 65),(R Z5041 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1161,Z6182,Z1161,Z1161⟩,⟨Z2068,Z7426,Z2068,Z2068⟩,Z3463⟩,⟨⟨Z406,Z5408,Z406,Z406⟩,⟨(R Z1304 u90 90),Z6758,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2270 107),Z3707⟩,⟨⟨Z724,(R (R (R Z5616 u90 90) u96 96) u127 127),Z724,Z724⟩,⟨(R Z1490 u30 30),(R Z6929 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2551 113),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4895 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,(R Z5813 u127 127),Z1022,Z1022⟩,⟨(R u109 Z1918 109),(R Z7300 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z323,(R Z5216 u86 86),Z323,Z323⟩,⟨Z1185,Z6302,Z1185,Z1185⟩,⟨Z2094,(R Z7466 u122 122),Z2094,Z2094⟩,Z3512⟩,⟨⟨(R u78 Z496 78),(R (R Z5467 u86 86) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1362,Z6788,Z1362,Z1362⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3767⟩,⟨⟨(R u78 Z814 78),(R Z5658 u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1588,Z6965,Z1588,Z1588⟩,Z2649,Z4608⟩⟩,⟨⟨⟨Z159,(R Z4959 u86 86),Z159,Z159⟩,⟨Z1042,(R Z5856 u127 127),Z1042,Z1042⟩,⟨(R u118 Z1981 118),(R Z7327 u16 16),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u64 Z3274 64)⟩,⟨⟨Z349,(R (R Z5267 u93 93) u127 127),Z349,Z349⟩,⟨Z1202,Z6410,Z1202,Z1202⟩,⟨(R Z2203 u110 110),Z7644,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3574⟩,⟨⟨Z579,(R (R Z5502 u86 86) u127 127),Z579,Z579⟩,⟨Z1408,Z6858,Z1408,Z1408⟩,(R (R Z2485 u110 110) u128 128),Z3848⟩,⟨⟨Z901,(R (R Z5713 u93 93) u96 96),Z901,Z901⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7016,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u118 (R u113 Z2714 113) 118),(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4800 u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R Z5760 u96 96) u127 127),Z985,Z985⟩,⟨(R u107 Z1819 107),Z7188,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2840⟩,⟨⟨Z193,(R Z5017 u96 96),Z193,Z193⟩,⟨Z1148,Z6056,Z1148,Z1148⟩,⟨Z2050,Z7400,Z2050,Z2050⟩,Z3392⟩,⟨⟨Z387,(R Z5327 u90 90),Z387,Z387⟩,⟨(R (R Z1253 u86 86) u96 96),Z6719,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,(R u107 Z2241 107),Z3653⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5588 u90 90) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,Z6912,Z1432,Z1432⟩,(R u113 Z2518 113),Z4108⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4865 u96 96) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z5780 u96 96) u124 124),Z1003,Z1003⟩,⟨Z1875,(R Z7236 u122 122),Z1875,Z1875⟩,(R u113 Z2934 113)⟩,⟨⟨Z270,(R Z5048 u124 124),Z270,Z270⟩,⟨Z1166,(R Z6236 u16 16),Z1166,Z1166⟩,⟨Z2079,Z7434,Z2079,Z2079⟩,Z3488⟩,⟨⟨(R u65 Z449 65),(R Z5414 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,(R Z6767 u16 16),Z1310,Z1310⟩,(R u107 Z2277 107),Z3715⟩,⟨⟨(R Z749 u16 16),(R (R Z5629 u90 90) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,Z6936,Z1575,Z1575⟩,(R u113 Z2558 113),(R (R Z4552 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4902 u124 124) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,(R Z5827 u127 127),Z1027,Z1027⟩,⟨Z1943,(R (R Z7305 u16 16) u122 122),Z1943,Z1943⟩,(R u64 Z3070 64)⟩,⟨⟨Z330,(R Z5224 u93 93),Z330,Z330⟩,⟨Z1189,Z6310,Z1189,Z1189⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7507,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3522⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5472 u86 86) u96 96) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,Z6800,Z1382,Z1382⟩,(R u45 (R u43 Z2383 43) 45),Z3794⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5667 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1615,Z6974,Z1615,Z1615⟩,Z2653,(R Z4640 u124 124)⟩⟩,⟨⟨⟨Z164,(R Z4976 u124 124),Z164,Z164⟩,⟨Z1063,(R Z5863 u124 124),Z1063,Z1063⟩,⟨Z1996,(R Z7335 u16 16),Z1996,Z1996⟩,(R u64 Z3284 64)⟩,⟨⟨Z356,(R Z5271 u96 96),Z356,Z356⟩,⟨Z1212,Z6426,Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R Z7665 u122 122),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3585⟩,⟨⟨Z589,(R (R Z5532 u93 93) u96 96),Z589,Z589⟩,⟨Z1412,Z6869,Z1412,Z1412⟩,(R u49 Z2493 49),Z3859⟩,⟨⟨Z907,(R (R Z5724 u93 93) u127 127),Z907,Z907⟩,⟨Z1731,(R Z7053 u16 16),Z1731,Z1731⟩,(R u126 (R u118 Z2762 118) 126),(R (R Z4726 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4828 u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z5764 u96 96),Z990,Z990⟩,⟨Z1840,Z7194,Z1840,Z1840⟩,(R u64 Z2849 64)⟩,⟨⟨(R u1 Z206 1),Z5024,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1152,(R Z6096 u122 122),Z1152,Z1152⟩,⟨Z2056,(R Z7409 u122 122),Z2056,Z2056⟩,Z3417⟩,⟨⟨Z394,(R Z5353 u96 96),Z394,Z394⟩,⟨Z1266,(R Z6729 u122 122),Z1266,Z1266⟩,(R u43 Z2246 43),Z3671⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5607 u90 90) u93 93) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z6919 u16 16),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,Z2522,Z4224⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4873 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R (R (R Z5787 u96 96) u124 124) u127 127),Z1008,Z1008⟩,⟨Z1884,(R Z7270 u122 122),Z1884,Z1884⟩,Z2970⟩,⟨⟨(R u78 Z288 78),(R (R Z5055 u124 124) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1177,(R Z6246 u16 16),Z1177,Z1177⟩,⟨Z2084,Z7446,Z2084,Z2084⟩,Z3495⟩,⟨⟨Z463,(R (R Z5430 u86 86) u127 127),Z463,Z463⟩,⟨Z1317,(R Z6774 u16 16),Z1317,Z1317⟩,(R u45 Z2300 45),Z3756⟩,⟨⟨Z774,(R (R Z5640 u90 90) u124 124),Z774,Z774⟩,⟨Z1579,(R Z6944 u122 122),Z1579,Z1579⟩,(R u49 Z2588 49),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4936 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1033,(R Z5834 u127 127),Z1033,Z1033⟩,⟨(R Z1966 u54 54),(R Z7315 u16 16),(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u64 Z3216 64)⟩,⟨⟨Z336,(R (R Z5244 u90 90) u124 124),Z336,Z336⟩,⟨Z1193,(R Z6342 u122 122),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7570,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3546⟩,⟨⟨(R u107 Z545 107),(R Z5484 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1389,Z6824,Z1389,Z1389⟩,(R u109 (R u107 Z2409 107) 109),Z3820⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5699 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1622 u93 93) u96 96) u127 127),(R Z6980 u122 122),(R (R (R Z1622 u93 93) u96 96) u127 127),(R (R (R Z1622 u93 93) u96 96) u127 127)⟩,(R Z2675 u124 124),Z4680⟩⟩,⟨⟨⟨Z172,(R Z4985 u90 90),Z172,Z172⟩,⟨Z1084,Z5978,Z1084,Z1084⟩,⟨Z2020,(R (R Z7341 u16 16) u122 122),Z2020,Z2020⟩,Z3320⟩,⟨⟨Z363,(R (R Z5276 u96 96) u127 127),Z363,Z363⟩,⟨Z1217,Z6464,Z1217,Z1217⟩,⟨(R u43 Z2224 43),Z7797,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3595⟩,⟨⟨Z607,(R Z5543 u96 96),Z607,Z607⟩,⟨Z1416,Z6889,Z1416,Z1416⟩,(R u49 Z2499 49),Z3868⟩,⟨⟨(R Z932 u86 86),(R (R Z5737 u93 93) u127 127),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1756,Z7072,Z1756,Z1756⟩,Z2787,Z4745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18233 ok18233)
