import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s35483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8560054952304818077732) (lf 57349)) (node (lf 1400875) (lf 6715326495137909162008) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 116553870213172) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1062924286097981448) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3490127) (lf 7231970444888118886438) (lf 900812293645844612)) (node (lf 133602945163411) (lf 8265060162915189489688) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297806) (lf 109959484866624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 8707709954294892953608) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671562903) (lf 3473791) (lf 8560145031993947045938) (lf 10671562903)) (node (lf 31339638497305) (lf 918821190502973470) (lf 31339638497305) (lf 31339638497305)) (node (lf 581655) (lf 1044957718224109576) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 828760191729549324) (lf 16443662515) (lf 16443662515))) (node (node (lf 794689) (lf 139648916504628) (lf 9445777905315035807806) (lf 794689)) (node (lf 12819325087) (lf 1008898683830009896) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 950373881993625642) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 9445561706144642564110) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3457325) (lf 7010591500505180471332) (lf 1335435)) (node (lf 33538124898317) (lf 756688308603781144) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 131949717749812) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 3440993) (lf 9445795906519405789222) (lf 5167489029)) (node (lf 64324987412501) (lf 6346436652957855711262) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1144030862041055296) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995278) (lf 8781695088973470040072) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094462601) (lf 107212585271320) (lf 9002857885863061717048) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 8265069173412979130398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 129756532932620) (lf 2023575) (lf 2023575)) (node (lf 7986798647) (lf 882808885621522444) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 9003074085033454960744) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 7822239236948668891180) (lf 8657575997) (lf 8657575997)) (node (lf 2089183) (lf 1098994319501459506) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 6936714443421567451156) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8707718976887310499876) (lf 11074084997)) (node (lf 130304812884133) (lf 927825091356950552) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 8265042165009354391606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145189) (lf 6567788562548890320904) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435940877) (lf 3309933) (lf 8560136020396645777450) (lf 5435940877)) (node (lf 34638441930803) (lf 8264916051025648255006) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353741) (lf 8855365009061525962828) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 738671705165299724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 1008895937332641822) (lf 9445804923614265196600) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 7379472340983537303592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777865) (lf 1004417076045676564) (lf 1777865) (lf 1777865)) (node (lf 17248985321) (lf 1071971067906097164) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282290311) (lf 10939760704) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 94566322012204) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 1062965523153518652) (lf 942187) (lf 942187)) (node (lf 17249067249) (lf 7010591491709087449108) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 9445795905419894161444) (lf 11208417415)) (node (lf 16040583311) (lf 8264979098121896673304) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 900822188377571386) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 6789203534629336137736) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3277173) (lf 9003074050948594499626) (lf 1220629)) (node (lf 135801968418983) (lf 819741997895434270) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 1144030862041382996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 1098968476816801804) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87421577519247) (lf 1008913530458210348) (lf 9445669817824467091516) (lf 87421577519247)) (node (lf 12685099180) (lf 837761893963087912) (lf 12685099180) (lf 12685099180)) (node (lf 1810635) (lf 1044957720103157796) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 8707601871202370748430) (lf 8523849851) (lf 8523849851))) (node (node (lf 11342766245) (lf 1144027565989544014) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 9371954890327439704108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1153049062921994344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 9445498667844487168036) (lf 548883)) (node (lf 90068884532266470469812234) (lf 7526983234382605828120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 139646432968756) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3473749) (lf 8781496947082539794470) (lf 1138699)) (node (lf 1089971177395601554) (lf 8265069170114444247064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523156041) (lf 1008918473160097856) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 8560145008904202862600) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159251) (lf 139648916504643) (lf 9002947954557074407474) (lf 12282159251)) (node (lf 101717107875993) (lf 1080950779504230430) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827033) (lf 116009482878988) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 1098976173398310924) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 927841589735833654) (lf 9445831948510564352062) (lf 352291)) (node (lf 17114325175) (lf 819749693805723692) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1071972721200316458) (lf 15101305045) (lf 15101305045)) (node (lf 70927023726655) (lf 8707709957593427836942) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 9002839860469435924516) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 7379472332187444281368) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 7600896327959819272246) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 6272631650169745866760) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5301854223) (lf 3162467) (lf 8707664936990316838954) (lf 5301854223)) (node (lf 31339638464533) (lf 756691603112132638) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 131949717749824) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 9445795890026731372552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828746454143238280) (lf 1144021517937393688) (lf 9002866893062316474424) (lf 828746454143238280)) (node (lf 103916399648939) (lf 8265096195010743402526) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 140752454680588) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 1071960072789655564) (lf 2023607) (lf 2023607))) (node (node (lf 1026915284316102818) (lf 112161125400640) (lf 9003083094431732973676) (lf 1026915284316102818)) (node (lf 1630403) (lf 7527109346167288709164) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 950362887816708152) (lf 141302345474257) (lf 141302345474257)) (node (lf 9408965512754617893054) (lf 8707601874500905631764) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3178813) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 1400975) (lf 1143997876691959832) (lf 1400975) (lf 1400975)) (node (lf 130306155323595) (lf 8855446061760190873654) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 7674593206973476683784) (lf 16175145161) (lf 16175145161))) (node (node (lf 106505) (lf 3244399) (lf 9445579735936314867754) (lf 106505)) (node (lf 65424767508519) (lf 819741997224329246) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080978823360118984) (lf 8855446073854818779212) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 1153002877057400844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 107212987924510) (lf 8707718990081450033212) (lf 12550627467)) (node (lf 68723839311931) (lf 8264916056523206393896) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 1004393987374891044) (lf 761931) (lf 761931)) (node (lf 16443449529) (lf 1153049056546455564) (lf 16443449529) (lf 16443449529))) (node (node (lf 1384489) (lf 954873083104755784) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 900814491796176940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 1153044112770859068) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 9445561709443177447444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751668233) (lf 3342661) (lf 6936741474914936373286) (lf 2751668233)) (node (lf 1974441) (lf 900803493190172696) (lf 1974441) (lf 1974441)) (node (lf 100949364644900102929465358) (lf 8855392020763685584954) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 6936804508817045258248) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 6936804531906789441586) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 7822239229252087496734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1144046255204171888) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 936839987327189004) (lf 16175177961) (lf 16175177961))) (node (node (lf 999903581552459918) (lf 10939269172) (lf 8781713131959281877052) (lf 999903581552459918)) (node (lf 69823350956091) (lf 918826688061112360) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 1153037514090479652) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 7674593210272011567118) (lf 17114816747) (lf 17114816747))) (node (node (lf 101716168335497) (lf 1080980469741125716) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 900819985864507444) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1153055659991761012) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7010510435711887654948) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 7231925407792333471780) (lf 1204357)) (node (lf 15772000427) (lf 8855148807692109463576) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 927853678659469364) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 6936615357632695353352) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3424599) (lf 8560226090190170095654) (lf 10403045515)) (node (lf 31339638579237) (lf 8855392002071987912728) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 954876376337989696) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 7674728314962298044424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 878301993096364056) (lf 9003083062545895768114) (lf 6715326495144419672198)) (node (lf 101717040758936) (lf 8265042151815214858270) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728711) (lf 116010422517772) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798452) (lf 882806686598234124) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 9445831951809099235396) (lf 1400995)) (node (lf 35738356260921) (lf 927836086473228332) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810645) (lf 950360688390766642) (lf 1810645) (lf 1810645)) (node (lf 115457138711701987074490430) (lf 8560145012202737745934) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 7674692301558441803812) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 8855211858086892765208) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8634004080183119200394) (lf 918834384642506806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 7010501413119470108680) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3178857) (lf 7231952432688632627242) (lf 13892706443)) (node (lf 64325524299813) (lf 9371702681051725103134) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 8265060189303468556360) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 765690004797243404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972878684850667656) (lf 878301993499017246) (lf 8707800052675719594040) (lf 972878684850667656)) (node (lf 105015911276715) (lf 1008893186271871006) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 1004406080526581774) (lf 5973286937) (lf 5973286937)) (node (lf 17114783927) (lf 1044939574134423564) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 116561319460928) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 837764097012875308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 1004417078461595704) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841345) (lf 6789203541226405904404) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3244351) (lf 8781587017975575740452) (lf 2617319431)) (node (lf 1958055) (lf 7527091320773662916632) (lf 1958055) (lf 1958055)) (node (lf 130306960662733) (lf 918836583665762362) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 9445480638052814864392) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3408241) (lf 9445615764733333897258) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 918821190502875166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 1144026463994871884) (lf 696403) (lf 696403)) (node (lf 70926084186193) (lf 828752495148040204) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14765211796) (lf 94568939159596) (lf 7674728343549600366652) (lf 14765211796)) (node (lf 35738221977645) (lf 92363272126504) (lf 35738221977645) (lf 35738221977645)) (node (lf 1007699) (lf 1004400584444756004) (lf 1007699) (lf 1007699)) (node (lf 15638143161) (lf 1153052355081388044) (lf 15638143161) (lf 15638143161))) (node (node (lf 31338833174537) (lf 1008918477656555596) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 950373883738456132) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8781505944386189901844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370119) (lf 3490121) (lf 8560090982201348735014) (lf 110511187370119)) (node (lf 32439284441139) (lf 1008889885857677336) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 9371954898024021098554) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 8560117987306438590472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295441557) (lf 3441021) (lf 9002839868166017318962) (lf 14295441557)) (node (lf 35737953558581) (lf 9371765731446508404766) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 950352988990685192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952553) (lf 846770192460890124) (lf 17248952553) (lf 17248952553))) (node (node (lf 4362330137) (lf 113260637044788) (lf 9445831947411052724284) (lf 4362330137)) (node (lf 34638576148511) (lf 1080956277062369320) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1044957720237375526) (lf 1728667) (lf 1728667)) (node (lf 1144052310303654074) (lf 7674611224670521081870) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716168319113) (lf 123158389555296) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 102258876825652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 765686706262343688) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8781397866791225835556) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 8781451909986754379812) (lf 1204359)) (node (lf 1417261) (lf 756688303771942936) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 113258019799092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8559928836122088685576) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820593553129611) (lf 3490139) (lf 9445669805729839185958) (lf 909820593553129611)) (node (lf 33538661834773) (lf 9371954879332323426328) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223439) (lf 1144027563506122816) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929871) (lf 8781587002582412951560) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3825410057) (lf 927848735823216664) (lf 7674692312553558081592) (lf 3825410057)) (node (lf 33539064487979) (lf 8265060166213724373022) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 116011227922444) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 1071957873766367244) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894308389) (lf 102265520652346) (lf 9003074071839315427408) (lf 55528894308389)) (node (lf 70922862583865) (lf 94566321913900) (lf 70922862583865) (lf 70922862583865)) (node (lf 1040479) (lf 1004407182454145074) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 9445669792535699652622) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9002857874867945439268) (lf 2483200005)) (node (lf 130303739125925) (lf 837753097467363352) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 1080963973643763766) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 8707601867903835865096) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892837519) (lf 3342697) (lf 9445561721537805353002) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 7379472335485979164702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595529) (lf 1008916276016054344) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 936826793187459084) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 107212987432990) (lf 9445777902016500924472) (lf 1302683)) (node (lf 9224227824150620029098) (lf 1144001175227432990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 950352989795991572) (lf 14564368537) (lf 14564368537)) (node (lf 16577896633) (lf 1062957271447273484) (lf 16577896633) (lf 16577896633))) (node (node (lf 88859811120682653817520134) (lf 123158389325888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 927836086473326636) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1099000916973879352) (lf 876645) (lf 876645)) (node (lf 70926889525345) (lf 8707664924895688933396) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 8781695104366632828964) (lf 11208302727)) (node (lf 16040419495) (lf 819738703387082776) (lf 16040419495) (lf 16040419495)) (node (lf 1062963875027697860) (lf 1080966172667019322) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3506545) (lf 9445669807928862441514) (lf 12013707411)) (node (lf 135802102669491) (lf 1080950779504132126) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 8855446078252865290324) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 936838887815544844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765490324) (lf 900814494413422636) (lf 8560226102284798001212) (lf 14765490324)) (node (lf 11658630518499585720364) (lf 1144006672784982056) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1007643) (lf 1004406082002976804) (lf 1007643) (lf 1007643)) (node (lf 1108019664322756792) (lf 6567779558648170446862) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57728185999397) (lf 1008919577168183374) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 8855392013067104190508) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1044951125986181200) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 9445669795834234535956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3490125) (lf 7674674288259443916838) (lf 110512261111941)) (node (lf 92487031301390908245950482) (lf 7527172385566955733016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 927851479636181056) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 9445561702846107680776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3359103) (lf 8707709977384637136946) (lf 1237015)) (node (lf 35737953558553) (lf 8855274911780210950174) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 936823494854443016) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 1062942977795899404) (lf 1990771) (lf 1990771))) (node (node (lf 6510092319) (lf 123158389325876) (lf 8707800055974254477374) (lf 6510092319)) (node (lf 11732696719620923932726) (lf 7822338313941447966760) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 9224371956932425629850) (lf 950362886877184042) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329366077) (lf 9002812826777043746830) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637881001) (lf 131954482577520) (lf 15637881001) (lf 15637881001)) (node (lf 99135754527527676485861384) (lf 102262903357492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 855758700151930888) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 6936741473815424745508) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8707628904894762926116) (lf 155653)) (node (lf 10994520700901422022666) (lf 6862900447727854010392) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147913) (lf 123151745286196) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1071931485486940168) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 7674692302657953431590) (lf 7379454317793297612932)) (node (lf 133603213598867) (lf 8855355973274968883224) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125265038) (lf 1144024264971190336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 9002857859474782650376) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893319) (lf 3506559) (lf 8707718984583891894322) (lf 10268893319)) (node (lf 35737953443865) (lf 927828389891932190) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 1153037512211431432) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 846774590507466764) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 837769597188259894) (lf 9003074061943710777406) (lf 1335331)) (node (lf 17114325179) (lf 9371954888128416448552) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1044951123436044330) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 7231970431693979353102) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3162419) (lf 7674674287159932289060) (lf 1597579)) (node (lf 59927477723179) (lf 774702702281457688) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 139646433460276) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8707529810309797806088) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167751181) (lf 3473761) (lf 9445831935316424818726) (lf 5167751181)) (node (lf 33538930286629) (lf 756691602306826270) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192781) (lf 1080987063388209216) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573198) (lf 9445777875628221857800) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 101715094446217) (lf 1143997876691820568) (lf 9445579743632896262200) (lf 101715094446217)) (node (lf 105016045559987) (lf 8855364983772758523934) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 129757338238988) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023667) (lf 936852081955274764) (lf 2023667) (lf 2023667))) (node (node (lf 88255274414891845003001860) (lf 1144016570873266234) (lf 9445795942803289505896) (lf 88255274414891845003001860)) (node (lf 11806492703664705601592) (lf 8264961094718503436332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826975) (lf 1099000916571226162) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 7010501419716539875348) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 8781505953182282924068) (lf 13221568645)) (node (lf 1062952877763674276) (lf 1008889885857579032) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 900819989354315830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 6789149491433807593480) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 122889) (lf 3342701) (lf 8707709972986590625834) (lf 122889)) (node (lf 31339772796967) (lf 8855211861385427648542) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 8265096220299510841420) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202605) (lf 828743699054886924) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 9445831945212029468728) (lf 10671579275)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1044951121959649300) (lf 14564270233) (lf 14564270233)) (node (lf 17248985273) (lf 1098992666072973324) (lf 17248985273) (lf 17248985273))) (node (node (lf 15503646887) (lf 13087244352) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 1144008871808335916) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1062972120223285308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067233) (lf 7674674278363839266836) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 9445804912619148918820) (lf 13356032135)) (node (lf 1071961176328683662) (lf 8855274908481676066840) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028331806735) (lf 8265060181606887161914) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 7674647250169005228040) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 3252619) (lf 9445795908718429044778) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1080987064193646688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952559) (lf 1153011673150554124) (lf 17248952559) (lf 17248952559))) (node (node (lf 105014031999119) (lf 94568939749420) (lf 8707908141265799938108) (lf 105014031999119)) (node (lf 1564735) (lf 837761897989619752) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1062972118612672548) (lf 2056413) (lf 2056413)) (node (lf 8389615675) (lf 9002749776382260445198) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416524455) (lf 1144027568137027662) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1080958476891324460) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1071986467847127148) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 6567788577942053109796) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 6789203550022498926628) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 7600770210677578252312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 1008916274136809524) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 6124958618387998687240) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3490133) (lf 9445579733737291612198) (lf 1006739467)) (node (lf 1089973376418857106) (lf 927825094444171288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 1080976068271767616) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 8707718961494147710984) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546503) (lf 734173610880778264) (lf 9445669812326908952626) (lf 10671546503)) (node (lf 12416639145) (lf 86869740617758) (lf 12416639145) (lf 12416639145)) (node (lf 1777863) (lf 122606552645644) (lf 1777863) (lf 1777863)) (node (lf 68727329415221) (lf 1153019369732063244) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 927848737836482614) (lf 9002947964452679057476) (lf 417827)) (node (lf 140200551833759) (lf 837764092583641132) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 1098994318964588586) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634747998) (lf 8781496933888400261134) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1089541) (lf 3375413) (lf 9445561718239270469668) (lf 1089541)) (node (lf 59926403915789) (lf 7527046284777389129752) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 8264979114614571089974) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 6567779555349635563528) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593097067773902854) (lf 3195235) (lf 9002812842170206535722) (lf 9961593097067773902854)) (node (lf 64325255864357) (lf 7822176178857304195102) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1144046255204073536) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 9445831918823750402056) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972861642219094152) (lf 89620801290270) (lf 9445588750832151019576) (lf 972861642219094152)) (node (lf 103916399648923) (lf 8855392005370522796062) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 1004392886386851854) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 1098981670956531724) (lf 17114783987) (lf 17114783987))) (node (node (lf 8412490009117514285188) (lf 112163272884288) (lf 9445804952201567518828) (lf 8412490009117514285188)) (node (lf 1663171) (lf 7600896322462261133356) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 1004407182856798264) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105473) (lf 9002749779680795328532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 882795696851320965) (lf 3244349) (lf 9445615761434799013924) (lf 882795696851320965)) (node (lf 1958059) (lf 6863008534118911098904) (lf 1958059) (lf 1958059)) (node (lf 130305886871749) (lf 1008906380411404342) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145129) (lf 8560036922513145774088) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435924489) (lf 3285391) (lf 8707718980185845383210) (lf 5435924489)) (node (lf 34638307680295) (lf 837756396002246686) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670284) (lf 1008918475039309900) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084202577) (lf 747687700647411724) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12684845205) (lf 1144003926154002462) (lf 8781505966376422457404) (lf 12684845205)) (node (lf 33539064504365) (lf 8855211866882985787432) (lf 33539064504365) (lf 33539064504365)) (node (lf 1007709) (lf 950352990869733412) (lf 1007709) (lf 1007709)) (node (lf 17248887001) (lf 1071986461069115404) (lf 17248887001) (lf 17248887001))) (node (node (lf 31338833174565) (lf 927853686511222860) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 950367286265937982) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 8707709960891962720276) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899151881) (lf 3375433) (lf 8560054953404329705510) (lf 4899151881)) (node (lf 16174653609) (lf 918817891968090136) (lf 16174653609) (lf 16174653609)) (node (lf 100949364644900102929432590) (lf 954865383906115642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 7010591485112017682440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876947) (lf 3375485) (lf 7010591508201761865778) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 950340894362599432) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 1153012772662198284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552427150) (lf 13086752820) (lf 9003074060844199149628) (lf 999903581552427150)) (node (lf 35738356211743) (lf 927833887450071080) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1153044111160246308) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 6789167509130851991566) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416524453) (lf 1080987066810892384) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745221) (lf 918834384642424884) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 639585914816921608) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 7674593222366639472676) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 7674647265562168016932) (lf 1335429)) (node (lf 12550758539) (lf 711652312329994264) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035209) (lf 954875276826345524) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 7010402333927667777544) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3490135) (lf 8707800042780114944038) (lf 13624270987)) (node (lf 31339638579221) (lf 9371900836136794882072) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434569) (lf 1008919572671742016) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994217999302828) (lf 9445615746041636225032) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1253401) (lf 89620398735384) (lf 9445831941913494585394) (lf 1253401)) (node (lf 1531963) (lf 8855337962174994251806) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 116010825220108) (lf 2023635) (lf 2023635)) (node (lf 13724904574675183108148) (lf 936849882931986444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 8707908152260916215888) (lf 1466531)) (node (lf 4362592317) (lf 954857684640104492) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 1004403883919212594) (lf 1810637) (lf 1810637)) (node (lf 115457101795695841518534718) (lf 8560226076996030562318) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 8560136017098110894116) (lf 1409392645)) (node (lf 11611234469) (lf 774702707113295896) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 927841584031465526) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 7231862342004387381256) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480967) (lf 3211625) (lf 8560118005998136262698) (lf 10671480967)) (node (lf 64325524299797) (lf 774706000816341022) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573325) (lf 8855355999663247949896) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114734831) (lf 828740400519954444) (lf 17114734831) (lf 17114734831))) (node (node (lf 972878684850651272) (lf 837759151492251678) (lf 9002947957855609290808) (lf 972878684850651272)) (node (lf 102816351084699) (lf 9371954882630858309662) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 950363984509779982) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 1062953972912341004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10846928731713944436742) (lf 123151745286179) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115941660810297348) (lf 9371783753541599313964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1044951124375568440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023743073) (lf 6936777493816350752788) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9002947946860493013028) (lf 2617368583)) (node (lf 1564815) (lf 7600878297068635340824) (lf 1564815) (lf 1564815)) (node (lf 130306960629957) (lf 927843783054721082) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 6789167505832317108232) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3441009) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 105015777091763) (lf 927828389891833886) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 8855446074954330406990) (lf 1745107) (lf 1745107)) (node (lf 13577380161132323242064) (lf 846766893925957644) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 120958896783508) (lf 819749701120606252) (lf 8560172059089269456956) (lf 120958896783508)) (node (lf 68723839311925) (lf 900812289283096616) (lf 68723839311925) (lf 68723839311925)) (node (lf 679963) (lf 950360687451242532) (lf 679963) (lf 679963)) (node (lf 1153056760913527000) (lf 1153055653616320524) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57728185999399) (lf 1008918479804039244) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 918828890305691692) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9002866873271107174420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3375437) (lf 9002812839971183280166) (lf 110512261111943)) (node (lf 63225610018867) (lf 1080947480969347096) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967751) (lf 1080966173472718906) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722466349) (lf 8707691939896383438856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 3473789) (lf 9445561725935851864114) (lf 117108257235077)) (node (lf 31339772813353) (lf 837756396404949022) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 950357387037261832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 855777391849848844) (lf 16175145169) (lf 16175145169))) (node (node (lf 6509813785) (lf 113262784528436) (lf 8781532989073698357310) (lf 6509813785)) (node (lf 69823216705591) (lf 92367298756648) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1062965521677123622) (lf 2056395) (lf 2056395)) (node (lf 70926889558125) (lf 8707628892800135020558) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 128105521160357) (lf 1144037461594194016) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 900822184887795764) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 801715503818178568) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9445480653445977653284) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 9002812838871671652388) (lf 1335431)) (node (lf 33538124898341) (lf 6715371531134182948888) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 1080987063388209204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 8707502788712033533960) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005387) (lf 3318163) (lf 8707908129171172032550) (lf 3020005387)) (node (lf 64325524299827) (lf 1080947481775046680) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965263) (lf 1008922871206674496) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 9002947931467330224136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252196339615170568) (lf 1008895936929988632) (lf 8560136028093227171896) (lf 84628054252196339615170568)) (node (lf 34638576115755) (lf 8855355976573503766558) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 122608297689100) (lf 1826967) (lf 1826967)) (node (lf 134706416615636) (lf 1098979471933243404) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 55528894341157) (lf 107214866481210) (lf 9445795929609149972560) (lf 55528894341157)) (node (lf 8657575999) (lf 1144008871808237612) (lf 8657575999) (lf 8657575999)) (node (lf 778271) (lf 950367285460631602) (lf 778271) (lf 778271)) (node (lf 141304358953151) (lf 9445795893325266255886) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 9445579732637779984420) (lf 4630683653)) (node (lf 12684992677) (lf 83567179104280) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162573) (lf 100063880151094) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 8781388844198808289288) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3178861) (lf 7010609518202224869418) (lf 927828394254614662)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353743) (lf 9371954905720602493000) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 1062927584632881164) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269907) (lf 918841536971112478) (lf 8781713129760258621496) (lf 1269907)) (node (lf 9224227824150620029082) (lf 774711498374479912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272265) (lf 950360686377500692) (lf 15101272265) (lf 15101272265)) (node (lf 17249001705) (lf 1153029265336860684) (lf 17249001705) (lf 17249001705))) (node (node (lf 10847144912192639614982) (lf 131952334995520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 954857684640202796) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1153044112502423608) (lf 942181) (lf 942181)) (node (lf 70926889525313) (lf 9002812830075578630164) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 9445777891021384646692) (lf 13355786375)) (node (lf 16040419471) (lf 9371765728147973521432) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472298815690) (lf 102262903406650) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846266603) (lf 8560054936911655288840) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3178869) (lf 8707908131370195288106) (lf 12013723795)) (node (lf 105015777091735) (lf 86869740519454) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1008922873085821012) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1044925280483049484) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 900827139401121836) (lf 8707800054874742849596) (lf 1302559)) (node (lf 95509714830349899919687724) (lf 819747495453573160) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 104576584825608356753915930) (lf 1004407181514620964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760108089528) (lf 6936714440123032567822) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 57727112224777) (lf 1008919579315667022) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 9371900847131911159852) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1062965524495695952) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 8560118003799113007142) (lf 110512261243017)) (node (lf 92487031319405306755432466) (lf 8265042148516679974936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 954873077803057216) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824868412175078228012) (lf 7231970428395444469768) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691192343) (lf 3383707) (lf 9002857882564526833714) (lf 3691192343)) (node (lf 31339772715033) (lf 837756400431480862) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 950373879711924232) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 1071950177184858124) (lf 8255348851) (lf 8255348851))) (node (node (lf 532505) (lf 131952334995508) (lf 8781587032269226901566) (lf 532505)) (node (lf 12819325111) (lf 8265060171711282511912) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 1004406082405629994) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 6936804512115580141582) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15637749897) (lf 6198817661073102192664) (lf 15637749897) (lf 15637749897)) (node (lf 114912455614661) (lf 109955995140148) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 882780298318807048) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 7010528450110397169700) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 8781415881189735350308) (lf 90119)) (node (lf 10994736881380184383522) (lf 711652308303462424) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119311039013061) (lf 131948912050228) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1098953083653816328) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652502150) (lf 3391829) (lf 8560136018197622521894) (lf 900812294652502150)) (node (lf 837769598262853778) (lf 918817895189413912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092016033906830) (lf 927853678659469376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 9445579717244617195528) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282175639) (lf 3539327) (lf 9002866889763781591090) (lf 12282175639)) (node (lf 11511056563710617616424) (lf 954849988058808350) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 103367511432038938879508502) (lf 1153044109281198088) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 936846584397053964) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 100066497396790) (lf 9445795919713545322558) (lf 303139)) (node (lf 140200551866527) (lf 1080956277868068904) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 1062965521945559082) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 7674692289463813898254) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3195187) (lf 8560118002699601379364) (lf 1335443)) (node (lf 59926403964941) (lf 6715389545532692463640) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 837769590544482358) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 9445399573259522048008) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 6789203553321033809962) (lf 9887797121270128132100)) (node (lf 33538930286613) (lf 6715371534432717832222) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510223437) (lf 123153624596544) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541540430) (lf 8781713103371979554824) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 119307280490633) (lf 1144003925751349272) (lf 8560145035292481929272) (lf 119307280490633)) (node (lf 105016045559979) (lf 927828392979054622) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 134154579509260) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 1044938474622779404) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414894044026257412) (lf 1144021520219095098) (lf 9003083092232709718120) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1153037515030003762) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 7231862348601457147924) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 9002866882067200196644) (lf 11074183301)) (node (lf 1400999) (lf 1080947480969248792) (lf 1400999) (lf 1400999)) (node (lf 100344827939109294114897932) (lf 7822338321638029361206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 6936723444023752441864) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435940873) (lf 3162479) (lf 8781496949281563050026) (lf 5435940873)) (node (lf 34638441930791) (lf 774706005648179230) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966728) (lf 954875279510765644) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 846758097832804364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 1080971123556745246) (lf 7674701321951836094524) (lf 12550660251)) (node (lf 35738222026805) (lf 7600833269868454576168) (lf 35738222026805) (lf 35738222026805)) (node (lf 1777817) (lf 1062965520469164052) (lf 1777817) (lf 1777817)) (node (lf 16443580633) (lf 1153035862406725644) (lf 16443580633) (lf 16443580633))) (node (node (lf 15503515783) (lf 139648916504640) (lf 15503515783) (lf 15503515783)) (node (lf 117111747289221) (lf 7600959372857044434988) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1098994320172548156) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 8707691946493453205524) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 9445831934216913190948) (lf 7305658333200028598407)) (node (lf 1417385) (lf 837753101896597528) (lf 1417385) (lf 1417385)) (node (lf 100949364644900102929465414) (lf 918836586887086138) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3449251) (lf 9445804915917683802154) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 9372026976508780085344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194321) (lf 828753594659684364) (lf 16175194321) (lf 16175194321))) (node (node (lf 999886538786652302) (lf 107213927448620) (lf 8781695117560772362300) (lf 999886538786652302)) (node (lf 35738356244535) (lf 9371783751342576058408) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1098994318561935396) (lf 1810587) (lf 1810587)) (node (lf 8523833403) (lf 9445471634152094990350) (lf 8523833403) (lf 8523833403))) (node (node (lf 11342766217) (lf 1008922875703066708) (lf 11342766217) (lf 11342766217)) (node (lf 57729259987013) (lf 1144008871808827436) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1099008065611399276) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 6789149506826970382372) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 6936777502612443775012) (lf 1106053)) (node (lf 12550774955) (lf 7822131139562495524888) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 109959484866612) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 6272532570977943535624) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3539285) (lf 8560145025396877279270) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9371873814539030609944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 112158508154944) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 8781505937789120135176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282224791) (lf 878288798956634136) (lf 9003074055346641010738) (lf 12282224791)) (node (lf 12416639129) (lf 1144001175226941470) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 116009885581324) (lf 2023641) (lf 2023641)) (node (lf 68727329300533) (lf 846777889042399244) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 954863187500105782) (lf 9445669822222513602628) (lf 1351843)) (node (lf 17114325151) (lf 94562295382060) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 1153037514493132842) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186634616894) (lf 9445579720543152078862) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3391797) (lf 7010609514903689986084) (lf 872488965)) (node (lf 59927477723149) (lf 7600833261072361553944) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 9371783759039157452854) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040712) (lf 6789140484234552836104) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480971) (lf 3228003) (lf 9445534699940041080874) (lf 10671480971)) (node (lf 64325255864341) (lf 8264898036627138740254) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965257) (lf 139646433460288) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058063) (lf 738668406630367244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878684850667668) (lf 107212987334686) (lf 8707746009480191049784) (lf 972878684850667668)) (node (lf 138001394393267) (lf 9371900839435329765406) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 950352989393338382) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 1153024867290284044) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026913085091496068) (lf 113260637044800) (lf 9445831973799331790956) (lf 1026913085091496068)) (node (lf 1613893) (lf 8264979109117012951084) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 950367285863284792) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023841393) (lf 9445471637450629873684) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3277117) (lf 8560226089090658467876) (lf 1105927)) (node (lf 1564839) (lf 819738699360550936) (lf 1564839) (lf 1564839)) (node (lf 121510062301381) (lf 9371954895824997842998) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638012073) (lf 8707610875103090622472) (lf 15638012073) (lf 15638012073))) (node (node (lf 663565) (lf 3342703) (lf 9445588743135569625130) (lf 663565)) (node (lf 93694038668630720082395158) (lf 86865713987614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898670280) (lf 9371954907919625748556) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186217) (lf 765702099425329164) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14832607381) (lf 1144021518340046878) (lf 9002866895261339729980) (lf 14832607381)) (node (lf 68723570860085) (lf 774711503206318120) (lf 68723570860085) (lf 68723570860085)) (node (lf 761883) (lf 1004396186398179364) (lf 761883) (lf 761883)) (node (lf 17248886969) (lf 1099008059235991564) (lf 17248886969) (lf 17248886969))) (node (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 7600977387255553949740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1062965523287736382) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002857866071852417044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899282953) (lf 3408201) (lf 9445498668943998795814) (lf 4899282953)) (node (lf 16107536552) (lf 927825091357048856) (lf 16107536552) (lf 16107536552)) (node (lf 114912858300615) (lf 8855446063959214129210) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 7231952413996934955016) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 3391869) (lf 7674674294856513683506) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1004392885984198664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952557) (lf 801734195516096524) (lf 17248952557) (lf 17248952557))) (node (node (lf 8191210140077751713934) (lf 109962102112308) (lf 9445795918614033694780) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 954855485616947240) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 950352991003951142) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 6936741461720796839950) (lf 16846315707) (lf 16846315707))) (node (node (lf 11342749833) (lf 1080987068958376032) (lf 11342749833) (lf 11342749833)) (node (lf 57729259970569) (lf 1008906378532012084) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 738665108095467528) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 8560090981101837107236) (lf 1597573)) (node (lf 15772115115) (lf 9371657641756916432920) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906121) (lf 1080976068271767604) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 7231763262812585050120) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3359067) (lf 8781587019075087368230) (lf 11476885643)) (node (lf 64325255864371) (lf 8855446045267516456984) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 1080977167783411776) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 107212584779800) (lf 7010609525898806263864) (lf 1677893641)) (node (lf 34638710399027) (lf 9371846796239801221150) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 116011093688332) (lf 1728663) (lf 1728663)) (node (lf 13724936101521842143284) (lf 1044936275599491084) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1351717) (lf 1080971125167358006) (lf 9003056057440805912656) (lf 1351717)) (node (lf 70922862583869) (lf 1008900880973856812) (lf 70922862583869) (lf 70922862583869)) (node (lf 794719) (lf 950362887414054962) (lf 794719) (lf 794719)) (node (lf 141304358985975) (lf 8707800029585975410702) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8707709969688055742500) (lf 2483134469)) (node (lf 12684992683) (lf 9371720692151699734552) (lf 12684992683) (lf 12684992683)) (node (lf 59928551710789) (lf 954863182198341686) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960348811304) (lf 7674584199774221926408) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124955783) (lf 3228009) (lf 8707691958588081111082) (lf 113810124955783)) (node (lf 64324987297813) (lf 6715389548831227346974) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 8265096218100487585864) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 846754799297871884) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959676955) (lf 878304192522305566) (lf 9445669815625443835960) (lf 3959676955)) (node (lf 138001260109995) (lf 1080950780309930014) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 1062965520066510862) (lf 14564368585) (lf 14564368585)) (node (lf 17249001717) (lf 1071961172301299724) (lf 17249001717) (lf 17249001717))) (node (node (lf 10847144912192706764834) (lf 123156241842240) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681115943859833552900) (lf 900814488306450476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564909264) (lf 1062965522885083192) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023743041) (lf 7010564470111323176980) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9445669804630327558180) (lf 9597689991)) (node (lf 1958079) (lf 8264961083723387158552) (lf 1958079) (lf 1958079)) (node (lf 8707854109071898132676) (lf 954865381221597242) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 6936741458422261956616) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3457393) (lf 8707800044979138199594) (lf 10134659219)) (node (lf 101717107957927) (lf 954849988058710046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1008919574550937678) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323209296) (lf 855774093314916364) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14765490330) (lf 94568939257900) (lf 8707746011679214305340) (lf 14765490330)) (node (lf 68723839311917) (lf 927833887449972776) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007691) (lf 1004403882979688484) (lf 1007691) (lf 1007691)) (node (lf 1153056760913526968) (lf 9445399576558056931342) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 57727112241161) (lf 954876381639639118) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 9371864818334892130348) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 1098994320709419076) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9445588731040941719572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325701) (lf 3391821) (lf 9445534697741017825318) (lf 92919001325701)) (node (lf 92484965266054652776169490) (lf 83571205734424) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858267791) (lf 9372026955618059157562) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 8781478916191355863048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408773) (lf 3506557) (lf 7010609522600271380530) (lf 14295408773)) (node (lf 31339772813337) (lf 7822257243650597011486) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 950360685572194312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952529) (lf 936842186350477324) (lf 17248952529) (lf 17248952529))) (node (node (lf 532511) (lf 116559171977268) (lf 9445615775728450175038) (lf 532511)) (node (lf 69823216705567) (lf 1144006672785080360) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 950357389318963242) (lf 1663131) (lf 1663131)) (node (lf 70926889558077) (lf 9002776797980024717326) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 128104447385737) (lf 1144037463741677664) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754491495030974873608) (lf 927843783054671924) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 828737101985054728) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 6567806592340562624548) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 9445534696641506197540) (lf 1597575)) (node (lf 24741897609229) (lf 756688304577249304) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 123153624596532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 9445372551661757775880) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489035) (lf 3375457) (lf 8781695105466144456742) (lf 5167489035)) (node (lf 29140480991253) (lf 9372026936926361485336) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 1080980466318344256) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 9445669789237164769288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 8707709980683172020280) (lf 84122774184073)) (node (lf 94902964506261946789871642) (lf 918821193724297246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 116011630624780) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 1153022668266995724) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 927848738104918074) (lf 9445804936808404729936) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 819749694476828716) (lf 4362575929) (lf 4362575929)) (node (lf 1843423) (lf 1044951123972915250) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 6567779561946705330196) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 7674701308757696561188) (lf 4630814725)) (node (lf 15906218149) (lf 900803493190074392) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1144014369366474806) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 9445471630853560107016) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739465) (lf 3195245) (lf 7231970447087142141994) (lf 1006739465)) (node (lf 93091568025198314593222676) (lf 7600833264370896437278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 1144024264971616328) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 1071934784021839884) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 927848736225869854) (lf 9003074058645175894072) (lf 1269899)) (node (lf 9224227824150619963546) (lf 6715389554328785485864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843417) (lf 950363984912433172) (lf 1843417) (lf 1843417)) (node (lf 17249001657) (lf 1044949469739221004) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282306727) (lf 131948912074816) (lf 12282306727) (lf 12282306727)) (node (lf 125908377215173) (lf 1008900880973955116) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 950367286131720252) (lf 876647) (lf 876647)) (node (lf 70926889394241) (lf 9445534687845413175316) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8781713118765142343716) (lf 10134610055)) (node (lf 12819161231) (lf 837753097870065688) (lf 12819161231) (lf 12819161231)) (node (lf 1062970472097464516) (lf 1144016568389730362) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 3195253) (lf 9445777894319919530026) (lf 12013756563)) (node (lf 105015642841239) (lf 1144001175226843166) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 9371954912317672259668) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1062939679260966924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228112399) (lf 927848737165393964) (lf 8781587031169715273788) (lf 4228112399)) (node (lf 11658900734477227950124) (lf 8264961092519480180776) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1827037) (lf 950373881590972452) (lf 1827037) (lf 1827037)) (node (lf 1153055660596461752) (lf 7010501416418004992014) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 57728185999369) (lf 1080977173353726030) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 8855446056262632734764) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 1153044114113036368) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 9445795896623801139220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309476966532) (lf 3440975) (lf 8707691956389057855526) (lf 756688309476966532)) (node (lf 102816619585683) (lf 9371846792941266337816) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 1008916274136809536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 7674692286165279014920) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 3408255) (lf 9445579740334361378866) (lf 3691241495)) (node (lf 35737953542185) (lf 9371783745845017919518) (lf 35737953542185) (lf 35737953542185)) (node (lf 680007) (lf 936823495659749384) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1098971775351734284) (lf 7852679219) (lf 7852679219))) (node (node (lf 794649) (lf 10939760692) (lf 9002947961154144174142) (lf 794649)) (node (lf 105015911309471) (lf 8265069178910537269288) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 950363986388828202) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419772) (lf 8560117990604973473806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128105521160329) (lf 6346391613663047041048) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 112155286831156) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 936823494652559368) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 7231889378995314442276) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 9002776810074652622884) (lf 155655)) (node (lf 10994736873683535806474) (lf 7379409281792660979736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 8322023476) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1152996279987568648) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294652502148) (lf 3424597) (lf 8707709970787567370278) (lf 900812294652502148)) (node (lf 1089973376620322978) (lf 9371864807339775852568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1712209) (lf 954875276826345536) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 7674701293364533772296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 123156241842243) (lf 9445588747533616136242) (lf 10671546515)) (node (lf 11511025036863824265240) (lf 1008893184392560670) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777875) (lf 116008409006092) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1062947375842476044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 107214598045750) (lf 9445804926912800079934) (lf 319523)) (node (lf 12819292319) (lf 1144006672785571880) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1062972119015325738) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 8560136005003482988558) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3227955) (lf 8707691955289546227748) (lf 1597587)) (node (lf 33538124849165) (lf 774702703086764056) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 7527109351664846848054) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3514795) (lf 6936777505910978658346) (lf 1171471)) (node (lf 64325524332597) (lf 6862945487022662680606) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965261) (lf 1144037459110920256) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538450182222) (lf 9003074032256896827400) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119309428007061) (lf 1143997876692082712) (lf 8707718987882426777656) (lf 119309428007061)) (node (lf 138001528627387) (lf 9371873817837565493278) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 140751649374220) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 1062952873400696844) (lf 2023655) (lf 2023655))) (node (node (lf 774711505958748292) (lf 109962102112320) (lf 9445831971600308535400) (lf 774711505958748292)) (node (lf 1614019) (lf 837764092986343468) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095537232) (lf 1153044112099770418) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881518900173848766) (lf 7674584206371291693076) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 9445588739837034741796) (lf 13221666949)) (node (lf 1564843) (lf 83571205636120) (lf 1564843) (lf 1564843)) (node (lf 114912724082885) (lf 8265069186607118663734) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 7010510420318724866056) (lf 15638241449) (lf 15638241449))) (node (node (lf 663567) (lf 3211631) (lf 9002857878166480322602) (lf 663567)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322191048) (lf 9371900864724097204300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202601) (lf 882786895388639244) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550627475) (lf 89620801880094) (lf 8560145037491505184828) (lf 12550627475)) (node (lf 35738222026797) (lf 7822194198753371848744) (lf 35738222026797) (lf 35738222026797)) (node (lf 761939) (lf 1153044110086504468) (lf 761939) (lf 761939)) (node (lf 16443580601) (lf 1062977062656868364) (lf 16443580601) (lf 16443580601))) (node (node (lf 8486322021408760414342) (lf 139651063988288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 8855337969871575646252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1153037515701092412) (lf 1925349) (lf 1925349)) (node (lf 141304291786976) (lf 9002839851673342902292) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1122313) (lf 3293509) (lf 6789167522324991524902) (lf 1122313)) (node (lf 1974445) (lf 9371783742546483036184) (lf 1974445) (lf 1974445)) (node (lf 100948774286038799349235726) (lf 7822347331036307374138) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 9445534681248343408648) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 9445831937515448074282) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 7600878300367170224158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 1144037459111149664) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 846767993437601804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999903581552459926) (lf 100066497314868) (lf 9445777904215524180028) (lf 999903581552459926)) (node (lf 35738356244511) (lf 900812289283194920) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1099000915631702052) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 6936723447322287325198) (lf 17114816755) (lf 17114816755))) (node (node (lf 15637749927) (lf 1008922877850550356) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874309) (lf 100059853537332) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1153055659186454644) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 6936723459416915230756) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7010564478907416199204) (lf 1138821)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1144024264971190324) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 6789041405042750504968) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3359063) (lf 9445588740936546369574) (lf 2885804043)) (node (lf 33538930286643) (lf 8265096191712208519192) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465229) (lf 1144026463994478656) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 9445588724443871952904) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12282159239) (lf 878296495538143256) (lf 9445795913116475555890) (lf 12282159239)) (node (lf 12416524441) (lf 7600959365160463040542) (lf 12416524441) (lf 12416524441)) (node (lf 1777815) (lf 122606955347980) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 855785088431357964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 9445795923012080205892) (lf 1368227)) (node (lf 1144019321196298398) (lf 918828887084269612) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 1153044111562899498) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 7674701296663068655630) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 7231970443788607258660) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 8264916047727113371672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 900819985864589366) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040680) (lf 6936714436824497684488) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113810124955787) (lf 3342691) (lf 6936804527508742930474) (lf 113810124955787)) (node (lf 33538661720085) (lf 756691607138664478) (lf 33538661720085) (lf 33538661720085)) (node (lf 7584096337) (lf 7600977402648716738632) (lf 7584096337) (lf 7584096337)) (node (lf 16175194343) (lf 747675606019325964) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822186296669536392) (lf 819744752982736926) (lf 8560226100085774745656) (lf 7969822186296669536392)) (node (lf 138001394393259) (lf 8855446048566051340318) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288921) (lf 950362884998135822) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 936853181466918924) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284114751620) (lf 113262784528448) (lf 9445831974898843418734) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8855274919476792344620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 950373882933149752) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023841377) (lf 9445498659048394145812) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3211583) (lf 8707800041680603316260) (lf 1006706695)) (node (lf 1368207) (lf 7379517368183718068248) (lf 1368207) (lf 1368207)) (node (lf 130306155323589) (lf 900822184887844922) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 8781397851398063046664) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 663561) (lf 3375473) (lf 7674728333653995716650) (lf 663561)) (node (lf 93696104730989123407855654) (lf 900806791724957726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 1080976069077368908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 801730896981164044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12617728148) (lf 92363473453096) (lf 9445588753031174275132) (lf 12617728148)) (node (lf 68723570860077) (lf 9371720700947792756776) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 950357388916310052) (lf 680011) (lf 680011)) (node (lf 17248755897) (lf 1153051255569743884) (lf 17248755897) (lf 17248755897))) (node (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1098994320306765886) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 9445579723841686962196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3424585) (lf 7010564480006927826982) (lf 92919001325703)) (node (lf 1466419) (lf 954846689523925016) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 1008908579434659898) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 7674674271766769500168) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876933) (lf 3416479) (lf 8707691962986127622194) (lf 10268876933)) (node (lf 1515577) (lf 819742001921966110) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1004393985495842824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 828755793682972684) (lf 16175177937) (lf 16175177937))) (node (node (lf 253977) (lf 112161125400628) (lf 9445804925813288452156) (lf 253977)) (node (lf 69823350956063) (lf 1008898681950699560) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 950373881725190182) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 7231889366900686536718) (lf 16846250171) (lf 16846250171))) (node (node (lf 15637749925) (lf 123156242071648) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874249) (lf 100063880069172) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 747672307484426248) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 8707610890496253411364) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 8707664933691781955620) (lf 1138823)) (node (lf 8633913990596238000266) (lf 6346436649659320827928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 112158508154932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7674485120582419595272) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3391835) (lf 9002947947960004640806) (lf 13624500363)) (node (lf 33538661834789) (lf 1008889887736987672) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192783) (lf 113258019799104) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 8707800026287440527368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3825410069) (lf 918841536568459288) (lf 7231970454783723536440) (lf 3825410069)) (node (lf 34638710399019) (lf 7822338308443889827870) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 122608163454988) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 1062950674377408524) (lf 16443662549) (lf 16443662549))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 9445777915210640457808) (lf 29140078370853)) (node (lf 4362592313) (lf 1080958476085526572) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 950363986925699122) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 8781587005880947834894) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 8781496945983028166692) (lf 4630618117)) (node (lf 15906218155) (lf 819738698689445912) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 1008906378532094006) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960214593576) (lf 8560027915313891016712) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13892706439) (lf 3260777) (lf 9002839863767970807850) (lf 13892706439)) (node (lf 93089501971846011145191444) (lf 774706001621647390) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085573321) (lf 8855446071655795523656) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718443) (lf 855761998686830604) (lf 17114718443) (lf 17114718443))) (node (node (lf 3959644171) (lf 89620801388574) (lf 8707908139066776682552) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 9372026940224896368670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777877) (lf 950350790772703252) (lf 1777877) (lf 1777877)) (node (lf 16577896681) (lf 936856480001851404) (lf 16577896681) (lf 16577896681))) (node (node (lf 10847144904496058220550) (lf 123151745310784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747322053) (lf 918828887084367916) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1098994319904112696) (lf 843877) (lf 843877)) (node (lf 70927023611969) (lf 7674647256766074994708) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 1958031) (lf 8855256894083166552088) (lf 1958031) (lf 1958031)) (node (lf 990906280989769924) (lf 1008908577555349562) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449960491) (lf 7231889363602151653384) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 3482023) (lf 8781587021274110623786) (lf 10403094675)) (node (lf 101717107957911) (lf 1008893184392462366) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 1080977168588996686) (lf 1990867) (lf 1990867)) (node (lf 13577380161132188991568) (lf 882795691481792524) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 120958896783508) (lf 107213926957100) (lf 9445615774628938547260) (lf 120958896783508)) (node (lf 68723570810925) (lf 92367298658344) (lf 68723570810925) (lf 68723570810925)) (node (lf 614427) (lf 950362886474530852) (lf 614427) (lf 614427)) (node (lf 1153056760913395896) (lf 6272631653468280750094) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31338833158153) (lf 954876383787122766) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 7822347323339725979692) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1153037516237963332) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 9002947938064399990804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370117) (lf 3457357) (lf 6936804525309719674918) (lf 110511187370117)) (node (lf 92487031319406406334308386) (lf 1143997876692058136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 918844280247222336) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 9002839845076273135624) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954846693886673028) (lf 3539325) (lf 8560136024794692288562) (lf 954846693886673028)) (node (lf 35737953558569) (lf 8264979101420431556638) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 1004403881100640264) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 1044928579017981964) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 794655) (lf 123156241842228) (lf 8560226103384309628990) (lf 794655)) (node (lf 69823216672799) (lf 8265042157312772997160) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 950360687853895722) (lf 2056347) (lf 2056347)) (node (lf 70926889492541) (lf 9445498655749859262478) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416524425) (lf 131952335093872) (lf 12416524425) (lf 12416524425)) (node (lf 99135754527527676485877768) (lf 1008908577555300404) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 846751500762972168) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 6789167521225479897124) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 6936804524210208047140) (lf 1204363)) (node (lf 59926403964965) (lf 8264898033328603856920) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 1144037459110920244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 6789068426640514777096) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005381) (lf 3408225) (lf 9445777892120896274470) (lf 3020005381)) (node (lf 64324987412517) (lf 1143997876692549656) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 116556554731584) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573222) (lf 8707908112678497615880) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715094462613) (lf 1080971123154092056) (lf 8781496956978144444472) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 9371864810638310735902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 116012436029452) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 855787287454646284) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414894044227608610) (lf 1008908582051905594) (lf 9445831958406169002064) (lf 88255274414894044227608610)) (node (lf 70922862567481) (lf 7379517379178834346028) (lf 70922862567481) (lf 70922862567481)) (node (lf 1827023) (lf 1062965522482430002) (lf 1827023) (lf 1827023)) (node (lf 140204578824383) (lf 6789140490831622602772) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 8560145024297365651492) (lf 10000343173)) (node (lf 15906349229) (lf 918817891967991832) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 7527172402059630149686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 6272640657369000624136) (lf 15638257833) (lf 15638257833))) (node (node (lf 122893) (lf 3244397) (lf 7674692304856976687146) (lf 122893)) (node (lf 1499191) (lf 7822194193255813709854) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 8265069198701746569292) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1152999578522468364) (lf 1974385) (lf 1974385))) (node (node (lf 1532059) (lf 954870333990141982) (lf 9445795916415010439224) (lf 1532059)) (node (lf 9224218816401005428890) (lf 774711499179786280) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 950367283447365652) (lf 15101272217) (lf 15101272217)) (node (lf 16577798329) (lf 1062963868517138444) (lf 16577798329) (lf 16577798329))) (node (node (lf 11342766215) (lf 131954482479168) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 1080958476085624876) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 936852082156765244) (lf 942183) (lf 942183)) (node (lf 70926084087873) (lf 6936804515414115024916) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 9003074047650059616292) (lf 13355835527)) (node (lf 16040386703) (lf 7527109335172172431384) (lf 16040386703) (lf 16040386703)) (node (lf 1062970472298815684) (lf 8265042167208377647162) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726059) (lf 9445498652451324379144) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 8781713122063677227050) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 6863008537417445982238) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 1080980467123880020) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 1071946878649925644) (lf 16175194345) (lf 16175194345))) (node (node (lf 86441664369572064459407374) (lf 1008900885470511148) (lf 9002947960054632546364) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 819747499480105000) (lf 12685107373) (lf 12685107373)) (node (lf 1810643) (lf 1004417077119418404) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 7674584203072756809742) (lf 2056315) (lf 2056315))) (node (node (lf 10920940896786378424328) (lf 113262784905294) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503777927) (lf 1008900882853265452) (lf 15503777927) (lf 15503777927)) (node (lf 1597603) (lf 1153049062116687976) (lf 1597603) (lf 1597603)) (node (lf 3293453) (lf 9445831925420820168724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900803497552822404) (lf 3457359) (lf 9445561719338782097446) (lf 900803497552822404)) (node (lf 133603213631667) (lf 7822338305145354944536) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 1080973869248479296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 8560136001704948105224) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893331) (lf 3441023) (lf 7674701316454277955634) (lf 10268893331)) (node (lf 35737953542169) (lf 900806791725056030) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 1004417075240370184) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1153014971685486604) (lf 16846332147) (lf 16846332147))) (node (node (lf 6510092313) (lf 13087244340) (lf 9445669818923978719294) (lf 6510092313)) (node (lf 140200551866551) (lf 8855446054063609479208) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 950367284923760682) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658288700) (lf 8707691943194918322190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118005452542083208) (lf 711652307498156056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 113254932676660) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1044909887320064008) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 7674611236765148987428) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p35483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a441d2803b0769484646f8cfb074e012430583cd0b1e14dc27851dd89b6137474888dd874e012430583cc916f139c2f388df1c42063445987cd11ba1c5426e91dc8fcf392446f8e2109ce489c92281c903de3a542f386130fce136c26e8e91074e012430583cd07c618cc45b87d1107e48423f3ce4909ce06343f391dd9d2201248ee47e7a48a07bc74a86130bce07240c388df1c4200ec92486bf0c5e22c445987c90f9a20243f3841f000e03a2924c8df1c4200ec92281ef1d2a184c27381c9030e491c9245211a42239ba924c3a50bce217c45888db076a18bc38a8433249d491646f8e2109ce489c73792231d220e942f9803b09ba491474a861303a6492438a924d10121f2442f88b1076a18bc21986bf249f19bc3478e96a49b39bc0e986132497061c0da524983a6184c0c388db248f1f2440481b4a48b139c921c18d0bfe06a2920cdfd1d2233ec74b8459087a08b45e792398b2213d2919c8e7102948be0c388df1c42139c9138e6f01a61bf4161827910461f2446d922f24463a442f984dd0e2548be27392271cde0b0c0c386fd11be3884069827910461f2441e81c9242346e418348df89ce063402288df1d2e18140d7520b90162fae474882491bf37f4336804509ce489c0c6920b1cb206bc0d388df242617242ff860b0c1207841168e9108b239f421e92111cde392473182c317d61ca4174850f0eb1482e11288df8cda011427392271cde06340d781a70b9217fc305860903c23a4474d843d11be39f422c8b8f052a398c06c91b305161ca4191875908bf143c175445988be158422c48df8ef20a9c5cc44e7831a086411e823b04663a5c73e8dfd1cb21954046922f24163a441d3860b035a07240f081eb03de39247378e950c26139c710923311be0f343e987de91bf17941d384db09d63a6c3bc82a70e2a237446f87cd0f9e22cc45f86330cf60f8c21983ca8fbf0e9c3ef83cea467062406880d91cc60c6416182091032238c147882704e91f7e01485930852116a3e9c01907b203dc2a1841c89cf3a542f28e6f074e19546fe8e7d0432038401982a5246648e473187d308660f2c1e7853509ce10741ec91db02ad1f4e380808d0caa062405287db0fbe1f243e988151182082433d831306920a2c38d8bfd01ba163c0ab52399d361de47108033011a195410c8cfb247248fe33d923d814a230491dc89b0fbd48e61d3843307960f3c91bc535246b1644278523380660e9c04681890632034c10488150f921f6c3f280a501d210cc26d83cea4631f74907c8e310c5482e6fe8037047a3a5c21e85ef074a08ec73e82331cb248bc0468655031208640c6920b035a17243048e9b0ef219ec45d88bf0f921f3c40a886304120ed4189831909ba398c9078e20a41737f401b823d1d2e10f411d82331cb2023410c818d03c207bc7248e950c2648c43e4920aa4633a5c6fe85ef074a023432a81891cfa205445482090b860c4c18c86f91cc60a2c06c80dd029d48be0468655031208640c68011005601240228e911c420e942f7843d014a1f6c3ee87c90f9e20544318209076a0c4c18c84dd1cc63a6c916c7010515489e0f5818d24463a4491381a9245301147108dfd005600441d2818d0b92178c2ff86050c123a5474b8e9b087a13741da885f10c61f243e7880911521f749148e592457023411280a4a453092c12482451d32385c72486530c22014c0c385c303761bf415f82891cc5489e0f59225831a069a911c18d0092182c0d55221917e487e4718800a43b17c401c81a4a43719a404b8216a42f1c04194828aa427484c71092171cde07ac0d481a70b8e18240078e9b042e0a841598e6324330ca473e5217854a0a4c1568e7d1cc63a6c1948609242b1c041458011035d484e02281a7035e07ac2e486091cde3a6c15382951cfa398c908c329241f0364145520d8cbe1a42905c7db014948263e788ad0b85481e33c881511ce22ea902c323050a0a1c00885c9035d1a4e2c485330b5d1a3e34785c70d25480e0c48053036d1fc647d87f0a40315d422b51ff8a0a1fd44728890a34b38d473e82af1c4146868d091a4a353064c09d813f051546868d491a10d86469a8d2d1a9234947f60288613036d46be70b80bf1bf946a68d486cd0d8246ba8d4d1a90d8e46b28fdc13d012e15e28fcc0930af147de2ce84d30a66148a8fac59d0a7a1f142d851f381ee05428f8c59d0966109423f51ef827205928f6c59f23a1346e0c3818503123f82205c40b07fa148a68ccd191a36148a8f5c6630d7947a619f91e78ede1db42f051e5a38e05b48f1c1430051107e30981b88833107c2858418a3c30e9c2758607079d477e0c691dd8c1606ba331c6630cc215e28edc13b027a00a28ecc5430261475e44f863791de221231ac6370b6e18d28eac1430131474e477889e910310b424247958b42148c3ca85788fb31f6444051d187aa120a8e7c3d50b3a12dc23f51cd8ed61e9222ac42508a90ce63b58705051504ce1868545026104a6099850f02510cde19c8577066d472e32a8676a393184432b86a0a38f041c0a0816ca38b05140b351c385e20d9413882d0a38309c41a282baa37f1b243629162a37b04e40b351bb86ca09c487f51b99c42045c73751b7808a06ba8dac189062e08128d9c0d9051146c60c281a09c6738cc01a802f1bf538ce76b802d1c65) (ReplayFast.packedGroup 6 0xa2c15f8313065206cc72c880b04ea080a933c02b1c6a17d474d802b1c6a17ac45b5263805638d4930c0351bf9494640a8809040a080c2de8005036d1f3e90b83ce8f9b1afc344467f811a00ac71a8e87030a19fc10382030caa0c5c9338e968cff1ff40158e35006a061440c87cf104e19fc72487cd034a06742fa85eb0396498474d47cd90321f3c413867f1c92205c3e6880b1176217c3fe802b1c6a00d47438cfb19fe494474b86550be246c40e481cb039e39bc74a92631d360a7c15a887d1cc6388474883a70bfa011c39f874d1d3a1dcc33d84330796102c16b811f0621498e724802b1c6a1ff401a85f124c646c2934c1cb24bd49460158e35030a494474d9269236216dc2f581b51d2a0b1492f5269805638d4931c1cb039e498645b8e6ea4bb14d42915251805649a471a467f90be1ff4100802b1c6a00d47438cfb19fe063c9288e950c3a4974731867f24c646c40e492611d2249bc74b92711d360aac15a8e6f1c420b540e391b300c2018c38192738ea2148a938ce9103921c0437485f9074a193c1f183b309b61c6a937c3a5005638d43fe80352362072445d885f0caa305421e887d0d7e0ec474d83e324db17ec3275261831e00ac71a9261048649b474d87471cde0aa471080d906be48b2936c5fd0c3a063c0158e3519f633fc15582b51cde388416a81c72366099c030870324d7102c3275261805638d49308e9b24d30ac4933c23f1cf9499636c864ea4c317f401592611c69498e0158e350bc617d42fb8e9b1d224986380871b0e8e13ac73782a91c4119fe30e818f005638d40c28cfb19fe06940ce85e30be217d42fb81c91d2e3a6c7488701074e178433f864f0e6e102c16f8061038d49769288e950ffa00ac71a8035030a0c6c92e81a50b7617d413b8e9b0582497e3a38e6ea4bb494474a802b1c6a0a4414f8e6f24b71d1c74d525191761ff40158e35006a06142f591b1034a07240ec8e6f249a08fc74b92510d8249661288e98a4a319540c7802b1c6a33ec67f86790cee30542198e9124a2398c16a83110a8a495474d82b50ee6388474e91b3023e1cf42e8852324af018c0e3525585aa063c38087390512006406d81c724a7188c2915251805638d414e829f1c423a6c927c04723c149360c7802b1c6a39f48d282970562398c74d82d50ebb1c048d947558eaa14343ae48b591c622d20a4c6590d15051e0a4814700511f2640487c9107a0c12924c81910a2480a922c6571d31490632f868a8f97061c161827680171f2c00552398e023a6a917c6050d1548a674d877906b9489e0c382c5036a06cc30a80531d32096c70b5219874a17cc26e83b4a36f06348db521788a6112c2bc482391ce208a90ac31706b1484e2b9845a835b06342ff81aca4231814903c18d0359481602f852290cb0e9c1e747d18c2e193a389c8650fa223843894c158caa0624046843d1829477640a88e710bd33f609f814e99f318240d4c18d03513056903820691bf036491647d58faa230a46dc8e7101122de3a38e94915f0634024860b035921f62f683a5006e10f41da870f0cf5069e0d3880890a31f3c4064849903e18862e187d5115d11ee1d4805f08f618841f047e7a432396238ac6550409199634484e78cb619742bc41af829a15e20d3c7c9116218ba015c18d09ce489c73788df1c4200ac1499213055a069c7318e591d3607240f081ef0e0206243048e491d2a06bc3098011245a0a246fe8313057e06d43f282c7901609d64748816805700ac0f081a789ce488c748818d035248a40d3402b91be388427392271cde06347248187058e3a6c304802b1d0e0b1438a8e7d035206bc0e481ef001e00440248e951bfa184c33281b510161f3440b88250fca396413a92171cc509d606982748fcb023410586510cae195474c8e970db61a2a332ce911bfa0c4c9168e630636396410b865f0cca09a474b84591d3210f43608c148e2b00ac74382c71d361824273818d0e2a0c4c18a92151cc51c562738e4900563a1c38a8e59244e39bc1c882c5058e3a6c30481871bfa092c1248e991c2e185402981bb101220343e487cf109221441ac8379045a1e2474b8e9d0cbe1bb434547d7827e0cea38ac4e7244e39bc0158e87072239240c383171bfa0234110835904061bee9198848859306340d7402b858e3a6c3048e49030e237c71084e7244e39bc0c682c91cfa06bc1b0802b06260c8c73180d3058609d441187c90fca46e407342c985921bec1238e588df708846fe42c991be139c91391b90252288a163ce4911be388427392271cde1c249178e630fce0afc1628e87059239f41638e9503de488c74884dd24821a36374826c87d748cc3ed42c789ce48bc73182bf244e39bc1628e87059239f446f82c70ef21dd474b8e9d0c0a1bb4345865f1cb239bc6fe91b9025208841ce8a26858f139c9138e6f03a6184c2f388df1c4222dc31983e323ba1c5446d87c910120b1a164c18d24090b1e27392271cde179c46f8e2103a6184c45b863307c6477438a88e10fa2219431782c9058e0b143848cfd19f233ec90886a71d220e9401d83eb07ca0ed428288910fae21f447f92390d1a2e4c3398e968d4f0e9c024860b07951a3646288a90d7e184c2f3818719fa181434686510cb2197c2e18e991cb21bec36392030f1a1a9c2118466a423237c71084332422)) (q (ReplayFast.packedGroup 6 0x38d410d8185236a498410148c381ce0b5472482d3009a13a414082bf06b600ac71a803d0bee39f40c2824b04923a649498e170c2a014c0dd880911ce1ff40d0827d839209b2026c4e91cfa039c16a8e4905a63a1c140827d05b20b5c15f8193005638d40c28e970be208a446187fd1002239c4718809102a22fc3ee927d1bfa396491c804d1d22116421e8bb7171e092c1a98e990ca619ea026c02b1c6a37f401a8e7d1d2e08a415f83a7249a084c026524d9cfa00ac71a8e97045213ac74d82b1254d48e60158e35030a039c15f84e91cfa3a5c11488c30ffa239c40a82d51c920b4c743880924fa39641068280879f16f40dd404d805638d40c28047005201341e781bb0bfa184c74a4863830a218a461c4e91cfa00ac71a82290be206146fe803510c706943e782b10fd3496c74a47e7874a10f41da44e981ce0b5472482d305020c4c93383291cb213a43f38e971bfa00ac71a81851d0e392438a881711d2231c40c88e3100220544738035011a19fc0d081cf1d2a4a4492647e7805638d40c2823f1bfa00d494d82031032238c40081a1039e3a54374924c89d30a041add29f1bf9039e140802b1c6a0d6c74b80e70452087c3f340e786b63a5c0158e3501ce4a8c74d85f505020c4c0c9818519f633fc6fe8035254a1fa473e8329065a0a2472c85c90bb61c0c32a808d041249d440c881f056a238c4298e211002218c46181a110fa07247488311008e151408f8523235e017c01487df012613a42bc47e9805638d46fe803506b63a5c07392a31d3617d41408313030a48e43bc87e8a54f1de45cc52a586b63a5c0158e3501ce4a8c74d85f505020c4c0c2832b066639f472c92390caa069410292a1a4661ff21adc281254204fc1ad52a383261c0414452a181ce4a760c9870505110d6e0738281005638d467d8cff06b610cc90b8e911bfa17dc01e929b253e4a72433c89b10cd4a7e0158e35043a089c3f3529d862600ac71a8185014a1f743ed88e311ce200440a81a5247239f419482031cb14a6e046808b1cb2092470b435b85020d6c11f8237067a4a5e94b8dfca473064c0158e35056248e414452998bf21a2294bc253017e385a94ac8db0ff94a4e74c8e87005638d467f86e90dda09a474a8e9d239a073c1ca878916e949560158e35030a095492282048f9f00ac71a85eb030a1f3a926c02b1c6a061413681c903f23a5410185eb1032487c0d052298326172414447e9834a2004471884b06b91f3e0d281a1249a4a3a1adc0e703260a24141c5c90baa1a42073c281005638d407392851cfa0ca472c80e9843a37f2073c02b01b23884140828301ba03440138011032649548d2835b1d2e039c74d8601005638d401c81852529039e0158e35007206142fa81a51006232c3f480e901ce136c26e87cf02263a4432d83110c060f342f0854103f20f5c20e435b81b200ac92a91a51cfa388414083131c6a061490e880111c6212c91480d9005649548d28e35030a388490e880111c6212c45f8e7d005638d42f8828106261d1c3a18e951d3a1b343bb835b23960e5472c83311d0d49560158e3501b2388401c828105060374189818519f633fc9338329065a396493a82b51d364a3474b87151032238c40081a103921d1c3a48e9524aa4a3e0e78e48a51b08fc300871b0e9216442778579242e19743485275805638d40c281a50ffa239c40a82050406195c930c08f1d32095c70b47cf99f633fc26d84dd1d22180c3e7524783c6071a1cdc655011a19fc919820685034a1c0158e35030a4a3415f82d51c92498c1408e950bd6184c0e781a1248e1ff2140d25b03f20a0494682d305b20b5c0c9802b1c6a33ec67f82b1056a39f4710814d0296036414585c90ba217542ed87050af20e6c930927508b21a3611f868ca4eb1c2467d8cff061a150429184ed07aa03dc0078430a4c33a446fe81f91d0e33fc327874d0dbe1ba474e87a31d323a5c22c87890ee610f4668439b83f23a1c67d8cff0816011c1e5864f0e9a485c36f8e9d0f463a5c74c839b0ee61c463c48cac85034a3416a8e49057e4a1c0c9802b1c6a0614140828b245a3a6c2fa871111c349840d24711805638d40c287fd11ce20249478803119623840158e350bea1be493a8e7d0e9a1c4474e877306c208fc74b52918d7e1b7c37486f11d323a5c74e86150ca61e2434f4281a51a0b5472482d905ae0afc943802b1c6a0614008802701a203641408e2100724a4474d9293252b1c6c26d80e90fd2232c401926703494a4e0158e35030a178c2fd81a51d2a1ff430981cf248d4a460158e35007206142fa81a50ffa200440188e711c6232c40487dd0fd203a426d84dd1d220f3c2fe928f9d2a184c0e781b4879f00ac71a818519f633fc1e783cd0866102c74a81cf083e00140528dfca51b4a1c0c9802b1c6a061414382850b92176c380801101a2036474d8e210bea00e415a81a50ffe200c47488cb11661fa407480e709b613740898e9106220f340e481f903c60f8c74a8e492517184c319528997e20dd4566528784324a141b08e7ca50b00ac71a9283844e37f2940c2491d32385c30a927f80a606ea93ec317040a080c2de8005037549ee32a867aa4f30f640145277811a029293ac6f9005638d42fa874d0e221dd474e5271874a13741d951b58cae46d2937c0d9032600ac71a81852366) (q (ReplayFast.packedGroup 6 0xb2c029881910a206ea20fc19f1d2e4a5c743804d1cc600ac71a8185083e23a43ff88170732396412482451c2e392402982cb0376203447188c90f9e3a740158e3524de091472488df009a398c0158e350522072c9404399830a0c6c10f871486f34a5c743804d1cc60b0433f83991cb20c6c1bc441f833e3a5c94b8e87118e107c74e87cf8f121b0c34f441f8fd222cc0cf8e970d8200ac71a87430c5e0764737419fa52e3a1c0268e63005638d40c292630c021f3c74a819f1cfa08fc20f8e5906361f947248251049e3a6470b808f0416206440b88e311d22004463884b1d3a20540ec88df8e8639ba425c7890d8e1a7a40ac02b1c6a061407481a08fcb4a5c743804d1cc618043e78e9524c6067c73e823f083e396418d802b1c6a061416581cf036a202c47488170fca37f220fd2971d0e0134731802b1c6a061412482450496197c70b8e491d321a2c02982cb039e1afc376841f1d3a20343c488e311921a7a0cfd2971d0e0134731802b1c6a061414b819f0436396412482451c2e392402982cb039e107c94a81a28f9f498c0158e350f9e39f4941819f809a398c0158e35052e4a5c7438315030a06943fe88e710122054102819f1cb2392412482cb24fe385a3e7c6e90c02498c94b8e87009a398c0158e35030a08fc345865f1cb20c6c6fe821d0fca20644718801034a1d76148925e86b706ec002820a850b0b1430a87ce81cf1804348404d809a39bc0158e3501ce0a1415188df064639f2142c02b1c6a37f401a828501ce06141ad831306624a7c72c819d0ffa239c40a925486b71d741ad8e588ebb091c073435b81ce0a149498e7d250a4a043fe88e7102a0954922802b1c6a06141298207011e385a142c0e7009a39bc0158e350396093472440e7850a0d6c073419f848a48e472c40e781ce067c425804d1cde064c0158e350eba2e345c482f71675212e0cf82851d0e039c0268e6f005638d467f884b171a2cec1c88303039639f45118e49065a0cac0828729049e05b41288ab30f520dbc5cd484b850a067c74380e7009a39bc0158e3519fe0aac1518e9b1cfa0cb41cb8b3f039607647248e9505c21d043d18e9d17861e2492c419f850a0c4c0268e6f005638d40c28cfb19fe07244258e59033e392492888e70ffa4a0415482ab0546388474d8e7d24c60cb419581a10bee17c47488e97008e485c8f0419f8392212c72c8285062601347378193005638d40c281e71d2a17ac0de82511d32195c102881911c620040cf875d85520aac3ae8e2090970a1474380e7009a39bc0158e35065239f4151839117190a167438285252639f446f81c9250a4a0440088e3109601347378391005623840ff8245242a3962470c1c903ce392447092931cf923860268e6f058a237c0158e35030a4a1494087fd11ce202492692271cb10a16142804d1cde00ac71a81d91d2a039c67d8cff11c23a5c37485f90d161a3c2ea865d0cb6164c8d485788d3b17543454285805638d41428e5901d24a92142c04d1cde19fc0c980e724360a1446f804d005638d440588e9115628648dc80d910c60a2c74d86f90e0a1c0c2fa894f005638d40c28cff048a09241258e491d32120430a8b550f52170c34e8b58a54b237c0738b3a850b01340c9812901b20a14099c10502654a6e290812ea527039c1b052918a8a1c943ac483d830a20f441f88e71196202440181b5036616dc00081a291c300ac71a85f111be01347378185039639241278e172522091472c8655011e081c40c88e310022382948c02b1c6a49be1158dfc91bf0134737802b1c6a0aa41558e211d36218e0c988de8737195c93040e7a4de39241278e1710c63964047926f1c920e6c73e824d01cd4a060158e35030a4a02073c219005638d40c28e87062e080c0738814873749bc72488631cb209341cd526f90c6396410c804d1cde00ac71a81cb2522094c70b808f00a64a4c15482ab0546388474d8e7d0e0249ba949c053030a4a4c0db85b70b7a067c9509260a5270614404880b11ce23a43fe8817033e16e49305291805638d40e58219030a3a1c162839b1cfa0a8c92688e70ffa4a06931819c873708640158e35030a08fc74b839b1bf949f602e85228ebb1d7474d484d9196213293ac0d924cf064c1425261811e081a92dc58909e1469639488c38a8219343ac486384320134737802b1c6a061411a82371cfa3a5c6fe82a30be200d40d287fd11ce202433f47e98e823a523e7c185039606d233fc02b1c6a09141238e491d0e072c91344e981ee0a062c8815481cf239c33f8dfc809b13a407382d51c920b4c7438281057e01341ad87e91cb200ac71a81850f9e1ff4473880904964a023e7c02b1c6a388401c91a5030a1f3a3f4c02b1c6a388401c91a51cfa061410d924d11ce1ff43e7c7cf034901362748e7d01ce0b5472482d31d0e0afc0158e35030a01343f48219046e39646fe924d11ce19fa3f4c04d09d239f4140802b1c6a33ec67f88c31d22496c72c821b19fe33ec14084e9009a230c748925b1cb2039c16a8e4905a63a1c73e82bf005638d40c2924d11ce1ff493188630f9f1f3c2fa87e8a4b7180c19983350cbe485c348486389d2218a461c4e91cfa039c16a8e4905a63a1c15f802b1c6a06142fb803d1186396410d88630ffa239c926c809102a49f2431ce7d0056218c71a52398056) (ReplayFast.packedGroup 6 0x4a162018522a4c7167493152838b3a1a5434d8bb907aa12dc23e85610b5d49962ce85410f8a4992940c7c1178549563e18bc290df4954437527f91ea21e64538878a4e7222c47a526f8bfe193a934c70f17190fc640a83f0a4cb130c2da52638b1612f42d7441f8b3a107a8e8c8e510dd23e635a91d091c723ec2cc88f90f19209e4718826a4bf1d942cc83730e3e1e3292dc729061a1d6a92cc4d90a45067e2d1838b033d47462d180b923a1138626884e0a4af16742d843f787a60fda92ac8e511a5494e3ad861b0a4549463928756a49b1c945e14e4f83ba38f2445c8a7111538ee7508e3b039e393a43dc8fb10f5491647088cea4831d4c74c86a889db134c276427789a609da46ac8d711a948e628785210ead48de39386390ea548d629187530c920f82913c3850b42107a90ac5a3083d47162d191c4a41712e48f642e59052215a171c2e30a420b925aac34d0efd2d3607881050a7204b2404c5a310112d268ed8150906f04d441b4b4789a648da41bc2d1064220dc421c8ef10852cfe26883af09bd2cee3b088b6906b23ec41a48c78b22231a35bc6b70e5d223e1e988fb111e1412397c72b0e5e1782550c4d32469216e42e885a942f240443fc8d710fd22b62d18385238908164568b3f142e2d545a48b4d167e14f45508101025a03c459d8b4706a61c3c10251e18a5a12a42d351d389ae15e28e7c61d0c9d46be8ed815499ff02b4014484b8b3a14f44254b5989a6496a3fdc85d0ff52d3e158901c9073239441c47ed91ca1fb259ec7270e461782550cb3f15422cfc59e8a1782f6285a59ecb59169e168c59f8cff169a1d848d787ab05de040418691bd16762cf41b1835311be46e647c88fb237119fe33f88f8a37321541d151af8b462d544258b489d371da43b385e09d33135c3b387069d2f16843b583850f5113c6269858f09e1392626984f089db0edc2764e218bf21a2a70bc4d309d9229645388a499ff151429e8a1702fe2d22043c5a1071a1acc3d34085810a003404346a98c821aa267dc6170bf249925cdc6b70d7217825acc5a116aa2d2429e87c310952d560c08b3e96971d8c1a4877e968b09c487a4b438a8a04b25a0c2f505a11f3e2a287ce954305d45504a19827205524a7c58d02a520ee42e883a8c1f0d4c30748ed8a8219243ad48e191f623e246fc5990e3e0db43c648c781e2054a45bc5990e3e0ddc3c648ad954205d459f48878e3e0db44004885a3ea09b2427c0ef01d600a2102c84f0b3a163429e85af0b621f0c5a68b4f040a0d8c1b6836f167a2a8408691bc840b1f0c5a7860f11ea229c44588ed11de23f42cc84d11002081427c8b4509be12dc2598b41075e2d0a427c5851699212e2c685b0905323bc4764825910e1dfc47288f0902f09c415d4815910a23bc436480d91ca221a404c37d021a4712400c5990ec21ec4307878d0ff323b447788fc8fdf221447787ea8fd3040409647e5a3a623b2354c7250b4218e42f087690d521e823e7c10502591d7626987190cc61782349c8a70ff119fe47d88548c1f1ec4217c7610efd107e08091c4879f10bc2bc43998b3a1a4a1bcc5370ead068601e81a086b714d42c884ee84ef163c1db84ee840b1eac3e287c316962d345a7869b0ec21e3a0dac42d239d067e39887a28333063c311925681d31c9c9294063914e1fba004c8230ff9000e94b8e87009a398c0158e35030a03a474d829f0bea1bf400483130636396412482450496385c7248e9900a60b2c30a81bb1012202c47388e90ffa209413c8003250e0692004c04d1cc603a474d86fd005638d42fa829f252e3a1c0c28cfb19fe066472c819f1c92063c128824f083e3a6470b808f041620644718827115a09dc13d82bf0582002473785c30c1e18449238e9500c6018439f9272833f066472c804d1cc603a474d86fd005638d414f92971d0e061416582771052232c407881b033e385c12b8e990cae18541ad419f811e014c1e7820a8333013473180e91d361bf40158e35053e4a5c7438185049209141258e171c923a6416580530c2a09dc90581ba81d300ac71a8399033e178c2f885eb1d2e3a5437480e9046e4902074c399033e4a5c743804d1cc600ac71a8e5906360de470b824f1c9203a4165881911c60662074d2971d0e0134731831b005638d41cc818501d208120ccc5bb0b6e06144068827036a066413b4379a52e3a1c0268e631cb20c6c33f8e99005638d41cc819f0bd63a540c2808f0416206440b87470e82238c4748e6f1d3a2034427878906f119fe1cc819f0b6e4a5c743804d1cc600ac71a81850496094412b8e591c92385c18d82cb00a6023c0dd82c704150e6694b8e87009a398c0158e35030a19442de841f1c920b2c33f8e990496095c1cc8e591c2e3a5c18d8053011e180436d81bb101623a440b82030e2b0864345467f8cae396412491ae883f091412892451cb1067e94b8e87009a398c0cf841f05960b047248e6f04a23a6430888b6883f4a5c743804d1cc600ac71a8185083e3a64125825104ae39647248e170636184c029808f1d2a082c40c88e3101a49a40d9441f8b7e4a5c743804d1cc600ac71a81850c2a18447248e95048a093c72c8e170636023c105881911c6209c3ae8276833f067c74b8399083e3a621ccd2971d0e0134731802b1c6a0614125825104ae39647248e170732)))) (q (q (ReplayFast.packedGroup 6 0x1dec47a80632682038495a8b9d021a47dc23a91eea56b03ec17a811a90db1d842c6853324ae1eac1cc813909662ee4436877f268623aa436c1390b1a4af23f5cbc1144e05f45de858d268a2eec29992570f862f0c3b09283176a01ac3d58399177e05bc55b8139256a392470b80e101ea03b41d69349177212cc5db93270cde1fac2c3934e8fd721b43f588fd07e6140427f811b0f1a0bbc99d534f90521e041a184e8a6930f4c1f9886b268721ec4709348a5072efc513817d177a498c5db8bc10cde161c2c6853324ae1eac0b78ab702721f0c5e1876125064d0c95e8780a68b289c0be8bbd0a7a4d145da8bc10b0a2efc513816f156e04e40be8bbd0b1a16bc92b87ab171a1c3c9978883101a21ec47088f124aa1d849a4877b177219bc2598bb6a69b137c9a5d2730ef54d261e9869b08d61e3c053836302d14d1e31b92bf09c1224e2cc80fb0e3e224c481878aa68b2efc513817d177a498c5db858d0a76495c3d58bc10cde16143e18bc30ec24a0c9a192690ef54d0e47988d50da54cd624384af095a2ef499a8bb4a52f119450b878aa50323b494b9280a68305440ac813f06c14cfe05a91eea67b16340aa533b8eb20d8c99cc52102cd4b7625c92dca66f0d8c0b353358b1a14ec2d753338e4a1f1a998c04702a14cbe2c280e50e1e138a996c10d0e620e2c173532b8ae61172994c5350e320ef470b53278c9a191c1e5532580aa01fa991c38526431dac3d1531f90fe1fda98ec51d0eb54c6e1c392cea63315543c548d78a66235a98bc5e1262b10ac355847ca6270cd42bc5311807e01fa40ac3f9102a137a23cc66308f210c296ec3d508fd0f461e883d525b94c3e2148456a61b0f4c233530b8c5e225c45952dda5ba2ee2984c04307914c1e1c6838707022f0c5ce925f174d4c163008758a60718043455301884e15e297fc53d0f8a16d2084c10f02114bf609f8ba6a5f7475c26f4b498b262d2297cc3af09c210fc97bc87711114bd62708637113e16521f8c583075e0fc427052f3827205423ecc7d911b14bc62c68b48a5df041c01452ed8ec21e32975c66f0da54ba628791eea5cf189c3ac52e58c0e0f2a026c04d052238d2971c42508f94b8629e92df8b1a16ba96ec42308cd4b6e2f591b0a5b304e496bc59102a14b5608380dea5a749a427152d18bfa0f2a967c1bd05d5477e02491dea59b108c23252938aaa1e02930ce17248f011c1e5521d837a0b8a8fec4490af147963948758a3830f5420b4c15807e010c27748fb821e23be02d852291d30f0c70b48e78e7a148a472c6010c061d4c28e841691af16242d644f3808a13ca084c1090051233643d88728fbf011c3ef475d8e2e1d723e9c00d0fa5232e2d191e48d531f0435448c5844a305245ec2f1238122e61599292834317dc0d048ab830e49823f3c5ef0fcd229e11f836090bb063c92345a783aa47f213cc185243906ce0c381b28317062c13c427b831609ea0dbc187036d06ee0c381ba840f062410342038312080a104c1890411082e0c4820a87630e941d843b3874a0eca1dac3a5076906960c281a488cf165c23344e389a2138a26fc4d109bd139626884e48b2b16542d3478d8b321e320afc59b02bd1e3e2cc878e8f1716643c547938b321e4a235c59708d511962cb846488d3165c23441a3830a068a0cec1850339211e42e884690672174419455b914e156a449c8a7112521c64538870912f23a444b400b91d2002a430c8e910c11ffe47487fe915323a445e487791ae21da410c8d7104114164728504905f2394417489191de224243ac8ef10e920b6477882c912b23ec44a484191f62102429c8531199226e42988b890d3214c43447e391361f8a41fc8cb107d170e47385c29133239c46245c39152170a44bc8ab0b85156e44c855a912b22542ad4891912e156a282c8910a09224e4498504a597184c0dcc187037147862ca91e0a5931c0406d82d7051113b629a858f09d94b1e09c925b8202059a3c8c5990f2148b62a2925a91f312e447c47cf861a1f3a1adc4d306b5486601d9218873706241cd51a5861646928f7c5a323dd47360c9922c9cc716848e648818b3e220219cc19306710f1e1d383c6879b0e9c1e6470789ae1c1a06fc4d901bd06ae0c681aa838f063c0e345b38b3a16ca2d7c59d0b5d16b62ce85ac89eb134c27a44ef89a613ba279c4d309e510c61d5843087930e9c1e443cb874e0f2a23fc59f08fd16d62ce85b487c30ea41f042178322085a240c59f090111f62cf847c8907167c24144858b3e12123d4c5a10f511e862d087a08f4b16843d24e35805638d2026c04d1cc50a2e0c9828a851b064c146428983260a22143c193050d46ce0c991b282d7168c0b541658b4605920b3c5a302cd1e8e2d087a28f4f16843d352638a76498a74cc72b1d31486e0c8921aa38f168c8e352c58052213c07f812aa56b221495a45b18b3a14ec2d852c38f56212a960c59d0a7a16c2442c58d11094afe0708150a57b0d0c0aa51bd8b4604341c391bca57704e495cc10d070e05b62d1816ca56f168c8de52b5977a05f451352b38b260542958c4a30cde466a957c423087d4ab600c80f6a557109422d52a9828a0e040b4c5a302d14a9e2d0810d071646f2952c52102594a7e2cf83d50a454a5e3d587870ec21f1c3bf86490e121d62949c2ad056a407a943c1d51fcd) (ReplayFast.packedGroup 6 0x4ab29bac04526e718241645371801e007c07b52f9808e21921f8c58308460fc436692f8a6df186c30c8522a6db15f4271535f965a05bc5494b4fa6be4db45a790fca6db0a6c14f903aa6bf41949af9170a6d71c7c471c8e30b294da606c80f6a6cf0ebc2705365a4e610ba9b1c70323654d8638091b2a6bf0a5c889535d841a0cf29adc59302a920ee41d89049063222c4184817869a205a9acc3d5097210729abc07b061204148ec5355a466081a9a9c6b30f4d238e471889ca6a309fc38d534f801e01fa9a0c52925f148be32f922ea63f4c7c235530d8d6a4c1e25a8480a5fb0eac2bc4e638d66398a97bc70f16a9495630b8e9a97871d6c3b487670c2e17ec2f04bc19d361e825aac76316a92efe326875a9777085419e4547834a0f46434880680c70f442a387ab00c62ee629f8882976f192c3aa4ab78c060f2a2a3c0630a8e03c455b4143828602bc0b24bb58d361d8447085b30f1e029c1b1816a971b1d0c0944ab787a2151c2c493408a8f018c1e8853f0a8e220e2c692568a8f018c92a8ab702022f045dd8547176e160c1e8853f0b1a04e48f785af014e121c0a880e1171a1c3c44184e5075e2ed493284b70f862efc5dc8bc30cde4c32441c06324aa2adc963888311c24c1a92acbc10a8e2edc5dd92f701c2160c03183d10a7e16345c685af0e1e121c92a8bb9096e12ec5da8bbf0a5219bc27192f9101a1554478877aa4ab018c1e8853f0b1a16bc243870f0b064bf427284e3075e13dc5da9255098610f43e18bbf178602a4986c7610b6623ac3bd52fd8846018c1e8853f0b1a16bc243888310f64bf43378bbf09862ed4054930ca5fb203447883d10b1a1e141a1834d25fa055297bc3d10b1a4d02969c4df25ee111292ac423090e0f442618bbf015219bc23388cd088522563b188948a8f0f449318bb5177614a45e0858525a603842a38ab7171a1c3c271888311c2018c98392c68a8f4b4c5dd8bc107a2018c29f858b0b5e12cc5dc80a90b0a498c5da84c1177e14a42438547110616cc92a533781fa2cec38f850511fd4b4e1e8858b268149a61558ee299fb3c4c1558ed8908f0c8442388f6977b1f0c9284ba7885211725cec10301010f461e8806301e216449a049558ed61ea2446c3d508f920ce08281308fd701bc0818cfc87a30f445e047078e461c1a1e8c3d101c24b4c3d587eb177a2eec2be85270f5e2f0c392926909c62234419895512af1acc3d0495580c6255c4aa8b8d0a8a1dac3b38ba70d520d349169337173a0bbc40b52838a1a148409546b18c0e0f321e8d2d30f561fac1e88bb5177a2eec2be852717821ebc5e1872524d24a0c5db849d075e137c441887b0d621e842b185770ed60d840a946b18d2a1ac45dc83d325994d162a2864b061e1d6a969c3d1177a4b4c9a28bc0a5eb15f4293849d075e4bd29a2c0e1176a2eec2be8527268a138c31b889f095616529a4c3cd0c06116a9a2d26917754d0e0b6933b815a02cc01452d387a22ed45de8bbb0afa149c5e09283176e12741d78595113e18dc9694455896a115299bc7c10e4a1d6a99ac7250f414b4e93484dea58b144c3d4528184fe1c1a926c71f25d9465632385e099fb1514187812e9693182c4324501820247ba1e8c95512ae018c5de87eb19fa01dc03891db177615f42938bc107a2048c2a3884f171a18dc406870f113e23c45de857d0a4e14045db84a50b2a1eac3d7924d11d914062c984bf0852055422d83430cda4a043c185130a321d7c2bc43d1977a1fac0318cfd17762d245db84a5178225544ab807700e2476c03d85430afa149c32487cf173a0f4425c84011772108c0bb8ab70b46040496391ef025a029c1778b8d0a0222742ca87af17861c94913852306c2425e2af81528a030d8c41a887b08ce140427f82d104e20e045d343d180c61f3c5db84a5040a150c5dd83d1082e488c43285c50c0e071c5c6870f232a414c0e7909687a3018c252857d0a4e147c0bb8ab7258e47bc05383d110f622742ca87af071a2f0a5a4c95512ae018c03b807116914a06031854325014af62908130a56b21fc4515235820204c267ec0630a862eec2be8527178233f45db92b50a8e220c31b887b113e192491a84870b2a1eac3d7817717862adc392810123de1d4c053924f07a2106a91acbb700c6150c5dd857d0a4e255c324841d08321f4c28f851d0a22145c1ea83d7249e2ee491a848b0f56165295ac0630a8604ac0808177156d33f6031895512ae12fc2c985432506192407580ef083a10643e9802923b6144428b83d7077210a40aa857923ce0d823f5cbbb177a2efc257857d0a4e2f043dc8595113e18dc414854725062edc33787eb0f0a1dec1a1876319fa2e9a941c5932681289e08192c490db0f5426547eba4d22f022d9c8e110f61d8434d878b09fe11aa2a3c0e125a514961c5816680c7289c0be8bbd0b1a018c24393350b661f145df4063944e05f45de858d00c6149429585310b5e2eec5da84c32505018e513817d177a16348fa934517764a0c5da8a2702fa2ef42c6853324ae1eac1cc8bbf02de2adc09c8bc10f862f0c3b080630a8e15242c38bb709662ee41e9869b08ca224c43f8b9d1202043499b878e80c7289c0be8bbd0b1a4d145dd853324ae1fac39a870917821f0c5e18761171a4a0c5da806b0f560e645df816f156e21b45db84c90cde)) (q (ReplayFast.packedGroup 6 0xa543e55465820e05929f1c2ad27c54f4628593d0a8bf1684a2f54378afa50daa18c607286150be3b0942ea3ab10b48ea53bf80824efa987c593261d2ef629e8bbc8a4b0434292532f8a564cba0d0c18503411f9e01b87e6a86b14cca1a53ab8d364eac3c75463a3c212a4451946191aa1b5a92ec4d324b911e60498478a8bf13541d4854528bb1c94291545b8eca4ad2a2cc349270545aea2c916b054e0ac4813516ba23a45ac1559034a8b344f482f82a322d52096387882509c51e162c387850686053a9d7c537275d392e2c88e4aa8af23f4a2ac829085d3fc629985891c2d3a8605192d29c773a8471d81d503b63fc2a29c53d28a3162c92b544f8ee215e2a26c3a70756117284ecfb11f8e0a447d5505983da06aa750cea1213a073482c544ba72a4762861d3c5218551260ca900304523be2a20c7312881392e29c8e4aa88f14dca22c59109dd510e2a284d507521ca4a20c1050a4550fe08682eaa87b0c8c145486f8e521e9a1fbc49307ee21bc36b543b8f824cd2a1cd3d70d12196c3d054378a4e16529a5c5852696138a975c4a725d5470625c91c0a86b16242775433837a0dec175543189d60f32a17c7b111bd0c7e1c19320863b0c7c2ac831ca32b18fc8ca4d878c2e19842f04bc38a7a1f0c3928bbd0f4e2f0c3d1477d8efa152c3c24d718ce21b4a56ec17515b935862508c7c9a9306f41744d01843a345a677cca5161605cc53a45a78326064419f4187830e169a004c00904f533b66778d491ac207546764cef9ae233bc0e78d009ae307340ed8d709ac7016403e4d4da73218ba691c1711581343e6a68d0f043e348a6a6c21d0456361a685cd0b1a9a08946b14d8f9b1e0874694542d82e205e4517542b97be1edc5f254298bfe07d402081aa9133226445854278a3216842ce85090f8e1bc43ac542583f61bcc1364ce999d21edc67154238ad615a49ae54218ba60714014541d960a0ebc57f54078b42168ca03941d27fe507e9fd8b0ca83b501c2d085a315c230f4612c375184923162f788c4a83701640e354198caa081aa0bcca5282b05dc58554138412504637d835ca81f195c9aa540d8ca619e28e4c4632391502e01f8080a52b4a549f9452d8a5a31eaa03c5a3280e50261b7836d06d22b7aa03c5a10b46501c616836715e1501e2d085a306ca0dac57e5405841e0262a01c37516e950061b48ab0a7ff0ddc1b98af2a7fb01449f853fb86e231729fcc08f040d339e3df87b50f76339a9fbc7fd11b6492a9fac657040d4fce02993f08cef194c36187770ced2d961b78b64a7e318540db53ef8d7e4f5a9f6c6810bc14fae0298613036d4fa6318889b10214f9e02a80ba833b00d40ce53e58a8a1d6a9f1c2a5055240e2167c2cf03b2075c74442cfa07e077471842cd859e140c16640838a82151404153e1805e46c29efc5f127ba488433c53dd806a46c24e7c17302f229ba4e6c9cf139a00a29edd3db1f86408c14e90eca7b74f6c7db82a920254f6e14882931f4d4f669ec82a90526405a9ecd027053a43ba9ebc6590d114ac63dc92b0a7ab015c08e90a68d5b1ab41ed847ca3ab02bc8ea53d3881e17f402183cca7a3147c201812aa5a714a496940d78bf218043a9409181ae024401453cf8a5a4f362c08594a56b125c34d93cd0f1613e427f8595256a11929e6c901120621fc452846509ee165283dc0f125ad1f2e37e87caa0e3010c2fe840f07953fb611c93bc9c9703c42774e379c9640947f681d11c6d392e83881cb03ae392a838ce71039a41ea732d00f02ba3d62720ce6503b6073c7204e65a0e2073473250a7807e020a776d3cd279e429c1138eeca79f086c10e8f02a79b3fd480682211d9d4f169e29031043a3c8a9e2c22104363b62861d0bf1dea089c7ff5003a006430c778821f1da5430e11293c4a0073c9c81a821d21853be677c8221044e400a77ccef904363b729e5d3cb279a432c1108f32a79b088c1168ef2a797452485d82251e3d4f2600d801d0e5d3b1e01c803d006a3b1a9e3cf2d043a43229e2c22b1ff14f0e14f8fdea78344ac1489046a77f07b491250a9a1524efc10f821d1e0d4efe80b82251d9d42a68548ff504563bb27d8cfb1277e406c1568f9ca77f0aac1548fba9f6343c47d882b520154ef630281a8a77716242999256a77312942578a82a76f15fc2ca53b58afe128c2ca53b3816a02bc01453b1808a012427753af8b22385a5c7d3af0ce219bc5c753af982e19cc5cc47f58fee21fc3fa859b01520f4c282854f08cd4eb609f8154a757155423253a9850e1c1438187a299ff4e4496c92b7027205a407a810b19fd4e9e2b1856506794e961ea8477083909de29a827682b3164407a8158a7470d3c60e4281a3b60a028f1d39102d605a408591e2a7431cbc3d3414f829e15940ac539f8ec61dfa9cece9b0d6f1e8c35b87a4a737172414353999136201a9cbc14502d14e56287851f08354e4e2f591b1252a06da9c8c141020e059a9c7c29b05a14e361e883b0a5ab050496a538b8272054a9c4c47709954e1e2118468a70b083419b52ef82164bba447c597111d4e0e3b1866f0f014e061388371069a43d298fd31f02bd4dfe09d8152a5a7160c1d792d28ab7156c47a537d8ed21ea2418c4e310620aea9bdd19f22160a7c82a5379a43e1f729bbc6750f01205e41888168223035408852ad801a) (q (ReplayFast.packedGroup 6 0x13fc3c9531d884e19aa8bdc7010e3545e6285931ca2ef45ec8bc86c122ed568e9e98043079a181c3ac55a186f650cc17581c10101337e66f87bf193d335e66b87bf192d32f664087b71979567e17f82f5187501360268e6eab3b0e0c4aa559b8d6650eaa31c62b28c51a661ab8698ab331c3ca7f55978b02149c4125455a8aa227aacac32305d5564e300871aab231dec1538780ab1f1d843c0558d89b2135c14453ab8f2213fc9d5558b8f821c9492887530c960c42ac4c7610f1d561e1098098aab7556c65687b91955556e3d987af1951555621294bcaa5354a4aaa8c7eaa5312a4aad46998ce21e02278c53709e1190e2cf8425096a54a4971463b8c8618ea2e1c6990b8518ee31d85e0ab0b19d422155838852026297ec4d525f956062c08780aaff476c2bc557d893231e2abdc4ab095e31faabcc45d08b210942665577a01241841128ee2aaeb04141848d48aae70d2c62d55718b0210baab7c309286555b6303845caad710942405517827e545aab4c7e50f0154be2be84dea90f1d8c338952e837f06fca43556789323262983c425260d0f161e284eea8ef1094a3b530d884a4c32ab2d1610ef2466aa5bc0b1296d558e31883b12ac3218445946ad8ce21b5a341c4250962223222ac4b5084a1ab42cf83d5262a474c34183b908a9474e2f091e723a5557e1388a4ca9ef53dc22b55558952555274ace95209a0734848555d8712523c175555b892e31e2aacc57502a10f6e1ed8522aaaf03c409452bd8a1a4af2aaac4911929554e30188648b4f04fc2d353fb984a4fec61e44f5a44a22bc07a84f4aaa31524232554f875e2a3aa18c04728615536429881096cb0d9c5b2554b89de4b947245549808a4892a82c2572a0930b61b78c2caa8f064c0c88336aa8b0114a54554382e229eaaa0c5630f4554fe30186011c2d54f60b98a6aaa77173c34555398b0a2092a9bc57502a954d62ec868aaa67222c9975531915e1172a7fc35729fd54be1a78780a9fb1614a7e527d80be49f2635c02f034531966308c6b18c94d269a484568f0b172c01445bb90521e12260c58b098216ba13dc27b0b760692a96c5f7034953fe338877c887f10fca7f877aaa570edc72555298a2215e2a93c585169551ce2c79472aa4b12cc2d75523827e4d6aa90c68508b51f6636a87d908d5547e35d9504aa3b161c3c08555087d546e46a88f2aa33526c1364c2586ee3092a8bc35f02ad5456398837f12a90b9617283a2aa270dec9ae5511a4f2106aa87c34307454dde2c3835526ed54361c78669a20e3f5414e9046886319a4218550ba2a210f479155098b1a51a2a83c2d70a45398e1c18e6296b314cc5ac5279875249e2635c3af18d5541639883890f51540e398838926a5540625380a30ce6110aa7fc3ad0e123fc2a7ec0e5104953ee3b0876318b951e62119478a96b161ca5a54f986de0dac62654f38ac653caa7bc57502ad53d6a7a8c5706de31c2a7ac36706ea329aa79c57702ad53c6a168062a9df44841579028908f211c5aa54cb8b8a532aa27c5db0bae0eaca2754ed875610b442754eb827a15c40829481292623ec42754e9820a0baaa73c2370d1d539617582e30e5a0a2aa71cd6b1a8e0a746d34b4980922d22a70c045240d537e09d828ca9bb0114a6054db8b8e17243b854d981b20a2aa6bc0b700c953562998b5925ca50d27bed12502ba3df2a69c409182a0f2a222c3d924b9110632f8216822f11042a48444822b045c08a5461a8c223caa68d4cd0c0615e43b78688a5a3101c96854cf827e1dac19e54cd8c06197434454cb8b9e1a22a64c7631049531e3bc91a288cf02a42334e2380aa01f208bc1170232388aa62c1c105d5530e9ec8fc51f520a447dc45098a1215e244ac5c90baa1a2208acfc5022a39ca2cdc59b1129530630282c8a97f19d41ab877ca95318249034b478b222d1ca5454bd87ba1212a5dc5910af152e62cf83d524b952de05b8028a96b1d8ca5a445f8a1a117aa5ac34f26ed52ce33a80a3088551de25c947690db106c4368418a963180c97c54af83ca52b602c8080a5f712741d792fb0b2952ae240848507aa133a9bed3d726fa1a22a54c6a709e951c629c9470a94f30540955469827e0d7c0aa4c2d86d60d9c6165409a81251a457e54a587460b943be54a38fb21b4aa50c8e1116d527e07680f500512e661a28349068e2e62a4ec87911b1526e1c1876b26b95266585816f14e94d7609f835f26b93dce7c48f6104363dcaa4bc13d02a952560b78938a9270ea426a8522a92319cc369548f84a209343d4548d9c9614e49729470944f143c513548b9ea60a7c7855489848e091417540df81fe037a952c50d2549521e0818064a90b158c2bb8150a90704f42168098a903064c0c782e8a8ff144c26b828b05d151a61b39468a8fb05d40c08b2895af05d40c08ad6a8f7150c72580f1081204aa421c8fd10860c82a3cc4d10b062242a3bc6b511194b3e34d8791142e4e1a44ac135112924c61c48731020a0c24967488181622202497c92f126200a2a3ac947129200a2a39c0f102a151c60788aa0a8df0e048e2546d8a7612dc2d7546b82ea284a4fec17513f94d9e2c19366a8d30d941b48af0a8cf05d40c08a0ea7bf08ac9ef52b58f664ad29c1c587270516ce3d685b288f3158423c48e58bf22392a10c18f28414ffe1b693fe8f97) (ReplayFast.packedGroup 6 0x47bc05680b32ccf213c0a8566582f630e2b31c0ff168559865138130acbf150420e54698b2651a2b2ec5932a6e1172addc1012b75596e29184030261550639295412b5d56ce0c9818f05c5480e2f495b2800b185432b80049157236c91992030b7a22aab2cc5170a16147c288936f03f6100c32750cfa19e3fac0ea8e94a19f06540ed8e94834f069c0db4e59a19e0fb472c4e33806238cab2bd43b0ded59561c680b90f5215cc2bb84850a3e05b2b29c729061a151491687570bf645ea97ad58d23661c142bc43f18a4e0f4c1f892f4aca3517c4e3533f82064cfab27c291221959162d0876b2c8a15e2b26d64d15b60d24565564d868a0d4c57d564ba6f20292b24c655011a0294b23c3eb040d59161c1876b0a2656344aa824b0681590e56783af15a9561626b828aa97f094c242527fa97e028c93f9584911307ec094484786e2211a43bc5870a520ebc26f8889101a053c43b88f106865472b20c10505d604c4096963f80b2502ab1ec429109d58ee07095388feb1fd40af5639826a58de3878846ac6b04fc0a856338b0e52ca918d231014958ae495892d2c5551062d09440ac6304e449c893723b558be08188eeac5b071c09080e8aa771714a9d562b82064bc2635c5f518d518663e28bb8881718649b7840b2c5314dc1e651bfac5246fc8ac86c122b558a68ae91650d9e45a2a77d1232076072c84554c78dbe50ea8d3c0f1029d3efea6391a68a8f00f42a383b091733efc45c94eea0170ac48055627853643c2b12d625052a0aac8065625a03e0a7c874562383de490a40ac4a1075e2052355c6ab11194c7e1e9849501524c7ab10c545061e2efab0ec1232c39587e11d93beac3b00fc0fb8e22ac370ca414556198be208ac9ee56178d36126c3b092eb119e4b3643d88e1259a13fc3c55615820a0b9aa92c58b2a494ede33a8f2690871f949db452584e2210c92f446d833e15dc29243e1820a55d49ab806f0516174426b87050a4615e423683e0ac2716348fa560fa6021782addc53f2c1e56eab08c7c5110550ee35487672875583e0488166ac1b46e492648478ec609c41a68846ac170e3496356098f862ee296fc53f25bd581e1a9960585e20e8a1bec37d258d580e08692b6a3b3040c03891d88cff19fc92f54d58b123054a6a56018bf21d52affc7610f5a1e2aafec10d02cd57ee3b58360a493492445545c18e4a1e9a004c5b90b8200240d2555baab6328c65387ad194957e62fe83cca7f319549fc4827880e0f1a389c4dd0e2649c213dc819243e209c13d55f78f7a2f7213cc22904f119de2f88676a52b0234910c655041143ee30e80618332071c0308522a0070ad413c4677845219dc91081a49f774a540d14fb398fa12546494f9d802e003c0404ef98246053a14cc2991df23ecc15882971f750a667ce829920720a84806429985320acc80d4f9d9f3a3e8414d8faa9f673be47d9829f1f993be615a82af053a43ea766d0031df208b41118eccabeb1b14a0655f39c46015496380baabe317ac0d155ef8396068a002c1b7000a081aaf6c10d0ab257ae2bb816cabd31ec4ac755e78a7616b2a64c58529914dae3d7936a8aa7238443d869b0aa605749d552bb81724aea5cec12d173a04a2a69d4711c96181c07885910a7204a4a698398a59f123496755e585a6499a511c06302f6288a4fec17b13f9578eaf182a9053a43caaf1cfc905223ef2af0cad7159a05dc60155df9486060451d55ddabaa576e43684cea8cf519c502817714e15766aec95db1f5a0a6480e55db855e0a5c7de55d9a0763f3c14e90fcabaf0f5c20d55d58a8214f426755d388561212ae8d26724ea036c09553df887a4f7aae7c69b0aa5565e1a69596ab9b22bc90385ff0835572e47a88a5286d0246098812d00aa00fc0484785831a1e1490355c9808206b2a53c53901e6529aae3c701050d548609a80fd06e2057a25ac593084a12d4a9055c58bd2061cae1c3b110c2202a890c667042d43c6890901b21f60a8c8785121ab8640e41489120ab870a3c14b9028aaff04a409880ef0a2a146c081957eab83168c09c92fc9b4b56346d255bf81de053aa19c729061650ca2a9c87b11c2154a7d2c53d0b693b1e2a287569d833b1c7d28ec100763b5a7d2c033006e3e927cfcf9f054240a2adec13902d14c6637f94db0e3547fe7ef914305524192349c4d309ae1c6a2acc7310f51154e235846909fe4c622a8c5510f1a23fc48185050d26154c0af45518ab215448ff815eab7704040b555b98ed61e82adbc3a510162184005809d076156d601685e5087a56ce1f683b08407023c101405f80ba017c29181270a6e4ab27e3d57b18fa12b46514fbf9f7e3f1c1588f9eab6305ec03155af8a7a1f0c92b55ad8b0a2006387882509f22002ad5c53d0f86220aad4cc390f7230eaad3c9852b4b0414a40c729290154be3d78c3aa9030c34a4054cd8c8a18f474d540998ba1a6c62c4ce1a8121edc3de8ce0a813327c3d78ca0997b32f43d787bd1905044602e811091d31c6429b88e8985b30b4a0454598f76516223cc57508f123962a088e4a6db149c9b654658a4e54ba940c72d2501516e22594cca6cf14a49b34141828251929a3c583268d0fc624983f0976b1eb45da47f5892a1fd2140c15905014cde2cc9336902b14a440a47b38f66516aa2cc58728b113b63ae84ec8f27))))) (q (q (q (ReplayFast.packedGroup 6 0x1604ae592f6979308f4b114bc7a9521d4a5e2d68d02a12ea6387936c973f04e49ad4b41a7b23f1241dc3730e3e20ec92f4a3582f628d2562c0b926192b0e394864b06161d6a41dc83b157b03ec1388b4092c7258c5ef8abb8302018a55cc0f125b128ce02392d092cb1cc4aae496380c605d4562896512c605ecb348a32945b238443d869b09364eaa4adc5371541256603d8c1e8b6325642d8895b00c605d4b048a2d132a2b1a516d26324ca1634a36806302ea2ae44ca8175145a2aea55cc995158525ee246866f0ec257a434d8967a59a23aa2adc55b2705256e4ac85b112f658244b380630b1a51b44ad8a2d146305d45634a2d8d5205d456296171579259e03192630d522ea45e98bd50b1a4b7c0ba946d090e2aec5e6810128f62ed44b38bcf11d61c3ca93497b92b2018c932858d02ea2b0c4adc13906c205524acc063145a2f242d896091796018c96f848717721f145e3895909662f144ad88550d524b1c4b3836306a60e8c17891bd173d256e47085b3285e02a45cf91bd1571256603185b117721f1496f895912b613244bd8a2d82ea2ae2514c8cf0da516c62d895b1145128ae05c92a88b6328c4ad8926314561aa42c685b128da28b451996170f8628d299cc25704aa56f2518d26500c605ec518531b821a1ca498d47f581521fd2961c17500c51aa696186a899fb33f47a152558e52148a5d8c5851761470e08181309a471c9c31c875a8d531aa46914be381c2053a422c83523851aa6422806317c6258c4b294c7108a495403187ab0e4a1aa49f29694a4ab21145ef472b8e560a1a901c0312405205e38780e5265e0bd440b50f78e4a1504a66875a976314a42714b998e4a170492a87a2908b5a7442286a90f56257c4b08b990d661c94a1d93e4908b5a744228b9997c6018a422c84529e22b02422c7ab0d660e3404393390f491aa63d58b992bee1c9418f92c31762018c5f186b32a06021c9a9895706c61d7c3b396970f7a0d245608135285a25844af86a917460814177897d06c20a1c5ca8cf904e2403487b8321039e2112b4bc725010e5a5c5ef4bb1a58657dc39287ab063e2eb45d8969d8f7a018ab4dc57702cd5a662b79334ad2f05e4562569582fe28cab49c5772d23158c0aa568f807e03dab46c047079157de3d5884b1a454ce62bb9338908b211441c82cc97cb2e2407e8ab2902b160c40a47ef8fde046a27accf909e92d161b28b4497334b0c5f24b8b86a62e645c548378e3e03f41b583450eca09c441b4be580c62f945f1d5f717be1efc5f155f78f7657da5f2c7ab1a462f94a15c6b30b81348e031942b0f7a1ec45f04be5861e1eac0318d2314665a345f287b710962f7ab46d68d00c5348e3d587bd0f62212c5f08a2f071a348ab46c38d02e22b1236cc5f90db21a2ab45c323050d5a262f483e70d920ec4ab0d5610c595a1e32c86db26055a1630981d300a6069ab41c5391c2d5a0695293e4a7d307549f4567f80320a2ab3ec89b0c654fa630983ed006217bcae281870ce64fa2b3dc6f504d949c601d9270acf3014430981d5037159de02b812100f957ce12995f2aceb1024a46807ea39f079c8e75673865a0d82b38c613034d41660209058acdf010c55b566d8baa18041b0871b0b2204fc273468d83f21a32b33c1eb277959960f58754ac57558431a55c187c601faab7c8b51031232e99d88caaa1f01ec0ff54b3820a55baa46d48d07910f462fb83b307a20682a40d31102a1517eb17940a948705ec4818a42a4db1ca42a2922d24da1d5a60fc545183d25d60518675022d1fd607e871f06ee1fd2481c10123de25d448180ef01d630844bc8977267512561e9849508d54b3e3fc878ea5670404a2f5241884652ca610c90301d603bc08091ef030225a44b5933a983f0c3c0984bed8e4a49024bec5450e4a1f04a1d8752920725d4481897d2c16307a4bec9032c1625f2481cbed1846240c0c08bfe92074b1c1c08bed18422fc424c89030f5e301a481c7cf17ce2fb409c925f11fa240c41488a5286e3004a3888c7180e1c241a19570984306045f6c10116860bbc3e78975258e300c6108bed06c60e045fb925f120a216ca87814e9847040405c91ee984330743d88c0292ff04e4959497d830230224bad60912ce308c4b392df090e2ee43d5858d020247bc05392c706c61f144be897f184225d4606897b18321a6c1e9846b10fe24043c787910eca1c7c5fc880917dd25ee2c6810123de04e499f80af2ccd25d6931946d182e3064211869b259e11a438f887f17de2404404878f0eca2fe24b3c58d23ea58245dc815b12f626044b3897528e21d0cb15497b8b1a5824963813902aa59a409c85a309aa5704193944e92df04048f78253258d25b62c692f292cf2ee43d592df020247bc05392c706c604e44b4897b2902259c926896d120a038442d8b43129e0bbca87496d890e1c7c92688fd120218dc43f966512e24b3c34d896f08d6498c1e9896caccb12cc25b896f26ce25b220fc381083d58ae078858d0a7e534c09687e9078a58aa990c7c326271c94990433386664c4a90ac7530eae46541884c498e4a4c8a61cc4ab11c52bb69b7864e94af1c5c38c8b9a904b16142948824932b0e0490a4993932a264c6244995830230e24c9c9932cca295a4c9cc3913262654b34817515d959aea38874329a559a62c681390202) (ReplayFast.packedGroup 6 0x134ca5d4b3f8a522cfa7e6c4a7095e32c27d0cfa11e76463421d918e9f5744d48b082a7233d3e867d0919b08723d3a7d0c437087a3d12748c4a11d2122e645c8fab27c63e841558fcca04b32041d78c9e8fe71fccb1290f08fe7589c3f9500baaf2133a7d5c8b927c60a8c1538faa8b7316e41044ab787c62ada163c65727fa0b1c10344bb89764bfa1d9c3ed07653f9637293889fa300c4ae2432b807a0caa2ebc5870bad20de1788836837f01bc0df43d1807a0f427d8c53329a9262e2bf898a93af13644eb43b58bee0ed211cc239245d31ae0eb8c6a8db3196436c4e3385a65a2a355c0671c6509e61578278885710ac35544798ada11e25e6c041179910c604b843091d3163c4744e978ad653aa612c7bb1ae1285e253949093af1454a3f49af8b064d024d5c7af2ae126962c292f6934315d4a39499b86de30921dac03d076925260bb817d15b2240c52244958f16285c24a41c383860baa4a2c76d250124fe2c9859110c924f60469230865717dc9c681a081bb0cac06e91cc927740940ea8fe4926b0a741509064878b163c1e247138be61c4a494c5a30af214540b349218baa171c38d491fa7722a542538a80923306a491285c7001e085a487c5f127c1175e24792408b671aecb2a458989aa513a235ce970a4222b2221c443121e11ac49a89190b12584c48f894d1292251449c87b52c2e24ec2c694690bae172c345944c888724640ba8921088624f44e344439232163449081751232162449487ab0f8a270c4df869b0152126c2d988cf088524a69608918924305d4235899a923f24641c193208f231a6c3da8790922f161448b491993ae26e44eb890f02ea250a48bc353135d243e4eb846b121e268448b89951239245e0bd89189223028c79f490f923211ac4878911134a265449449118f860e34aa0490f927e14f4a3d8589132a247c487817b1241243e3da869b0936585c48b817b12220db4a348a2d13be243a48bc17b122d247e2c691f502f6247a48cc9191f61261e3d696169233584c29e947b08d616244cd8987137e126c4e1891911061d7c3b587ab138e276c34d890111aa110e6b8806328d2110c4d54fb193ae26e2766c1771d993e7e39287c12b713b360c0893893eb150420d49e38afe108c3b092b493af05dc0be818113ae24524efc8cf1ae1275e4eb899512710c7e39287c1063d277638f95fe93b71a6c38f878a93af11ac0c0899a93a71c9418f49cb8e4a1f0499148918f6a22422adc7630b2e108c2ad492982f624a24d8d0611e9e0874871490d82ea24324ced43526ea3fc22e9c38b2bd913060be89b8833f0e2c0cf810d2bd511ae2e984c108d605f448a498b8a4e4bea235c46b0ba626e23fdd0291f620a5414f8f9e8fef512476647f3a1e21e4c80596248f2743c41539624835f052c0d744c188d6174c2c483a71372126427e89391c9626c429384c1138513f60bb89b8898316043b1854528f604044c3965106e64daa235c5d30b121e4c18987fb13861674a218987015254843fb887f0fe604d43b1846b1356108c247858709f911ae3b1859d2886261c05495210b1613044df849b08d656bc4e347938ba61e4c18987fb927e24e23c9c5d302de2452235c7fb120a1fdc43f869b06ea1e4c23543eb87d650622e9c98b02ea174a4c5c18102f6262c2d1899d06264acc26a81391396274c2c9944e939726742d19443256626444bc8345074e392c4f389f50b0627c44d7c70f110d2676189893e93170c4c48e893f8a7a168c26a858d0272220c3e1944e8c330bdc1d145d38302250c0bd890d0c32009c00a801d00461674a21892f06ca0c4ca3a8349294624fc00e8023002a009ca3a8585128a24bc2ce8589074e175c26a85d30b1a58244a686bd071e513c34d888722e6452c26e814b1fa122461b4878e89fb165c44884fd08cd130629e84c092e70c2c98d478f8eca1a6c3c740878e4a1f04043495d84e20d9487545898b12278cad589da927b1dac48cc59d0b1a04fc97e45898b12277a307c72929e116264ed860f123226bc2c488eb11c250bc4c587290a7a24f22c4c9af13b616241aa834912ba54244ce45898b12275c2c289af2bd2276c29e89732c2227724b9c9db0b1a19b433789ca8b131d844ed9493135e0e9c2c48ff10e1225cc1a9942d0efe1df42c3866d139751344e5542d93b614cc3078919135e23ac470942f13161ca449ed42d1279276e307891913b626baa49c60f123226bca4989db82fe276aa49c9af0b1a56ac4f187b523ea277249ec1711279183e4d7860f02ea24f284ec13f071d183e84e89db0a7e167408094930c1e1ca44c5460fa13a276c2ce853f0202524c1d3860f13ae3fc439a93ba8c1f549c4f189af06da42744ed853f020216744ef87b129261c7497688fd1052183c38789728c1f1614a9389e3135e183c4b95527a13a58244ed509d830226ba814cfb1213a0a4c14e9028a9e3167429e9492a98f07d4ae454a3874e392aa3dc729285b168c0869492a7b303843e753ab8ade15a429146a5837a09b2351ced11dde087c78b45bd8d4616f43524c7586ce31d29a9c23b19f116b62c585aca5b3214c40f527189ce3882635c2ab18d5179e2f383ed24e1110e3378423091a110ca518468888719bc2c380bf25d652742214bdfa27e0a3c8874bd58c1245ea5e9c23320b12f360f894a89797)) (q (ReplayFast.packedGroup 6 0x4c8e99182ff05e2286a991cb5b05ea2872990cce1193543ce5ba87af16dd3f061b682f11b133f04810829d21d51a8e6c490b50d46087481345658aca0cfa7e8cfd121e6407415591129fa33f44815829f22854c6e2b0856501314c261d483ab08fa110a59fc583167d165e2cb9478a5ff4cec8f1521d820a48740de94e505d603649525183808250a49b98754a24f440c8938295230535e60468d792c312e2eaf18b8b1f594bf639482ea9a9f0a546a751ffa3fe4bf415582ad1f594bf67e482b52055254697e89511f694bf614882931f454bee0209224a5ef1ee45e552b58b9a177438d529d866e4a7419e524b8e4a1e8a923c50f256d43c62e285cf27411e7e2b9879f090943a629e85aea1c70a1cae387031d8d432e3b58340a12f3c2c80e821d21592576178895c9fa30a4414a90649ba3519c6e88e8382fa05bc5834dd182f6519a6c5cd8b1ba23fec1128ed49ba308ac10f8ef29b173ccc820821d21953626351822504563fda6c2c10d070e4d0a6bbc5130cc62cf26abcff1248e2d6266cc66f0f761df2666c6c128192f962f7803707612f6610e82211aad2f5e65b83af19b12f3e66687b119952f0e29b8522977b17fc0f7864e97673d140648e9c975f435479f821d209d2eae221939d0d7909063028241236d210e3dc8842974b1d9c3b48b9b27412e8645c94d90fe52e5e7418e850ee63a025c9d14f21fa0c6c8644b91ab4a263a5c5d02b05264072421c4a310864e0a0d3c6130bd6069a1f2c3e51c892e263378ca292af09c461b47198a6e255c38c8752957f55a42ca4a318fca1dea4b9c50f110a48e24abc5fd0bf6385a4a9c5770ac614dc1bc875b0c2e1d724a8c2a9201d253e0088080913318bc44c869e910b17ec3ad460f8c123a6a1f2c3e5210916d62958830835b01140d64505908221521f2c1db1fcd0f8626c958484fb0bc4a52426184fa098408295a5061a183c2828a3107122f0a130c54504c21c943e185b12b5e16d41f185630b161e844ab86bb099109861f282610e862ee2130c27d04c228c213ec27d040a22141f087ce910b0f9413e8205061e1e1c130888502ea2ad2442c70912c61aa41b6924d120a216c44286a917162542442c6a906da258c926890510b623f431b85b1027e22144a7834312a30e8c0ba82f11565221607080f117622afc5c942618b62584c1f289630a8a04044ca92b70fd21404ae3890312a6098405c8baa84fb584c13e43e587ca2212282c3872b751386337946128b10f964a883e509c205d43e78ab489c30f944a8817516b20c3c5de8963158e2afc55943e592a20c3c5de8d7712e60afc2d880e112c61aa407892df146216641b6924d0e3e2e2447e88ff0c6e2afc5f28b9309a2161429484e107ca141255fc91702ea2afa5c4c96317122f6448b8b9697131aa41b68963249a240446a84870dae1b5434d8b8909662f5c48b8b90971319bc5c78917179d25ce2d8896307c2254e07086a9174a1d840788ba121e22e221f0c30f020a1ca40de94b305d203640998729061e16742a28e970b1a0f8496f4951861e2ef46bb8963020225cc60f806f02022d0c4ca813902ca059c13080ad0172110c4a892751756254c4274bab86a60d841788d851756447c5d7869b17653616178834904e243a24a8c101027205944a880b9088602b44274d778f8a2eda5edcd771ba2376a5ebcbd917ae1a6c5ed48278bfa209a6c1c409261136066a28de509ba374a6bfc56d09a6157c5a488dd080e116a6bcd2a1283135de21c90e284f717d40d24009801209ec1044d4b8a261d62686c1f3035916de09880f6800f34342db80071a964efc0038d4b03da3624aa28d8b1b0235dc2b684d30abe08ec11e8d791b0a0a9c3bc8d831b0a34342b6855f1afe117421e8c169b13001c6a585710abe36246c080071a96144c28390592852363630487589b03001c6a593bf000e352c6c085710abe362611d81569b072d2446e840908b5360602084d309b2048c07b4d7d8086554a6bac5eb039e184c31841b98ae2425a003c0071aee06e469c81b09adb0f8c0424d3989a61364696c1232d1d208e3d182550f41200e1f68fd083671bcc3ad41b18ae2157c0a8418b8a26141c3ac40079a1a001c6b680bf049e34b2003c2ef0362001c0c582a3052206cc4eb8d79064635d20dcc5b71a19062e68681cb000e06e43fe88db104616dc401883f03160d0c2dfc5710abe05520c5cd7919e235d4161818b0b7e492a0c5c2c309a613640c580d31a7200fc07b8113060d33c626b84d9287916de0648cf0837306e42f185f50d26362a003c1cb03620bbc289851505d635f416281b3000e202c3ff85b70bee17c42fa85eb1afe36146c58d831a1a067410c86e913261a3c36c844f1b121d046c086cb1b1916de003880b0ffe144c177851503620bac0d981b9abde00d468640078a260bbc28a81b105d606cc6be82c50396134c00388230ffa4ad496581b91b0616dcaf7803d005e35fc9e98cf0a56b072c269800100a257bcaf88cf10bee360c9e98d7e83670a44ac68d74800f35f416281cb249635f416281cb0b7e4ad46ba818b000e06ca95ac51305de14540d882eb2b1914262838508a567164c22d52818c2a4fcc920d54d0d4148be155964ea2e714ac9a54dd1887a37428a5c6010d2543c629483532a71438e21d8dd2996712ac2578cb2a053) (q (ReplayFast.packedGroup 6 0xc0aaf4c365189946e65308a55153246e492f55758172140495d8c57186e29c4653883b18053376265916119ba33242478cd299bb132c8b084a72bd12f7666e8bdcaa9f29a40368a1ca8bf2a04aa78a7a99bb584c66e53fb82f6572a66ed57519ba2b0e6e38dc91586374266eccdd27f62c1a561c5450e5248b43e7813315861924a2f5575ad26566a4abc95718ad53d60368a7aa7f70e3c9fd914ea73b4f1c81d527f843a3cb2671c25121152f769ce927f19c62ee45988bdd29ea45b2671d27f273a371c5dc8b33160e2cc457b8b2f1632338c5e8876112f62f741b488eb164245b48a788e129960e3c3c681050e3a1514186929f04ca49b293fd27f273a2ee4aba55ed8e1e45c2abad4f522da05d45c48ca4a9eb15149c7527fa73a2ee4a7a914f071e04146e38dc90a8a1ca43e78cc3245a0c34929886324fe55d493655eb826a156a5e8c68f17a245b27d5c7252baa3eaaaf4c4cb197e126c8b055e3899e32c42569160ab97282450683af140d57260bd8a08ab77161cac74c75960219bc5854af995f256ec63a8caaab8b56746564af996122cdc1b48af8ab770dbc1ba8c58ab3b0dd41b78c5aa73b212c6e84ce396624e0c58c4bdd965e19bc58c4bd197a2338c9ce8cca97132e246444bd1ab3a2f743378bd08ee33fc422783988d3b172434e46678cce1dc2a0ed41d1601165e3b2859711fa4e22adccf0d203e087485755b79e1a407c115911cab3b19c433a8cc8aa7f54fc3454c458ec253c2399cc45236d070e39981c2ab233d34783cedd053e3c1aac6d035052243e2ab8d5712b0b19c43398c8caae332a433a8c8aaad329ac21f8a6ca18b40dc794821d218955760ca82b68acf159c22e540980d601a45b35317a812314a2a7c4930a6314c438f854e887f123421f454f8d360f4c2a744b989724c5ca5c555b97ce0dcc5f8554da98e3a12aa0cc050e1e3272a93c66f14d5515ea2b924ca9fb0fec2915349801e4d22527ca4f075e29429a4c429269125ee2c3897a8e271f04a7e403b80761c4a292c7650a493a5e0918e96a71b1ca49c64ccd8bca33326bcc21f1af10ece2f483b28f270bbc3c951c98d924722672cce52ab5519e3b5946697cb10f45f249738a4225caa90c23d2ccd03ce29c80f2885712e421544798ace11e2a84c02d2b6d4a368a5928ca4ff150cb2d440b8b8a102a2ccc58724fd15462cc855092f71ec44bd54fda612595a5f6c7c117d914961b985249d2f049474b50cf80ce433aa78c52b29f9512642b83a2a62f14743969316a503118c940499da3be267223dc47b02d50f6e2cf873307b54c7623a8522974b0ea41d58c128d6f2e9435b512987fe02022c7c94516b23fc402387290a7a167418587590c7e163c99341bd837a07fa875c4292809163e0a3858ea04344a4810829f21d5498619192748cd719ac98e856124c23922670caef05e22b6a181c303289133761c78c2d229d03ce07983c499b7337467087b119b5163e26988e90b1e53ae8f3960ea6031c9c59e91e7260113b62c784eca9cb134ca9f866499bb338466e4ccfa9ca1efc3de8ccea9cb33243dd8ccaa9ab1fdc35444f3a3be13ca181c2f906062d72a5dc7bb183931b663687bb18dd1a2e273868aa9670db41b78aeaa9470db41b48c2aa93b15b422e54938ae205b2a48d1592062073c84154898a1e14843a9547f85e246e2a3dc7292c2951e6b218ad09453126c34d8a2d14514b9e97386d699d3162c121845d08b612f446e467f8cfe1862673c3872bf933966738ce485cf1ca4082830d2ca60b9a3c8c7911515339667487bd0f623392a3ac62b07f14fb634393eca8e712cc955543f8e620e2ca1f52ff871a16cc9c8844325fd16ce1c685b3017214840b5544f8a1a143ca2747a78f4e1e9429095eaa8cf0e140a28340954b0bf41788aa4a8c31844b445449a8922952a27d69b0f45512617b8a1e97371aec2218b9a908b3a6c99a48318e124e7a415c271117a20c441584fb09f22112a1ec2f10a0950b62a08752a81b50b4a0654398f7e1ef454d542d8f7e1ef459a540d96621eec5974c738f7e1ef46394c4b93261efc3dd8c4aa7c71aecace53b9942e5274a8052938da6233c468887b10524a4c234539d8ce6258a9c7c7251f57035ca1c4d8da956132a66fc7550e461c6a663d51b1ae1331634d8494957f16043b1834d157d14161b2834504e20e8c282832099870c343948ec6990f158c2b98456988b17fc6c64c13890a110a424c70d10912de639287a8962f337c3de87b9193902d605a8c8694ff0dd409a8765273927367d59161226a0a8c15290552a8a3f6205ac0b50302330a05ad5ab190e331466389cd188a50bc482885b06da02d40bd8a7e816b212c3e2858d0a7a16bc3d5938f162e33140808c13016a18644ac8b78a7431c245a5539d869a14929c7c175190d4e36082830d291127360ba91bd162d02d62c6850109924bcc05780b501d603bc4e64c1386a6304a7a3cf47271a40cc1168edaa71b08a41158f249e8f3d1c82b822722c5224e0e78e4290e71d8438f80fd06ee22dc47e88ff105220e43bd87812b224e3a2a7d2970a9e224a21fc69b0ec2161c3378423259a21cc475843ea7130dd43c74431886215e29b9c013003615142a0807e85330a2414c5287a50e38ba9b5c193031a0a629a5c1cf20ed4d0e742903b03b6459a9a0c2251ce5) (ReplayFast.packedGroup 6 0x11625dfc0ab086600b45df87dd24552efe1f1920f17ca032c8ab840722c12b0e05584611e5a45b4219822b2c32201491d920d04964322230c0ab0866400c23092311d0a2f248b38ac321163cb44019157089e2efa561d00308c248c47428f2d017a2b0a5e4d0031792118681d84612bc63e3412493c6a48702549ad52198bee00f40e6805107d2570c9f84461a0764864864916f0cae02ac2198460a43340ec90c91670bd645bc1248f8d048a422c0e793f310161ffc9ee8f2ca43340ec8b780ab086649bc92144619e5a118490c526fa0061ba481d926f0cbe3882937d00322de02ac2198219046e490e79690c908c2489632b9219ac8e4832801d003244a08649df9218a44b400c8b692252192089479652259d0a49bc7965219a2da40ec8d7c22b1e59400e8b7916d015610cc8019167199a22ec45f9233241e46bc9128e85243243249fa808d1e5948660f68bd304661824305917122ae4864aa48fcea44b45bc0558433199a230491d88bb11b648940c3908aa44b02ac219824521923cb4046802d014946be8b780ab08663334460923b207646bc8648f2d241b00d493b51af815610cc66688bf243e40ec122908b039e58647965003a2da400caa68f2d015610cc01691af03de08cc9215003a2da02ac219903b1e5a00d480191afac924322801d03b015645b45db8e851e5a00d40fd8433048a09247c6808b018202948b087dd0826487c042961929de1d1c091917120063f3a36cc2190db1429e4579156a0b308649124d7580aa02020fac41303e932ce09190a6918f58ac90146dd8102015446341f58dba07d2429c6f30826133a353c4a5196502ae42991571aea180c5e8905910a6455c6ba86031e5a40ec0558219043a483486440ab90a6455c5e8907122ce1a9c20491611aea35f42c88043074e02ac2f58f2d006a11849aa87dd243e46c40e7908b031e01648d75355894a0292937c249017a3e326bac85322ae1a9c1f18bd1081241c46ba81ed115d48f604686551f9e19e4019923c9aeb459c8b691610d9e3cb481d8d75211603045614d75839e35d49cc9618915708648ef485391562f44429916d2463181482cc23d20b1214e4558bd10d4e0f8c796885324de4584209916724624d0e10c93bea4632f9443388c10bde02ac2d29231199a022c8b78fe51f1949be937822521920924972c0c11f1949be5f28867118217bc91895f5011a022c8b790c904b63e32455cf2d0d4e2f44937916d207622ac10e90c904923e3406091610dde539a455cf2d0d4e2f44937916d08c240ec2fb83e301561694918843922c21bbc209916729ce4324455916f2bd24b940e7824f21154b9632b81a126aa1ff2455cfe504a23e3484581cf11561ff40d05231806e48c41d8526fa07600dc1f1885317ca08ac433886911821f84052808d011643247c6926f019a4582937c41304b6459c666916e9a9b06ac657c045029d2f467428bb781923cb2561c24f1f1907d630b81f524dd1a9e3538bb72cde455c3538f2d17a22edc377916115861ba48b384610db602ac01b83e70bd2030424c83b11f1a32bc434824926861f84864903b043a02925dbcbd10d7e1a9c79680ab0b4a45b406691610de61b94263916722de194c9a1903b1a9a455c021948d25ca02140fb8bb6a68707b4020808100b60154242914f8ac254da6a6cf2d27be07640e4912319bb3be40424bd18d4e3cb405585a5099e45845618cb28d4f3cb45e886a722da3a143778bbe8d4f1afc74280cb22c21bcc372916f22ce18442f28e8519ba455c353903b268608ac6a6890e99bb18442f283ed2ac256d25eec2190d1d1186046808b08c243225ebc0cb1d092f467428f2d015616942678bbf81964582561c43b087245b4b379156918f02fc7c64853887610f48b087e38812455a181c6ef1f490bdeaa481568157212c0558bbf10120bdc0558bbf07024b1c13487e307024b1c134830285ef02ac5df8809177e02ac5e88cdd027e0e0405c820d238e4a72055cbbf05ee02aa3f1cc3714e22dbc17d94a2893f55240a7446184923e3217bc13f1b8e37247318dd105ee127c8a795470b4e04149c68729061a1514916944308c1127e35f831304a60954123824d1f1a45bc864908b011e195c30a820b103e214c05486a088c30cf4929864123cd0bde5838e63166609a45568ac315d652cc17b83a310aa2384a178b3081572efc5e8820d2936337409f8dd1093e453caa393a7015602c405b824f08c2169c082830d25f911864a1884f02ad02ae5e8849f26ba15cc106813f229e4324a4d8cdd08c208641898f8d2956023c1018251103a422c3f180530156169c46382e68b4f53e46538377186d127e66e813f04a609547c694ab0ae6169c2b08cdd118e054c06180ef29da3a1403884cf291a45848ab849f17ae33223d3c38d0d661e9a5dfcbdd02724cf45ee91bd2bde2f745df82672bee094c8a791b92be157de13382690a0257c4181c303294557c6644806301463cb2af7cbdd010e2efa316c8c9116a18b2af4cf8d2bc702fc7965575843209b25dfc84b177d528e1889122977f2efc66e531b841e4c6a5dfcbbf17b92a560bd8a94893f127caf14bbf977e458405c80c71f19127e24f8fcc977f16cc09c84cf0172140495d95752baa2efa8dcd4a32bd231c25dfc16902ca0d8c2908bbf02f646e25dfc2ef177e)))) (q (q (ReplayFast.packedGroup 6 0x1ef62b192128f471c9441146d18ac64caa31fd3b70f7910e6a6a89f8803f50ec00f80ab19ca1c9421c82550f4510e621c801f015618fc36885c1266a3a141298d8c9897312cad48c3685b70b6c18854d5a9aa1eec3df8b80a9ab2dbc3dc8b72a957094412685c099f7150404247a3ad261e8a667c5ff0fa127b672a8e81044a37da21cccfb287602ac00f8ce50e4a27b40c682550d6e1e8c30586090bfe158c2b9845d0ea6333caea8438a87702aca1d824b295533ee055801f19f552ae055943b048e170400f8ce48c7f52341e5d1630d8645921d5c6470c7e176c1d58b9b0795528e12b94f48c7f18fc3238b9904aa2112a46c6c70d9a45a26c6c5731b195136128824d2853170467253c7a15e447410f901ea76f4edc3dd87bf13dd4ede4da87b913814c86155915e9f9b12b47e649f7acfa20423dec9f713d61ef44dd46d18da24574361915a8da31b2c3689168a007140417bc38f04c5007e17b900303c2007a801c2f701560914a1d42f785ee4c8200fd003003d09ae3058049240e09ac16442f7803e164c1338269244611742ba82f6a4df164c9375321815650ec00f82690496091c99086f7097e4e641f28cdd17a14e662e08cdaa643164c379926faa6e116a668d26f19a1231e1f688c68c1f063430751538b4637425e8d48d17a2446c0e590329cff4bfc6e84e7b9eb607347b343ef9cfa37dc0608e1087d30fa48a983ef1cf5007e1348267093e007a1f4c3e707d239fa00fc0ab003e092ca1d5205a7ba43cc0608f87039e3d6a879ced3039e3c92840d4ef22c5336ea6a90f30f7a1ec45c140d581aa047c07b48fb8e5215a42b7807d010a150447d4bd197a2523265ec0c3018e000a5e8c1d3039e407a263c0bf0192384221cd3c722b610e4793401f803e1afc055826704d21aa49119399179e50a437b93b7098e091412493bf17a2513477380bd1ecd131e3548bcf276e488ca5193bf17a24204127824d2796131c6e894e1272a05aa263cbcf245a392c2a2819919b6131c20d83af0ae615d49028cbd067a46e2840d44d2101336e66d9320a94745547908225217950a63799429278e2f448ad80cb1e4d5136a518bd103aa458c21e8f248f4b1e9404a9690a733099c13493992669420683490871dce23148405399aa9253ca307c725266a1d548bc86250c1d007e0559399003d43c62a2831087cb52ac1f2469f9f123ad41158f5a866b08ac78f401fa8761afc1248247048a099c13486a91e8e43c4309944d039e40d481b8f5b1da640b432980530f121a7c464885103760afc165900d003e028c5e7401f9cc61e9400f8334a89b17045e793b7a9aa028c9db50f1a89a421a437c86f049a43c40e354f584a61702a77d033043e4302a55d4ab039e0754717526f997a49bc3d88cbaa9cf3d6c10f8f6ca9c301b40348cbd29e953565c08b870f6e2dcaa55d0331cfe07348424bc389a62f0aa51d1531cf60754840548da10a3f9c0ec9076898f12144fa84c6a24348141d78cda9cc7398c89087a4887310e48aa53998de650ec0c88249048a099c354939927bf456c79380c11f114e6698486bf27324f7aa26cee704563f9aa1dc24329a94fc68ad93dfa06208ac7915399a73250ec5e753dd9dce03047b35399a78e10ec8388f291da637dc75a8ee70ca64e629e3d50b087610dc7905399839a4a02667cccf19154d566678c8b191a1ee464452778c2618ba937ccbd19710de638b8378a4935034584524182ee2c2291ec30f1ba148360b78a72a40b33441d79320970b32643d78c9696ff4bbc8f7416da5de05b25b8cb6f02ee2aa219ac3350e0a0a324fccb7116fe1ef45c249ed937e27e43de89ec982704241744bcf979e304a8d8c729062121a605d88692409429e2bb935a9d0b17fc2c9944d031a4cd4422863f1d092f4e0f98bd2a00722bcb2e4e858b2615cca984bc1a55a01f2437c38910dd1436285850d0c4a2f0267dcce519c75a4c99a4cd1997a31f25e7cbcf0f7a1edc6684c13991a323c3d78c8897a753840a74bd19bee3a0421e8e7a979304ec07b4bbf810202142a2962e976f194c940486980ba02ea3f1c50b0ea50016919800488c3264c17a8a7287d70f8c26443cb8752304a1d8cbb92bb907d61f183ca8343185492093fc815707d4055923117a102ae23081f5015610cc81d81a103920fac74282512116073c8b38cfb07c6103c8ab8bbf007a17dc1d890c910d21f8479686dd843a48321f5d03b039a338a0d0d03b03ea1184055843307d63a145df90c91e5a00d410e920d0fba487c8d881a10bd6455c8b381fb081e33ea1f5c3eb22c2032c79643eba07607d40558433089e455c79685f7177e432410e920d26f24f820fac0ab086645b40fa91670bca3cb41f58bc903922edc74286dd22c21164367860b24462f4ca708219247a432236ec461176e3a141f5804117920724055916d1e5a10cc12b824b1f1a432404582252832207491d922b006e1f8c36e4bc988c245b40fa91671e5a0944845861304a2422c12b8f8d04964324561c655044a49220fad16d08c202ac36f86171e5a2b0c1f58bbd03ea11840e4824b2192185c36f8bbd07c602ac219802d24561f749078be5214d0fae0558f2d22da10cc81d822b177e432404683eb24192efe1258460958702ac2308f2d0c2e1b7c8b68ac320762ef412590c9177e07d674281f5081e) (ReplayFast.packedGroup 6 0x2aac394810d02ca029c51e83690d3622445da890110aa233c475887f07461b5423482ef0c4e15244188758892b1d84a1788fd10524e0c51e8495148305ec51f4495a4c6125251ec17b1481125638f869b02f628f424a80bf01864ce47014aab82f628da3fcc7f9122e319c4bd80b48ff3309c4bd8c2889731e1c25c879102660e3c616853d2ba22e347f6858d0f560d0c3fc817515be2aac5748af5134a1c3ca36952511ea2b8c572888b167d2aae33f891712ba0c3c5554af595ce2ba451688eb13492b7e56f891715e92b3e33780e110ed1fe63c3838f185a2b3ca92817515962b24568942f0ff25162567c76102ea2b4c8608ac924c61c7c5678cc5017e030c6fc44b99fda0d8425c89fea243282c4bd8a0889731e4429e87ab06864594a9284b906d205d4ae4945911ee216c8905165868612e40ba817b06d2282c516885522430e8c17e826513f512e60bd84b8a1bf29044bd8a3ea1832b4c4bd8ad0947305ec51c49ff82ea05ec4ff4fed8f221f143d58fed0266264c5c6896f18d142ee129850098d3427448b8c68971b51c40788b8c98d331a453f8b2aa13b05d456c4fed8f221f143d58ce11f563fb41b48343213a0e8c17890849edb16147b6509d90aa2384a179084a11320ec842d1bd13253fb60bd8a629f5705ec5224ce18f8a2c960ba817b1421232690480a911921a8257dc38321951e463c8896f0f221f143d58bef15f6582458ec17516712bee099834315f60d7c4b18aef95de05d46704aefa5be05d4577836d0746215442b88e1145a21d446f8b250a961554259950116392bee09996090a7e30b41c795d115b705d457d8adb15de19fc4ae830f155d2fbe0ba8b34953f126cae742f985fe0be45f7479182f61f143d5834315361f0c54f8f8b148e51ac4048a590e3e0bc41b683a310aa4aa447080b90f213e2e54f8a65068651ac7d5890510b60da47c54faba4be46f452c4f8b874646f4488ca5905e2291a23cc4a70ce62442235c1390ed60e14235892908f256f225cc17514050ef61de84b89edb1d844004f5b884616627a0c17b14193af62c380b49c5f37d49a08e529c3305ec54f4d7b82f651aa6acc58d256e143c2d74d4d94ee05bc5864d318b1a4ba42d749fb82f605d44fd4ce399c63862680cded1c02087c6f84ce39c16073c7044bc184563c4a5d2cba5043e08747a5486f90de3af40658f969757437c77d822b20092e9682e82251dbd21be06280bd1e81069e0d38ef5018a3ac20d3c0bd01963dc2055c0ab003f069c127801e8d73338c5e743e987d234c20e3c5c51755007e0d38251031e131c0f28ba500b221bc67282670d52007c918824517821ae46808059245a15140e385c51a4648dc349849c9a0301f401f814e99c744846684bc1803e1ba4a2681a687670ecc6444bab8b9e1a4235ccd591a0235ea24ec0590a8a58b2244cf6d043a3d6a1f7cce31bed0ece244849d091631e2018c0310765035e285851d01ad0eae24784a51925069e5e08e2f034e007c1d5863f08720fbc136823d0d761ae43d18257240a110c3b3949127da3eaa1f7c63f1c5e007c0d386590bf2185c35d825517550eae71794a3003e069c1d583ef03f607dc3aa82652d0d0eae31f8e2f003e069c35d826507561334b438f1e9047353406688229e3f1c94a164e7b81b6499a72ac5a7160d38be5e08ce49b1b05ac6e84d4d9e46032473e4d31a2b239f41f691509a5f021471185410086105a671ce55043a38ba5ecd0c1043a40ca5e3c041240d2f0600f86db034d2dee2c994f68e2f14dc38b875296ef04e484e41a799c6069c67249f9a8de37420d3c269003e069c7f689f896d3005c9a749f984d2336c0d38249276d192e0208bc68c1f192c3248080834f007c0d389f9047a18142d09699266a158c2bb868b0dd21bbc98495210c1d27e64fc826919c927e600f81a7047a18146a6448998fa1224649475180b612120d3c1a704a617043a84899861e543a3f1c515025d1ede009802501ed1b2e3f186248a1b001c5ec8d14834f098c5d281a70d96007c3a8838d0c7e0eac91e850c8ea33394365c269034d143639281ff0c6a1d6c9b9850c8c6b1804b0045bda05a42ec10e8f1e88c700fc5e042db894a2da20d3c2db034e094ca1442db834e094c9cc801f0dd20f945e8961d029d069e00f8263034e10e42318f671eb639ec0e581cf1c223dec7c3873f0bf259646978d310ea2148c09082da88c71edc00f81a704da086426386350b7a030423186cb1e5118d62fc96590c69118e06093dd1e523bc430a84630cae0e6c96c86a08f6f02fc4fc463590a6104c2248d8c8b7b02fc79141a7803e1ba40d38f671eda3e2c7ad8f870c2a195c2f581cf0b7a1e1c66d45bd8d7e22620d3c01f0dde1ba435f93b7260e16f48449165034e40da2dec6bf29aa1afc23185bd16fa4c349058b7b09422dda2dec4630f6e12ac2de88c9116a214431a93f321094c1e35f8b6f260e5356841903122b2069e02981a6a60f129424c8b69260e2daa9dbc01f0dde1ba49029490a3bb47745f243efa76e0fba5e3c083178d0cc619895e4a8770f8c26753b7a76e3c8c05e8f84a76f032c0628eb491df015c477532b808252a2879c001036d1d1639b874521e5484e39f87512cee43ce9428bbe9d0b01b464044c7898e3ad40618df69b1b121426649f9a1e63b9a411c0cf1bed)) (q (ReplayFast.packedGroup 6 0x1f142c6884921d2121c29e811706be018c09f87ab0b3a1a5c6568c09194219c4acc88f511e6222c46a932f0dae29dc31392bd02621d6428a827d0c021a2a34bc35f027e045c3e287ab14821a5c336868f08d2294ea4c83430ec2294c243834302de29bc53685850d3602a4949469786be0c4ca4c83430ec21a5c529cacd160a53c4502469780c619c4739826d039205747bf82570492093c89d90b520fa1a5c9fe880b04ea082c0468f16948314f4031858d0b3a4af409881330a2a28f451a8a3fa4e24c143454a3d96160ddc61d4a358ce209f250ac58510e5212608b8849161a2854aab8a2382de29da50ac11710922c3462e8135195a1eac6508585142a30f41b89637181128561a18133117b22f460448498f8a045c4248361114e266caab858d0f2209f40b78c7524c623a4a398aff16060994035869b155239d431587d11ce1212608b87ab1092266e73580c91e1d21261a186ad026621249444927aa36563a491c4d32a7d242653a8a5d140a29bc5358a6d0b0a57aa45eccad194222c453b48498f222124458959d161522c6a7d94f090932c141ba8c548d5b266c356479194ba0dd450246ada7fe2b822e1c10d132514168de8a52826f05d450a912114a251b447a93fb10f225d208bc137022e1f0c282890302f62922282c137022e1f0c56e427d9ce6032478b4137944625bc2c68a230f221f0c87484870a7a04e408b87ab0686170c10c835f04fa549425e815101c246f40bd8923124e296c53e8a8d14ce0bc41e9876304e20d9428283a30a9a155c09b885510ae20d4420887b105a20a4166831d08ca22f43c0861527ea1954385884884fb170c1af87c314461ab408b87910f560d0c458817b150e2a4c533866f237a296c387836504f922c62e1835f0b1a288c3c887c321d2121c35681170f560d0c8de88b10e1205ec52d8a8714ce0bc43378365294922c69d783ad02f6296c5438a6705e219bc51f83652891170e3e2858d14461e443e190e90d5a045c3d585c3097a2424458870f146a53fc51e88f52a6629f251ec70f027253fc47a888b257e2ec2484ca230a7a1eac3e28791022e1ab43e185c32a4a110c1b08343121228d43388809147a0bc4a52836302f628a64928cfe9213134c09c858d0b3a23a4345899d0a7a54942218361101243a438493af16b2111c97a9029065e0c9c9cb8a350ce242a46c5829f19fe093c7f782cb132d170e2c683430b8628a448483e328da16c44f0c8b12b3223d443c888b265e175c546490991621c3c484927319b12426387932f167e29f2458c17b1525170e34783610b1a43a4243853d027216741a18a4107c651b499485b10ce228a42e18cd911ea23cc43c88d50dae189c221859912ea175c21083ad13c240a4aeb91e68b8716c433884430b1a43a424383430e121c2c38693af075a28fc468826d184a1b5c1c081c90c2218cc67f88b10306278448485c294830d8440483431452290466c88f511e621e446a8a350cde1b5c05189751c0205ec1f68a7c948304e42c68151145219bc076899d0e12355c2e482891e0e028c51a4a3f90ea20a4a8e4a3d82f6296a514c17b150d288e51192df090e1e445c681332c1214fc35681170f5628a425e8a3d06be5744616838f02ea2bf45788b2d12ba09c43878743220928f60ba8ac7165a2c5433895990e1e23d4479888b11aa2ec436b80e10c5604a41878ab0945304ccb04834314520d7c6168175163e2bc4596866f05e228de38794a494534b7c24396090b1a05d45638b1f165a19c4051870f0b324b4c2118b1528da2c9a512c70f25a510c6197843094471f0c08b89df82f605d450a46ad822e1f14356960902ea25bc59b46ad822e1f1424ac7c3092911ae235849582f62a72234c58d096643a208bc46906be1e443e2853d0f560d0c08b8809092a240c7d58a230ce21a660bd8a37285e0db447e8a29105228f45289525147d12564ca822f8f5608bc404817b106228943388a2b14a628a45598363119e4e5c0538a9e845f2024448411788d20d7c3c887c50a7a1eac24a813313fe33840ba858d21d2121c4fe8761068605ec08b8a0b22421a6c5599263119e2344503887b10520f4caa88698822f05ec4fe86710b1a0d0ca92946d14821a3c5048a0711ea23cc051887910422354118822f022e1ab40ca820107da34022a9c69b0aa6277a559c69b093635c2528c66f2b7529069bb952514111256234835f0f221f143d58343092a29045288b8d1062297e96f848714be12dc2598175156a2ba45718ae50ce22aae3878ea094bf05d45738ab515d21a6c663959894a30d0c3c887ab149720c4500c17502f62802520c7ab112320c44c9449588d20d7c3c887c50a7a163424a90e928da549424389ff171a12e4a1788fd02ea21d45598ad128f225d225cc175159112563d5909d02ea2acc5648ad30ce20db45144469897225bc3c884b91fda0d8429e87ab068611a444891bd2a4a0d0c24a836915560da4528945911ee216c5204495949619bcadd88eb11c250bc24a4a4b82f6297a448d1bd11220da45258aaba8fe50ba4bdc97b14a305ec5284a4b949605ec5294a4b86d228b442a8a4187460bf451cc2652645224624a8831a85e0db4a3f449582f6292a234c53d0f5611a4a928a39092a46f45554495a85e23f44149383148111a62c690e9090e04e429e8a39092a) (q (ReplayFast.packedGroup 6 0x9b43268cc7234a4dd40de446182524af413688c30c9a493ca2542cf8b1a044417781170f8a1eac93187c30a7a549422185510a6230141678733237a1182167cb09059e4832298c35f0a7a54942c690e9090e498c1778343176a1ccc8de8a8d0b1e53ec2ab8c790a6228e61808a3894fb0d8c53e453197f614c45f3455794ba29a451d8a6d149a0f4c34d871f0a4a155c94b4bb586be110c167899b02de2b341808265155129060b78acd05ea2b82167c35f05de555c094883301de08ec11f82cf2bf211742149661138a569c49b899912d228f653f89c0859f0e3c34b82cf1481154608882ef022e1f141a183610aa2301451e8b090e6620242304a3d8f8632ac65487ab12472ed45c6920c8aa31eac3e2811702221f0c1b0858d21d2121c29e952505de16742a887331012163c08c887b980e567c53a458f947a29da08cc0630ce20d84404813f06861e2c491858f18f21a6c99c81188b1f1d845368a4d156649144ed45518f56045c3e1853d2a4a1634874848700c60d0c08882ef0aa2154c61487ab022e04443e1853d2a4a018c2c690e9090e0d0c17785510aa6331c2c7878b1a99163e3e2811106c214f4a92844305de26741369433037a0dec08787412b66163a3c5c7610ce21ab46b888cf11a221ec47088290f16563c27f85490b0a11946484cc7947a31e4633959f180d31e65ff82f5186528f660482f51879154e53b8a75140a154c5364551aa4a1634931813101f220ccaab8c79195a320464f8b0b192e30ec51e852907a602a438f855098f304a407780e1106604c4aab844318f227146048c831942289c29484292a721d7cabf4c798ec2319c5ff8c91104a31e2633c7611566233c4708a9f13b602a4570499b94ee1e4453b8a5d0eca266a614c16f1615046608c8ea4984b04647004a9394ba26fe92f8a4c8ee3549453647338a7e48d2088c7c30f8a309429e8111022e3014654835f0e6632ac4dd89bf0f560d0c549826d061e0e043b84a93937626fc549923504a61dc65398cff0ee13096399811702221f1462c8cab0f5625bc539908918092ed66028c9d2a821614622842f14e623ac09988e11676264a399c1170f8a04445848bb5027e0d7c1368733061e4832399c111022e1f1429e858d0b3a018c5498249241a4af409887330a2a28fa5dac7c50222045c62c8b09195232ac3d58c0514fe2eae4c9813324191dc66228c9c8b6b3114602427da5de4ada088c7c502221634874848704fa1d343a1873d0a7a04e408b87ab068605445da835f1012018c612831103d6078c1c092a928de092412b80b9014e147c31285b50cda1a3c3b8844912521d7c61486ad0da6233c4688a9f0c6e325c5368bff265e32422dad2a90172110c1c0939102722e942da8cff138a1a6c4d645b58886038407b8013008e18348f3834104de1ab46568c0914ee32842c2870f0b692e965d28baa985332b46048a7729e23282356c69b0d59309e5ff8c4519213096088841f176b09f4088896f06c246f41328310951b301c6568a8d14e92bd6628883b18612b4e6568c091942323c641870f10ed294e34d8bff190a2c0c6198ad3192d0446088823f14a51dc62c6859d16b21dc40a594e494a71634874811106be09f43a681170f56294c186830b1a9a2a7411d8bb514ea1e44a7d8af515a2498c259899a95eb277457a82530192030c75d4bb5890e01a40b78af518ea498c2598aff160618ac34d83d31bfe02fc3ec4af59c0238e474f80bf039e386c1278e4c95cf2aa4a018b6094a70e3c34b89dd14a629061328a40956b2ad4571cdf9017e384a55ac0c901863ada529c23b14a637e474480bf0d82384c12b8e8c94a7032479881db1da91fd66008bf117ce2fec5ff8529026a1fd2520caa916e62d6c5b08b5114fe2dd24eece8b01923cca2a7cacd188a2c12088c11704fa1f143a1873d0f5614f42c6859d21d20d8409f8111124619b42a7868e822304441b08327064616348748063156a09b41bd81eb13b904462c690e9022219b434787710a9f12cc55a8a531a9904462c6806306c204fc0a890e9090e0d0c55a826d061607ac0f181110a9e0cbc19489dd9a9a29044ee8adf02de2b3458080a32b212b7e53a8a3b140a29345358ad38b0e21ca4eec13f0b3a12cc5298ff1088e40a22a7cd8b04c6353434a8a3d15a635c40b788cf15c223844ee41118b3a09246c581111a9a28f43b08ad302de2b346228b051fe22f0c23a83fb15a605bc5708b030a9e2bfa569ca0506ee293255ac30f04d909f655a827c95a3549c53a4ab584a62a4e55a8a928e67054439986a2956b03240618eb2933728145348a6d133602a42818cc493372974502813513352a76554816f14392a4e6fa8a35817e383a4cdca0514d229b434d931e84fb163408b87c50b3a09f409c8d59256e16ac28a852113360d7c51f95bd256e28d44e1835f00c616340568249152528d61af8a3500c52a4e09c81510d46063402292ee933709f409c925b0b1a045c3d5859d068616244cd89c519fe22f24cdc1390b1a16742c4960324b60d0c4cd8a7d9092556c54688b114fa2a4c4cc8cfe952720ec4c28cfe951b316c41d8c3a94fb315441d8c34909329741b98a4c8d5b29b46488bff188a325a34bc6ad283e30f213ec8490a7a1a5c2ce87c50b1a04fc1af89232aae045c031827d148319c4a4c46979336) (ReplayFast.packedGroup 6 0x23ac470942f14be12e22a4c111026e1f1401d835f0f1a048c2c6813f25be1674238403b8f0e1f14232813725be14fc08887ab0b3a0d0c2218549099201c420484130802392c438803b01c2048c08e814b06c20974616838f24ea170c41986fd1eda1fe40ba895d15d11bf60ba90c084bb1ca4ad287590a46213c431856d13ae51ec12e9404807721c409b92df02221f142a484c90812392c200841300e201dc1f184430f0e119429f859d0f9e30b41c7803b254a1d6495a92f08077048439e87430a46373c1f08d3d1b96365c37e82a1007521c609b92df02221f142a484c900f60d7c13645498f0e1f1423281370a921e3a419cc6913251e3e931853f0b1a04442ce83610d3200fc0a580f101d6155c1c7878f0246229c11a8265281658fc13188332b465274b1748338a261c9c8f5478fa4c609946ba4557823a048c01f84430e5256942ab878f106243ac014483180b2275cb17478f807e4f9c6ba825d012635244eb86d58af21c14a6c4699a4c614fc2c681110b3a05442b88575114e099422e8043177e1cf45ce45c38f0e30b456d4549826e4b7c09f907b0a920d7c93184430f8a119429f858d02221eac2ce834304c2141438e878d0246170c19283270d3209b40fd825504a601bc36a8ba50d361e3cac1884e8f1f25c441889888dab1a7422495931a9615e234cc03f031a4bec34c806f2c79170e09b87c5088615243c3835f04c20444931850506861eac23292df027e41ec2e1878d024614fc2c6859d0daa09b49df81fb03ca01bc3c78d8b0322084c427478faa761a7422495930eb2144c2bc91eb065e098a3c6c13f0b1a054238ec89121391b56931850504c21d8409f84430a7e16342ce805527ce003c010821301263e74978830f01e24bd41a0856f0b861a646c5866d147e1c743c688fd1052563c2c2817515d220c456a4699a3be530422e45c386de0db45648a5f132515261af813724c61f1423281110f560d0c4b184ff0a0b1ca408287cf061a00fcad044ff95de2fba232c96f026d0be605391bd267627a44ea89c9131a1c7c662422f8202136407585230e7a1fa209bc78702221eac1a1813705f21f14592822f02f627fc0ba87610a7a16342d7848700ce280c1b4883114021ca42328a0922425164a3688eb11ea281c47088710f1a13e427f83f3075a572ca22880d2621119639483690a7a54949318a0b010a281c3c7869b145a0c2c1e98901119e23ac43f86d508ca189c2a493a10eb10be609b858d02221eac1a187f124c651b417c817b0b86437c2c6946d24c620c428291bd12f5170e2c6853b0b5e1004204926324ca1eac2ce8a63148a2a0c1b485870d322a447f887090e6a221c2e1925c8d3304e495f8f6c85f31e1c09b822f8f5605ec7c5413782ea04dc17c87c5045e04fc2c681110f560d0c59289ff14961ca4406948124c651b40bd9120826f08bc1af89fd02ea1f143c3858d21d2121c17c822f0f560d0c59289ff02f62834acc88f311aa2acc5058469026e282217cc17b28d608be1af858d02220d0c3f8853b24ca498c17c88090f5608bc7d58b8f0d310be6088858d0fe2499440487ab068621ec41982f9122120cea36883307462154516817b151521ee0bd8a9a90670db40bd8a58901b015c02d91f68fe304e43f8801d29011fc609c948116d2003400d805516fd1e463e28a728e670c3c5a143218ec24ddc1904597807e4da22abd21d2c81155609a8596823332843b081188aa7323c5fe8c4501691546650855118010b3e2c39367135e20342aa88f10f0106f65fd85571905057e62e8c51262e4b346294119994202d40de8c90822f1e2c24d8c26822b154c24d8a6c82231f0c08882ef022a1ccc08b87c5023229cc60282f5210904663d58117059e04540888119237a0d0c177873306be057c2c681390b3a1624546858f14fa14c452888eb11c2493451c8be68a632ff417a8c308643563c2c280b482bf297453b8a7514d64e0c47588e1237a2a4a08cc11700c6044417781150e660b3c3e28119191629cc05180632ae21a3c6124119822e044417781150e6616343e287ab0b3a0d8440490e90b1e21ec24385ab1456046208ac1170f8a1eac1a1811519522c243e18923195504563e18115059e163487485ab02220bbc08b87ab0a6252643d5811702220bbc2c690e90b5614c46a687ab022e0444177858d21d216ac298835f29f6057c088811702de2b3418082651539057e1af834314ba281451d879114d604d49c188eb0fe22104470832125da0a44281815f018602fc11d8dec8a630d7c1a188330d2e0e3c11f89dd18ea14c46568c0718b630ec292c1350a4922de1798c3a8a6319bc6478c5117fa118653f8c30822b045c03182cf0f8a1eac1a19571022a32a46458b090f8632ac3b095bb11d6238445b8baa822b1f0c3d587c5022e04442c682cf21d216ac08a946d05de11841b0813f00c655c42ce8d4d0a6211c613686a506f650cc171851506520cb42bc846f08e2098a298ca4115bd118603195710686555c094813110660d84070814b01de040c29889c3118627144e384609387040c07789c313821182461c7610aa216144128aff0aaf21cc6174551816a30d42c38873160914c608180ef12d225ac230ca2729da02c4ac34115890e1a3c031957105de132423081150aa506f634d896714a10456177811500c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8208ac07524c6163429e8111182a04640ad811700761eac3c8811500fe4c944cd805b23e101d608c815b0f8a00ec2c681110f560d0c09b92df097a12cc0da807506c20be4070814b01d60c8417b8cad190632841728c0885ef0bdc3b087f507a2209462a8a7f18690f466178a7f189d0c8625984bd0a7a16742ab42f980ea0d8434c813685ef316c6408c972b8a1d9409a80a90d363314281931e80eb0d0c3d5803b0f8a046409b92df097a12cc0da84430222019c1af806305f201d465689c5190632846048c990ce214a42c2870f2b320fdc47a862b11162dd424a84e280eb4b7c25982f700e90be696f84bd0a0a044217bc67102b6319c6488bff142a30ca03ad2df0966110c25e84870b1a019c4e08c9f1902325c29480a90d360f4c3ec8a9f0c5621ac4678b7307e61b4c03a806f075a19b49788ba7109d06d66548cab18fe301464e8c950ec214a441284d107a6038499b87cf132504de08c853d022e00ec3d583430f2229d453b8a3b14de1614387842f11d6238408a8a5d27121dc208ac11700761e4408c815b0f560d7c234811500c5046629e811700761634088859d023204dc2699471182a41ec39a962f2c6104de088803b022e046496f84bd0f560d0c09b8361036a2c2c57f8acd160a53ec41280e10d3106d696f84bd007616343d5834312064bcc07081b5195a320c65082e5a9f620920dac03b0f564b7c25e84b30a0204442c692f3007e03ac0da94fb01c2240c22187c506864cec17c8825134d06d622189c1267504de1a187ab00761f14088811702324b7c259835f00c6107c2328b0a82330b94502411782de1f0c2c681170a66044460a84d305ee0c84089803b0f56046409b8939159a24dc5808b0d087e2c0c1e88af310762b84394880d00fe4a7c0da810887a30d0c3d5803b022e046409b8b0d06420bdc5808c752b7623cc46a88f510f210fc58184a70b1a14cc0888c1502260d7c03196331ae2057ea3684210d2a01fc9928750826f0c843e2858d0a66044460a84db05ee044c01d87ab0b3a04e43f890e928da53941f1840908023fc43a18735101a2f0c03e810d039204dc0af8361043210c4337912d07a208ec813443197fa2bd4647415f89a600ec2c6859d06be10c4031899d0d4504de089858f0a6210fc63c411986421f1408b82f7022600ec2c681110f5616741a18cab1612301464587610fe2161c874946d090e10242008c951fe2108c38487350b3210bc5e1806311d604341af88e102be497c4c941178f860c8417b84730f8a044c01d858d02221eac1a1846b0aa61fc4874946d090e11d43378119022e018c1af88b129f622f45ff87810d5a259a08bc113022e302409b8c9888eb32ac2da8c9c88e7161475e42f782261634088859d05ca1f0c29e847309a63054474926300fe4c9400d801d00b2203459e87350e521c8c2138b59029640a46bb93010cce0bda239c7c30222044c172832100761eac1a1816f08d7153c586446596122c345828b030ce216144938ab2864300ec1908c8d0f8a32a4089858d21d211ac64f8c2900761f0c65684a70b1a04443d5859d0fe21194a3684090802152c64b8ff10d361cd49668bc3119e043450b8a8d06be018a235c03b02261f1419087c3191a32a42c18c2908cb00ec656858d02221eac3f8946d192e1194031835f237a2a320dac0b103691196211869b27710c86088811305ca00ec61442e58b1a498c3f8403b8f8613fc3e2846b08ca0d8423a847306424b7c29f803b0b1a04443d5859d0686152425b84b9185a2c742d8817515fa2bc4a2c82f105c916c60ba8b1e8a930d0c22184c900f601dc0388409082610047258b1d04ba30b40ba8b1f165a2a943378a3684bb0414ad287cf061a476c12e44ff8f8a119423983210a7e54943c7446b88e611aa23ac4730f8a00ec23a449d8a0202e4264447392de0c82232c3210f8a00ec088835f08ca11cc24e847525be121c0ba8b39158e2c7c33880a304da0c3c03d94d3162a2894596449d88e611943e2835f027e0c8401d81110f5611a483d84750886498c033817516722cb4563894b164e2c54acc870f0a5219c447a83f7111618ac5d88ab1092b038403a806f25e111d60ba8b3688e71194235c03b15b9119620f83218076277c190803b0b1a04443d583430fe2498c232846b02f6299c5248a8728b246f447b8a5b10b60d94b02446b8f8a00ec24a44658b1a04443f8946d0886498c1f183210f8a00ec3d5835f0b6211ac0bd8a49150e27841c08a28864300ec70c41378e1e3d6a01dc32106c2099401d4121841e520a01dc3210f0e16342ce81210296162408881370a7e119401d946d09725494078968d023a00fc1b0838f185a502cb1f8d750036016c453961f046a400c239962f1a3202fc69944738e761cd43068d7682430c841b082650f0e04dc23287c500760c84088961f114e0d0c3d5859d0b1a14fca3684b92a4a3ec42398121071e054409d9267185a170c23a895102ea3f045a0866f15c911d63c38c2d02ea2b2c564867f154511ce4198bee82431674088858d026e14fc2328787007651b419084b9071e0d840a8857125be048439e830f093a148c23a8473046a098a25cc729020a56943e7830d106253b40a5940b1a920f8436a4321826e00ec29f95250f8a11943d58343027e0d7c83d854904c213fc38e86710642) (ReplayFast.packedGroup 6 0x27cc25d84c089ab0d4c4f744c193e625dc4da83a913de0d4c3d887610746215447088df172205ec48d43a985e20ea44c744bb86de0db41b48941131e20244cf4443926a4f0c7d643a985fe569448d43a7874e2b644a4887118350e9e0ba8c0486bf040c39a87432c5e04c2164d35d00c5009ea4d80628047005401d87f7029e03bc8ed401d86be018a00ac023003a005448a887103022472011c01d002a243448a401d803a1634ad7801d0b1a00ec221859f004604e49d68588804705eca4a401d82f6130200ac0152c12135400e85df1271007600a960902ea13f200ac4d5002a271c0ba894c802b172c2ed83a71c961c6c26a85450886167ca218015004e008c00e88870076549425d92df0b1a053c9d683a90d522e8416482650f09221e766899113ce26e44f8891712f11fde01d933c8e6743d48a6829522291b562a2929b27c9177e0c0894289ab005401385df076311ac28043a98a8a110c2cf83a709aa0ea408f81230a461cf439f83b08d5325ac0ba892c8afb315462783af18a1090e12187f700c72aec0314261827e41ea102c5270afa1b52031c06304c227f443882048c334e4423595bc84c3098410243d3a71658ec481420587a60814ad8960b145d0f4e4438062840b018c4438be111622eb435483d31746497c482885b00c60da44af89612b6228bc2808101015a02cc4278b95068a1864399820487a74b0c56083d30e521f3c0998e9719cd211e09a88469163018c44395b1145e489c5f0813f24b60d8c1be8ba300c61aa45ca82f112c622461a9960c910f05d4560487b8e121de497348778076469a438c58d00762862435c3ff081a148a419c1d324ed20c630a8ac290573a8c0e6909e904b1b2436290570ff3426c0e68e9e8feb3dc47b482c71f2d1f6636086c5232d1f0e6b58de103b634123dad0cf1d2a4a3c71a43b38a9e0eca3c8cd0f1a151e3e6c78d6a8f17088c7ab47778eee3ab41168f608eef08a41138eba8ee3109c22d476fa636525a14bce61052e38b23a8c539115e4ec4a5496828d4f1a9c3a84757827e0cf23a8cfcd196e1284664471d8ec6565a38bc70f01ca45ca37ed07f1ca2075c7f946d58cde28c49da46d399be1d6a152c2a51fbd1ab603791c28d331c3c5d84697839638f2347d05b2272075c75145518a8a15443aa8757298e4af2298c53115d919fe05c95bc8cd709c41a690fc8b1f5a4c925455b8ab605f42c7455b8ab62a5a306c7630c19199e93a937f24cd18361a694f08baf441c18c90cc8b870d34af645b58eee3a9a2d8d09903aa465a2ccc52b09c5163e0b78b308b073d3c3bc8f528ab705dc509455785121fca2aac863239a06fc09745538cb21af20dfc019129d02de05b81be8aa355149958128837f0f740df442d80da51d2057c5450c924d6403b8071005202bc21692dc8a9f12acabe454ba2fe0c5c86c454989323252298c73b250914b6021967489bf1ed426f45258e461c5a282c30d28f50de639183788a07171c33544ff868a20aa270c56912a5137e1b4867e80ff01fc67444b98f76138224ec72724a51256112893c88eb452cb364473861a49b2238c345168911ae05c8443267511a63b78bba803f1eac00f4465a37a3742230c171163110fea38947c88633bfc1159008883f149c29643f78a6e1d4a1f9c38b258d0f4ead88a2e87a305fc509432182f62a5a17cc4ab094a31da17bc03b1ba10b96a388c9a84db161c2ad422f891e08ba12ec1f70eb508be2eb88cd270d06f63d68a5082bf245c4c941118b0e044201dc03b109504de7498e07087a3aa208cc1cf1ca1045e0ba8a08822b1e0c939932e82230ebc294870f26ca137a03fc58b00764b0203acc2d0d2d00ee3e1807500fe59ac03f92df090e14fc03a803b0b1a04443d5859d068604543e281170992127425c869702be046409b847329f608bc0da866f14a215440de82cf11d60384470887716761c3c5f3422f959a2bfc5828b090e1e2b3c412413798b6301c61d85251615045e3e2811500fe4b7c29f80750076163408887ab0b3a0d0c03b807128da104c2008443022e0d8412e8697026e057e6568ca1181230f45868c5d08e658e209bc1190d2e04dca7d815f036a19bc5288a53259d06d662c8c0514fe264a0afcb03130e2c2209bcc5b1952327c64b8555161504666468c8f17fa2c042308c50822f110c280822f267627144dd89c1135a261c4d44115822201fc96f80751b0600ec2c687ab0b3a0d7c3e28115096e04641a1835f00c655c42438995022e04dc239813f0146057c0de8551075e14a416792d3268e038438788fd15a62cec5f3415f86be04fc1868470826f11cc6478c77016a2ff43b08873104a4f64618411980c655c43478c9f190232341d780a31e71045e5808acd15fe2c145558b0a822b0d7c03a87c500fe4b7c08884c900f609b203fc075022e00ec2c681110f560d0c5358a770a7a1e4453a8a5111d623d447988e110f2235408a95690b0e305408c835f15261ca4406946d00fd046603a8117007629ac2c681110f56018ca80815f142d04561a187ab0076045c53b807514d629d43c88a5111ea222c47588e10b1a29bc2688a3b0e1e2cfc534811506be2a4c8de946d1211045608b803b00ea29ac53783430f56294447a888b14761c3c59f8a69094e1634031946d0f1501d63e18075022a03c483d813f0d32)) (q (ReplayFast.packedGroup 6 0x49d44318cc28167140405680b3109e4bca10cc2192cf5018ea898062829308640a4428384320a0a48ac2191229135610c84d48243048403144f5843213d23b7c76f00c527869c28062838f08640e349df843254ea4eec2191cc5127e10c849e8d3b086434e407f80fe018a4b3c96700c51a2e10c868a93af086497d49d58432460a4e4c2191c41110610c84409233086448c49c7843249c2352c2190d49271610c954893870864b394475843211d2073c21901cd270610c968693730864b1149b1843233e24d7c2192bf512d625a8062935b086498149a9aa2e018a4d3c21929b9268e10c9424933f508c031499d84324ef24cdc21926e9266610c91b6932f086491149918432486a340c68100c508f611e8062847f08fc031423b8476018a119c23300c508de11b8062842308440314235846a018a107c20f00c506a610c81a8835708640d5426784ce018a342c68500c51a4610c8690842f086410b46878d0e018a1b0c21906c109961328062841b083403141b5836a2ee24c7c01f2245259600f90c8920324e4550487f820a0c344b244e599462a54272896f165d13960ba8ca289c71a4c8a5956c88cf0deca624435836a328c0bb8984836b0e9c4c287ab0076163496f960910ee121c0ba8cab195232743878585131e264c0da8377249a21cc09f88fd1202054c31b887f01c213942718bb109ee31fc93184b71916325421a8466931f163401d872902661f3c74b8154930b25bc584815f82be582cb048181165d057e0af8985166d057e3c387c702be2636280896d015a02cc4c4c021109d057e1d388771656163401d878702be4eb457c415f9312057c59a49898f561f3c59a80e10ec20d4cad6498590e21f1a4c1ce071e763bac4018f488d2f1a5c7fa9007052a3fda4c0c21d0e19001646d800492fb07449fe497b803e45b24bcc7610eca31ba00ac015296d25de00a93b289db005427640af802a02ba1dec015077925c600a8c1292d700545bf416d802a05b2422c015108925a600a94ea919700544654967802a4fb24b1c0151679258600a8d848d6f005435b44e1802a13824afc01521ed254e00a8b98929f0054b30494d802a295a4a5c01525dd252600a897c928f00545f64943802a55fa048c015012118ee00a863a92830054a664455802a115249ec01523a524e600a949e821300540844935802a361a499c0152329051e00a814685030054140492f802a478a496c01519fd213e00a884e8ebb00543ae472f802a1cba495c0151d35249e00a91da924b00548f34923802a47a22f0c0150bc100a600a8028886326c4abb821f086124762c490c91dfe089c80449158b9a54d2488cded039637ba486c2271be9242e48590570436436a485c22904464002484c1d31d95241e48381d92695241e7f381d3203d13f69f884fd045208b476c468f8d1e241c0ec81db1cf1241e727902a91d300ec3e348cd8496090a461c229045a3b4245ec8bd264240c245ec2a3054e414a458c993187619bc6184301a6460bcc17e83011499146e1f1864e80bb005428d851500ba051c8fc802891230d5c1a88b72910f54a463e8c930926328a442c60122f5216667287c71fa120d63f68d531b6e0a7c6c847ed8fda353c6b247ed85220aac6d047b79b7635ac1488da68f0b15143ac4721a722202414494668e1b1c3478d829f1e011c3614882ab1e1109f600a827c8dfb419410e8f528d533d2482d821d21b91a5e34b90b7052242aa34bc2ab053e4292310cefd017e3dd22efd39106464b522eec6fd0bba074434b45dd9cf2073481545db8b3e132c1b38ddc8b9740141138efa8b13162410d927e8b1340ec1108ee28a13142481d8ee3045a4182284c509235e45b2284c229044e3d3a27ed04f044e3cfa279c4f309fa43bc150913c89fb13cc1568293221913ce7ed8fb9052a3f1226ac53709e5130629b94472a9612ee1ff8bc288e336c41548d408753401c82f82251dc10dd62bc85090a262214349436da026414c14a902286cf0da41b3848f093233221b4c49b094e12bc65f436799a6129466042cda17244fc1128f1c83074cc422c40fb802a4854010c0fb0042060c0be8912856f50dc8eb8ba88307008407d817712de24da08dd46900c503ee0c08020804b0754714402180420d9c0128175128203ec043863e81f700940c9819100420d9c4bb81751282519c4cf89ef06d2263c1b282710ec613541d48907030650f41d1854d10aa215c42c8835108220b441487ed059a0c744d28b4b0f022794384870b0e1a19542c8853728e2392448d958b01c203ec55e89eb056e13e43909487023618840e6880727c10da6398818f03260e2c08682ec86cf26d4012d5ab004312ec01080250f562ee44b4803b27760d9a012c02109760da4438896906da00921b3c5dd0b9a1c6c3db936a804b24dc4cc816f122628f4ad3402189760d9c1b48871004a004c010801b06ea05d40bd890b17721eacad28947125e0bc44484375897621c40ba892a86d312ec1b48871132e27144c0803b03260db44d1838f08e10db62c6803b27590da625d8871129627140b895a512490d9e25d803b0322064c1b1833706d226044e289a308e20d9c4cb960312950da60c88193097600ec1b1833706d226641b98375130a46f449b43698322064c01d8363066e0dbc1b68369126646f44c144bb936a) (q (ReplayFast.packedGroup 6 0xbbc237836d0dea3f443b98447239511be04685ed087657d4223d40f117500b64e3901b05fe40543c9823f161e0bbc34b90170bda00b435f86e31fa21dcc22391ca805b271c80d82ff202a1e4c11f90170bda00b423782571eb1111e45f88b51066111a237d685088f09447f1402d938e0bfc80a82ef0f2608fc80b803b0d9e0db40168433087a3f948088f59099e102405e8e2a805b1e4c01d89c7047e2c3c177869705fe405480b86cf06da00b4366901d0caa406c3fd87ed24561f743f0920f0faa21f480888590f2e1e640d7875908de111c567402da02e00b401b8e2b202209442048fe3099a074c309847715863d6217fc793047e2c3c1778697138e405c80d803b0ff61fb417f86790d7e2ce42989019166e1f42298c6bf011a195436193f5203a206440f8851241e1f5443e90110bfa101c3a591cf1fc625f471581fb27aa14c23e8c7d1202200dc91547d18bfa101c3e881fb099a38ac23b80bd1eb12ce617789c7019a0db259bc6170cf21afc17789c70f2608fc80b8b0f0d2e195480d803b0ff61fb401087dd0fc2483c3ea887d202217f442c814b029a3a64519c6630bc119e617789c70f2608fc80b8b0f0d2e023432a8679040d0bfe3fd8433087a0bfa33cd01b0bda1fec40c881f241e1f5433c887d14652c3e11a8792946710cc17fc43b202228cc1b6415f82ea0bfc0af89e6938f1e4c1558291138e2c3c11a90aa961f0bbc1718793047e48bc14882ab161e02fc7bc4b0f85220aac6bc81cb049e41ca4e3c29105560bbc171822b058244324c0c98105560a446d149819ace0a546a842e38e1a2c3a160c7f3047e20d43fd814b029a260416082951aa23b3c59c8573142a271c5ee945b202a10cc56f901106da00dc06094611eb2095c80c42c18fe608fc1b087fb029626046b38b390ae60b04192803b15f62cda160d01b0682411412482c1072e3d8c0b4824502ba0b8c57049818fe61fec11f814b05560a444c090ab0492091c7bc8169220a09140ae839705c641cc1628ae096731fcc11f803b106a1fec0d789af166f285442c483d9b720a7c6aa430587220b1441e8304965f356c6cc82911b5525464a88d88965b4a8c9b0966296571684331933493a7274c6724b278c121b4a591c5df25452c7e1878784963b4adc58ac10d1cf52c4e3aa90f10ea51c765b08b730e3a2db2587cecf052a3b8257ec92b0f512be614f8df295eb151407b4acb96162c1c3d78b0c95932b2c5644aefa5921c0406e8e3302cd2b6651b8da51ad20a7c6f34a138fe23742508c03b14be284c56c8a10929f03bc427962f129d2bb638194d8822b28dc1a1870f0b0a0452552c03b15492ba63dc8c56800b00143fe4ae59b4e35ac14f8de895bf11448fe4ab1946e2b7c3a38ab095bf28dc9ed95c715bd11c62388d5e95bf2b7c7d39053055a408a56fcadf1fae0aac7e14adf85520ad48994add80ea543256acf43053e3c12509ca370076297c56b8ad5140628345098bcb141d2b6e56b8ad514062834509871d141d2b560bf8ad495af2c2c56b8a0495b328dc56a817f16162b5e579860d16092b5651b803b16622ca43068af694bf00ec0ba8ad502e6315c64d8ca50a56297a56aca370076297453a8a6f0e3a29c255dc73105d9110e221901d1576444a569c075071e4624823829f220d2b3e2a084c495972b2c82282a1201d2b2e15a829d22092b267da8fa3053e3f4a563d189208e0ad47ea4ab19562414c80982a11f4d2ac65589109053a3f5a560d0ed20460a7c8994abda0aa3f6414e910a95770ad47de4ab3a2fa40f414f90fe878b00ec1e28ca495630a7c15a8fb6878b28dc01d8c5714e230dc40b8c9a84ef008429a83c5076e09dc98780ed155711ac4b54887894a3582341c1771601125e2a484971f8d152625284a709c9125e44384970d0612bc6454497892e1522443c4e519121a0c24b4493895e124a254c03b155a05d45b74497895e126c649449389362a7a248c03b110e05d424984e51626124459144938076125c54f84931621125e2548497161d2a960ba940c953f00ec54dcb21152b05d46494a9380762c640ba8c88952351f4546cb0502ee326a508ca0f142212a45034a8b8492091cade4a8789ca2a0e0b989e694fb54f46444a73941a05fc5944a6794ce40041158ef694cf087c1128eda94c742cc89b82251e2923a637388e894a70f842a291cd0516294c7634a5f946e0d0ca644a5bab2a0ba252cc6ed0dd248b252bc99b0861294e3c285c90a61294627386030d21292e8518ff3053e41d221fc03b1ba228dc384870f087d29163928954946f00ec51b8c03148a2b5a435c6072b461a4c4354a49a976300a522c03b146e290c6014a418b0a10ba51fc36104cd28de0bb8a36947b4d4c4dc8754946f28dc51f8a3d02f228da1e2c0f5078928fe481817d147528f60bf89030076577a51cc31f06c128de566803b15ad18c62f2861303aa18c2518c0c91db128be4b3845c945b17bc93d4a29938a0542513d55908b9289631285e0942f267422c4a158dd21bb43aa4a0b8bd20f9c3089562940300ec1a18c891936300c6528ca7022231f24fecf0b1d920a847a949f3992e1c3c648468f8d521a3c4f888c71c0e38f410e8e5e93e3434479d821d209527be0c084e493cf29cc4f38175142127ae0bc84e493cf279c4f4c87109c9279e0c08a7293cb) (ReplayFast.packedGroup 6 0x6263518189044a08b48588b7f215d06263518f111dde2dfc1118ace81c7204444d880b10c20fb490186730c6100c635190b51e2e0624110911d146e587c5bf8e2f225a0fb42f4846f227a4d4c4cd81e11f8a41f402881871016542443080e3006111be110911d16fe44b42f48a370e1211bc4e281a920b23f1427985c90022179c14588c510be0c4c15f88db246659e483e824f04a23dfc298913a88df0fb40e481e120fa10de3098633116621840519202864b0d5cab942e983d6277212ec1fb04b90b0e1a9834514c90a4e3878a40851f4a9c6e841b98ae223bc49341b3821a4cfc3e78143109d062e0c585710fed062e2698b3b11ba28a40c581b9036615b42af845d016a133c14741b389a615b42af845d016a0a3c28985070dea06ca147cbdb1a3a348421b8d1e837306e40d8418b8362062c0dcc9a70479062e26984d9051e06e4149818b1452134c59d88dd09ae136428985150476586c6788289000e0bac11281e11a3a341c4d884dd1a490a4e0c584d3167623741498bd51b010a4e26984d9051f011407b85bf14521454283961f0261062e514818b1b6a367c1478a37047611bc14a899b1bc90a3e0c58d9f0abe15c46e0828f000e055c1228d73145236d4119899b16ea0b0c12582491bc634d430a80530376202c5f587cb048e0c546e6428f9b82367c5148db509a62cec46e8dd30ada157c22e85710ade080418c833f073a15f20c5c56d0abe134c59d88dd08ba28a42b8856f05260784122800705d20cfc5b485b72a8a1f84046818b0caa36f46cd8dad16c20c64147941283170784aa28245000e28a401b843d064a36a46ca8dc5052a305c6e28a2916761dcc6e3818b0c3a1bc45de47e189a62cec46e87e08b6f091400381e103720ba651b823b138a4d4c1128b4085270ba42db82928fc3347468a8d1116960c6463245b7808a28a426984d90a2a141c2db42e9852628a40f682e8864b023491587db0fc248cc3ea9221145a0c643bc8da085d35514a63818a8527157c2b88b390ada157c2698b3b11ba117459e8a29064a144c28a82e909a62cec46e81b9146e26e41498dad1a2633d469d8db3087a0fb40728a788527293c17a8293171e3442149c293058634da5c7c4d3167623746cd8cf31b3a10f41f68a78949f134c59d88dd171e2e440728293149e366a5c8c4d31676237469f8d4319d610f41f68c3e971f134c59d88dd1a3a341c0728a4e945316fc0f5823b0abe15c45144b6996d237041128d1496ff22ac11d4b759a4a08b46f24b3b9676134c5ba88ab0abe08fc6bf88af0092182c2b884d709b2144c283871b0eb20c3c8f94b759676134c5a4857126b52da611182211a412d866ea87791b792d2e68a87791a492d1604c80289683341c69282a11a212cee2b8855f1676587c0aa4b3b967601142888507083607bcae64b3b8a22141c59d841b13722cf611d81b8967715c42af8b39ac3e055a4eec1ef0eb525f64be822113b9259610d8d08920725947fd8227120525962de8221120716f4779821b1da922e66b48d6b0af11fce45c80d90fe61cb22e5d0c50b96088459c45898b12240c804822712c92ce610d8ede85330a6439648b991721cb2494d2b70a3e04e42c9842525c61e5c4944b3791ea22949e64b2b909e1514356492fa72225dc497497d92fa3c32587d1d9109d2bc68208f33044e45224e3c6cf0d92271a567d11d044a3c32521c48706ce47b43534a178cbe1c523c5cf7329ce08a43c58f72937b053c9ad803f124d06ae0d5814e891312244de48018b2620020d5c605008a06aa505c8c32b6d27767fb8eef044e42ba4e3cf4b22d2089c82e49bd9d623ab410d8eb49217242c84048c391863c5c113902692fb3bbc10d8ed09207162477f47778206008a2c5c58b21d11a7e3bb869e918b41640d48011245122fe9d18bf6916b269c0a7472d8e5a0f6cb098c029153042492c80288917122c957487d98320d245fa472d8e5a0f6e2d283db2bc11cb6b09863b948657821edc90307b510ae1aa834717f10f6e2d2817d2bbd0ef621584d30a6a52e41ed872d077a18ec8e0439f873e007a42cc76916551c9e3648a0a8d971c9c36541838b26060a102c7b904091c861c28720885b12b42164467821e119a3ecc6c30fb111d623a823e906700f4a9641218162048240fc9ad047d039e073823e86770b649b1427f86f6551c492833b08d209fc2f04801924e05523f6c1930e0217823efc0210fbd1f8e0fe92128fa31acc4ee44ff85e213fa1e7c3cf0bc115962b185648f331d841a988008f27073c72347858dda090a385c997142d1b36a04954e8d2f4f1c34b8ff7045242d234bc21b0446409a2dacb970d2e16d475546978eea1de47544679990232348128b731d0a3a42317d16117ae3cb2298c657011e082a237cd9f05263512223cc3d02ea2bc2192c5070fc50bfe0f889d685c71ca43c242c1864a092c522415f85fa0bcc570402d85de0b8c4e3802d017e3d62016c02d04920bbc16090a8805b0bbc17189c720361e4c11f90170bda0bbc5878697011a0bfc80a802d20321b0430884470cf23f8c0af853108de0db20afc23f202e19540c485ed0c5e22cc45491cb0ee61c2c80e930b02be26f2298c793047e405c17787fb03ba14c47154679a7ea55bc419453183ca58fc20488c52021111e3c9823f202e1b0480d808d0bda)))) (q (q (ReplayFast.packedGroup 6 0x4472173c26904ce009439681a905721bbc50542b9a232408c0cb889082bf0bbc13482670352057c012824305de09a439682670352057c012824b0492091413bc2b905de1a7cb09827685730d441ab88b7112109de35f801f0a121bd437884fd17a20304139cee71e522edc793423180ea4f2a117caf1045e08b41148ed4845f0cd481641c7848606ae5458dd082bf09a40d581910cbe1ba4376863502bd06ae37786db0dd21bb40128267004218d48bc8fa504e6071c3488845262a06acb2f89d50462430a0d5c6ef0dda1ba48bc8fa5004a099c13481ab218616241cf822e84e71bb43748635004209a433e815f82be1cb2118c589073e0eac5e7422f8cfa4c541d9415f8602258c9f2402b92fa56e2012c025146e09a4015896f237a0c02015c02b2c3e009417782b9146e00ec13382690c62065c1798dd100620414394938d14b21f3c075822f0dea1bc4139836103120dec52d80cd049e057a117c02b0f9e00fc3948105004a0bbc0108269198623b47ce963f12e256848e641df92123b6a015c2690b6e077c127802504d20ae4117802b049e08bc51b82f3007600c2117ca37027225bc95c830083bf009451b826903be25bc18083870c65077e0128a3705e60ae401d802b00632b840bb8c36805704cc17b4025804a0ae401d826912de00c4379802b06224aec324854f015100ae01886e9005600941338a8b0d4500c6012803103be099c1b08021070251bc496850f12e61b4a0efc96f027209a427a40fd93864a32018c269004a25bc37a80310dda00ac133813909ea408c5e091308153021436680028063009415c803b006202a42a78ac505f102a615c8031093200944b788f902fa29b2018c6f50f5600944b782b9087e28dc01d8343194e29c401888f90756322413b8c9b188a3292018c2b90076153c4438ac5191100ae1338025027209a44dc899d00560924129803119ce4b1c188402b933a26e40158247272e2462015c139257200c42808310804b0ae451b826704d2009436d824b04a2095c37186e50dbe03f40cb80a903be031c82a85b113ae00aa0efcf9b1eee089475f40a984ce09a415c843f004a1ad4357825504ae077c01d8c93160e02a451b869501fa065c37286e300420d84652813f045e3224385885f1ebe3d742a785a709da0b9c6e841df857210fc01d8177159503f601d8b70804b099c51b8269057210fc01d857d032e23743b98a911ba2009426a8683065a03f433c9055019a3b8a07ec03b282e1d8451b870f0b0a0d8409f819700420d0c5838c3701fa1c7c118866d0dee0ddc0a681de84631e0c47888f3105e208415e823101c2028c0a885931911077e26886270c92190431c8c7d124a01b429481df102a204c644888f0c86324a341c03b282e28dc38783430f561bb414988f1105e0af407083778076505c1b0813f04e619d40a885930d062a4a139d04f019a3b720aec4ab093212946688b8528ee2f3a012c6f50de61bbc26a82b9087e28dc01d826704d21afc2be8dd1032e0cb43e88025048e0924122832904e6411c7b28ff3203a05741658ae084e700ec46e8a370cf2111c58389b713660ddc7329043207e41047ae82730c22179432988c8804b00ec15c843f11ba09a413384d50dde1bcc2be86f51ba20cb43e8813f146e065c3f0824d0049237665388b382ee2c3242fc59f1a5602a464940258d4610c40128679024632940a88593179e028c33a8edc8fc3099c21f82b909aa1bbc01d86f50a0e1f845d2878908611f8613386ef09aa362a3e8ca37032e01d41c78d8b04923d7405f8ed48f97416c7f981d51c79111e01d84472a5e30da3d7c75323621d522a7c54f1f650b6e16d8b6e8ee7099c1b0813f007641ec6e846798f5e505226ac26704d241644d884d504d2099c15c843f133a26c44eb8997137228dc01d87730f561bd422c84190cf22804548870f05f205dca0e918a8ee726c44e289d7137200ec6e887cf0ee51ec64fe8225235a443c1508fdc8f4b42b47d782a121cd19ce5868293160908660108963061a2c4a012c46f0432299c11280251fc10ae60c082b889eb339c18842b98ce600ec0ba82b9166610fe51c8266865b099c134830d271a296451e86a2857305d401d8673146e18c417e8267032e0d0c1348a3f16621ec415c8aeb2966583215cc03b02ea2cc43d88761087e04fc6e88a3706860dec3d2826f065a0ae441788f126ee0a4c2178a93152215ec4d084f528e22d343a188b88f4b00ec2828dd08ee74a0c589467384ce00ec09c867302f6339c3b98361004228dc01d8381132a29544968a8f122e2a5a339c67304cd1dce4b78a988ce7272c1b0463385de0c0408692fc8c6309a42db45e7a0c6439410e8f508b6f00ec2be818102f612a44b78a1e8afb2dc45b7817d12de2872283cca702fa05dc53b92c7161907760e981dd1c4d13ce3598243048e1e943e844dda50e076c0e78e4488df3fbc82b81d51c71086676d8ecb03aa34020c4cfff044a3b620afced51d5a28dc01d839702ba56f46e88aa902be031c76c8219245900c63518a6300620624717961f08de3bbc1118f0c88df089411690ae831300c40c486a308de13741129067049e02f47b544dd9dca3bbc0f082231e1a28dc4d889c50352416478d8ec30b92004415085e7049e3c0442f82511d660a2c9198f19062614c2237c03127d2) (ReplayFast.packedGroup 6 0x15dc02f85230e0e0f7c1188ae32aea259c03f824b01923cd479886c11e650246b04858d23ea00840da8bb90a7e00ec2ce93ad02aa21c40a780230ae204f407781030d5a47641af894f01221ca4391873b15da2ddc03a827705b60b9c14c82b90c5605d455142e780ea0b9c5a8862b1e6202fc7c842e7974222bc908965d224e31d4458866f2702314216dc07505b62fec57f8c4f270230ba16dc2b916a62fcc6078be90692137a15cc3530e6509de13b8c4318c230344ae8c8084ef01d413b82990c562e1c5ab8aaf16be20dc5b142998076451c1ce912484ef301c5b98b0b187618ac1798f7c84d300ec77c423180320f7493c84c8816f090c0a5802104d237440758031016e005442794ed013100c66e88021006208c4427427398ae05dc57941af8dfa439a018c2651ba203c40a6800f006205d40c084e5035e2bac9ab84cd269211e458c41af9ba228dc178830f0d4500c61328791029a052c007803102ee09cc0d7958304ae2e92018c265001e139464980312b06132c23c8c8880632c1c00784e51ba20994129809304ae362c5d2869b194e24c4b22803106e2315a0d7c695029609940078b0316121a6c58689af04e6560c2148253258a06ba139cb091602132c23c426984ca090c0108a37001e46f44b7933925fe18645d292610702094c854896b23aa09a4139931702fa557a139c4e5192626d434d92ff194d09a60bd89e703022a2448d869b25fe2a62118c10300de307a10bc5930cda55e20efcd230bc1071e00a94bd0051066eadf880080bb1dac1c288ad00ba56f2007c26904ce003c012849e82cb04e44b041578706533a007d613001d021e007802504861e14181400f804a099c0b28087001e1e142c4801f0e5a0d5ca0b400f810e374412581570336091c52c85c1001d055e124802504ce1a7c0ab80c709f9055e01281c703361bcc0ab922d001d066e122824902ca009413386f50dda1bc427e81c70d3e3d1c16d819b1df2137419a846f045a03146f6419b9e8e282c48381d303b23fbc11681de810f009409c80870dc61bd437687850322092495c8713001d021e09c8025033609241218267004a04e40cd82530492162400f89030172059436d86ef0b96430c3c480872a060cb2043c087001d066e3d392b9001d0596133802503361bb40b286ef0e5a0d4400f8f2d25ca45820b2c2490b12007c0b282531205066e01282670486091c11781650a121bd427e80250486092413380c70d3d05961ca801e82bb3d2477181cf1dd5055e377802509e6099a007d61304ce09a410b81570336003c376872d06220c04461400f82ba0594007415d82ae0574134831112e5066e0ab8217004a099c134872d06220c044c786f503360ae210bc26902ba003c2ff860902ae0594287852106221d620b2d2b704a647ba0abc96f001d035e080816504a6496a007c15d01ae1814134826702ae171c01288c520b22714007821729e61f5a06bd61302ba009411882450486180406b42318e5a584c0ab815d004a099c13482310c0217ec11782430496092413b8a0b06221d0c77c82990a1108c6396961302ae05742e4802504ce09a435f82310622190406b822f0486092c1248ef90d3e0a6428486f509fa0b9c06082728533007c66d839506ae1c4471d40d782ba09a401285c904621904188872d04ce1bb436d86ef11ca035c14c82f921861624173801e85f3092424182f8853308c409181bf05310be618f862f05f2224218fc01f19b60be60cb82f884631fcc2ab872c842f085c1184157848e009413382690e5a055c12187850dde430c173831f2739055e1c788c5138a15945bb815684e70f941394231871e08c20eac1d51fc113560c79421127910fe39683b386a20c921d1cdf50442394a1cfc39f20d6073472d439f83b6073c71f437786ee42340e68e8886ef076c3c9433584520cd412287f903b6073c72643358452086c0ca890b03b6397217cc24505f21ed43e58e3b072a1e24196d567194d0be6123824503530cd481f415f8492090a0aec15f04d20574188826703521cb40129613065a0d4417c81972c2625bc134836b82ea0604556432d84d2584c3968267065a065c2be43359fd20754718432d82be09a40ae831104ce06a43968267004a584c17c835712de505a17cc01f20621bd481d415f84d20574188826703521cb401286bf090e0be40af896f2c26007c19682db032e40ec19a86e30dda1bc481b90352066194c2f28e550c221264255862d0d410b6e1348b6f093212ac16d8b6b28ee2d9a0afc18102bd0cb6396802106ed057e1348267004a1cb40d4848705f2057c0ae832d00420c444b7961306d60dde359959b1f3e252438987670f82571cac980f12bb10dae133826906ee2ccc5c18c4d06d6065c19a437784ce09a4a5983a310aa238419a8197170249345ae4335804a099c81d902d0dc61bb4378824704a60e3c81b90331ff21e2c18991c925b214c2196c7ab063f3e9400f42f98e5a0b9e133835706a2584c65284a5095612646468c8128ee325a0aec26704d206a4396815f004a0b9c0cd8351064a0d5c448831f032e05743e286ed194a1a5c2528499049232349868c9682bb121c7d2902b02ba32920cdc487004a099c80f819703360be434b86ed1f4a263a17cc0250d7e092c1248245223e3dec83b8053250259c4329911b0dd2)) (q (ReplayFast.packedGroup 6 0x20a49b689ab01c225fc64742d1883e160416843ab883e1604384870f05c60b466508c3518f61d8438f8c38842f02bc1498ab9083e04040ad83df0b0200b451b803b06861eac3e384352af61c944568437279a315463d889f11421d8c4218abf1052474405a877f042e25fc38483ad01c22c7c216871c85270a4c3e087ab07be02bc21a957b02ee160451b834315fe10dc8f08b05113e51c4414870929fe4e7c26e4293815e0f7c2c083430f560a4ca38870902ee2bfc58684ab28aa4f3a149c177146e0d0c57f867309561f949e740af87be1514010802d146e00ec1a187ab02ee02bc4b78ae1020a0b8c1868729026601c403b807b29520a4c3e384c901e21644725952b077a13042968b01075611c2149c07707be1eac2d087c1130a12bc21b8b0501e21644a9584c0815f05dc1ef85810a8a00840168a3700760d0c3d5846f0f8e137c09c92c702022ae41b1895905a2129424c84550ec2493447e88290efe0a4c4f980b5096a02bc1b080eb0bbd11560108c8f1932164c25a845506c10b469638363146e0b4444e88e1249a32845e5812b18b90b462c094370b2a32845b684fb09f2493417988ff10720b44138899518a9137e2c08a3706862c3426494711c9654ac38483ad160210bc25288eb11ea238443c925f12ea137600e8af289932c14339870f11ea2294445943728ca12641d691c1160511be0bb83df0f561f044c284af086e11bc09f907b244e2c12237ca3702ee1f043d583df130a0afc257843708de0d8411f960b160a31d4a3880f11c961d0cae38b7f298511bea95960b160910de51b83430e1e4bdca1b889f0c6e20a49b695990efa038400e866f15e625fc62843df8076505c01d960b0613003c3e3412b836a007202dc10509a603c42c88e4b169a14e4a2094a7061204ac02d912885c70c3417143cf98b220ec65543a99dae08947fe43a783d627121cec1f703690a86150839d221a0a747ed439d856a0a7c7dc42a1a0be3ea4150901686db29cc58242c1a8022a9a147c28f0d9e1b2482e428fa09e1b04828421fa782441a098c5a10b46501c1c78b2e825b007401682870e0a1c0c36f87a0825301d41c7895081b725dc4b5402d825208fc06d8021146e00ec378823b046a1d043a694270f8e20d43fd874b1d32052c0a6821f051e04b4098802d0602011c49995f90cc61da4281412d843e04a401d874d01b608ec51b87410ff637440a6814b0e761bc43e3812d004218f44a083a7071a1ea2098ca370ff6008401d8131008e39fa10fc1290476036c51b874100761d343fd814d02961bc43e38e990e761d2c41a9427025a08fc010947101de253c10f95f9005b28dc01d900b2af200b4098421f8c7a25041e7412d825208fc06d8021146e00ec2ff85fb0bfa04b40a686f10e9a509c41a874b0e764ebc3238645043e253c5d3900b073a00b6353802d05220db210fca3700761f1c0a680e1047e00743d58a11265a0c04098c03b2af20e72096c5fb0bfe04c2094c9b901b6008451b812911d217e4373869d13be16843a6836117ba1d0441a813f0b2625a2094c12d025104c606d8a370e9a1fea094c0db146e42a43a08129052a1d34351412d80761bc41b082c10f8d04a61d4821f043a08ac87040db87be168439d874d0f8204a400e80db0f3a2c7409680d924ea0bdc099810503f6294a096c3df0e9604a400e80db0f3a2c743a6812d05ed04be5388175141d036e3a683df01b604bca1f824f0ba504be06d83df025200741438705071a10da06dc129003a0f843a5873b07be168406d85230f821d34098828724ea1724b2c812f05ed04c61ef8129003a036c3e0874d0e761d2c2d082f702621f3c0fd80d914a50ce62fe926a81b7036c73d82dd06721562096c12d020a39ea194c593144d04a61ef83610646291409482572b7904a639d83df06c24f8c4dc8323148a1b64194874d08de07ec018812905ed11be3e0951906c10f7e01d83de88cf249c0a843df8de21f1a19dc33b25050e2e1c583de88cb1cbc3d443a7804228dc41a8707074e28ca16ec2dd1cf510de3d485590e5510a601b85ef087a48fa1d3c981074d0f7e0868aba874f20f46c9439d946e00ec26786a715810e561c78075204100c601d933900610dde2c9845c824f011468683f70ea6049c07b43518e5a0e9a1a0c24b16f10cd6010802925461ca4233432d88ea207a181c7b10f4906265d783030456062218fc3ed086d087e77e821f1e990c0e76c8f3f043e3bd217cc9e709ca2a1c0bf8b0885cf15b427142b9a37a02cc1884299801e0a6415c830f2ae90ae614c803b06c2052c3a1800f13a6266c01081b506164d846e88381151624b41a084310dfe564a14cc03b04ca0a642328310853309942db814d004202cc08f8123026603bc07580f1003a218c11d823f001e1d1c3a187390e9200ec13b829905b61f0c15c42dbabb61174abc84292a210ae630383cd0d2653f214cc2990c0e0f343e987de8533116420c86a7176509de0078a37007633945528c4b04e652ac13882699c8238ac0648ece846329f458041b5801e55d20d4d0c7043a3caa048c9030b790016002890e80ff0ddc0d4405f8b1a00ec9d6805f027a1fda02fc0210eee0244186898d2c120e3c03a803b0b1a199c0108bb90e7a09a43a1874d061e47d40da887725be14fc2ce812b01de213c0aa914f0ae2) (q (ReplayFast.packedGroup 6 0x56a208ac5fb1269018621c827106e201848379101039e403a02ec7ab00ba163a07dd24b0ac61c9438c895307ed01763d595ab00ba1ee43df8115282e492c3b385c10cc21c94963944f08da03ea08ad5ab022a4d5431f805d0f7e1ee43d5924b0b8204bc07086bb0532253466b895f162e0fc4640412f8f56521492541158f5656ac31f82bb249615cc0cf837680bb1c943d58343025e01743a985450229017615d87ab00ba492c2b983772b5618fc0cfc6070d6d045615d87ab0686017492587bd025e1704ad587251e3e1d4c28784cd08ee363202ec343025e1eac925875f2b561c9402e819f07ee1d4c923811480bb04bc3d59313057656ac91692c72752312c5528c57194a2c1c02e8b8906e2440a0cfc7ab2496067c9279484833f56ac3d5863f0b8225341af8749068604bc3d5931324961d9c3af856f2b561c942e085a1022a0c7c4368389033e0c2c47d825f00220a2c1c5438983ee0c4218fca37099e1a9c1c48b15021a0f1462591bb063d0e2623d852286bf0d0c09787ab2b5618fc15d924b0ece15cc3af87250b8213849f287550eb61c6c3038377289e0452097c7ab2b5618fc15d924b0ece15cc3af85630b821c9449a85fd0bf61c641bb812f24723b1c95b8114825f1eac925857326260aec2e095ab0c7e1d9c49a85fd06ee198449985630e4a1c641af85fb1282185c51b875f025e11cc62592c72752133c3538aa51566315c1b88b06825f1eac188846d022b2a940978ca519362e2408a435f8ece19844a08933199d0d0ead587ab2626007c524832505c63292192c345063f31cc63642bb8f56492c2bb8563057608fc0aa42e5980e1ee460142e3869a2ba2168cc5919520d341a842bb8f564c4cad5924b135e007c21f87ab249626bc15d42bd864a2fc41a78c0685771eac92590a717b90a4e39e88ee84fb46a40aa426f8076156a0eeca37007607740ba836d0e1e0f4459841dd99de1c3c0ee836c84b309648bd42618b3e4c7212cc0dd25ad085e2c98bdc830700ec0c141e9946e00ec52f8ada83bb273c64d419791de065a097c03b025d06ce24384591485065e0a68597196612ec70b405b8bd20c7a016c05b005a0bda0c1c231152605d40bf8a08815302a406680cf15f237b20b1c17d03022872016c00f00590586076895a820f144426b8a2481ef008455540f39c6e07640ee40a9819a033c7024079a42e2942016c03b0f8e00b41c695bc80bb28dc01d8956805b03cc0b1803b0f8e016c010802d032e15cc4d7823f00ba01e426684cf125e25fc023837680f3058c0838021007601e49ca80a9125e132ca4283b701ed02a6023948480f308fc2b98021007610241bb84cb125e00fca42405d80761f1c0cb89af047e1e5c2b180f3020e147c287872500b60084016805d0fe234bc20b8079290a1ef407b924f26521d6449581e90c49017601d80f302c601740cb87c7135e147c016965f0152158c0b0805b015a08fc010803b04fa060c4968003178a05ec0c080c928be3cda054c05b04ca02a20cbc03b0f8e03cc0b1872504ae1ea202ec0f302c60584083851f0a1e00ec3e3872500b6008424381b30f52065c1b382170b260d8412d805d0e421a740c14197890e0084016803b125224bc35381972749085e11f848702c2008401d83670b26060c22d8093129506ce243803b0f8e15cc3cb89af08fa08fc3de8366832f01e4697419593ce3164654860d193903ce01d87c7071a4ada02dc05b02ea00b401d87ab01e625bc00787c7130a06cc0c0819502ea085c47988f711aa216c0ba803b032e1f3c57541978e4a05d451b803b2c0e0d8c1b28af7003a25549f18695092635c20cac175146e00ec070814b01d606cc38785850302085c47a88f111ee222c41786991622216c0ca8af709fe2bac17191cd071214120cac1750e4a28dc01d8343003a06545758105061a0eaa0cac72505e2581c15e82bb06c606540cb826f12aa2ab486582591131085e51b803b2b32269400e8af681e700ec07987c72c1603cc01d947d00761f1c2d085450042134ca3880f10b222e341af8c1508cd06ce0ba803b0253060459840f392de1f040d980f3061a00ec10b40f3804228dc079947101e2164472587432b8e04a43a880490fd60ef210bcb4d28f906ce09f907b01e700eca3e40af946e1f3c59694c280b700ec05782e51936098401d80af03662c1c1ef8293042e1f043d5802d05a20b9464d805b186e03c426985a10a8a008451b8c57108e161c549835f01e60ef649392d685cb0f7c0578293042e1f0401d87ab005a06cc168874309ca1c942d08b070a8a28dc1a184d109b61614490881f05ca0414099886b0756315c09a89a511d623d42cd888b08420ddc549826d167e2a7c63e83d52756547a1d5c01d0d4a296a172c7ab005a0f7c05781b30526085c3e082d10b0a00ec3a18b07146e30dc4238c57027e1dac596838306822bea168c03b0e4a0a4c5838a3705c651c458f8c3719361614423951918ad0a4e51b803b0e121c3c172421780760c220d9c0af07be28dc01d83430f5604e49638ab906c6326c38785852c16329c21788eb11c249346738c36815f0f7c010802d146e00ec1a187ab0b0202bc14992c715720d8c20f82170f820eac1688809036653ec2a78b370efd0b4696383631572160416883bd1906515c61743bd89564f3c4c5889f0c6e) (ReplayFast.packedGroup 6 0xc401d81aa843f0c2c09541fd804217840f186ca829705440168a37171600c48de831103ee052a0a8c02d146e3c2c771829d1d91052e0168a3701260324733829d1c4902be018802d146e0994057821f06220c0478e80c903fa39e2057c0af01c21504018801d004200b40f4892102a209740a5875a84bb14744b1860713e907a6018802d0f5d054601880af08c5052e12c81e8815f05340a58021005a134c05785252652216478f85e109d60f5c0a889f483fb00c401d9153298e07f4326840f04ba00fc231807d275e015c39b844484bb1914326803100760d6c12e82591ba109760168a37171645ec8ff4259806246f418841fda98e00c40168a37010a191c0fe825d171609648ff425d806200ec0a68a1282a3054411ac0310076454c1328219807e00c403e808508c6015c2228725015f086401880af043e08fc0168a37049a08ec11a825304aa09941888301227244fc815907f1e3a42e47c09141039e20c210fc031043d02be01880af043f46f417b40af803a164429b802d0a4a00c410c823f004228dc01d8287043e46148c0910704ba1afc367917f0476411c0578669053e0c4407680f5231207dc27582da84bb00740188219146e00ec00784e513ce264c0bf83ce843f007401d821f04ba00c401d8a4d02fa30da12ec0310076097412f884906e605f462b425f8076141a12ec03b043f06048dc42198076099c6724045808a34320f3d1bd00be27fa0d6d17f07264582099c3db0c7504c617287bf149104b60da89b903d62c9c03d41158076017c2c68caf01af053c5e48154816f180450b40b3a2860acc7e4407b83de5992026c5c90ba2193a018c07b005a02ccb298105061a48b4394804d006215140998e4b081e010c2aa94ad14b502ce026803100f604acae34097ab8e4d84591407b809a01ec018935280f7003c03d8097061a01340168a3700760a644b7801d290a1e8c6728adc815f00b410f8a36812f003c04b40a986f6141204bc097009a00c42a2802d257a04cc9f280a9015e06d42fd92bd005a28dc01d801d0d26339409890fb0bba48d4254818116e102be01881ad022902a601680310aa200b404b92bd27ca008402685fb12a604cc018803b0f465464129960b0ece257c495871b0c3603c43cf8491099a2ac204bc07b047e0134018932b0a8a00b451b803b012e02a45c580af0fd24d545529417171219bc92040a980f600740268031265615140168a370076047401f814d029603c40548ce526321edc1ba856d093a1d14916941b01ae01d41c785b7211e46040e9912a815300fc08e804d006200b42d0872527ca17ec3498744812f164c010809716860ca40a880570086249a04bc04d0b260b9c0188545004200b401d811d007e03c404b86d30c0e55e45d38b0e812f1d149e98566812738f40648ee2809b013400e807b806206d202ec02d086101360168cc30062151401d836100f6024c02e828721c60f8473d92670b9217442ea87230032004410c80972ba2183c672804d0b461f8a04bc0310a8a1684096852327a2193a02ec07b146e0d8411f8093054200b4221947119861514010803b012e251c02e8c4b21762a9451b803b1522505c139870f025e09c436182552221025e51b807b012600b4661896f00ea0e3c564409380f600b466180310a8a008451b803b13ca053404992511fa202cc66d839505fa0bcc2234093829a00b44f2807b198600c4010812301262c4c39280b3009a09dc2db409381261cfc09180ef029a00b44f2807b06c208fca3885450076025c0078ce4812f00840168a370076251c74c80970152097c3228b9b0f4102a6afc900a812f02a400180c915aa28c2049c73f023e052c0a6802d13ca01ec1b0823f198600c42a28021146e00ec56c8ae526de0ae402689471d32216419c85e10c8a55e426786a726f501ee1b0823a809b00b4661838f00ea28dc56989e5158d00c60168031061e2224b40403180420c3c59580f101de03ac0a5814d005a151451b803b0062587c0fd807b04ba48b43aa85130a321c9415d870925461ac431a8ba7009a15e4a6d832f003a0c9c85484310d464b1c548829119a22f3c35c84a101460ea4969404d81e203bc018802d061e07ec0108b2b0a8a0aec31a961f0076025c05b403180420c3c595802d0a8a307c95e897324724d14b1093e505d2079c07780f1079a48d404486ad029a07240108a370076248438d881f0dfe2e9c4a1809729da024c0188491098a062402680c30fe90aee01686d2822b00b411d89b926861b5207dcce500c31eaca15805dab56017427287ab262618fc03080fb162e045462c8ca90576330c9d48c4b06a209c4963870f220a0dc458442bb80ba04543d595ab0c7e018498984e501f62c5c15d82d1003d0aee4f38ca918b2139451b88172b5205cc953924884bf250478f412fa482139208ad5ab00ba1eac9898115154a007c1928350822b56ac02e811509c90186ad5805d09ca1eac9258577262601841a8812f09ca097c584907b1505097e27292c7033f05f44f340618f56492c3b395ab00ba139458b871b2b56017427287ab26260d44030812f864a007c5528115a58e05fca1c406180ba0d443d586090b8a170492587672b5618fc08a856f0e4a4c4c2d08c59025e2c2417c8545245a4f9418793a900c2312a097cca909ca4b1c4f38817254e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9c020818d1b82370c0a780bf1f1235d402a8e230a861004011811d0a4625ec37a933281e702fc79340859d020324793404d809a00740af404d803a3e247938107025a007407986f3048640d420981fb048a02140df804d210e044c4d180530c2a0834123938d22920a3487c82cb0376203c41f8127223a56340e58306824f00740fd8cdc81e70074121903522c603cc00e8f27025a00741218245003a049c8aa83a5206a458c2f58f27006a022c1218185210e014c9f98fbb10161ffc00592db01a20e7488e916b055256347e591cd007e084c19a4127803a049c09b8e81081207dc66e4137803a02f479340fd803a03f2093c01d206a458c2f58f27006a44740ec8127025b02f4740412b87c650c2093c01d223a40d40218409295e421c7dd82a922d650c47e54107803a4f7a07ec245048503ce0e78245210d039e00e8be281c700742ff8bd281bb17ec3f640af82f205fc4c289e6812f00745cf4087803a0d4c387915e81070074a91407b8042178203cc513020d01de00e905522c2086c86c405d803a142202dc01d02a500ee00e926e804b053c00ec01d0076003c012403181e600c201cd1c7119500c671b8031112638b2018c1db127500b67398e6d087a37d2012cce501f600c41c68dd0803b06ac016805b004a017401c8f5314ae08ec01c8025005a016c7a9801d10c63c2c51b8ee305220a6478e4039819200b401281ab00ba01dc218805b00723aac71e80af006a01e203bc05d019201dc11d405d803a229a012c0250476017203cc23f007206ac0168e5f1d5204dcb24405d80b600e4016805d1d5603247a9405d80ba00ec018814b1ba1017600e8361007200b402e8e2501923b2202ec05d047600e40168a370552024a02ec02d1e3a00e40648e7880b700741b0805b007200b451b805d1cf20aac11d8e3c80bb016c0168a37047603249348f1c80b700c401d8dd104b200741b08264804b0d8400ec079005a06ac02e807b003a10c4012860313e217e43548601035e17242e28039146e00c410f93af255a46cc133885d212e0724525829f1dc6016c71e4079803a01ec01681ab086218d4012c083003a00b40d5807b0862009438a8a1500f2020e03d802d0356007402e878f0862053409f865b0cba139c45c8007043a349a03cc12b003a01ec01281ab005a10c438a86e90db607f400e805d00f6009401681ab0f1e10c40a6813f0072135c37c876d128a1a7414180790d7e1ba436d843313e21aa42f383a50bd2184404382670392078c68d8082810f0074016807b03560174218828308661a7437486bf09ae1e3c0a6813f0eda01e401c868e804b007401681ab00f61e3c21880250659020e463930b0cae397a02ec07b00ba00740d5802d1f5e3eb410e8ec880f7017400e813f007206ac016807b1f5e38947648d47031608947ee80cb0c0a3f6437782170d1501ee00e89b9115600e40d5802d1332266c12089c5074e172416681c903c201ec04180c900ed020e01c802d146e381c7a48f3b1ea63bac14a80e32cf23c2c15f91b280f73aa48c791a31e9e016c850405d810e00c400e802d00ba04b4287803b13f1017600e81b50392021c03d892101c204fc0d5802d146e017444295932296039c4d689c129c61bfc2198adf242e1ba455e89f11d821aa439385e680bb00740d5805c80f7007401681b500f6097404180e1005a28dc22191ff06461a34a4492b68107021c0708031003a06ac01684311156020c194826f03ba025a041c01d005a06ac21889b901c2020c191802d2912471204bd1ad0cea060a043c59101c258d2041c1ab005a0c0c51b4077807206ac0168e5f044a3aa201cd61f00ee00e40168f1d1a5206ac51b8ee305560aa41488f531d923c2c06c91cd010610c400e408388ea18040d9832c8073021c03b802d146e07dc01c8041298e0bfc0f88bcd0b9227f40f4801d2cfe020a01cc077010e00b47648d29035628dc7718151056a3d4c38080dd007203f4218403980ee021c0a8802d1d9228dc77182b51ea600e40fb8031005a3b8c1888747057e0b547a48eeb02ba184c9fb92da810f01dc0438299024600b451b81f706221ca404b948b1dc6531c3258019024d025e39481231a7200fc16b93690a6e065a043c02d1a5101de12e80872c3e025c0ef80770b4608640a5caef029508660fb8218815f02bca184097ac3e28dc0168097010e2e2c03b8234812f025c12ec03b04b9025e0ef809703be037467341df80ee077c0fb825e83bf01dc0168754835f06ac01681ae8367077c8bd4087801e00b4b0f81ab08621e3c03b81b503ee0cb43aa407780ee07ec0da4077804200b401d823f03f6021c36f8617050e09dc12b83e3082a103c20184590bb606cc1b3847f0ac215d403b82a108c61d7470b407783f609dc03b8071053906ce11f81ab005a06ca150c02d047e3e8422c8a3700760d9c48f847f0ac213bc05a80e501823d5214ec1fb006201f2043c00f010e06ac11f81fb005a0a1c13b83e3081e11647d0829d036706cc86c429d8076125c1b3817501722c6c2578a92836702348cd918d23ba5062043c1ab047e587c0fd802d0076021c143827707c6103c0d9919b233a46345f2920f21b220641cd8f98850f104c13bc0310109099e018831084bf00c467d81e883e307c45e3425d806237420efc021005a0de429b81de8357) (ReplayFast.packedGroup 6 0x7240f782f9030e0fb430985e913ed110606483ee85cb02f412482e487ef078422143ef89da0fbc1fb8440814f029c1ba44e189c61384276c24906e913864558242843f087c27082ca89d3011c01244e3801e2f74227837883bb077410e830289c3031405e823e883715bc2b485770d1508c6a58802482ff106c1384179846205fc0bc44df8ed604fc56f44bf897e09c226ec7970f8d134606280cb03f908c61188a80891b15ac24642ed8f520bb403a44cf8dd61f1a230cb790f8d10ae51d8c0302e62b321d9c613039e4e4a0b1c16316de05ec50f423188c232220bfc5a502fe08c21b5c36b16e10b6e4fd8a9c84bb0b6c10b83e704b9007620c801d04e105e6504817914d50af615e83b30855132653a834f14b909ee158827a898f05bc57944c587da09c2260c0e7175103ee00780fa80e701cc13844bb847a116225ac59102a90f561ea8270892719c424944ab8a7609c2254d5e704e1127e89781cb21210ce619c919e893b1504b144497869202aa248c84b02661242249c3550045124642583db87b6300a246c55d02a9122620c8270860f498c138426d84da1234183447b884a11d6446827088e7007c16b44718d7e11b63e380aa863b19bc011427184e211b4238817b063911c602f831d02ea281a236c87104e309c40c0831c883f259c368436fa67e049a18ec00f190211c457f813902aa11c457f8c7f08da03ec13885910b2631ec20f8c77276a227c414817d14d20c746108c2f134a0dba238c46d02ee09c2236c87115fe017c0b78a6888d30d3c011436f9012313a18ecc81063a238407d82712af605dc57f8ab9258e308463d836317964934627922719050c76138889d063a2ae40bb8afe863b03ec1388c7b1f8e50da178c0ef004909c663e827118be0bc41b78b11132a11b2178c27118be1dac1c1834102ad09c663e8473181631f465c84691882003c272827106ca0bc41a4801f0ec6581ca1e885510ae1534420882d10522d543c0831d134a4e0c384866d040232d465884f101c25574121446988d24a9c65d446998fa11cc6058c7d08d211c43b28ab9196a11d447589a5197111d663e88e111be46f4620447382ea2c42238cc7d08db05ec53d4469803e0d14605436faa86302c65d8cd1197211a4620830d027e0dbc0aa8025169a15ec0708799196911a609f8cb9122e41ec65a42a7827e537a152c46d08d102ce05982a7054905b609c816c88df1974814959288db0ac41578fde88d3419415082b31f590c7e09f831e88c7118c5ae805f143605ec5ad446383022d6a22dd3350aee04f21d0c3bd09090b8e2b1857702a904c607780eb02420054a5e884e81f7339400f83a101f604c422d84e5194a0e0c171445b803e0e8422d80fb071a505a22dc01f01f61ee41c182d088ab1fbc2cc413182620d42223c35f029d08a67af82291f2910f631a871487d3008c0c286c105710f2e21e83ca803b00741f44445803a2dea0d6c01d035909f600e827c81af007406b4443803a127a0acc01d02b1110600e89ec887f007424443cb803a0f2a21ec01d291910e600e85ca87cb00741f2402b803a00aa0d4c01d0351055e00e8156886f00744de4435803a3be2218c01d0b6910be00e891c845f0074117427f803a09fa216c01d138d0fbe00e83ee8843007450c4413803a15921fbc01d11690fc600e878487c300743b743df803a525a1e9c01d11990f4600e84fc879f00741e943c5803a22f21dec01d229d0eae00e85c287530074a6743a7803a19aa1cac01d13c10e2e00e8468803f007400f4091803a02421c4c01d17b10de600e882286eb00742634373803a3d1a1b0c01d13990d7e00e93ac86b7007494e434b803a2e4a1a1c01d0b7d0cfe00e965c867b00748df4339803a559219bc01d2a8d0cd600e899e865f0074861432d803a3bb2194c01d27890c9e00e93a6850300741404325803a2d3a191c01d09d10c7e00e8922860f00746df4303803a3b9a180c01d1fcd0bfe00e8d1685fb007468a42f9803a3c9217bc01d1e550bce00e915e85cf007479042e5803a3e0a16dc01d222d0b5e00e915685ab007485e42cd803a4542165c01d1f090b0600e915c8577007479442b9803a45ba155c01d20190a8600e903a853f00747fc429d803a3b4a14cc01d205d090e00e8242852b0074762428d803a3c0a143c01d22890a0e00e8dc884ef00747e7426f803a371a0aac01d02a9099e00e833c84bf00748ac425d803a446a12cc01d2071090600e9082847f0074791423b803a37da11ac01d2061087e00e8e7c843300747b34217803a4462109c01d1f0d07f600e8eb483e3007419f41e9803a0cda0efc01d217d077600e9068837f007477841b3803a43220d7c01d1c2106ae00e8f0c833700747344197803a44520c6c01d1e59062e00e9160830b00748b34183803a422a0afc01d2245057600e917082a700747c64151917e0d5c1a58c6e829f00749218440829b00743ab414b95ce2d941604141803a01d41c78090800f0074003850d0442259209ec01d26b502ae00e80aa826f04f4ac1412d8042049e00e819a823b38ec41287b4820f0504129939081e717ac0e7928a81bf184c90f885121e64b6a042c01d234d013642780de808300d496d4023803a01047c4802304ae45a2020c01d01e5008e00e802322b603347934023803a021400e804d03da)) (q (ReplayFast.packedGroup 6 0x104418b8315215910460c98191066e06542eb834a881f007c2a484af13a1022601084d30e4a0222206cf971f261b047ca44098dc211dc1dc44079932497c6194405807e57021d3d22703290e1e106819483af1cc41c3810d0a464eaca8281d685a313642b68571074e00a211dc10305a106be11d80c1035d100e6f880c11c190a4602380d6851f0a441474401855609c2105c4ad04150b0e0ca82c3069a29d21ffc44f03e90ff6287851f07390fee30b851a87ef146c30d861725c50fce87487c687530d8c18b83a903290fbe2c587c687db0c5c0ca43e9857623bc13843e3868a0d345b943d98b1a12ac2d7419f869206560cf817b032a067c43884c687af1584aac4299853212a20cac19f02fa06521e7c7310b4222a21e5c42507950f361a3852284e716149a6419f833e09cc02f819484e7067c2d2818104e60f3404b8c50879b060462d85a501f606041398ab918aa1294a1b889f0c6e13045f8419f833e0f344388a02879b05d452e419f833e29721d5c00f003d0e9e107809886a30fb40bf42d18576148a10ec2bd0015067e0c0819598ae067c10e81952c162bda10ecc5701f631c4637821d185646e4926890510b6581c5fb421d98ae067c0078c7112f231bc62b821d02ea318c04b8af6843b161c186872901f6007c3e385490cde48b476386270e121b5ca8d877a833f05ec530419582ea315a097c3d50905007e00f812f13dd056e99f8988803f087462c801f06a204bc07d84e502b632ac3b28ca905a2067c64e81950a4e2f2c1e784a50b26322a0adc15b193a067e09784e5003e2ae40cf415b825e03ec1a8821d18b2007c0ad83cd130a0fcc4c98ca90756571c1d343cd825e067c272436f91de01f210ec01f1012264c00f821d189232ac38f884b195626ec00f80fb09ca05f44f392c715720d8c64e8ca90b0a149c3b088e3094a1264645836f1929087600f815b130a279c0be89e8825f21c400fc01f043a04ba1e5c3d508fd07460e890ce8683091c1a041b98ad606e2114c2290595013609d804c852f0a5c0cd4225844a59221d1c3a300150f2643e8bfe831b160c0c643c797be008a1e0c5630835037e0e780de877f15fc24543bb844a4a5219dc33b257902061f1808087730f8c26643b787c60f1a1dac3e307990e961f183c884e31074138439d882e09c21c4c3bf04e10dfe258827086e7101c1384371881209c21b6c3b704e10d561dd8270868f1004138432d87fe09c2194c3fd04e10c6e1fd8270860b0ee41384303878209c2180c63d04e10bfe201827085fb105413842f98c8a09c217bc40f04e10b9e202827085cb104413842d9881a09c2038c07104e10b5629a827085770f6413842ab87ae09c2154c54104e1065e3ba887a82e300844a140af804e0e0c1aa8171073a065a00fc0af003e27ac057c21d09ca2c2405785a501562cd4584835306a1087602f821c82e30d54005401f82e2007a14fc819243e20ca079c3a901e60dfc8d9420b84163a7208cc7cb1056076c08c429d8c9a09c214cc4c304e10a5625e827085230a446fc80c11c250a4606280cb1d6d0a3e7c78f2f017a3a1a146d24f00b50a2e14781cf21261b0484a427585b2541a12cc49f209908ae1f383ed000508861b689cf151e05c464d421d93ce2c940b78b088433113caa941dd8832077413842139e263cbc76c83051dd101be03781268417465c1f6918c83ff3aa41f6918e83af1454a4941d183ae3fac82a81d10e9a408a0ebc1d7039a42643a6907883bb002c0ff81dd044239620ffc1ff04bd07f60fe825e83ff3cf411090d283fb41341138f3c83e30d1c00541e3885a0dca063c0c7019a3afa0eecf371bfa3cf420c84c4837f12dc13841b797ba01720d5c0fb194e315c538883b186d06a606c81a90eb247949b14129a82e05d409441a98a6e2bd20d1c54304e106861ee94d6830f04fc492902926a105261928490828b156c1a78355028a2bcc0b98c56828b156c1aa84c881e704fc0f840d18a561152053c9f504e1028e1b283711551026e2d084de81230ef422b40898a6e49f449c402b87960fa200fc05f13cd007618994d88017002c00f802b0cbe00740c381b5048a27240ff400b8056002c04483ef09c206d417280bd014607e40f182191006084a028c451088d00ae044800b030e0fbc05e843e8017022400f83ef09c2061c3558249049e095c1298439012206d405181c9001608740ee82d510064ff42fb8389101607e43ff8861005631ac0d183b503520a4426d88850659002e0e4809b1a361aac14c829f06020e9432b80510c2a4ff440582750016082c068831306360aac05388970df20a2a053c5f3239a0962044c0a703fa093c05381fd09c20b9c0c3829d07de0c0c0e6808905f20fb412b82bb27fa204444d80f281130fbc0c3829d06060734028801f014e07f412481bf09c20b9c2fb82fd05fe007435585f902920aec30a8657036e202c3ff82750346094c0da81f9035631ac154829105ee0a54146886326c20c4c193845f2a2a082c04481a106522f74345846d0e6e051425988688343073490c848f094e06820a4c5f90291007e0c384ed048500760c383ef09c20fdc011801d0de61bd41b9805d003e130c13883ed05ce08ac14c401d830e0fdc270801d0de20174b09801e87ef138437786e90039061e22083ef07ee0c0c27082e7036a) (q (ReplayFast.packedGroup 6 0xb243448603001e0d8cae98461040e1adc0a54223862e06541b1814d0ade04fc193833501a6071c00794d10485086e0ca8327135107561cf8e2903aa400210cd48508c1081e12480b9038e132a0d0c4850995047e012800f0342047c0e4812b06e60c6c173824f04a209141268207249e132c242857308c21eba103c0d3038f113c12141a1808e03c410c811f01fb034c07e411f81f604ac1b9837101a600c408c8ced0dea068407580f1023e1cf40e341a1839204ac1b9837101a600c407d81190dea33b4023831b05ce068410341c7808e04ac18d82e70a46157c2b6857107be04f43e384cb25f21aec2e681c6840f03541a188e68343011c095837106da164407684cb07be0084188802902120682100c3e304022d420d8c4d325f206c2101c34d069210aa100c34916ad078630183fe837715d409d81c6835351c40b1412b801e04ac06983b92876113c226824303220924125955502aa13a449341a585621242095c12b0c06113c0fa8159076d04ae0d2812b004906962c6805f034a0a4401241a580be167406984d30a662a8401081a503520f0c438824303760994123820d0492083c6b6851b127256ac9b7810f00ea2ad20ddc24310e2008402f811b05c6092c121801f04ca09141238249042235b44b18ab50f52052c315806d19c602fc6ff41a9834a14cc55080ed008e134c2c680d303ea0fac121824b06be56ac010858d0b3a536c8fd83bd038d069637a93ba833706541a6855a83270fa414041879af65262069c265115d006600c80ed08cd02964b181b881431d5494887c680a7104c0ca4049870a0652019ca2106922872004c3f509ee0fe2000c19b001239dc029802d047a08cc7398e531bea17b43bc8655011a10a473680a51cc2012400080330142387c33d88bb115e236c91981c903de07841dd8e711c860c4c96582bf24e902963bc829b06320d7437d83ba8093014c0168df5047a39cc1198e530caa002473b819b0ef202342148e6d0c1601242f680a50cf610cc21d8b4903ea39bc5a38373035102960048e770336014c016823d1ce61de41198e531bea195404684291cda01243058cf719ea22ec460923324760eec0528313062e10cc21d8e6b169207d47378b4705aa0c6c16e8aed0a4500b6007819b001239dc71682b10bea014c00f80d31ce61de40c38e750ca61b043628e711cde37d401a81a5100e1f5433d8433005a209c9688373008e2d64a1d4187830e09547354187801239dc0cd80d31ce638b415880091cee066c3bc80530496095c7298e0f062e50449fc40d39bea28d402982371ca638b40048e7703360ac42fa8df5006a06943fe9233011a014c12b82070cae39d2029c19b00a6243471640538746066c11c80d31ce500260cd80091ce6014c069c22d1be9014e01280531ca637d41198e2d006a061c402923b0326493c21980a50116383c275860722f60a5c40387d5001239cc069819a8327061c40387d5100a219c91d80531ca608cc7168df5006a0024739819b1cda00b43f380a509b6022c707819322f60a5c069c25b1cea19dc66680d28327014c7298df5046638b401a8187100a48ec004802d014a022c70788070faa39cc2fd8e71199a096c73a418780a6394c1198e2d1bea00d40048e730be2066c13c81a51c3e0a5c106886280a7002410080530485034e73c87411ce1014e00480d31cda00b402940d381a600247398df50c1201240fa94a904d60a740e481e1003e39c472186130d822b0c73a82571c1d034e0048e730336088c21980531cda012413294a880a70024739819b044637d40468037092a48ac3f387db09b648cc5ea841724410026004823d04720e8a004c19b1c5a0024729890d046d002671686010336086c6fa8035011a014c7308297063200240698e1f030e064c36e84330d12493c3288e6d053e08220c9c7dd0fb6487c91985b90349061e37486ef0d0a493c1f34053833638b410d8df5011a180414c8e710dd2080c2e786810cb2196c32e8e75030e093472193f52542014a0c3c20103360fb47354053803e1c04046819b043633dc30a93f510322074428923b0dba129c737805326c20a9c70f9029055e209c18f4053832633dc0cd82bf030e06ec0ca8053062e383c1298e6a84071ba40cd8e2d043637d404682010c02080c3448e750866489214cc7011c5a066c10d8df5006a180467b8cf50c4e17ac14c8041034a00c415788852352387c29b859126c2139c16f80e90fd90a660cd8e2d043637d404682010ffa2014919923b0dba10cc14c83f10d1219441034299886639e407d858d08361bbc14c84a11cdd106e00f93d70d8e39d21f3ce6f1ce239b41f384888833017c16d431f906639b211cc00f047109ee18f81948407066c7168e530436185c20c80dd1cee095c70782551cd60c5c1018819243e09ec01a8df48833394c0cd8e610632065412a81e8882f0c6473043ed829a0fb20b4c03f0371042e33f800f012e21c42658367256e042c9638139082e05a443880fb04ae0b8c2308bb2882f003c01f807d03da09945ee83d0882b180c38a440b862e069a1a5c49b095e311a155c56f0cca15cc2b787c70ece102c1dc82ab0695102e2b78c870f7a011c3018967076a1274205840088230d9c265800286971f1c154879485570c6c155841e8417082c24443378326064419b81950696) (ReplayFast.packedGroup 6 0x1601c802d04ca0dac00c808f000a005c274800f003e099406980091ada01f416c82f7003604dc1458603127e1c940dc81548013006401c808f000a019c07d8017001e007c06983ad005218ac00491d111a61b5c336843500fe0962014c00505b20cb4038802107c2009c2748281024e00a41e7886527360132047c02d0072003c00f8019095a126c257812f15350206007801f095e126c54a402d84ca13a40168004806318ac12c402da3de015c080807c800b005c00c80d3005a0204001803101863da47af8f971f2a3dc40e680048063006404080310bfa00e400781910422091c07d82e3176611943e34081805a00e4007801f003212b4253849b095e04bc01d8cbe805b00c401c8017001e007c132801901a60204256849b095e04bc5be802d011e032c75681cd1d5d023e07d8e1d1c12382c3a681cb1c1d00b607d80c1018a2444016874d1c0d020600b8237007203ec00c80d3000621bc0d3808103a2023a018c039002e003c132801901a602f411b803100061ed443781a70102023e163808f011a3ae2018c26306c603ec00f84ad093612bc0978b7d192600c41f2811905de33543e380af033d02f601c8017001e007c132801901a6047405e80f1093612bc5be40f18032003c074801e817b13a400c8483025e55ac090850b07ba0e940fa85cd0c0e240201cc0191a6200e2040cf69017a3ba203fc03b20e100e613284190072167400b84e9001e007c132801901a601fc29e81d1000603c4040805f00fa058c0b6849f1bb20a4a0b6c1d9039e35bc149907882c741346ae8feb03a623bc39e9022826f3e4c05f8f3c81030bdc9e9873b101a0202078c8d720aa42648ce85ad27a6073c3ec8d7d232501fe3d58fa48073003c0b14017801e007c1328019049e093400b84ad025e01fc0ca8039033204dca0d805f01e104de0cc824f0032003c00f8017095a04bc122818f09d207040b6805f06ce04dc42780fc8333093c00c800f003e005c256812f09d205b40b1836706da24fc06b416d80fe06541278019001e007c00b84ad025e126c25386030bfa0c1419e8c85068a30420b1c01f095a051e00c83d881e3007c04cc4af0936324c1a58365051d00e61278019001e007c00b84ad025e09340c784e904ca071401c8d6301e100e604c81010071026600f84af0936017c54d407f849e0064007801f002e12b4122824d031e13a4132832700fe17142e7861d0c4607140cc81471ac60b641338573013101fe12682450032003c00f8017095a063c274826502c605b40cc85fd00fd0666154827082db12b40c780d3057606640a3827f02cf180c121416383d2063c02c8d6305b20cb4a0d8147020a0b849d5826681ef0cf48bb831721aa434c36090d681e30aa407b40e9997a103200bc0d3048a090c301824d049e063c274800f04ca00640b1801710ca03a40b3819501fe03c46b140ff820e0a3a074c245049a093c0c78059038a0a3c083807f0329005e06982430c06063c00c845308961a04074828f020e065419a81e901b203fc00b813f09a903fe0a38b4481d3063c02c81271ac502660c782d1066a051c49e809909aa03fc0744163849e0064122824d02c613a406982450486180c0c7805901f9059e301886509a60cd4193814729a1058e1478107043504ae3c68194820f000c205821e809f1cbc312804e81fb24fc23340f78c3a100203fc9250591013e3978afc8033099400c816d0b5201fc1ef804f05b625b4083804701ed01fe095837306e2034c07e8163032a094412a83e500fe092c18b81d482c7058c069820d048503f6069816302560dcc1b880fd02ce01fc123824282cf00640b680fd0b520d8c0d085150a26135c2b7857102ce0b2402d94d905d90686095837106e6006406980fd06c600c40e4804f0b3a0c6c17381a1041a07a413a831083430f94018859d032a0c540d0827504d10686ad5887100e903f60b180fc82db04ac00c82e71105058e0958019052a08c4069812b05ce0dc418d837300320a54027814b071221c42c6859d07be1fdc1af813b004200a413295ab021e0e3c03a8ab505b6093c03f414b8c0606c2087c10f24a9047e1a4831c822f05ec08b404f80be0062017c2d3236500ae7b28e3d017a3b8a00cc02b003204ac18d800f0492092c017830306aa013c0d0402f823e099400c8249048e083c0c8814a80570064095831b06da092c00784cb04920e8200cc02b00320954017414b82da0daa017c0d3038e3f940958371156900ae069811f04ca003c015820706d500ae095831b01a6071c00784cb090a15d42b0811f04ca00ac027828d035100ae0a582630256034c007801f023e099407d837306e2178c301860702c600ac3e3838d06d500ae01591a10ef210c48308f9b214246ac01782b11f75058e5c0818116e5052e095831b01a6071c00784cb090a15cc00f801901f60dcc126814b0c0611848c091870d8246120a5c12b0636034c0e3800f099612142ba811f04ca013c83d8162809f15d42b092f900b5006608f801901a6071c132800f099611b42d9836a8033006411180d3038e03ec095837306e2003c12b825109961aec3e390091cbe43747bb906d005e013c1d940198042034c0e3824302560c6c00784cb1102180c0a58047296203c40dd893f00320c8a0a5c603001e132c1328363023e04ac18d80d3290a)))) (q (q (ReplayFast.packedGroup 6 0x6da05bc6bf016d02a60548194825f0c4c15e412d82ae0652093c313079104961898ad6823b05340ca411b8d7e2f72031c06303290466515819482131afc48a40fd872a065207bc38b032903c635f8b8881bf1afc9c740cf98920652065c6bf29c903161af819481830d6c0ca40bf8d7e272205ec6bf0cc902c64ca8194815f1afc94c40ad86fa0652052c6bf2995026e35f937c812b1afca2d40938d7e2252013c027032902461938194811f1db40ca408b842a0652044c76b0329020e35f86bc803f1ba400f408184ce065203fc13f032901ce35f87c680e30e0c0ca406586f60652025c381032900e6189838e80371684a2e40139f7e0612007c0b302b9003600d896311dd001e0038019001a0a5402f800f0026012c01c8681084e0dda025c00700321a1c19f40138036004cae04039801a14f40069451001e00342d58963027a05a401240338116592a007c00f10960032007c00d00be21c4259859d0b26001c00c85ab027a0cfc1af83df0ae21a1c340819500b60dd4019834d068a003c1614033809600340038019067e08dc2c9835f032a00e402f829508660dd4019806500e601fc03880bf1bd901c6038883280ff02fc6fd4073817e37c2038c80524761ff4919837508660c5c36e839b156a095470140659c1a38547048deb0dba4de4419403380d601b4019405b817621a400d89628097001c1324039800e0222006c00700320204003807104861a0434380250042003409e803905ca00fc0524039801a12fc1bf8039012e0b8c2c983df00b60d7c0ca804b06ea080c04f405b81f602ec12b825300aa1184049405980e610da01cc071000e006419f86810d0e04f40128021001a0dfc25f805b00720b9421b805500b205a4131861f2792154a01cc05b000e00640258097001a164c1af8195086601fc03280ab0bee151c161816f007101fe02d800700320cfc340868705c6008400684bf0866133c4b18461291e095c1ba8ab5075201fc19585f7073e151c3a082b10c4101fe72b80c31edd016e0038019012e0cfc340868700b501c60038019046e0cfa032c0fb22ea11cc18b90d080b7001c025813d004a046c010800d04a6258c154816901220dd202bc11b0329012e010800d002a001c0d180fb0b260064178813d077a049c17185710ad60aec0258171047605fc686833b0e6e0522025c007003200340d18015057605fc2c981a3097e001c00c93330f8e0c042d0823b09ae15b4517401580e204b2006c593000e006402d83b9084a1174343868100ae008409e8127004a003400a81250149005602b805b07720084093800d027a04ec00a8593000e0064212845d047a08dca418065109e012c233406587ba040caaa825100c9015e03f80070b26006402d83b9084a117434086870b3e009401f95c100360f7402b89631786035a03fc07f0156164c1af8097032a027c1a6849080ff0b8c02d807f0812094c230407f8b260dd41af80970121016e00380190d0a0cfa003c007268600ae0058083032a0d3c04a400f90e230a2003c07f08a20d7c02d807f10e214f4ad5859d0056001c0078915032a0504394809f069e023c005405b805601fc22880fb085e133c04d8139071a042c02d409b805601fc007891501f610bc2678007013602bc0da8025028a002c21b803f00e601541dc86bb015902be0ca81b512de01bc00581f1069e50540a84095812e027a03fc243005700ac03ac7ab00bb212c07d40518ce211a2015c02b048e092c00780512b5601fa028c59301062644028802b048a091c0c8800f036a1f1c438805d08ba08bc09e802500ea0254023810906160baa02ec72900ea08ba015c02b029e0172015c02b00b9027e094805f030d00ae10a80af0b2609141258249036a07240078433089e112450b80b71392178c058809f00560a0c15c81530542060c19983251f7500ae0da8227005607dc21e40b183923d444c18eeb1a523afc79d8ee303ee0ccc01e870d1f7502be6b4826f044e349a056c37f2aaa049cae04091832a066c2158345069200e452381731839023e477843681130064040c23d067d01fe171846080f7034c25d40798abe15b422b404f87a6078c1e8404d8b26024201cc3132c9a2b341a68b0a805b135c180807a8053164c3408770802f23bcae0400589d20014124801700520c1c069802d02ce0ed2016c019073100a600b84e9003200a41cc83a48053051c00bc005001e007c01484ad094e12bc00b830506ce322405c81751631005e0078029000a13a400b8367081e219405881bb0969005e0168019001e007c01484ad093612bc07d80050492094c00b84e904ca034c1b6824328b61a0423d8b7d13b201e401c804f0f8e020408c8b21015a57ca01cc93f01f6034c28f851705760cb449380fd02320aac2bc402d805a003c00f8029095a0bdc002824904a60b240ca846101f602ac0678e5f062e3a3a016c00f003e00a42568329003215cc2bb847d027a0d9a014c029000a0924129800f003e00640138195005a180c2fe80f6805b00a4274800504a600b42d0893f07be2de40448577027a4be2016c00504a652145bc402981f60c24004c0050492094c00b801901a641540c59099233a45fc2a590d9236a206440d885101be21341429197226a1d1c8cf82b1035a0d62002c00f0072023c00280fb00321f1c7cc80bf1e89) (q (ReplayFast.packedGroup 6 0x134c696804e82471d0c0db87490e72057c09b812b036e1d1c3a1812303ee06b2091c7490e861ce40db8747037200fc477812300f906e609581ad835a212c0a5c157029506de3a1805c82bf0ba4aa240b38c02041a01dc0932b25003e059800f0076057a0dac58d018902563018095027e11d20a5c15300320f54053413b82760eaa028c05107550016002814a823f047c1d54117800a045a0b1c1630755028605083aa836300140fa4157800a055c1d54155875600140aa4153875600140a941af800a0eda0a7c14f075506b610583aa829b05341d54145875600140a24179800a05e209bc005026e0eaa0d5c00515a20eaa0d4c4710755069e13683aa8237001408d83aa834708141d54197832e0eaa0d0d4630755067e23c83aa833b06f41d5419b800a31d41d540f1800a03c41d540df800a037c1d54199800a214a0cac3ab000a5612065c3ab000a032a0c8c4b90755063e4f183aa817b0eac00280bc8313276c1d54185930e0eaa0c1c005296105fe0028b48815f001405783aa82e753fc1d540a587560014052416d800a4b4204dc3ab000a026a04ac0950755024e0028093075505a60028b4682cf1ecc1d5415ba5d60eaa0a8d459075505260029070828f4ac41d5413f875600149f7413d800a4c9a095c005249d049e33883aa821319bc1d54107800a1f341d54101800a323a07ec005150103a60028c84818f00145fe40b5800a02d2061c005160102fe0028b18816f001461840a3800a322204cc00513a1025e36783aa8117128c1d54083894e0eaa03dc4af075501e604183aa80ef1eb41d540738f760eaa037c005191901b60028a6a80c30014542405b800a282202cc6d70755015e00283ab0236124a02ac3ab000a121c25683690d76547c2b98474809f14446818dd706a2377a026c1010286056a01ec03f004900ee1568276806b50dc0428b04806700142c0857f191900c6070812a8057019407e4015800a2ada005c357001500360028cca800f35b403e82bb07390016003858b0056001c07d800d0b2600541de805708ae001412b80c70496152c0c5400580560954002400d87560034019801580560014026400d875601cc392813b0056001c00a800d0b26009401383bd027a4acc22b857104ae00c402a828f046e0ea408381a7080500c6023802b04ca00d200ac02b000e001464387a8801b0eac039802b000e009c03d8257075601cc35d8167000e0034147824b10fe0264083400d875601cc0108725002a10d4128806f075612b404b8007001a53a4231820101460a1a006c3ab095a00340038030806b35b416c836e80671e74039402b806606d401583ab006a042402c4035836a00ac0f683ab001a001c0274033875606d40068007095a00cc0f680350492092c11c80e8806b0eac0da803303da12b4006800711560772019c3ab095a003400381fd075612b4003832f036a001c019822b03ca07dc1d683ab0c5212b40e4800d0492092c01a823504820b2c19e82c104ba00f47dd80b7078900d60da8007006608ac0f281f7075a0eac256824704920eac0da81c9000e116405b8035044e3d7c8118feb207a4fac1e282c507221f2201accfd042500ce1d584ad006600d412583ab001a001c166803b067900d61d584ad0066001c01a83d10077197c0a34035800e41241138f368067001c197402982ee05f4502401f82fa29d2006c00d000e00ea006c01f006a00cc0068007005217e40fc804d000a185c041816904ae0f2a026c007009900ce006874d001a116c2fc8255005b1d34030833712a500361d58007006604ec01a8029005a07ec02d806d05ee005403c8459088a17e401f800d00f901b60fd85931ada1d04a3893d3017e04f202dc2fd0a8a35b2016c007005a0de202ac21f09a206ba016c007006a00a41d58033027601b43a582f9005a015412b809708f60014987805a80ab0eac02a8593011601dc061849b024e0d341a28c96818700cc02a87ab0186022c0038003027e0744100413f800e091412680fe80db0eac02a808b000e12b4001806d040101de00383cb255617e40b6405584ca00d60da81fb02a2022a019c3ab0116514c01984af006a04fc0554035818600d41d59453006612bc24d84ad01f6093c02a85dd04ca001c5be825708f5015600381fb00aa0bdc00a807d007e111201ac3ab006612b424d84af28a6022c00383cb1926125c66a4033a8a603ec061808b000e062c89a817320aa01dc7cc80350066072c84c8245049a152a01ac007036a07ec65e4033800e10cc7a280350066067203bc00701864154219824f2132072c03b8f45033a201491d86dd0492436203bc24900ed04ee2ce85a100e5022e04583aa8187001c0f781b500f502fe00392008117015c04584ad053a06d2045c057000e06d40f7808b027601d403b408b800e06d40fd800303de022c12480bf018608a209dc1b503de001c0c485f90db204ec0a4807116f105ce00381730316085c3a083c482e7001c0b9913520460ac43a0913282e7001c15183c50e8241520b8c2bb02fd05b635f83f682d31afc1fd41678d7e13720b1c6bf0431028635f80a082af1afca1d41558d7e0faa0a9c6bf09950546189821c829f1afc230414d8d7e0fca0a4c6bf07dd03ce0798194828f1afc20a41458d7e10420a0c313035504fe189815082771afc1e041378d7e) (ReplayFast.packedGroup 6 0x1e1c03a800d06120114652803b186e497c47e8829134a300a01dc00b00be329400881092ca6330c601803b078d0116005808300ea00340bb802b286e149c44e88e1008a066c5858abf159901163c38075001a04e42808ce70172101a017c05f001a326c0bb802b160a308c648402b801615fc2118166801b003401580b1013d00ae03f800d00be41ec0588a8d001601fc03b800d0f0e017c184802f0ec2161c08480b100561dec0d188eb186e5284583402b8e1e1242006c00b000201d453a81ab001a161c502802b149a21cc51d4017800229d4022801714d9003608c8871001900ae0328a3b003a0e1c031802b0122023c13e402f820a019418680a9198648b407b81c301b90036005800114ea29c40c78a6c8007002c04181c91ada000a000c00110e200048de87870002044c017817d001900be025800782160092000c0750002001c00b816f1605005e0c2800a800f044c0c340018226167c0b78b0b03363a0c022853d25c2212c0008007160a134c0ac8017159a1cd4017400796161d840cd800680032c2c3b08e83008a01ac29e819b00022c14003c7171599000649b8b0b0b3e134c566800700020a0417a83dd021e2b82023c01d180501160df83d8801b0504601400b801601bc005804503020032022c00b00be05ec030400b808a05ec00540458016011c022817500b50116023804510e203f2023c04500be0264005802501d603bc0ba83b1017d01160c0800a802b02241a0812c801f046c028400b801e002c007805f02de01b2007c0fb014601ec063800f0612011c06180450029011e0bb80a2808b0e9c55c8bcb016900de3ac87550e4a0c22007c0c7000e028c03d80fb006e1c24387800f0eaa02d407a93af027a05b41b04037814600dc293852f016a02140364037818e028c03d858101f64f3444e889f11c220a45aa817300fe00dc05b81770186033c0808761249a06241b180e9070e02e48e380c0806f028c01b806d015a025a01bc17d014500560be806c8023001c0088015026500ce049823701e50056008800703ce001c02f805704ca0c42009c3dd021d0046008873d000e015c02780130b224ebc00c814d0022001c1a9873d0026013c02b93af003251c400a831103ee0de200ad5ab009e004439e801312b64ebc023800700ae006406981610e9e1d34a3884d306a604ec010830b00aa0dbc001823504be076c0b282da802700443a78011000e015c0098015068604ec012803700ba00cc1e6403780221eac003805706a6004c00a874d027600dc012858d00320114053817b02ea21c408b8a0d0e1e014a022d2ad0b1a0f7c1a1851f10e20dd413080ba806f0d0c0ab815302960f542918025006700fc06a401580be1d3405e4013800e0044027818125c20c24009808302ea05ec05f960b01f9004e9708181010e05d40bd8b292c162a3a003c0110276013c00383090e9a1d3c39e8033002a0f6c64d870f0146161c078801305de00dc0ab8153029602f41ea806714e20d0c29180e501f2034201bc70f0146020c078801305e60d340134015800e00cc0518083009e00443a6874f0e7a0f6c07880130276008400a4033809e00443d5800706121d343a7873d07b604ec010807b02fa02ac08480130066005626993af12b603d400c8015032500ce02780110f56001c18483db02fa02ac019809514dd00ce02780110f56001c184874d07b605f40558109002601ec019889f279e02f401b80ae80670044003830f009e1eac184874d07b605f40558109002601ec0198875012a2db40d080bd015e0eb402283bf192102f621a814a815f10d424440ab80f601b4a3880b517960e9c04bc177018500de0bf80370306009201bc023006e0d5c00c40958e1e04240459437056e227c07085ba8027046c0094015802a06c4305803680a714a408483af04e61d8c062402fa75e256c07a801903c2004a003c05f000e01b40b7800b90e2030a003c011027600bc39e874f00be001c9708343037e0174005801900a5017647784050049014e0278ff1000e4b840df8011005e21c4ad5858d00be1eac062834d024a05bc53b811114dd01160bf80370c0606bc04a4037804601148cc4007809e004401795ab0b1a001c9d7803702990116158904e806f055400c83710015001e01b8024800b0dbc00380051bb500de02f9371005e21c495680bb0b1a035c01f8375069a0312017c02f10e22b32017c05f02de28ea00ec11b024e004e1ab80228023017401780110236008c1ab8490802300bc02780110026024c11b8491004a0c9400e827c8027008c8d681a520c100460178011009e034c11e81eb002606340668339006e01140648430808b10d417287ae806f07fc21a8d6c805f0044027866d024e04240098097067200640178233031a011401b822503661de48734045a3221de416b401181c60044017c1090cda013c121802509220c9406c8331021600bc0ae870f016a4eeca388178805f049c1a6838680231244027802f235a05740528093015e17e432f865b002100be0278053014a024c05785f90cbe196c008828304de011419282a123520ad405e8277003b00740174045808a05a408a80aa802300841a6827b023a0b4c8d98289054a00440f9920680a7008c15882b320c201147ee402f812200bc029404f804a06dc3a387430e9204ac246812309b2))) (q (ReplayFast.packedGroup 5 0x195c1048819243e20cc004918c80070604000c00312de002c001805f01f6151404180130002027c3b18011000a2c345838725005600d2002c00b013e000c02f800502a603ec009813502ee324c00e81a6800b0014001802100be1aec0068157005e0484007801700360f74427401b8006017c00681570d7652141eb87a3029e094c24040178006151423e856d0035003e00180210a3e040c23e884f07ad00361ea800300be0112002c00300be00ea001c00b0066003c13280fb0106004c000801f0212161c0018a7714e228740d082a9000a005c0068029071a042ca4281630682095c07f40178066000c5388001002e29da002c033000629c40008a77000a005e0a985b3005100160058033003e000c0848a7101f6161c0078265143a06841548017000229dc39285a1010600f40024017801629c40008a77021203ec04186270332052402c800d11b21d0445293af286e29ba001c00b003e0424019800f04ca020c000804702a605f46538b6f0b421c94034800302de05141548b07071a010c17f82f9005a075c00b82fb186d010e005803302fa007c023816f160e0004653838d0216054c007826516de01a400182a9028a1c942d0810901060014021948507fa1e8c0a7825702d5011e019800102fa3a0c2d98ca6808b1aec17183bd0f4652fc0a7401f8066007a007c013001e007e00f8ca480670004ad5858d006610845864033800256ac511402f8026046c0ca812f004500ae0058109011615fc44f88a3105223543bd81972b0100761a68c02802700ac009801d004d00ae0098001036a329a00ec001005656ac604801d195900ae0238ca48027004c015802502360224019402b804a0004459804b0215004e2d2800100260094017803b009a00aa017c025005e0124085402f80fe00ba01dc00111b900be00585a501f605dc01d40138016169407d808b00fe054c0bb817d005e466c184800b033e004a01dc1290076025456640078092001a01dc02920f62c12017c00b000204240cd81ab074e32b2015c17d14ed005e2d091311b5e026c29186030bf20ff2009c089070e01c4040400d8016037c0a34001801600340008075010600bc0098a6f002e29c40bb9437140a227409c88e119ce26fa00bc00b0b1a00bc000801314de01d453a801700a61c3c51d4013800200bc48984d3007600ac538859d0a660e6400b815500260a02015c03b004a03b407a8001005e244c006817700562814536810d0286036a01dc001005e28ec526803b00160034000802f00ea26fc47e8829004a03b407a891308d62aac1f094b514e900ee0178075001a00045028a7f030d00be042802f00be) (q (ReplayFast.packedGroup 4 0x43c01c400f800a16341ef84ab000605c405d837480130554000800b001a015c00c80730212003c008800706920022008c00500be000c00081751e81003e0008057024200142c6859d0a6650d407a80210376032a006c00100ae0064052800500061a5409f86590c023fc4007800d0022017c9af800b000201cc0ad88d11052233c470958907260672008c6bb02a9003e00580010d2a00140398057037e056c03c802711a220a40a8400d8016000434a800500e6056c468863710524d9c0a88030800f06d4002c001001601cc008800d0212001c0118057000a020c0c5821704be0c2411b823d025a077c11f823502a202340ec804111e61ff446a923327ea056a002c0010016042400380230bf204fc313800d010600140c8801506110036000800b0212001c011800d020e197409f81530bb2000c02b802502623742006c0010016121c0848007004601cc00186010bf200440508037055214dc110800981ce0b3a002c0010016020c03980052339001e00083530265000e000800310e2001c1a9863a800f21c40d48001001621c404181390b46001c1a4811f0022064404986270012055c154803701661da42374009801600040418217072e0e3414340058002002c039808300ae04248cd8f45013a08f482a823721b2062c1a983490d2a) (ReplayFast.packedGroup 2 0x1887112de0002001c003013d0006000800303020c82001c00b010600040058003023e001a001c00325c20012001c009000a1634062800b0002001425581bf001a015c00c83490322189c00783470fee0004002858d24ae015c1ef805f0b3a000c2b88025007e08dc1328d6306de01f4af982630f36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35483 : (runProg 6 (evenMask 217) (s35483,get4 s35483 0) p35483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h87 h88 h90 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7418,(R u1 Z3 1)⟩,⟨Z1042,Z4925,Z1042,Z1042⟩,⟨Z1870,(R (R Z5611 u90 90) u96 96),Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z6727 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3686,Z7532,(R Z190 u72 72)⟩,⟨Z1296,Z5031,Z1296,Z1296⟩,⟨Z2046,(R (R Z5759 u96 96) u126 126),Z2046,Z2046⟩,⟨Z2770,Z6852,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z545 107),Z3884,Z7707,(R u107 Z545 107)⟩,⟨Z1427,(R Z5269 u96 96),Z1427,Z1427⟩,⟨(R u43 Z2223 43),Z6012,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z6982 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4466 u90 90),Z7811,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u87 Z1612 87),(R Z5410 u126 126),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2332 45),Z6426,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3182,Z7136,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,Z7445,(R u65 Z29 65)⟩,⟨Z1103,(R Z4950 u126 126),Z1103,Z1103⟩,⟨Z1890,(R (R Z5648 u90 90) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3760,Z7563,(R u8 Z260 8)⟩,⟨Z1317,Z5193,Z1317,Z1317⟩,⟨(R u8 Z2062 8),(R Z5778 u96 96),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2810 u23 23),Z6875,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z599,(R Z4116 u126 126),Z7739,Z599⟩,⟨Z1489,Z5293,Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z6086 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3019 43),(R Z7002 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z906,Z4536,Z7844,Z906⟩,⟨(R u16 Z1641 16),Z5448,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6526,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3258,Z7193,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7464,(R u65 Z64 65)⟩,⟨Z1139,(R Z4984 u90 90),Z1139,Z1139⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨(R u124 Z2665 124),Z6795,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3816,Z7600,(R u8 Z357 8)⟩,⟨Z1361,Z5217,Z1361,Z1361⟩,⟨Z2089,Z5819,Z2089,Z2089⟩,⟨Z2841,(R Z6902 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),Z4234,Z7767,(R u109 Z657 109)⟩,⟨Z1518,Z5318,Z1518,Z1518⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6212,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3089 124),(R Z7024 u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4582 u96 96) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1773,(R (R Z5471 u96 96) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2499 49),Z6586,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3295 124),Z7249,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7485,(R u65 Z128 65)⟩,⟨(R u87 Z1194 87),Z5007,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,(R Z5723 u126 126),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z6829,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3847,Z7628,Z459⟩,⟨Z1401,(R Z5248 u96 96),Z1401,Z1401⟩,⟨Z2177,(R Z5862 u126 126),Z2177,Z2177⟩,⟨Z2874,(R Z6944 u70 70),Z2874,Z2874⟩⟩,⟨⟨Z761,Z4352,Z7786,Z761⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5363 u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2315 109),Z6332,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),Z7078,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u88 Z1016 88),Z4670,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,Z5502,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6688,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7422,(R u1 Z16 1)⟩,⟨Z1067,Z4929,Z1067,Z1067⟩,⟨Z1876,(R (R Z5616 u90 90) u96 96),Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6733,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3712,Z7536,Z194⟩,⟨(R Z1304 u90 90),Z5037,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,(R Z5763 u96 96),Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z6858,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z3971,Z7721,(R u107 Z554 107)⟩,⟨Z1447,(R Z5273 u96 96),Z1447,Z1447⟩,⟨(R u107 Z2227 107),(R Z6042 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z6990 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4486,Z7817,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1616 87),(R Z5431 u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2356 109),Z6438,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3220,Z7141,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,Z7451,(R u65 Z34 65)⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨(R u109 Z1925 109),Z5656,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2640,Z6780,Z2640,Z2640⟩⟩,⟨⟨(R u8 Z309 8),Z3765,Z7584,(R u8 Z309 8)⟩,⟨Z1321,(R Z5198 u96 96),Z1321,Z1321⟩,⟨Z2066,(R (R Z5784 u96 96) u126 126),Z2066,Z2066⟩,⟨Z2815,Z6880,Z2815,Z2815⟩⟩,⟨⟨(R Z612 u80 80),Z4120,Z7746,(R Z612 u80 80)⟩,⟨Z1497,Z5298,Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R Z6100 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7006 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4558 u96 96),Z7849,(R Z931 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5456,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2475,Z6534,Z2475,Z2475⟩,⟨Z3263,Z7198,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,Z7468,(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4990 u90 90),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1972,Z5698,Z1972,Z1972⟩,⟨(R u124 Z2671 124),Z6800,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3821,Z7604,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1369,(R Z5235 u90 90),Z1369,Z1369⟩,⟨(R Z2098 u72 72),Z5828,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R Z6916 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z664 109),(R Z4248 u126 126),Z7772,(R u109 Z664 109)⟩,⟨Z1523,Z5322,Z1523,Z1523⟩,⟨(R u45 Z2299 45),Z6296,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3094 124),(R Z7030 u70 70),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z989,Z4598,Z989,Z989⟩,⟨Z1779,(R Z5479 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6600,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7256,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3641,Z7492,(R u8 Z158 8)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z5012 u96 96),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2020,Z5739,Z2020,Z2020⟩,⟨(R u113 Z2726 113),Z6839,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3868,Z7688,(R Z484 u14 14)⟩,⟨Z1410,Z5252,Z1410,Z1410⟩,⟨Z2199,(R Z5871 u126 126),Z2199,Z2199⟩,⟨(R u88 Z2879 88),(R Z6953 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4430 u90 90) u96 96),Z7791,(R Z774 u80 80)⟩,⟨Z1576,(R Z5374 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z6346,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),Z7089,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z1850,(R Z5589 u90 90),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6712,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,Z7403,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7437,(R u65 Z21 65)⟩,⟨(R u87 Z1072 87),Z4933,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1881,(R Z5625 u90 90),Z1881,Z1881⟩,⟨(R u49 Z2576 49),Z6739,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,Z7552,(R u65 Z231 65)⟩,⟨Z1309,Z5043,Z1309,Z1309⟩,⟨Z2054,(R Z5768 u96 96),Z2054,Z2054⟩,⟨(R Z2785 u126 126),Z6863,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,Z4076,Z7730,Z559⟩,⟨(R (R Z1460 u90 90) u96 96),Z5280,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2232 107),(R Z6058 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u60 60),(R Z6994 u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,Z7832,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,(R Z5436 u90 90),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6494,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3236,Z7147,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,Z7455,(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),Z4962,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1939,(R Z5664 u96 96),Z1939,Z1939⟩,⟨Z2651,Z6785,Z2651,Z2651⟩⟩,⟨⟨(R u87 Z342 87),Z3793,Z7590,(R u87 Z342 87)⟩,⟨Z1325,Z5207,Z1325,Z1325⟩,⟨Z2076,Z5791,Z2076,Z2076⟩,⟨Z2821,(R Z6888 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z616 u80 80),Z4208,Z7755,(R Z616 u80 80)⟩,⟨Z1503,(R Z5305 u126 126),Z1503,Z1503⟩,⟨(R u43 Z2251 43),Z6136,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3044 107),(R Z7011 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z936,(R Z4568 u96 96),Z936,Z936⟩,⟨Z1754,(R Z5462 u126 126),Z1754,Z1754⟩,⟨(R Z2484 u80 80),Z6548,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3268,Z7238,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3609,Z7476,(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4994,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1983,(R Z5709 u96 96),Z1983,Z1983⟩,⟨Z2681,Z6805,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3827,Z7617,Z406⟩,⟨Z1383,(R Z5239 u90 90),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5837 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2854,(R Z6936 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4318 u90 90),Z7776,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1530,(R (R Z5342 u90 90) u96 96),Z1530,Z1530⟩,⟨(R u45 Z2307 45),Z6308,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3098 124),(R Z7035 u70 70),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z997,Z4630,Z997,Z997⟩,⟨Z1784,Z5483,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z7269,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z176,Z3658,Z7517,Z176⟩,⟨Z1255,(R Z5016 u96 96),Z1255,Z1255⟩,⟨Z2026,Z5746,Z2026,Z2026⟩,⟨Z2749,Z6843,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z498 78),Z3876,Z7695,(R u78 Z498 78)⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R u88 Z2884 88),(R Z6962 u70 70),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4442 u90 90),Z7796,(R u16 Z783 16)⟩,⟨Z1584,(R Z5378 u96 96),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u126 126),Z7101,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1029,(R Z4704 u126 126),Z1029,Z1029⟩,⟨Z1858,(R (R Z5598 u90 90) u96 96),Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z6718 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7408,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,Z7441,(R u65 Z25 65)⟩,⟨Z1095,(R Z4939 u90 90),Z1095,Z1095⟩,⟨Z1886,(R (R Z5636 u90 90) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z6743,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3739,Z7556,(R Z244 u70 70)⟩,⟨Z1313,Z5050,Z1313,Z1313⟩,⟨(R u8 Z2058 8),(R Z5773 u96 96),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2790,Z6871,Z2790,Z2790⟩⟩,⟨⟨(R u16 Z582 16),Z4096,Z7735,(R u16 Z582 16)⟩,⟨Z1471,Z5287,Z1471,Z1471⟩,⟨(R u107 Z2236 107),(R Z6070 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2986 124),(R Z6998 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z898,(R Z4514 u96 96),Z7838,Z898⟩,⟨Z1632,(R (R Z5441 u90 90) u126 126),Z1632,Z1632⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6504,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,Z7162,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7459,(R u1 Z43 1)⟩,⟨Z1128,(R Z4980 u90 90),Z1128,Z1128⟩,⟨Z1956,(R Z5668 u96 96),Z1956,Z1956⟩,⟨(R u124 Z2659 124),Z6789,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3800,Z7596,(R u87 Z346 87)⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨Z2081,(R Z5809 u126 126),Z2081,Z2081⟩,⟨(R u87 Z2831 87),(R Z6895 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4216 u96 96),Z7762,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,(R Z5312 u126 126),Z1514,Z1514⟩,⟨(R u107 Z2272 107),Z6182,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3082 124),(R Z7018 u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z960,(R Z4572 u96 96),Z960,Z960⟩,⟨Z1769,(R Z5466 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6564,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3278,Z7244,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7480,(R u65 Z117 65)⟩,⟨(R u87 Z1187 87),(R Z5000 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1992 u70 70),(R Z5713 u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,Z7622,(R u65 Z440 65)⟩,⟨Z1390,(R Z5243 u90 90),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5853,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z6940 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4334,Z7782,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R Z1540 u14 14),(R Z5351 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2311 45),Z6316,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3102 124),Z7071,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1004,Z4654,Z1004,Z1004⟩,⟨(R u107 Z1819 107),Z5495,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7282,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3677,Z7525,Z183⟩,⟨Z1278,Z5021,Z1278,Z1278⟩,⟨Z2038,(R Z5754 u96 96),Z2038,Z2038⟩,⟨Z2757,Z6847,Z2757,Z2757⟩⟩,⟨⟨Z512,Z3880,Z7701,Z512⟩,⟨Z1419,Z5264,Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z6005,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,(R Z6967 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z787 16),(R Z4452 u90 90),Z7804,(R u16 Z787 16)⟩,⟨(R Z1594 u23 23),Z5391,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2328 109),Z6414,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3176,Z7126,Z3176,Z3176⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4716 u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1863,(R (R Z5606 u90 90) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R Z6723 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,Z7414,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7419,(R u1 Z5 1)⟩,⟨(R Z1063 u23 23),Z4926,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1873,(R (R Z5612 u90 90) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R Z6728 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3707,Z7533,Z191⟩,⟨Z1299,Z5032,Z1299,Z1299⟩,⟨Z2047,(R Z5760 u96 96),Z2047,Z2047⟩,⟨Z2772,Z6854,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z547 107),Z3885,Z7708,(R u107 Z547 107)⟩,⟨Z1430,(R Z5270 u96 96),Z1430,Z1430⟩,⟨(R u43 Z2224 43),Z6026,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R Z6983 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,Z4470,Z7813,Z830⟩,⟨(R u87 Z1613 87),Z5411,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2334 45),Z6430,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z7138,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z7447,(R u65 Z30 65)⟩,⟨Z1104,(R Z4953 u90 90),Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R (R Z5652 u90 90) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6760,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3761,Z7566,(R u8 Z263 8)⟩,⟨Z1318,(R Z5195 u90 90),Z1318,Z1318⟩,⟨Z2063,(R Z5779 u96 96),Z2063,Z2063⟩,⟨(R Z2811 u23 23),Z6877,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z605,Z4117,Z7740,Z605⟩,⟨Z1493,Z5294,Z1493,Z1493⟩,⟨(R u107 Z2241 107),(R Z6088 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7003 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z907,Z4550,Z7845,Z907⟩,⟨(R Z1647 u24 24),Z5449,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6528,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3260,Z7194,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7465,(R u65 Z65 65)⟩,⟨(R Z1146 u70 70),(R Z4986 u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1967,(R Z5678 u126 126),Z1967,Z1967⟩,⟨Z2666,Z6796,Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3817,Z7601,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1362,Z5218,Z1362,Z1362⟩,⟨Z2092,Z5823,Z2092,Z2092⟩,⟨Z2842,(R Z6907 u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u109 Z659 109),Z4236,Z7768,(R u109 Z659 109)⟩,⟨Z1519,Z5319,Z1519,Z1519⟩,⟨(R u107 Z2277 107),Z6214,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3091 124),(R Z7025 u70 70),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4584 u96 96) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1774,(R Z5472 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3296 124),Z7251,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7487,(R u65 Z130 65)⟩,⟨(R u87 Z1200 87),Z5008,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2006,Z5727,Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z3854,Z7629,Z469⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨Z2178,(R Z5864 u126 126),Z2178,Z2178⟩,⟨(R u88 Z2875 88),(R Z6945 u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z767,(R Z4362 u126 126),Z7787,Z767⟩,⟨Z1572,(R Z5371 u126 126),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6336,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3115 45),Z7080,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u88 Z1020 88),Z4672,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1837,(R Z5504 u126 126),Z1837,Z1837⟩,⟨Z2522,Z6690,Z2522,Z2522⟩,⟨Z3388,Z7400,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7434,(R u1 Z18 1)⟩,⟨(R Z1068 u23 23),Z4930,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,(R Z5620 u90 90),Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6734,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,Z7538,(R u1 Z195 1)⟩,⟨(R Z1305 u90 90),(R Z5040 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,(R Z5764 u96 96),Z2051,Z2051⟩,⟨(R Z2782 u126 126),Z6859,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4054,Z7722,(R u107 Z556 107)⟩,⟨(R u124 Z1448 124),(R (R Z5275 u96 96) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2228 107),(R Z6044 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2953,(R Z6991 u70 70),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4488,Z7821,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R Z5432 u90 90),Z1617,Z1617⟩,⟨(R u109 Z2357 109),Z6442,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3232,Z7142,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7452,Z35⟩,⟨Z1114,Z4958,Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z5658,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩⟩,⟨⟨(R Z326 u23 23),Z3767,Z7586,(R Z326 u23 23)⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨(R u8 Z2067 8),(R Z5785 u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2816,Z6883,Z2816,Z2816⟩⟩,⟨⟨(R Z613 u80 80),(R Z4202 u90 90),Z7747,(R Z613 u80 80)⟩,⟨Z1498,Z5299,Z1498,Z1498⟩,⟨(R u43 Z2246 43),Z6112,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R Z7007 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z932,(R Z4560 u96 96),Z7850,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5457,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2478,Z6540,Z2478,Z2478⟩,⟨Z3264,Z7200,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3601,Z7473,(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4991,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1975,(R Z5700 u126 126),Z1975,Z1975⟩,⟨(R u124 Z2672 124),Z6801,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z366 8),Z3823,Z7608,(R u8 Z366 8)⟩,⟨Z1371,(R Z5236 u90 90),Z1371,Z1371⟩,⟨(R Z2099 u72 72),(R Z5830 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2848,(R Z6932 u70 70),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z703 78),Z4250,Z7773,(R u78 Z703 78)⟩,⟨Z1524,Z5323,Z1524,Z1524⟩,⟨(R u45 Z2300 45),Z6298,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3095 124),(R Z7031 u70 70),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z991,Z4624,Z991,Z991⟩,⟨Z1780,Z5480,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6602,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3652,Z7496,(R u8 Z159 8)⟩,⟨(R u88 Z1240 88),(R Z5013 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2021,(R Z5741 u126 126),Z2021,Z2021⟩,⟨Z2731,Z6840,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z486 78),Z3873,Z7689,(R u78 Z486 78)⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨Z2201,Z5962,Z2201,Z2201⟩,⟨Z2880,(R Z6958 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4432 u90 90) u96 96),Z7792,(R Z775 u80 80)⟩,⟨Z1578,(R Z5375 u96 96),Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z6348,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),Z7097,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u88 Z1026 88),Z4694,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1851,(R Z5590 u90 90),Z1851,Z1851⟩,⟨(R u49 Z2526 49),(R Z6713 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,Z7405,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7438,(R u65 Z22 65)⟩,⟨(R u87 Z1082 87),(R Z4935 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1882,(R Z5626 u90 90),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z6740,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7553,(R u65 Z233 65)⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨Z2055,(R Z5769 u96 96),Z2055,Z2055⟩,⟨(R Z2786 u126 126),Z6868,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z565,(R Z4082 u96 96),Z7732,Z565⟩,⟨Z1466,Z5281,Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R Z6062 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u60 60),(R Z6995 u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4498,Z7833,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1628 16),(R Z5437 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6496,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3237,Z7158,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z7456,(R u1 Z40 1)⟩,⟨(R u88 Z1122 88),(R Z4964 u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1943,(R Z5665 u96 96),Z1943,Z1943⟩,⟨(R Z2652 u60 60),Z6786,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3794,Z7592,(R u87 Z343 87)⟩,⟨Z1326,(R Z5209 u90 90),Z1326,Z1326⟩,⟨Z2077,Z5792,Z2077,Z2077⟩,⟨(R u87 Z2822 87),(R Z6891 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z617 u80 80),Z4210,Z7757,(R Z617 u80 80)⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z6138,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z7012 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4569 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨(R Z2485 u80 80),Z6550,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3272,Z7239,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7477,(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4995,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1986,(R Z5710 u96 96),Z1986,Z1986⟩,⟨(R u49 Z2682 49),Z6808,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,Z7618,(R u1 Z414 1)⟩,⟨Z1387,(R Z5240 u90 90),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5843,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u24 24),(R Z6937 u70 70),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4322,Z7777,(R (R u78 Z720 78) u80 80)⟩,⟨Z1532,(R Z5343 u90 90),Z1532,Z1532⟩,⟨(R u45 Z2308 45),Z6310,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3099 124),(R Z7036 u70 70),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z998,Z4632,Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z5486 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z7270,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3671,Z7520,Z177⟩,⟨Z1258,(R Z5017 u96 96),Z1258,Z1258⟩,⟨Z2028,(R Z5748 u126 126),Z2028,Z2028⟩,⟨Z2750,Z6844,Z2750,Z2750⟩⟩,⟨⟨Z500,Z3877,Z7696,Z500⟩,⟨Z1415,(R Z5258 u96 96),Z1415,Z1415⟩,⟨Z2205,Z5986,Z2205,Z2205⟩,⟨(R u88 Z2885 88),(R Z6963 u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4444 u90 90),Z7800,(R u16 Z784 16)⟩,⟨Z1585,(R (R Z5380 u96 96) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3169,Z7103,Z3169,Z3169⟩⟩,⟨⟨Z1030,Z4706,Z1030,Z1030⟩,⟨Z1859,(R Z5599 u90 90),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z6720 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z7410,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,Z7442,(R u65 Z26 65)⟩,⟨Z1100,Z4940,Z1100,Z1100⟩,⟨Z1887,(R Z5643 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z6744,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3756,Z7557,(R u8 Z250 8)⟩,⟨Z1314,(R Z5052 u126 126),Z1314,Z1314⟩,⟨(R u8 Z2059 8),(R Z5774 u96 96),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2795,Z6872,Z2795,Z2795⟩⟩,⟨⟨Z589,Z4102,Z7736,Z589⟩,⟨Z1477,Z5288,Z1477,Z1477⟩,⟨(R u107 Z2237 107),(R Z6072 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6999 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z901,(R Z4516 u96 96),Z7839,Z901⟩,⟨(R u16 Z1635 16),(R Z5442 u90 90),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6506,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3244,Z7169,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7460,(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),(R (R Z4981 u90 90) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1959,(R (R Z5670 u96 96) u126 126),Z1959,Z1959⟩,⟨Z2660,Z6790,Z2660,Z2660⟩⟩,⟨⟨(R Z348 u72 72),Z3810,Z7597,(R Z348 u72 72)⟩,⟨Z1330,Z5214,Z1330,Z1330⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u87 Z2833 87),(R Z6897 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4224,Z7763,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,(R Z5314 u90 90),Z1515,Z1515⟩,⟨(R u107 Z2273 107),Z6194,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3083 124),(R Z7021 u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4574 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1770,(R Z5467 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2492 49),Z6568,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3279,Z7246,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7482,(R u65 Z118 65)⟩,⟨(R u87 Z1190 87),Z5001,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1993 u70 70),(R (R Z5715 u96 96) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2712 113),Z6813,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7623,(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5245 u90 90) u126 126),Z1392,Z1392⟩,⟨Z2155,(R Z5855 u126 126),Z2155,Z2155⟩,⟨(R u88 Z2870 88),(R Z6941 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z724,Z4336,Z7783,Z724⟩,⟨Z1541,(R Z5353 u96 96),Z1541,Z1541⟩,⟨(R u45 Z2312 45),Z6320,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3103 124),Z7073,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨(R u107 Z1827 107),Z5498,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,Z7288,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3680,Z7526,Z187⟩,⟨Z1279,Z5024,Z1279,Z1279⟩,⟨Z2041,(R Z5755 u96 96),Z2041,Z2041⟩,⟨Z2759,Z6849,Z2759,Z2759⟩⟩,⟨⟨(R u43 Z522 43),Z3881,Z7703,(R u43 Z522 43)⟩,⟨Z1421,(R Z5266 u126 126),Z1421,Z1421⟩,⟨(R u43 Z2214 43),Z6006,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),(R Z6968 u70 70),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4454 u90 90),Z7805,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u87 Z1609 87),Z5392,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨Z3179,Z7128,Z3179,Z3179⟩⟩,⟨⟨(R u88 Z1034 88),Z4921,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1864,(R (R Z5608 u90 90) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R Z6724 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,Z7415,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7420,(R u1 Z8 1)⟩,⟨(R Z1064 u23 23),(R Z4927 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1874,(R (R Z5613 u90 90) u96 96),Z1874,Z1874⟩,⟨(R u113 Z2555 113),(R Z6729 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3708,Z7534,(R Z192 u72 72)⟩,⟨(R Z1301 u90 90),(R Z5034 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,(R Z5761 u96 96),Z2048,Z2048⟩,⟨Z2776,Z6855,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z548 107),Z3886,Z7710,(R u107 Z548 107)⟩,⟨(R Z1435 u60 60),(R Z5271 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2225 43),Z6028,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R Z6986 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4474 u96 96),Z7814,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R Z5413 u126 126),Z1614,Z1614⟩,⟨(R u45 Z2335 45),Z6434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3184,Z7139,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z7448,(R u65 Z31 65)⟩,⟨Z1105,Z4954,Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R Z5653 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,Z6763,Z2626,Z2626⟩⟩,⟨⟨(R Z272 u14 14),Z3762,Z7578,(R Z272 u14 14)⟩,⟨Z1319,Z5196,Z1319,Z1319⟩,⟨(R u8 Z2064 8),(R (R Z5781 u96 96) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2812 u23 23),Z6878,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z606,Z4118,Z7743,Z606⟩,⟨Z1494,(R Z5296 u126 126),Z1494,Z1494⟩,⟨Z2242,(R Z6094 u70 70),Z2242,Z2242⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7004 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z908,Z4552,Z7846,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5453,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,Z6530,Z2435,Z2435⟩,⟨Z3261,Z7195,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7466,(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4987 u90 90),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1969,Z5681,Z1969,Z1969⟩,⟨(R u124 Z2668 124),Z6797,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3818,Z7602,(R u8 Z360 8)⟩,⟨Z1365,(R Z5220 u126 126),Z1365,Z1365⟩,⟨Z2096,(R Z5826 u126 126),Z2096,Z2096⟩,⟨Z2843,(R Z6908 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),Z4240,Z7770,(R u109 Z660 109)⟩,⟨Z1520,Z5320,Z1520,Z1520⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6218,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3092 124),(R Z7026 u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4586 u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1775,Z5474,Z1775,Z1775⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3307 124),Z7253,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7488,Z139⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5010 u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2017,(R Z5730 u126 126),Z2017,Z2017⟩,⟨(R u113 Z2720 113),Z6834,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3861,Z7631,Z475⟩,⟨Z1408,Z5250,Z1408,Z1408⟩,⟨Z2180,Z5865,Z2180,Z2180⟩,⟨(R u88 Z2876 88),(R Z6949 u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4364 u126 126),Z7788,(R Z772 u80 80)⟩,⟨Z1573,Z5372,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6342,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3121 45),Z7081,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u88 Z1021 88),Z4674,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1840,(R Z5508 u126 126),Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,Z7401,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7435,(R u65 Z19 65)⟩,⟨(R u87 Z1070 87),Z4931,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1878,(R (R Z5623 u90 90) u126 126),Z1878,Z1878⟩,⟨Z2574,Z6735,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3715,Z7541,(R u1 Z200 1)⟩,⟨Z1306,Z5041,Z1306,Z1306⟩,⟨Z2052,(R (R Z5766 u96 96) u126 126),Z2052,Z2052⟩,⟨Z2783,Z6860,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z557 107),Z4056,Z7728,(R u107 Z557 107)⟩,⟨(R u124 Z1449 124),(R Z5276 u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2229 107),(R Z6050 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2964,(R Z6992 u70 70),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,Z7822,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1618 87),(R (R Z5433 u90 90) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6446,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3234,Z7144,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7453,(R u1 Z36 1)⟩,⟨Z1115,Z4959,Z1115,Z1115⟩,⟨(R u109 Z1931 109),Z5662,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2649 u60 60),Z6783,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3769,Z7587,(R u87 Z340 87)⟩,⟨Z1323,Z5203,Z1323,Z1323⟩,⟨(R u8 Z2068 8),(R (R Z5788 u96 96) u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2819,(R Z6886 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z614 u80 80),(R Z4204 u90 90),Z7750,(R Z614 u80 80)⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨(R u43 Z2247 43),Z6118,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R Z7008 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4562 u96 96),Z7851,(R Z933 u90 90)⟩,⟨Z1731,Z5459,Z1731,Z1731⟩,⟨Z2482,Z6542,Z2482,Z2482⟩,⟨Z3266,Z7201,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3602,Z7474,Z88⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4992 u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1980,Z5701,Z1980,Z1980⟩,⟨(R u124 Z2674 124),Z6802,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3825,Z7611,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1381,(R (R Z5237 u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2100 u72 72),Z5831,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2851,(R Z6933 u70 70),Z2851,Z2851⟩⟩,⟨⟨(R u78 Z716 78),Z4252,Z7774,(R u78 Z716 78)⟩,⟨Z1526,(R Z5325 u126 126),Z1526,Z1526⟩,⟨(R u45 Z2301 45),Z6300,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3096 124),(R Z7032 u70 70),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z992,Z4626,Z992,Z992⟩,⟨Z1781,Z5481,Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7263,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3653,Z7500,(R u8 Z160 8)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z5014 u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨Z2023,Z5743,Z2023,Z2023⟩,⟨Z2734,Z6841,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),Z3874,Z7691,(R u78 Z492 78)⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨Z2202,Z5972,Z2202,Z2202⟩,⟨(R u88 Z2881 88),(R Z6960 u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z776,(R Z4434 u90 90),Z7793,Z776⟩,⟨Z1579,(R Z5376 u96 96),Z1579,Z1579⟩,⟨(R u109 Z2322 109),Z6350,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),Z7098,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u88 Z1027 88),Z4696,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1853,(R Z5593 u90 90),Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6716 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,Z7406,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,Z7439,(R u65 Z23 65)⟩,⟨(R u87 Z1083 87),Z4936,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1883,(R Z5628 u90 90),Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6741,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7554,(R u65 Z237 65)⟩,⟨Z1311,Z5047,Z1311,Z1311⟩,⟨(R u8 Z2056 8),(R Z5770 u96 96),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,Z6869,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),(R Z4084 u96 96),Z7733,(R u16 Z576 16)⟩,⟨Z1467,Z5284,Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R Z6066 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u60 60),(R Z6996 u70 70),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z883,Z4500,Z7835,Z883⟩,⟨Z1629,(R Z5438 u90 90),Z1629,Z1629⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6498,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3238,Z7159,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7457,(R u1 Z41 1)⟩,⟨(R u88 Z1123 88),Z4965,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1949,(R Z5666 u96 96),Z1949,Z1949⟩,⟨(R Z2653 u60 60),Z6787,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z344,Z3795,Z7593,Z344⟩,⟨Z1327,Z5210,Z1327,Z1327⟩,⟨Z2078,Z5802,Z2078,Z2078⟩,⟨(R u87 Z2823 87),(R Z6892 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4212,Z7758,(R u45 Z634 45)⟩,⟨Z1510,(R Z5308 u126 126),Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z6154,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3079 124),(R Z7013 u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4570 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1756,(R Z5464 u96 96),Z1756,Z1756⟩,⟨(R Z2486 u80 80),Z6554,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3273,Z7240,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7478,(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4997,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1990,(R Z5711 u96 96),Z1990,Z1990⟩,⟨(R u49 Z2688 49),Z6809,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7619,(R u65 Z434 65)⟩,⟨Z1388,(R Z5241 u90 90),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5845 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u24 24),(R Z6938 u70 70),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4330 u96 96),Z7778,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1534,(R Z5345 u90 90),Z1534,Z1534⟩,⟨(R u45 Z2309 45),Z6312,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3100 124),Z7052,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z999,Z4650,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5487,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6646,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z7271,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z181,Z3672,Z7521,Z181⟩,⟨Z1275,(R (R Z5019 u96 96) u126 126),Z1275,Z1275⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨Z2754,Z6845,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z503 78),Z3878,Z7697,(R u78 Z503 78)⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨Z2206,Z5990,Z2206,Z2206⟩,⟨(R u88 Z2886 88),(R Z6965 u70 70),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4446 u90 90),Z7802,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1588,(R Z5381 u96 96),Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3171,Z7105,Z3171,Z3171⟩⟩,⟨⟨Z1031,Z4708,Z1031,Z1031⟩,⟨Z1860,(R Z5601 u90 90),Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R Z6721 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,Z7412,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7443,(R u65 Z27 65)⟩,⟨Z1101,(R Z4942 u96 96),Z1101,Z1101⟩,⟨Z1888,(R (R Z5645 u90 90) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z6747,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3758,Z7558,(R u8 Z251 8)⟩,⟨Z1315,Z5053,Z1315,Z1315⟩,⟨Z2060,(R Z5775 u96 96),Z2060,Z2060⟩,⟨Z2801,Z6873,Z2801,Z2801⟩⟩,⟨⟨Z593,Z4104,Z7737,Z593⟩,⟨Z1487,(R Z5290 u126 126),Z1487,Z1487⟩,⟨(R u107 Z2238 107),(R Z6074 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R Z7000 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z904,Z4528,Z7841,Z904⟩,⟨(R u16 Z1637 16),(R Z5444 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6514,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3246,Z7191,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z7462,(R u1 Z45 1)⟩,⟨(R u88 Z1134 88),(R Z4982 u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,(R Z5671 u96 96),Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z6792,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3811,Z7598,(R u8 Z354 8)⟩,⟨Z1333,Z5215,Z1333,Z1333⟩,⟨Z2086,(R Z5816 u126 126),Z2086,Z2086⟩,⟨Z2834,(R Z6898 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4228,Z7764,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,Z5315,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6202,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3085 124),(R Z7022 u70 70),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4575 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1771,(R Z5468 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2495 49),Z6574,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3280,Z7247,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7483,(R u65 Z125 65)⟩,⟨(R u87 Z1191 87),(R Z5002 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1994 u70 70),(R Z5716 u96 96),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2713 113),Z6814,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3843,Z7626,(R u65 Z449 65)⟩,⟨Z1398,(R Z5246 u90 90),Z1398,Z1398⟩,⟨Z2175,Z5856,Z2175,Z2175⟩,⟨Z2872,(R Z6942 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z732 16),Z4344,Z7784,(R u16 Z732 16)⟩,⟨(R Z1544 u14 14),Z5358,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2313 109),Z6326,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3104 124),Z7074,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1009,Z4660,Z1009,Z1009⟩,⟨(R u107 Z1828 107),Z5499,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z6672,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z7289,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3683,Z7527,(R Z188 u72 72)⟩,⟨Z1292,Z5028,Z1292,Z1292⟩,⟨Z2043,(R Z5756 u96 96),Z2043,Z2043⟩,⟨Z2763,Z6850,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z531 43),Z3882,Z7704,(R u43 Z531 43)⟩,⟨Z1424,Z5267,Z1424,Z1424⟩,⟨(R u43 Z2216 43),Z6007,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z6969 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4462 u90 90) u126 126),Z7806,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1610,Z5398,Z1610,Z1610⟩,⟨(R u45 Z2330 45),Z6418,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3180,Z7132,Z3180,Z3180⟩⟩,⟨⟨Z1035,Z4922,Z1035,Z1035⟩,⟨Z1866,(R (R Z5609 u90 90) u96 96),Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R Z6725 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,Z7416,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7421,(R u1 Z9 1)⟩,⟨(R Z1065 u23 23),Z4928,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1875,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z6730 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3710,Z7535,(R Z193 u72 72)⟩,⟨(R Z1302 u90 90),Z5035,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,(R Z5762 u96 96),Z2049,Z2049⟩,⟨Z2779,Z6857,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z3955,Z7711,(R u107 Z551 107)⟩,⟨(R Z1437 u60 60),(R Z5272 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2226 107),(R Z6034 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6988 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4476 u96 96),Z7816,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1615 87),(R Z5417 u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2337 45),Z6436,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,Z7449,(R u65 Z32 65)⟩,⟨Z1112,(R Z4956 u96 96),Z1112,Z1112⟩,⟨(R u109 Z1924 109),Z5655,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z6779,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3763,Z7579,Z300⟩,⟨Z1320,Z5197,Z1320,Z1320⟩,⟨(R u8 Z2065 8),(R Z5782 u96 96),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2813 u23 23),Z6879,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z607,Z4119,Z7744,Z607⟩,⟨Z1496,Z5297,Z1496,Z1496⟩,⟨(R u43 Z2243 43),(R Z6098 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7005 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4554 u96 96),Z7848,(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2456,Z6532,Z2456,Z2456⟩,⟨Z3262,Z7196,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,Z7467,(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4989 u90 90) u126 126),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1970,Z5688,Z1970,Z1970⟩,⟨(R u124 Z2669 124),Z6798,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3820,Z7603,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R Z2097 u72 72),Z5827,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2845,(R Z6910 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u109 Z663 109),(R Z4246 u126 126),Z7771,(R u109 Z663 109)⟩,⟨Z1521,Z5321,Z1521,Z1521⟩,⟨(R u45 Z2298 45),Z6232,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3093 124),(R Z7027 u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z986,(R Z4588 u96 96),Z986,Z986⟩,⟨Z1778,Z5477,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6598,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7255,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7491,Z141⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5011,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2018,Z5732,Z2018,Z2018⟩,⟨(R u113 Z2725 113),Z6838,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3866,Z7632,(R Z480 u14 14)⟩,⟨Z1409,Z5251,Z1409,Z1409⟩,⟨Z2198,(R Z5868 u126 126),Z2198,Z2198⟩,⟨Z2877,(R Z6950 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z773 u80 80),(R Z4422 u90 90),Z7790,(R Z773 u80 80)⟩,⟨Z1575,(R Z5373 u96 96),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6344,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),Z7086,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u88 Z1022 88),Z4676,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1849,(R (R Z5588 u90 90) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6710,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7402,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7436,(R u65 Z20 65)⟩,⟨(R u87 Z1071 87),Z4932,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,(R Z5624 u90 90),Z1879,Z1879⟩,⟨Z2575,Z6738,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7545,(R u1 Z206 1)⟩,⟨Z1308,Z5042,Z1308,Z1308⟩,⟨(R u8 Z2053 8),(R Z5767 u96 96),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2784 u126 126),Z6862,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4064,Z7729,(R u107 Z558 107)⟩,⟨(R u124 Z1459 124),Z5278,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2230 107),(R Z6052 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,(R Z6993 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,Z7829,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1621 u96 96),(R Z5435 u90 90),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2360 109),Z6448,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3235,Z7146,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7454,(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),Z4961,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1936 109),(R Z5663 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2650 u60 60),Z6784,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z341,Z3774,Z7588,Z341⟩,⟨Z1324,(R Z5206 u126 126),Z1324,Z1324⟩,⟨(R u8 Z2069 8),Z5789,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2820 87),(R Z6887 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z615,Z4206,Z7754,Z615⟩,⟨Z1501,Z5303,Z1501,Z1501⟩,⟨(R u43 Z2249 43),Z6134,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),(R Z7010 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4564 u96 96),Z7852,(R Z934 u90 90)⟩,⟨Z1742,Z5460,Z1742,Z1742⟩,⟨(R Z2483 u80 80),Z6546,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3267,Z7226,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3608,Z7475,(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4993,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1981,(R Z5708 u96 96),Z1981,Z1981⟩,⟨Z2677,Z6803,Z2677,Z2677⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3826,Z7612,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1382,(R Z5238 u90 90),Z1382,Z1382⟩,⟨(R Z2101 u72 72),(R Z5833 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2852,(R Z6935 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4263 u90 90),Z7775,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1528,Z5326,Z1528,Z1528⟩,⟨(R u45 Z2306 45),Z6306,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3097 124),(R Z7033 u70 70),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z993,Z4628,Z993,Z993⟩,⟨Z1782,Z5482,Z1782,Z1782⟩,⟨(R u113 Z2511 113),Z6622,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,Z7264,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3654,Z7514,Z175⟩,⟨Z1254,(R Z5015 u96 96),Z1254,Z1254⟩,⟨Z2025,(R Z5745 u126 126),Z2025,Z2025⟩,⟨Z2748,Z6842,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z496 78),Z3875,Z7693,(R u78 Z496 78)⟩,⟨Z1413,(R Z5256 u126 126),Z1413,Z1413⟩,⟨Z2203,Z5976,Z2203,Z2203⟩,⟨(R u88 Z2882 88),(R Z6961 u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4438 u90 90),Z7795,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1582,(R Z5377 u96 96),Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),Z7100,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4702 u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1856,(R (R Z5596 u90 90) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6717 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,Z7407,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,Z7440,(R u65 Z24 65)⟩,⟨Z1093,Z4937,Z1093,Z1093⟩,⟨Z1884,(R (R Z5630 u90 90) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7555,(R u65 Z239 65)⟩,⟨Z1312,(R Z5049 u126 126),Z1312,Z1312⟩,⟨Z2057,(R (R Z5772 u96 96) u126 126),Z2057,Z2057⟩,⟨Z2789,Z6870,Z2789,Z2789⟩⟩,⟨⟨(R u16 Z577 16),Z4092,Z7734,(R u16 Z577 16)⟩,⟨Z1468,Z5286,Z1468,Z1468⟩,⟨(R u107 Z2235 107),(R Z6068 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2975 124),(R Z6997 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z894,Z4510,Z7836,Z894⟩,⟨(R u16 Z1631 16),(R Z5439 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6502,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,Z7160,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7458,(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R Z4979 u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1955,(R Z5667 u96 96),Z1955,Z1955⟩,⟨(R Z2654 u60 60),Z6788,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),Z3797,Z7595,(R u87 Z345 87)⟩,⟨Z1328,(R Z5212 u96 96),Z1328,Z1328⟩,⟨Z2080,Z5807,Z2080,Z2080⟩,⟨(R u87 Z2828 87),(R Z6893 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4214 u96 96),Z7759,(R u45 Z638 45)⟩,⟨Z1513,Z5309,Z1513,Z1513⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6178,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3080 124),(R Z7016 u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4571 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1768,(R Z5465 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6562,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3274,Z7242,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7479,(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4998,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z1991 u70 70),(R Z5712 u96 96),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2694 49),Z6811,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,Z7620,(R u65 Z437 65)⟩,⟨Z1389,(R Z5242 u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5848 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u24 24),(R Z6939 u70 70),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4332 u96 96),Z7781,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1537,(R (R Z5350 u90 90) u126 126),Z1537,Z1537⟩,⟨(R u45 Z2310 45),Z6314,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3101 124),Z7069,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1003,Z4652,Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z5488,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6650,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z7281,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z182,Z3675,Z7522,Z182⟩,⟨Z1276,(R Z5020 u96 96),Z1276,Z1276⟩,⟨Z2032,(R Z5753 u96 96),Z2032,Z2032⟩,⟨Z2756,Z6846,Z2756,Z2756⟩⟩,⟨⟨(R Z509 u90 90),Z3879,Z7700,(R Z509 u90 90)⟩,⟨Z1418,Z5263,Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5992,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,(R Z6966 u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4450 u90 90),Z7803,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1591,Z5385,Z1591,Z1591⟩,⟨(R u109 Z2327 109),Z6410,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3173,Z7106,Z3173,Z3173⟩⟩,⟨⟨(R u88 Z1032 88),(R Z4714 u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1862,(R Z5603 u90 90),Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R Z6722 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7413,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,Z7444,(R u65 Z28 65)⟩,⟨Z1102,Z4947,Z1102,Z1102⟩,⟨Z1889,(R Z5646 u90 90),Z1889,Z1889⟩,⟨(R u113 Z2612 113),Z6754,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3759,Z7560,(R u8 Z259 8)⟩,⟨Z1316,(R Z5056 u126 126),Z1316,Z1316⟩,⟨Z2061,(R (R Z5777 u96 96) u126 126),Z2061,Z2061⟩,⟨(R Z2809 u23 23),Z6874,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z594,Z4108,Z7738,Z594⟩,⟨Z1488,Z5291,Z1488,Z1488⟩,⟨(R u107 Z2239 107),(R Z6078 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),(R Z7001 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z905,Z4534,Z7842,Z905⟩,⟨Z1638,Z5445,Z1638,Z1638⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6518,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3252,Z7192,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7463,(R u65 Z63 65)⟩,⟨(R u88 Z1136 88),(R Z4983 u90 90),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1964,Z5672,Z1964,Z1964⟩,⟨(R u124 Z2663 124),Z6793,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3813,Z7599,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨Z2087,Z5818,Z2087,Z2087⟩,⟨Z2840,(R Z6900 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4232,Z7765,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,(R Z5317 u96 96),Z1517,Z1517⟩,⟨(R u107 Z2275 107),Z6206,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3087 124),(R Z7023 u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4576 u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,(R Z5469 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2496 49),Z6577,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3284,Z7248,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7484,(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),Z5004,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1995 u70 70),Z5720,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2714 113),Z6817,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3845,Z7627,Z455⟩,⟨Z1400,Z5247,Z1400,Z1400⟩,⟨Z2176,(R Z5858 u126 126),Z2176,Z2176⟩,⟨(R u88 Z2873 88),(R Z6943 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z750,Z4350,Z7785,Z750⟩,⟨(R u78 Z1553 78),(R Z5361 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2314 109),Z6328,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4668 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u107 Z1830 107),(R Z5501 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2520 113),Z6686,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3378,Z7292,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3684,Z7530,(R Z189 u72 72)⟩,⟨Z1293,Z5030,Z1293,Z1293⟩,⟨Z2044,(R Z5757 u96 96),Z2044,Z2044⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z542 107),Z3883,Z7706,(R u107 Z542 107)⟩,⟨Z1425,(R Z5268 u96 96),Z1425,Z1425⟩,⟨(R u43 Z2222 43),Z6008,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z6970 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4464 u90 90) u126 126),Z7807,(R u16 Z796 16)⟩,⟨Z1611,Z5408,Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z6422,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3181,Z7133,Z3181,Z3181⟩⟩,⟨⟨Z1039,(R Z4924 u90 90),Z1039,Z1039⟩,⟨Z1867,(R (R Z5610 u90 90) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R Z6726 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7417,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35483 ok35483)
