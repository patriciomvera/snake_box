import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s29571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 10773348923201055662114) (lf 9371702673355143708688) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128107668906181) (lf 1080977167783411756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1153029265873731592) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994520700901422022666) (lf 8855193843688383250456) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434569) (lf 100059853570102) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 140748226936846) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892837519) (lf 1008898686447255592) (lf 13892837519) (lf 13892837519)) (node (lf 11289920815357025861650) (lf 92369580261406) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 581655) (lf 1144026463994478656) (lf 581655) (lf 581655)) (node (lf 66528440393785) (lf 140750643003460) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759285257) (lf 123156241842234) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 139649252048936) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 17181597856) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 1153035866567475262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 12282306727) (lf 113259361976336) (lf 12282306727) (lf 12282306727)) (node (lf 15772278987) (lf 131953610063926) (lf 15772278987) (lf 15772278987)) (node (lf 108807751456828358694338600) (lf 96767761055756) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261243017) (lf 89619861700624) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243179) (lf 113259898847256) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573325) (lf 9371873831031705026614) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 8707800032884510294036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697059465) (lf 13087211564) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 109961766567966) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 918844283200045128) (lf 6510288981) (lf 6510288981)) (node (lf 17249034485) (lf 7010528450110397169700) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822190145161560200) (lf 139651063988288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 8265060171711282511912) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1062972119015325738) (lf 876645) (lf 876645)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 954842291477413904) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323595) (lf 15033172032) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 140748494503948) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820593553129611) (lf 10939990040) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16040583335) (lf 954846689523875864) (lf 16040583335) (lf 16040583335)) (node (lf 123709085524113) (lf 1008916274136809530) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314353) (lf 1044928582776586282) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 1080950779504181278) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008925627771322520) (lf 9372026965513663807564) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358985975) (lf 7010555475006696325162) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10551960965571011592206) (lf 1008919579315667022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 15033172012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 140746615259144) (lf 1892515) (lf 1892515)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222821) (lf 711652306961285144) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644899552838074382) (lf 139651667968076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 140749299908620) (lf 16175177957) (lf 16175177957))) (node (node (lf 43432789794823) (lf 107212987269150) (lf 43432789794823) (lf 43432789794823)) (node (lf 62126769446953) (lf 9371846792941266337816) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 1144030862041055290) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675403390463279188) (lf 882806692772347960) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3691192343) (lf 17046683715) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 954849990474891294) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 1004417075240370184) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8707718983484380266544) (lf 3219847) (lf 3219847))) (node (node (lf 123705863954585) (lf 7600743184681767469072) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 8053538860) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 125905424130181) (lf 79169132527632) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560262142083443769540) (lf 1144030862041055276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 128654337392778) (lf 83566776385560) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434513) (lf 1008906378532044854) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 8560226076996030562318) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 548908) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 756691606870229022) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1144027563506122816) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164312) (lf 1071984265401319528) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560988168) (lf 139648916504634) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 918826688061063208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 950356289404665892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 1153035866970128452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 9664659472) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 13422362682) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 114359947362316) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 13087408144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879637135) (lf 10201530392) (lf 11879637135) (lf 11879637135)) (node (lf 132505178595529) (lf 1008906380142968886) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 1062939682751217700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114910844690577) (lf 475171) (lf 114910844690577) (lf 114910844690577)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 927851482454802504) (lf 6510288969) (lf 6510288969)) (node (lf 2056429) (lf 6789194542823244169252) (lf 2056429) (lf 2056429))) (node (node (lf 3959644171) (lf 1008916278633300040) (lf 3959644171) (lf 3959644171)) (node (lf 97926681079912863791333380) (lf 8265096200508301541416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 950363986791481392) (lf 843843) (lf 843843)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 7822320286348798918672) (lf 31339370061833) (lf 31339370061833)) (node (lf 114362968260804) (lf 112163608428616) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772246187) (lf 855777391849848844) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 89620398735384) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369638) (lf 1143997876692008984) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8265082710607389065360) (lf 954875276826345530) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445818464107209818288) (lf 801737501433020464) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46730922074117) (lf 15033172003) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524816023593) (lf 918821190502973470) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 8855446074954330406990) (lf 761883) (lf 761883)) (node (lf 9445881521099733975230) (lf 1153018273038991402) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572064459407374) (lf 116561319755860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 100059450884140) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 738678308946083848) (lf 1990851) (lf 1990851)) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 7379409281792660979736) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532684431) (lf 13825409102) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1062953972912341004) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 878301993499017246) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661736) (lf 7822347312344609701912) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704470204565) (lf 139646433427514) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 1071957877122252856) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84022336846697872777953286) (lf 107214598045750) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244511) (lf 11274649640) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 116010288283660) (lf 2056347) (lf 2056347)) (node (lf 3318163) (lf 9003074054247129382960) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 86871082516496) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 954873077803057196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 6789167505832317108232) (lf 16443580645) (lf 16443580645)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1080943082922672144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769480) (lf 139646433427500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642343) (lf 1071934784021839884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 1080947480969183256) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1144014369366474806) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 765699907515662356) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361882121) (lf 13086703660) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 900806791724892190) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 1144037459110920256) (lf 1728711) (lf 1728711)) (node (lf 13872496542763149099064) (lf 1099008062188847212) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 101715094446217) (lf 112163272884288) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222979120) (lf 1144006672785031208) (lf 175926222979120) (lf 175926222979120)) (node (lf 123709622460577) (lf 950356289807319082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375385) (lf 1153051260938453072) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 79169132642320) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 15033172026) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 134151156957196) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 16040468623) (lf 7379517368183718068248) (lf 16040468623) (lf 16040468623)) (node (lf 132505178595473) (lf 112155286831162) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363561) (lf 792724804620124198) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 936845490254913678) (lf 524323) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9076653869361651925158) (lf 819741997492781086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 954873080219074632) (lf 5973286937) (lf 5973286937)) (node (lf 2007277) (lf 1153018272636338212) (lf 2007277) (lf 2007277))) (node (node (lf 10671579283) (lf 109964249989192) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 9372026945722454507560) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 140752455073840) (lf 1892581) (lf 1892581)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 8855355968876922372112) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 131954818023496) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 1071950177184858124) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797121270128132100) (lf 954852741401444376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 954846689523925016) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 954876376337989690) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 936845490254381104) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 16107044899) (lf 14295408787) (lf 14295408787)) (node (lf 12416630952) (lf 86869472182302) (lf 12416630952) (lf 12416630952)) (node (lf 1007691) (lf 1080980466855444564) (lf 1007691) (lf 1007691)) (node (lf 17249067249) (lf 8707746001783609655338) (lf 17249067249) (lf 17249067249))) (node (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 1080963973643681836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 855771899257929736) (lf 1876069) (lf 1876069)) (lf 3227955))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160329) (lf 9371657641756916432920) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 14228062292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 1071971067906097164) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671497359) (lf 918841536971112478) (lf 10671497359) (lf 10671497359)) (node (lf 16174686377) (lf 8855392002071987912728) (lf 16174686377) (lf 16174686377)) (node (lf 1098995421161226388) (lf 1080973869248479296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 1044939577892864062) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 1008906383028650038) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956063) (lf 11274813480) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 129757338238988) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8707718987882426777656) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 7526983229984559317008) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1144024264971190316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 8560081958509419560968) (lf 15906676933) (lf 15906676933)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 10847144912192706764834) (lf 9664151568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7181295691) (lf 112162400469046) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642281) (lf 936830091722391564) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261111941) (lf 878285499884830736) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416805) (lf 10201022488) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 918834387595395126) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 140748226986004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605750792) (lf 113260637044780) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 93696104703966975552176150) (lf 1144001175226777630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1630359) (lf 7600977402648716738632) (lf 1630359) (lf 1630359)) (node (lf 2056435) (lf 6494001601647080685604) (lf 2056435) (lf 2056435))) (node (node (lf 7969714099905612644488) (lf 123158389325888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 1080956277062369320) (lf 1614019) (lf 1614019)) (node (lf 1013431976446263456) (lf 950367284923760682) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 79172890738704) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 13422362688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 828752495148040204) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 107212048367632) (lf 11476787339) (lf 11476787339)) (node (lf 12819193999) (lf 83567179153432) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353741) (lf 131948912050234) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 792727003643379754) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 86865714036766) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 8265069198701746569292) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 8781713118765142343716) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269909) (lf 1008918479804039244) (lf 1269909) (lf 1269909)) (node (lf 125908377247941) (lf 13422362668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 140753059438696) (lf 1876131) (lf 1876131)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 8855391997673941401616) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465414) (lf 116561923440716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749316948012) (lf 855780690384781324) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 17043571204103) (lf 107212585238552) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605713) (lf 7600959361861928157208) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 1144027563506122810) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1098975076840013872) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1335416) (lf 14295408773) (lf 14295408773)) (node (lf 12416516248) (lf 9371846796239801221150) (lf 12416516248) (lf 12416516248)) (node (lf 1827019) (lf 1144046255204139120) (lf 1827019) (lf 1827019)) (node (lf 141304291786976) (lf 8560118009296671146032) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 10805829785) (lf 684626311150501904) (lf 10805829785) (lf 10805829785)) (node (lf 15503843527) (lf 112155286781996) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149)) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 7379454317788934766616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412365) (lf 139653010145376) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 738678309348737038) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 107212987891742) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 954875276826345536) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 936856485370658884) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 13086752826) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 116559507521576) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 116010826072120) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 1153052358839484472) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 92368640737296) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1080976068271767596) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845)) (lf 3375433))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 9664036880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 113257751363628) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 8560226073697495678984) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380184383522) (lf 9371702677753190219800) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523123217) (lf 900819985864540214) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 8560081961807954444302) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600770206283894702214) (lf 1008913530189774888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945163411) (lf 756691602709479454) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 954876376337989696) (lf 974871) (lf 974871)) (node (lf 66528440295481) (lf 1044949473497514064) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428896601853558792) (lf 123158389325882) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139650796011678) (lf 819747495050919976) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843297) (lf 17181179999) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 1153052359242137662) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 116557896908816) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 12214796342) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 101165807632396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6198790635083801870468) (lf 79169333854224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879669903) (lf 116558433779736) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595533) (lf 8265096208204882935862) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 747687708834709540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559503) (lf 139651063988268) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669491) (lf 112160789856286) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 7822347338732888768584) (lf 5973385289) (lf 5973385289)) (node (lf 17249034477) (lf 8707628904894762926116) (lf 17249034477) (lf 17249034477))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 42336097181701) (lf 8855355982071061905448) (lf 42336097181701) (lf 42336097181701)) (node (lf 942181) (lf 1071972721200316458) (lf 942181) (lf 942181)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1080943082922835984) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 16107044928) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 936839987327189004) (lf 16846282987) (lf 16846282987))) (node (node (lf 24740152582155) (lf 13087473688) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040386703) (lf 1008889885857628184) (lf 16040386703) (lf 16040386703)) (node (lf 132505178546321) (lf 1080973869248479290) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 1062942981286101034) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 86869472133150) (lf 66524279136297) (lf 66524279136297)) (node (lf 761939) (lf 8855392031758801862734) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 7231916403891613597738) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399830) (lf 1144027565989544014) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 16107044908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 7674485120582419595272) (lf 1990891) (lf 1990891)) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 86871619387416) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300615) (lf 116562057658446) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823949) (lf 855785088431357964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961376916589078724614) (lf 10940039198) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62125695639569) (lf 8855355973274968883224) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 1080987063388209210) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675405039932047444) (lf 936849888300892216) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 2080563219) (lf 17047249022) (lf 2080563219) (lf 2080563219)) (node (lf 11585104751532957843482) (lf 1080950780041494558) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 122606552645644) (lf 1728667) (lf 1728667)) (node (lf 3252619) (lf 1153025970023153712) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954577) (lf 7822104113566684741648) (lf 123705863954577) (lf 123705863954577)) (node (lf 40136939708425) (lf 139646432919596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 6494001586253917896712) (lf 7852564517) (lf 7852564517)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 92370051022980) (lf 900799095143497744) (lf 92370051022980) (lf 92370051022980)) (node (lf 7969930299079227113608) (lf 1144037459110920236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1153035862943596552) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 900803493190008856) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1080963973643714614) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 8781587005880947834894) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 1597484) (lf 26939175854089) (lf 26939175854089)) (node (lf 133052920774802) (lf 10603560990) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777863) (lf 1080980466318344256) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164280) (lf 1099005863165591656) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832560971784) (lf 139651063988282) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028280) (lf 954855485616898088) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1062965521542905892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 1153049061109858372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 139647641436176) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 13690830906) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461640) (lf 127554087092236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7379454317793767399558) (lf 878301992559493136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040468647) (lf 139648178307096) (lf 16040468647) (lf 16040468647)) (node (lf 114912858284177) (lf 9371954895824997842998) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488242360368) (lf 1071946882005975076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 792721505079378056) (lf 1335354) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 135802102669479) (lf 131951999451166) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 9371873840927309676616) (lf 8120967257) (lf 8120967257)) (node (lf 17248985325) (lf 7010555471708161441828) (lf 17248985325) (lf 17248985325))) (node (node (lf 1302683) (lf 1008916274136809539) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 9371900844932887904296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 950373882396278832) (lf 942187) (lf 942187)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 900799098364952592) (lf 57727649128457) (lf 57727649128457)) (node (lf 129756332400842) (lf 113263120072776) (lf 129756332400842) (lf 129756332400842)) (node (lf 9224444023324234301610) (lf 882798990016725004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652990688889487364) (lf 107212584779800) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731369614) (lf 900803493190172696) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855378520966094717072) (lf 1080976068271767610) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1990771) (lf 828759099197292592) (lf 1990771) (lf 1990771))) (node (node (lf 1243006692703223812) (lf 15033720928) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023577) (lf 927828389891932190) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 9371954909019137376334) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 7010591503803715354666) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014166282383) (lf 1144030866671910996) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 900819985864507436) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 765699906710355976) (lf 1990819) (lf 1990819)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3424627) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 7600770210677578252312) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 139651802185806) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1062957271447273484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365063) (lf 107212987383838) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 8855364980474223640600) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098997070630109380) (lf 918844280247222336) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 1098979474886524984) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 918841538581725238) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 92367030157352) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126021966727823514) (lf 116012436029452) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3326211) (lf 8707691962986127622194) (lf 3326211) (lf 3326211))) (node (node (lf 123705863905425) (lf 6715326490739862650896) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 1008916274136809516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 79172890624016) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 12214288438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642341) (lf 87970862497804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 83570937135128) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 7822320307239519846454) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017742) (lf 792721505279934484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398537) (lf 109964249595948) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638441930791) (lf 927828389891768350) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023635) (lf 131949449314368) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 140753327358060) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 113260637044800) (lf 101715631349897) (lf 101715631349897)) (node (lf 1597507) (lf 900812289283194920) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 950357389318963242) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424537) (lf 1153052360450097232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 900799095143612432) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 16107044922) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992018976014504) (lf 17181179916) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 12819194023) (lf 7822239225953552613400) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556937) (lf 113254932676666) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 1062940782262845478) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850312) (lf 1335360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076626847213796245654) (lf 819741997895434270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 9371900862525073948744) (lf 8120901657) (lf 8120901657)) (node (lf 140754267570412) (lf 8707691955289546227748) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10671579275) (lf 1144024269602144328) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 12214255660) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1044951125180874820) (lf 1925349) (lf 1925349)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 918813496874467344) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 13422755912) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 1098971775351734284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 1080947480969347096) (lf 35737416605737) (lf 35737416605737)) (node (lf 942163) (lf 1008919572671742010) (lf 942163) (lf 942163)) (node (lf 16577880243) (lf 1044931881311469616) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 16107462768) (lf 10268876933) (lf 10268876933)) (node (lf 12416630936) (lf 1144001175226941470) (lf 12416630936) (lf 12416630936)) (node (lf 614427) (lf 9372026969911710318676) (lf 614427) (lf 614427)) (node (lf 17249067233) (lf 8781713122063677227050) (lf 17249067233) (lf 17249067233))) (node (node (lf 8191210140627843104910) (lf 131954482544752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893181639) (lf 100063611633708) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 936836692550746120) (lf 7315726437) (lf 7315726437)) (lf 3277107))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092016033906830) (lf 139652204838996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 140751447654412) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 113810124972175) (lf 954870333990141982) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 954846691940007960) (lf 16174686353) (lf 16174686353)) (node (lf 729159) (lf 109959216431168) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 1062953976402378814) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 1008913531129298998) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 109962437656616) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 950352989393338382) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 8560226100085774745656) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 7600770206279531741200) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 927853678659469356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1153018270757289992) (lf 15906676901) (lf 15906676901)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 10847144904496058220550) (lf 9664200720) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 113261912113206) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 90170691190796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 878288798419763216) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 10201071640) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843385361) (lf 7822347328837284118582) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946225) (lf 7674584206371291693076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605734408) (lf 123158389325868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93696104730989123407757334) (lf 100066161770526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023575) (lf 7822338331533634011208) (lf 2023575) (lf 2023575)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 7969822190145161576596) (lf 131952334995520) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 950373881993625642) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 900799095143661584) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 13690830912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 855774093314916364) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 1144021517400522768) (lf 13624270987) (lf 13624270987)) (node (lf 16040583339) (lf 900803493190123544) (lf 16040583339) (lf 16040583339)) (node (lf 123709085556881) (lf 8053588026) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 801734202898137130) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422740499) (lf 13423370312) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 900806791725006878) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272265) (lf 8855365009061525962828) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 1153051257985663012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1319061) (lf 1080976073842098252) (lf 1319061) (lf 1319061)) (node (lf 117111747289221) (lf 13690830892) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 87970057125896) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289447) (lf 9371900831738748370960) (lf 128104984289447) (lf 128104984289447)) (node (lf 100948774286038799349235726) (lf 123158993305676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 882802288551657484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43431850270727) (lf 1144003925751349272) (lf 43431850270727) (lf 43431850270727)) (node (lf 62126769446957) (lf 7822320290746845429784) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1008922871206674490) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 140749300826160) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954846693886673028) (lf 1597560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 8855355976573503766558) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 950352988990685192) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 8707691961886615994416) (lf 3162371) (lf 3162371))) (node (node (lf 10805829777) (lf 83572547584016) (lf 10805829777) (lf 10805829777)) (node (lf 13893165191) (lf 113254932627500) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7527028270378879615000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434573) (lf 16107110512) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 792721504877281294) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 1144021518340046878) (lf 13892706443) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1080947481506611224) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 679959) (lf 1008918473160097856) (lf 679959) (lf 679959)) (node (lf 17114783927) (lf 1044942876427747396) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 112161125400634) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 123156577386536) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 116011228725310) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 8560172060188781084734) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 756683906530738192) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 112158239719468) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 8707691939896383438856) (lf 1892455) (lf 1892455)) (lf 3408201))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 819734300642869264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 1144027563506122796) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736873683535806474) (lf 10200907800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 918834384642457654) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 7010591488410552565774) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 107213658980392) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 7379454321087469649950) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511432038938879508502) (lf 1080977167783411776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306077753) (lf 140751448309840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573011789929414664) (lf 131954482479162) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 819747495453573160) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 950352990869733412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3539287) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 123154966773776) (lf 12282290311) (lf 12282290311)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 104464342564876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379382255801213173892) (lf 107212047745040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468651) (lf 123155503644696) (lf 16040468651) (lf 16040468651)) (node (lf 114912858316945) (lf 9371900852629469298742) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 765702107344224292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97317584773257) (lf 12215148598) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015777091751) (lf 113260301500446) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 8265069196502723313736) (lf 8120901717) (lf 8120901717)) (node (lf 2105595) (lf 8781415881189735350308) (lf 2105595) (lf 2105595))) (node (node (lf 3959676955) (lf 954873085252239432) (lf 3959676955) (lf 3959676955)) (node (lf 55531042086981) (lf 9371864816135868874792) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 1098994318964588586) (lf 876647) (lf 876647)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 79172890787856) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 983104) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 792726996127137804) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 878301993096364056) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040583311) (lf 1080947480969297944) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353681) (lf 109959216431162) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014896) (lf 1098971778305130538) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1144001175226892318) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 954876378753957966) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 8707655929791062081578) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 983084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1152999579059339272) (lf 1925315) (lf 1925315)) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 711652307900809240) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967695) (lf 123159127523406) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 1062950674377408524) (lf 16175177933) (lf 16175177933))) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446929) (lf 918817894920978456) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 1144037459110920250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1044936279357980728) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080563207) (lf 107214597996598) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 116009885581324) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 8707746005082144538672) (lf 3260675) (lf 3260675))) (node (node (lf 10805780625) (lf 684626316250775568) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 918844280247222316) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 7674593206973476683784) (lf 6778560549) (lf 6778560549)) (lf 3440961)))) (node (node (node (node (lf 548875) (lf 3359055) (lf 548875) (lf 548875)) (node (lf 125355601207458) (lf 918813493921415184) (lf 125355601207458) (lf 125355601207458)) (node (lf 8560226109437932765320) (lf 131949449314348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 918817891967926296) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 100063611666486) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 8781695092272004923406) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898505) (lf 107214597963820) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 819741997224263710) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 116556286296128) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466033208) (lf 140753058922600) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88520954912905) (lf 109962102112320) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 1008898681950650408) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 1062972118612672548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293461) (lf 8781695128555888640080) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 13825065018) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461608) (lf 129753110380556) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379454317793767399556) (lf 107212047859728) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819243151) (lf 819738698957897752) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 1144014369366933558) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 140748495519780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936836693155233928) (lf 548922) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015642841255) (lf 10604183582) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 8265096218100487585864) (lf 6510288921) (lf 6510288921)) (node (lf 2105589) (lf 8560081973902582349860) (lf 2105589) (lf 2105589))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 8855446054063609479208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 1044951123838697520) (lf 876611) (lf 876611)) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 9371846788543219826704) (lf 57728185999369) (lf 57728185999369)) (node (lf 129756131049668) (lf 116561655005256) (lf 129756131049668) (lf 129756131049668)) (node (lf 1941613) (lf 936842186350477324) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 900827138058944536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731336846) (lf 918817891968090136) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609906966672) (lf 112158239719482) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852679219) (lf 855780696961564720) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 15033172035) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279021593) (lf 954849988058808350) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 1144027563506466894) (lf 1007699) (lf 1007699)) (node (lf 9445881518900173848766) (lf 8707691958588081111082) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014031999119) (lf 1080987068958376032) (lf 105014031999119) (lf 105014031999119)) (node (lf 6912860231) (lf 918834384642424876) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 792721504474628104) (lf 1597603) (lf 1597603)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 8855148807692109463576) (lf 101716705222793) (lf 101716705222793)) (node (lf 8191291231262545068174) (lf 123159530176596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 140750642249740) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731956871) (lf 107212987432990) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 9371873814539030609944) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 972894631594852500) (lf 927851479636181056) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 140749837697080) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 927841589735833654) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 100066832859176) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 127557509644300) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 1153035865762168882) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821472912) (lf 711647910256951312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874249) (lf 1080973869248479276) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 6789194527430081380360) (lf 15638241445) (lf 15638241445)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1143993478645383184) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 12214337590) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 765693303332175884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 1143997876691894296) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418129) (lf 8265042165009354391606) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 882793497827508244) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 112161125400620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638307680295) (lf 1080950779504066590) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 1144046255204073536) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 140753461575790) (lf 8523833403) (lf 8523833403))) (node (node (lf 119309428007049) (lf 116559171977280) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 927833887450071080) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 950360687853895722) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473689) (lf 1153051262549065832) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 954842291477364752) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 983098) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 765702099425329164) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 1008913528579162128) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 8264961083723387158552) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579145) (lf 116553870213178) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 1098969579281874982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845490254913672) (lf 548928) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9076653869361651826838) (lf 819742001653530654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 8855446071655795523656) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 8707718976887310499876) (lf 2089087) (lf 2089087))) (node (node (lf 10805797013) (lf 954875282128011340) (lf 10805797013) (lf 10805797013)) (node (lf 125908377215173) (lf 475180) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 140751447679056) (lf 1990885) (lf 1990885)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 9371864802941729341456) (lf 128104447402149) (lf 128104447402149)) (node (lf 43435743043599) (lf 139651399532616) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144620) (lf 140748897206284) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 17043571204107) (lf 1080953530968047640) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941055115281) (lf 83570937298968) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 1080977167783411770) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 1062946279820984368) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295441557) (lf 16107044931) (lf 14295441557) (lf 14295441557)) (node (lf 101717040758936) (lf 8855337962174994251806) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007643) (lf 1144030862041350228) (lf 1007643) (lf 1007643)) (node (lf 141304358904033) (lf 9003074050948594499626) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503794375) (lf 1144014369366392876) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349)) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 756688304174596120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 131956428636256) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573198) (lf 1071986461069115404) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 13892722831) (lf 1008913529518686238) (lf 13892722831) (lf 13892722831)) (node (lf 132503030800529) (lf 9371900836136794882072) (lf 132503030800529) (lf 132503030800529)) (node (lf 974937) (lf 1144024264971190336) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 1071961175657136190) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 107214598504502) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 112161460944936) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 950352989795991572) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 8707800052675719594040) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 8855148803294062952464) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 954875276826345516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 7674647250169005228040) (lf 16443547845) (lf 16443547845)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 109960827043856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 91270202834956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 878294295977984016) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 109961363914776) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192721) (lf 8265069186607118663734) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 6494019607249497178132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417992841) (lf 131952334995500) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015777091763) (lf 10603675678) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 6494019616045590200356) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969822186296669536392) (lf 131954482479168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 7822320299542938452008) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 1044951123436044330) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 918813493921579024) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114897932) (lf 13825065024) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 1062939679260966924) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11476885643) (lf 878288798956634136) (lf 11476885643) (lf 11476885643)) (node (lf 16040419471) (lf 918817891968040984) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579089) (lf 139646432968762) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 828755800662409258) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 918821190502924318) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 927853681478058060) (lf 15101272217) (lf 15101272217)) (node (lf 14093884494345342271550) (lf 8560081975002093977638) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10738679956) (lf 112163273244748) (lf 10738679956) (lf 10738679956)) (node (lf 125908377182341) (lf 13825065004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 828737101985054728) (lf 1990887) (lf 1990887)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 1080943083460100112) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 131955086458956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148748914294828) (lf 1062946276330831884) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 43432789811215) (lf 1144021517937393688) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695672337) (lf 8265042148516679974936) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 1080980466318344250) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 1062947379332612146) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 918821193455861790) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826971) (lf 950356287525617672) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 1153022671488221232) (lf 3187075) (lf 3187075))) (node (node (lf 15100813471) (lf 684626312492679184) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 123151745237036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (lf 3506491))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 7600815246673852039192) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 139654083887216) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735783) (lf 828750301896310798) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480967) (lf 900827139132686376) (lf 10671480967) (lf 10671480967)) (node (lf 11289920815357227327522) (lf 9372026936926361485336) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 778263) (lf 1080976068271767616) (lf 778263) (lf 778263)) (node (lf 16577781943) (lf 1062957274937262148) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 112163272884282) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 131952670539816) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 129756533358700) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 8560226103384309628990) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 7822176171160722800656) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 1144026463994478636) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 7674701293364533772296) (lf 7449944167) (lf 7449944167)) (lf 3424585))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 79168729874448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 116556286296108) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 819738698689380376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 954863182198292534) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 1153022669206519822) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 1144021519011135528) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122240674) (lf 8855193846986918133790) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777875) (lf 113257751363648) (lf 1777875) (lf 1777875)) (node (lf 66528305946681) (lf 1062977066146562152) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10330573028832560988180) (lf 13087211578) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 8264961092519480180776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1004396186398179364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522833) (lf 8707800059272789360708) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 131951059927056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634004080183119200394) (lf 524346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 107762877497356) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 10939924496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243175) (lf 131951596797976) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573321) (lf 8855446061760190873654) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 792723705108496420) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114910844559497) (lf 13087719478) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802505339063) (lf 116558836432926) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 8855365006862502707272) (lf 5973385241) (lf 5973385241)) (node (lf 2056437) (lf 1153014974101405732) (lf 2056437) (lf 2056437))) (node (node (lf 3959644179) (lf 1008916274136809507) (lf 3959644179) (lf 3959644179)) (node (lf 46734412128261) (lf 9371873823335123632168) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 140751649718314) (lf 942183) (lf 942183)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 1143993478645547024) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027697860) (lf 17046683712) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 828755793682972684) (lf 16040943787) (lf 16040943787))) (node (node (lf 42332338626565) (lf 107212584730648) (lf 42332338626565) (lf 42332338626565)) (node (lf 855780697633505422) (lf 83570937249816) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8855446076609906966728) (lf 1144024264971190330) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 140748898172970) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953443865) (lf 900806791725056030) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 9371900865823608832078) (lf 1007709) (lf 1007709)) (node (lf 9445881521099734106334) (lf 9002803834970951778346) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 17046683692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 7674512142180183867400) (lf 1925283) (lf 1925283)) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 711652308303462424) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 131955220676686) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152652) (lf 140749836845068) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956875) (lf 819744752982736926) (lf 9731956875) (lf 9731956875)) (node (lf 11215908654132547092496) (lf 9371864807339775852568) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307415701) (lf 1144046255204073530) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547861) (lf 1062950677867495480) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691241495) (lf 100066497396790) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244535) (lf 1144001175227400222) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 122606955347980) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 1153035865627951152) (lf 3293443) (lf 3293443))) (node (node (lf 15100813465) (lf 711647908914774032) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874309) (lf 927851479636181036) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (lf 3473729)))) (node (node (node (node (lf 548883) (lf 3408207) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 927820693310373904) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 1144046255204073516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 87970459795468) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 927825091356885016) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388905489) (lf 1144014369366425654) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 1153049057485979662) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175837705) (lf 10939220012) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638441930803) (lf 86865311268894) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 1144030862041055296) (lf 1777815) (lf 1777815)) (node (lf 13872496543862660726840) (lf 1071986464424575084) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101715631349909) (lf 109964249595968) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669808) (lf 1080956277062320168) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441489) (lf 950352991003951142) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 1153049061915164752) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 14227767354) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 130852622024716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 107212047908880) (lf 1138699) (lf 1138699)) (node (lf 16040583345) (lf 819738699360550936) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573265) (lf 109955995140154) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 765703206855852070) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936845489248256136) (lf 1597498) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7010591510958326464662) (lf 139648580960286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 8855392028460266979400) (lf 8120901705) (lf 8120901705)) (node (lf 2105581) (lf 8707655926492527198244) (lf 2105581) (lf 2105581))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 9371954888128416448552) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1062965522348212272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245))) (node (node (node (lf 882795696851320965) (lf 3342697) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 97318121824421) (lf 7822338300747308433424) (lf 97318121824421) (lf 97318121824421)) (node (lf 129756332400836) (lf 123158724870216) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129722712141) (lf 1062942977795899404) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000834017446539126980612) (lf 918841536568459288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176328683662) (lf 927825091357048856) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855446076609906933904) (lf 1144026463994478650) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395719213236274) (lf 882802294725836848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268876947) (lf 15033983072) (lf 10268876947) (lf 10268876947)) (node (lf 101717107875993) (lf 1080950779504230430) (lf 101717107875993) (lf 101717107875993)) (node (lf 679963) (lf 1008922872817385556) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 8707718980185845383210) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191075032088930599054) (lf 123158389522528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302181895) (lf 927841584031383596) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 828750301493657608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 711652312061558808) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125297806) (lf 131955623329876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 1062963868517138444) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113809185431687) (lf 900827138461597726) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 8265096191712208519192) (lf 11879653521) (lf 11879653521)) (node (lf 1098997070630109332) (lf 954873077803057216) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147495) (lf 936853186835775550) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 954870335600754742) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956087) (lf 11274764328) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 129756532932620) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 7674701319752812838968) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 7379409277394614468624) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 109959216431148) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 7674638242969750470664) (lf 16443613413) (lf 16443613413)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 10846928731713944436742) (lf 100065222246416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302231115) (lf 109963377180726) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 792714901499052044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92919001325701) (lf 139651063988259) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 900819989085880374) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1062937482922655764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605750796) (lf 112163272884268) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 86869472018462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023623) (lf 139646433427520) (lf 2023623) (lf 2023623)) (node (lf 2089211) (lf 140753864228980) (lf 2089211) (lf 2089211))) (node (node (lf 6789122479188201341064) (lf 116561319460928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 581699) (lf 954855485616947240) (lf 581699) (lf 581699)) (node (lf 1153045214564909264) (lf 950363986388828202) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490073) (lf 1153052362060709992) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 1080943082922786832) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 17046683706) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 792723697592205324) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 1080971122617221136) (lf 10403045515) (lf 10403045515)) (node (lf 16040419495) (lf 9371765728147973521432) (lf 16040419495) (lf 16040419495)) (node (lf 114912724066449) (lf 123151745286202) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 140748629737510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 1597504) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1144024264971583560) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 1153035864822644772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319067) (lf 954875284275494988) (lf 1319067) (lf 1319067)) (node (lf 117111478853765) (lf 524332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 140752455336016) (lf 1876163) (lf 1876163)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222823) (lf 7822347307946563190800) (lf 101716705222823) (lf 101716705222823)) (node (lf 61028197523471) (lf 113263388508236) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 828759092217905164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43431850270731) (lf 1080971123154092056) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695672361) (lf 1143997876692058136) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 113257751363642) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 1071953479075741744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 16107724912) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717040758936) (lf 900806794946347038) (lf 101717040758936) (lf 101717040758936)) (node (lf 104576584825608356753915930) (lf 9372026976508780085344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248952545) (lf 7674674293757002055728) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140077751713934) (lf 139651063988344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 109955995090988) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 140748226887688) (lf 7047258181) (lf 7047258181)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 756688304577249304) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523156041) (lf 15033368672) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 140753326931980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 131953274978448) (lf 1008889887468552216) (lf 131953274978448) (lf 131953274978448)) (node (lf 729111) (lf 927853678659469376) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 140750240350270) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 113260972589096) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 116009886548010) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 1153049060304551992) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 711647914015047696) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1008918473160097836) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 7010591485112017682440) (lf 16443547813) (lf 16443547813)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 112159850332176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 123157516910646) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 93469226123276) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261177481) (lf 79167790276624) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879669927) (lf 112160387203096) (lf 11879669927) (lf 11879669927)) (node (lf 114912858317001) (lf 927841586850152502) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 8707655917696434176020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97316511015049) (lf 10939727916) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 10603724830) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8855355999663247949896) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 6789167521225479897124) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969822190145161576584) (lf 13087211584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1062965521945559082) (lf 843877) (lf 843877)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 927820693310537744) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 14227767360) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1071946878649925644) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 878294296514854936) (lf 13624500363) (lf 13624500363)) (node (lf 12819161231) (lf 927825091356999704) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353737) (lf 927851479636181050) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 882798996190953514) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 927828389891883038) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 8855446073854818779212) (lf 14564270233) (lf 14564270233)) (node (lf 115457101795695841518534718) (lf 6789194546121779052586) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 14227767340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 936823494652559368) (lf 1892547) (lf 1892547)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 9372026932528314974224) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 13691191372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 1098975073886666764) (lf 16175177963) (lf 16175177963))) (node (node (lf 43432789794827) (lf 878294296917508126) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416572945) (lf 8855337958876459368472) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 116556286296122) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 855785095008075832) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080579607) (lf 17046986878) (lf 2080579607) (lf 2080579607)) (node (lf 67624193450027) (lf 927828392710619166) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728715) (lf 950373879711924232) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 8560145030894435418160) (lf 3195139) (lf 3195139))) (node (node (lf 88521357598865) (lf 7379382255796850196496) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 131948912001068) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 7822176175558769311768) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 17046683768) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 1044923084010487822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955783) (lf 918841537642201128) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920813158002606098) (lf 1143997876692516888) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974919) (lf 112158239719488) (lf 974919) (lf 974919)) (node (lf 1144050111280365750) (lf 1098986071956291652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31337759301641) (lf 116561319460922) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200551833759) (lf 11275272232) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 17181179987) (lf 2089183) (lf 2089183)) (node (lf 3244301) (lf 8781587032269226901566) (lf 3244301) (lf 3244301))) (node (node (lf 10773096719422698307588) (lf 8855193839290336739344) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912455598217) (lf 1008919572671741996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p29571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d843df82850c72404a806c0af0ec6211c0688de51bd607cc306820d045237bc10c8ff7061a0c4418a8dc31bf237f407b8269058a380c703869f0c760a143df876110ba19c439a83828ec7211c6f28deb03e6183410682290b4a169c2ff82851c061efc3e082690ec21d8c6fc87b30fa20c448068216a07b18ec703503b8eb60042423c8471bf218340688def20620ae46fe8385176d40c66df860d01a237bc6e1812f0212280a812d03700b237f4818821a908f4094323820d04d2380c30681f705120054423475f8ebe0042812c20d04d2380c0688def1c0e1a7c30681f717861b1c2f98641204a084a81cc1cb1ba540d60f8821904360c5402c8dfd0572370a306c0d11bde183481a50318c0240c281bc1f10626086410b860100b2381c15e8dc2a06b03446f79035206e36fa1d6c3950bc2137c1d64f9b83ee3e6a81bc0d11bde0a346f581f70c8240dc1094443888615aa81bc0d11bde0a346f581f7204b0054144420d83ee083481280d10c1a37ba81ace05053636fa819c8830f991e660c487718ee21e62818c2bb1c0d21c62b2844a8ed31b840a6876910e140ae3708429205540be3828b7ea05b17cc108c1f7042140ae26e84df078e37fa033c0670a3940a61cc83c6a04f217c4375025841e37fc80085f31c0a36fc22784351775195e31c81f30cad408e44287c6a01f17dc800c1f70419195e05984350cad3ffe0fb90008caf195c429875d0f7a0a1242cce07058a370a105cdeb045209441348de51c0617fc10c820b05091db63b688589ff7220c3d8484783ee084c2fc8dff0be638140688def1b7e113c21a8fff1ff51fce2d7876d108d18366df85f305363812234c39b00ce11a430683dc8dc71ec444187c4847307dc2fb86d10426005c184420b8f6622143df40d18472093c1078dff03ee0834068820a8dbf0a7c6f54239a01e371c3f98df903ee37940f882391c1217dc36f8dfd06260834109822904ca005400b804d1c0617fc37182190f661d843e79021200637d2810c13905f5407e3988e048dc737fc6df90031bea0d6c6f582890c82191c1788e05089e381c21a869718b91b7e11c8e090dbe1b8a80ec1f704251b8e70285f703ee084c0268dbf1bfe113c21a8bbb052a1b8a36fc2391c121cac70542399bca1b7c6fa8239061a3ff60fb8ffca0370e6402685f9078521b61cc804d0bf20f12371c2a11bd508e66f281f1201e371c3f98df9047208a41328e030baa1c142ff86e309ba137c6ff8399009a17e41e283df0c42406442446e39bca08e413287f30452379470185ff1bf21c140f890190baa21b43714239a01e371c3f98df9041e37fc2f084df202e380c38282390dc51e360f882188ed31da43c64239847217fc0f8886d20331d743d88218a02f07dc2f6820ca02b220c3de46df83e2403c6e387f31bf204e4366831105fe1f343ae87ef10da40541078dff072a178401f84df0dbe0eac38283df1c06382c3608630a02b1fcc6fc831103e21b348078dc702720bfc3e787610f6608a41328e030bfe0862807c1f70092403c809ce050be6084a808c7b3110a1f3a807cdbf0c9a01243f981f7042617b42fc85f71bfe113c21a8e091bf2380c3828c5ea01b002417f500b8a6e13ba3f9c26103ee083c6ff900b041a03460248dc71b7e00bc00b839503ee16d42e885ed0be617dc7018e051c1210d426f83ad0fde1fcc3ae87630f6220fc3bf900d1bd602cc14a80d0a01b0a94151829f1c0e370c6f286370bfa01640f885af043e1b3418683091be9402e130900983ee082a107c1f7009a17e410750078bbe00f410350058c9202fc14450038da20c2a800c5f70da20c2c00b82129fff0b443078915042617cc70282bd0d461b1c5fc4ffd860a0c1c00b85b504253fee6df82d11b8604bc0848a0c9ff314d42cc4ff783e6016410d4ff58f063fce445879a9fe317c43994fef8a0a1e7c43d88209fdb1b443744aaf86860d345574feb94522aa403b8c5296d701542ff821a8c372dac30d8bee9fd309ec13985ed0c5514262848507016e02ec2b54fe78dda1c3c7f2c38f16ab21e443d87e4960f15ec2c985910e8e15942354b05960e2c145ab861916a93f8e43e8fe190ce1ffa7efc57b0a7613042cc4fdd94d229b430b8a6e96c72c84596861716552c260758fc4960f2d8c5848617160d2d8e30d861d16c518ce35f86318c6616c43184fdb8af6135429a851c9bc308d41158de09f8b06ac0e744018afa3f121fbc40107ee14727ecc6430d25104e0d9802c881b104c285840c9faf0e6427485f5078d3f560fb85f90425190e32286430ad53f4e29f819c9fa306b40d7802c9f9f14fc0cf4fcd90663f2e443881a9f93105c21c4815884611ca13cc1f703f209e23b7c76f102913f628184fd0e713f1e2be83d30836127c2364fc587a611c27e1c3d30af6129c2364fc18af612cc2cb4fbf8836111a7dec5790a66057c1a581c703123eee3cd888b0f213ee62bc81a50e2a07140d0c7390f4620ec44941978342143c0cb40bd817a0a227dbc5e90c553ed6050840e9f67256c4ac85ce9f6314cc1a2870c9f5f07647d24fad86da3e827d5c15503ca3ea60cc819b01360d427d3c5730a4215b42c44fa5835607427d1caa9188a0cf46114fa182ce070a34dce071c0a1a6c6f74f9f8ae61274296858c9f3b171c2d98f9b8092084a7ccc1ef0405) (q (ReplayFast.packedGroup 6 0x377c11682a71bc90a160288ddf03de17ec1748dea840302cc14240af840202ba18ec6b90bce182c12d862c840308040288ddf0bbe00346fc81ef045a37941548dc3063a0a7c6f58639016a0a143e088730f560c8218ec0511bbe0a4c36f4201863a01446ef85df1bfa00346fc81ef04021e9c44187b10f7a17ec6f586390da60c4c6f282a90cb7196c6e146d380a2377c0f78285000e02d410b8dc3055237922fdc00d0bf637e218ec0511bbe177c0068df903de0a4c6f585fb0f62220c3d3831d04091b467038dc30d9718ec32d45a1855a370c191c05903de168410d859f0b4a0804191865a8b4307bc3d887b3110622143d387bf0402168432d46738a161434583465b816a0a122fdc0511bbe0a7c1508de51bfa08b481b45b58b4a087a191d0150f4d063e7fd87a6829b063c1ac41379b8e06ec6e9400d8cb60c7c6f2830d0b5a00340fe80511bbe07bc09b830b200638242f1814d06430c74103414d80a2377c0f787a711061ec433985bd0b6a09bc31686c11c1504de32d831f1bca0c8c190830d0b5a01446ef81ef002e00ac09b813d0606371c01e86cb1c121b4437484dd029a1e2c42f87ad0bf6081a368c0511bbe07bc2e885e9040e380c3d385ff04624062365c0511bbe00f40f785e3040e1e9c3d6888310be1ec43c5814d09ba137c6ff86cb0bd619ca365c0511bbe07bc6af8d61078a0fdc339ce030bfe08c410c465b8b5a07f40288ddf03de0c1c18286d1026e04f47048dc70bc600f410387ad10be1e2c0a5817d06a516b60288ddf03fa08346f58451852236fa1aacc2704270ddc58f420d80a2377c6af8d61200a36fc14e8e050c821ca405e856a80d70f5c0164069872a137c1d5400d9bde01446ef800d04563794114831f03fa0904701860b044e01a4035801f1abe358418485b50da614741aa853f0c5d07fe0f78200828302d4140400d84260c7c0fe8141041a00320a0c213063e07f42de8306801b37bc109831f03fa01446ef81ef1ac2089c12e8e030bb211446f5828b060e0c143658137028204fc09e8dc7007a07fc3d387a9110622143ad87bd107e1f1c0068e0705820b0c6fe81d71b8602d414282810b5a004432b82e701b22c7a32bc36906ce2c6a006c63b0bfa0032228c21308a20c7c0fe83070b860a22228c31f03fa009418242139bde01446ef81ef0426220c3d3863508a117ee0288ddf0bc617ec704463580a2377c306c2971b7d17ee0288ddf0bbe407a2d4c0511bbe07bc228c1ff00a2377c18ec03b1b7d084e6f28def04260c72221ce07078f180431d9012819702c408480ca84271ef43d880511bbe07bc1868213042e1694300800700b2381c6e18443050a0f1a221c0511bbe0a2c1e3c2bd1bd50c760fe83051bde07f40288ddf03de009400b802b026e050409e8dc7007a0c7418385b50b861b2c36a86d11c12178c10287ab0f5a21cc42f88570f1621bc22880511bbe178c1e38e052056196a1e3c0511bbe00f46af8d61029a137426f8dff08860f1a228c0511bbe0a2c1448dea863b01446ef87bd0f6237940f785a50432086c0038059063a370a140c1ef05160a0218ec13f004a37bc0fe80511bbe07bc31a8d61051237ac31d828b1c0e0a041628dfd06ce0dcc58f8faf06a5084e0288ddf03de0c3418f8de504560862106c01f0609082e29b851c81a3012c7eb4051841a01441288df901a237bc1058dfd070a18345db420b80a20afc818400d850a00342d740518c1a2edc028821304160c747fe420b8426211c068860d08a237ac0f9820d1bde37f416382c90b5217ec10545a986de0db45e38b0b0d0a03c45e182e5140511464238deb0c7202be702872f1c1501466f2820d042609a470185ff108e37ac0f982291bea16a43df87610f6608647fb83151b8637f432b8df51bca083411488471bd607cc068821304d2380c2ff85a90f7e1d843d98219062a37f47fb8dc30436014442e87bd0eba1f14057860d1bde0b14703869f05d619cc08284512072040a2d4cde5041a084c1348e030bfe211c6f581f30c1a08a42d4835b1bfa3fb44238deb0c7640fc7034657858a40f22d4c1f305060a042d580070016086c80883008427211c0688de51bd607cc10682291bf209ec2f685a9042637d418882190f661d843df87cf108e37ac0f9860d1f36371c09c82ff0b563fb2174c0b30c720a12109c20d045237e46f286571bfa0c4c0688def070a211c6f581f30b5208643d8875d0c1a1f1417486950f661d843df87ef04f617b40fb890904260b24017804d009218146df8dff1b8e3fa405983df050a16847ff83ab09be382232bc657207f0b148184657841a034413d85ed0cad404e0f987b10f7a086c806c0070509195e4238deb0c1a03440fb8e0b042601343978dbf1bfe381434d85dd0cad3fb62fd82848ec7370c0848dbe8bf702cc6df45a99bca180470385fb0b5216942cf820d01a209ec2f68df9108e37ac0f9860d045237bc809802f009a01246df90311bfe371c05982c50ec60a146fe8df50f7a0e143ae87c50fde0ba434a8fe907be0eac26e84df1fda3822057d03f015e40346fa8025002a211c6f28deb03e6083411481f704d2380c10985ff0b6a08641868308a07f0054809c0d1041a07dc13d85ed042502be0578015108e37ac0f9860d03ee404a806c0af002a211c6f581f30c1a07dc80690138f66) (ReplayFast.packedGroup 6 0x7bc001803d1bca001470182410b521e9c44187bd0f9a0504180800b050204da0a0c0071bde01446ef80051c0609042d487a711061ef401e8de50006003c0f785ab050604de6f582b50ec5038e43f80cb90761e5a002c00f000e37bc0028dfd001a37d40288ddf03de032c6fc830f047a16a43d388830f9a408409b40cb801a37d41008e090d9a01446ef85e3007a379412e800f06a20974305800d1bea01446ef81ef1abe3584186832906560bf410c87d31bfe217c02080e28007000c6f2803d800e37bc0288ddf045600346fa80051bfa0c5400781ef0b521e9c44187b10f9a085c00482fa8007032c0028dfd000e37bc6e98e0b070a37e4007803d1c06000c065814d001e001c6f780511bbe1f043e482eb0d3e381c15b82c31bd605046e1403d801a37d40288ddf04ba00f20a6c0051bfa001c6f78dd3070a37e4007800d1bea01446ef82290482380c01ec14d1b8e00f409c83510c1600346fa80511bbe07bc6af8d61061a0ca419582fb04321f4c6ff885f0bca038e3d682068197003c0038def000a37f40068df500a2377c0f780cb1b86080c6f282c3056a381c6f5863b05061efc44287c705ce0bb411482410d2a038a101c31504560b9c3e48873050a080a065c0071bde00146fe800d1bea01446ef81ef0196379418a822b00b20b9c37182168197032c6fc8e0b040a000e4398002840b003c0038def00a2377c3e087c902820b9c1768deb0452090434a82b701c7380c34d860b019f179c3164003801e001c6f7800d1bea01446ef81ef0f561f442d482411c06182c00185a9045200346fa80511bbe17a431686b71c0a177c1a8830d0409032e0038def00a2377c11e82e705d216a2001ce090bc61b341038003060102c605a80e2801f00146fe800d1bea0d6c6f5800f056e0ad4003812f1bde01446ef8dbf052e370c08480b1045208f46fc82411c06182c067869b0076083417687c7110a1df4065420d80a2377c002800f1bfa00346fa835b1bd60ad4003812f1bde36fc14b8dc3021202c4114823d1bf20904701860b019e0adc1b4836b06a238143058dbf1abe3584194832b043237fc227843513e2083452a42198bd60fdc317420d8e9e15a40eb40cf9bfa00346fa835b1bd607ec6b08641017a0a2400e82270652075c4f38369141102c60038def1b7e01446ef82970b52001c6f780051bfa00346fa835b1bd6003c15a8dc31b7e042405880511bbe00ec14b82b71c0e1ea43d5888510e61f1c3bf82eb019e1a5434d869f0852190470185e70ccd003e0028dfd001a37d41ad8deb000e37bc0288ddf03de379418a822b001e370c15e8e070c0208643d888830f4e36fc0288ddf04560a5c2d4400f800e37bc0288ddf1bca08ac0068df5000a37f418a81ef00b2085c3d888830f4e18d42d44007800a37f40068df500a2377c0f782011c12178c366800706b637ac0fd82a3053e0a946e18de51c0e016418a8601043e1ec43d98883110a1e9c3e782ff000608341034007801a37d41008e090d9a01446ef85e303de0b046f580071bca0aac15482bf1c0e370c05a82870f8221cc3d587d110860c04001800f040e16bc14985fd1c0a0c747014007858237ac0068df50402382436680511bbe00146fe81ef062a0bf43e9885f0f6e1f0c1908dc30562381c31d8601000d0c8605a80590b6a0a1a160c00d1bea080470486cd00a2377c0028dfd03de0a8c14f82a51b863794703831500b2180417e9011043d0a162d181ef05090afe14f82ab207a37aa142c7d105f908160f782fb0006081a100c72d1c1502be0f78204800f087c0038286800b01446ef80051bd611440574005800a01446ef82a1056637bc1158de4815f00140288ddf03de02bc43987c1064237bc1158de505820afc36840af800a08a40288ddf03de1ed405782a7055a0abc6f28dc31c0e08b402c86011bf2087c1868350815f001411480511bbe37bc11e822b1bf237941928350800b01446ef81ef000a379415382b305820afc6f78deb1c0e370c14586cb0f8221cc3d585a8800b01446ef80af1bd6001470282930401080e0f787ab0f6a080c0008216800b0014100c0af1bd601446ef85a906461e9c6e18883058a110a002c0af1bd600346fa80511bbe07bc1458def055a0abc6e18e070c7618047fb87b10f66220c44287a710821cc470485e30d9a081400285ae815f00346fa80511bbe0a8415d8def1c0e180481a87b111061e9c30685a8801b01446ef81ef001a37e40578def047a16b414287a711061ec41008de5065a37f41e38deb057240946e143c7865a37f41008de50b5a0a143d38883001a37e40288ddf015e37bc11e83c706462162196c2011bca16b414287a711061ef43d8800d1bf201446ef80af1bde08f40f78313206e086410b8deb0b4a4032100c2011bfa16b414287a711061ef40288ddf03de0acc16082bf0da237aa100c5ad050a1ea444287c70f4e220c3de800d1bf201446ef80af1bde08f40f7838505ce36fc0848dc305860ad47038deb0c760802174d0230f510a160068df900a2377c0578def047a16a2057c0511bbe36fc17480af03fa357c6b08285027a0c14185832d0daa06e46f2856b200a37ac14885a0850b01446ef8dbf03de371c705872f1c0a0a7480387a711061ec43de828486430abc81e80511bbe07bc156865a85d302bc0068df900a2))) (q (q (ReplayFast.packedGroup 6 0x89e0fc82268b3b15ec2ce45998af616622cbc57b0b2d13c626a84f089db13542764427873a109a1e0c39907810f0e1cc83c288db15f423643dd87360f72144c1fb051111be2be846e88d715f423544718afa11c2239c57d08e51d3e2bf874e8e8f15fc3a3474b8afe1d2a185c1fd06150c260fe8308860b07f4182430783fa0c1a0eac58103a93e962c08fa4839f16040e741d18b0207420e9c58103a51d262bf87488e9b15fc3a648098a762022368c6f50da140160fd90049f8314ec7e0506f805a0a140b581988f8b15ec0f487c4a0db011c224506b828a06f2834c1ab02f20dec0ebc58103ad16a62c0817906f616a2833c5810b5141960e0855308b5418e1e984ab0821418620b8436803f007c0ad505f8836112a82ec8390e1918ee2bf837f0c75416e395844e876b135437383b484031be410043c78dce1b941e3505982b206f232fc65f10353f262be83d30a3906ce2c081b2901315ec25985988fff20ec40447a38af61e8a103c3cb1f920fc41038804841b08341f740eb90ce13fc3ff83f281cb0394075802c8b1315cc2c45057898602740cc851908214156299834d00f61874829c18901c61c3a828c4a1088d413e2bc815f038521962bf87e50fce21ec433887910ca1c3c35586eb0cd21d1a826c47f2015412e3ad8188a09300f41c75047828a1b2a822c4f70f351c6e3f0838c8e331c6c38c85ce8ffb21ec3fe50438eba060a3c9c79310f61f941c54b098aee2c221fbc7510e2e0fda5fbc47717ed410638b83811bf92c2638a8b088b3715ec3ab859aa07f1c3c43a8889911615dc4448738a07b15ec2cd43f78afe0fda81cc1410e1d40de38a857706ea1bcc39c432d865a40d627b84f5034140c62bd81e30f8940ae37d857f0cd20df43a746418d4e11643268640a04b15fc34187470a2e03d43d543438686408e378870e800b16041bf8004a04320343fc44e389a2138a80fc5810a7a07842cd4b078af22c1a3cdc579071e1f843f2888b10f61e6c43c81c32033140c387501386920e3a806c6190c3a2fb2805c3cb07e5401e356887910f6218a6f5c2f3026136fe1b886ed069215e40af85331bd636fa3b3c011105e1d9a173c57905cd400e0af818689df13542774fff85e6130c0994ffd80ea06227d0c57906f23e827fcc1971fdb06640b883509faf14640cc4df99fc21e523f6c70f0cd637e443e47878fda1e1a406c88b1019062e17082df1421060e0c584f703053ebe3ab87fa9bfb15fc6fe4e0b896a113a704c75b0fc91a6e26a869a801713540054e078c3a14bc03c83cb09060fca701c83d1bff1fac1c84dfd8ea21a143a54df98d5637d643388648f2f199439944eb8ad61ccc3cb8665084d0ed61da84ea9bdf1f841c74deb91161f8443a8791071e1c3c1258188880312a420046e38af21b8a6f2c36902be0e2c02882809bbf0ddc0d0c57703410cc629983309ba721bc38642c18aee0b026e3c61707e5370e20d856a85870b0c1ac83349b7f1e6c44481c30aaa1ce2198c18701c61c32197c32f0a360cc23d2c7a50e1106860d081c29ac305540b885390335357e30b86aa96131bb41b582c0960f070c52ac051071d282601e838c93e3034c0954909813a3f3a439cfd1037921be7e5887690b30244043802c90af16040d581cf0656039409082850331211e26a900a8fb7221c3ed484389a20e8427047d591161f5241fc68b103520e617e8874903f222c40f850490371bd437c85ce85d3155417444ef8a7213ba409c6d90e191fee2bd84bf0a76165a3f5c7ed0fd51f5e1a88eec8fa722443e8c86710251f3e33284bd08951f3603b81888f9315cc378871506ea1ce418785888f8b13142ce47c38ea6166a3e0c52f0f7f185c38747b58af607743da45858a52125c2c247bd89b215aa3dbc07700051ed60bc837b1f491ec607b802c8f5712c423847a589fe0fca3d1c4b90b2d1e5e32f871b0e651dfe07a8fc688a31f843f4888b10761e6c41c845103850b9e173815f107a070c3bec7ed0f491d8e25d85988ec321ec3eb475d906a1d6e43d87928407222c101471d82a200b2371c13703851b7e3f087e9111620ec3cd8839038615242c446d386de0afe15f82fa807b00f44444385870a1e6a368c4d90e3a1b5a18ec7a3063a0e32365c4d509dd1a6e1d784ea8d1f129420d84488cb7059c1404641882a113231dc1790b5118d626a84ea8c1b20ec41c45fb83d2166a2dacfbb030d16b60af82808b53076c7d240ad8afe0e04342874c815702ac00980ac8b4715fc1c087488b4319a4355445189ee1622221c68b0d1e173a1fbc6850e8d0f1e33b867d0b9d0cb62bb832c870b222c41842038aee080a196c5891062222c101c79b1112080a195c177161106ce0d980e5039d0ca67d3832387160c8641c831d90761fa2102c20510350c3e41882fd9116222217dc5770de60dbc39c42ed90623e9a174c5770de60de439c42e78a5a1622160c739057f2224445829f8fc20e2a142c153029e00b2141c33907150a062bc8369034a070a10cc3f5041b206c103c8870ff50816443888c8407070c2818738840318143a341ef81ba04620a6c83b0f45050641c883b10fd04de1c580518f3600f644587e0801f15ec7fc400d8a6e13b2005c3af09d9001e1a585330311001637d8748800701446ef80071bde183400780071bde00346fa80511bbe) (ReplayFast.packedGroup 6 0x3e9a8b0c51b03ad457e03b8617216945761b981a510623fcc83a42e9911e0ba2196c1a506ee1c5419646278dda1c32311c6230c4e173a8adc6910e9d43f606e90fd08b943b606e81c08d1b069487646898d1a1a242e751598be20f0a8abc6170a5e1bb42bb8417079619ac22c88110fa24504448854d0e6d421e0b39086a2ab037485250c59022223c862514190561ff43c7870f07e6057419c9140a2a7205c3be81c4a2a31dac43f514f8de61e3c447514d873e1132884d1090381452e38b85390d960f1c3a3851b0cbe06640cd827104da1b128a4c87f228f18342c451458cca19841e1514390561c328a0c06f033d44fe0b8819ea27b0f4c235513b82de06627d5c6cb09da1b641cf8faaa27320ac3fe8faaa26f079404e81968cbf198432f5135882e2082899c51b033544c62b3844aa25f17d41e2512d81ba0712895c3cb110944a62b6852109160e8484b512780960f12892c68f0836448e1e285f10895448607b80fd0059447e3828ee6a23b18741a14fcd8946106c7e64fbf89463efa88dc0d310f14466095844d05a2193435651178136065a88ac16d03660cac142511388be042c35545a181a6042c2d08472a22317e4814510f8a36067a886c7d1106d442e0b6819ea213140422d510788f22212882c39f081d440e1b99101834a41d2837c16f20dd43fe335845f08ba140487ec553038143ee334874e83bf05b40ef463f8c7e199a87cc51708e543de38b90bd8ea242f287ac37f03a143ce3e888910e7943c602181bc84330e842b8821909c543be06e88409ba7374c27250ed86ee413a875c4590fa61cda874c75b216103fe07f8fc4a1cf12fc29d8598a1cb06ac871c17906f60742870c3cb01ba437485850df82f23f1286ec7fd07e5436e3fe83f0a1b31b6427050af8a621b64278839f07ea42bc1f850d78df60dfc3a745a38e2e168a843c1a5210d433637690cca1ab037442850d38e921d1c1b28669038e1174868c7d10f411c6638c856aa19f140c38650cd8cd61cda865c60f081d4326023844ea18f10742e750c588b2430e2a88736a183155439c4fa19fe60bf4174c2e91f4142fe3a98717217b1bec85dc37d0e9142e629a85968cf319e42e750b78dda1cda85ad0a701c6408a859c043014942c63cf881110a142be2808705031142b638a90478dda1ce2321c6d9208d119e3218467084d408e1a29022a1570f4c23650a9883e1122853c161068a0622852c3cb08b5428e412884aa143011c1e047a58c2e1e920bac17b02e9427e07a846ea0b71a6c1d7905aa13b03d409940e985ea04d4044809301d13f36343846e8e3b3f3427046638e5215aa074c41b0d1e3f442258131037a198c074871d0789426e1878588a1330e842718437100e207284bc4e31f9620cc2c3420d8ae20e8410684e29047208c449509588b21a9c3b7c76f10d14246848874e9b8f0f2c6e3509382e600b2848c66908bd423e06982ef02554236060802ca11717d41e1486f90de1382844c41b08d5421e38a8373034142162a9845aa1070bbc099508182e6050a3b3c7170e9516be3b385aea0ff03d4238507d87ca207a83dc5eb07853ee611083349f573ee43844aaf90562abc7d5839f0db213c2832c22104f53f560268fd4a0af1c5c3a4503b828216327dcc4ff07dd3eae30b87109bc33fcc5b5c8310b192abe3fe882b0c2e0fbc27f870e91171a0c443c7170e8d221620b84589107203422c487b80960f0a43cc41b08d921ae110832e90cf19ac22c485f8bd60efa42dc033028e01fc3af877490af010c02384ec90ab05ec030851c82eb05d40164803886e116440688028c8315d432048518aea41920efc1df10ad213e29c8faa8dbf15cc36f44518ae61142422c53f20ad1f2629587c890830ddc7dc418b85a6062a3d5c57d0f5517ee2bd85fa90770d24557423384663782417c23b16d507162bc81c4842f07c410b458d8ae6163217fc1f505fd0c060fa8300843707c410d421f83e2087a143c1f3050d0ea61ca83a887570e541d5445b8aea116a272c4d109c9138626884e08b1715cc2c547398aee1ce20e4c579039107062bc81c0838f15e40e3473b8aee1cea39bc5770e6d1cfe2bb873e88c315d4230445f8aea117a22cc57508b111762ba845c904720ec411476b90761daa412c88510491d7e442875e8fe322143f84789910a1e223d4c8850f5120b644288548c7b219c31e480790ce201a3c2c8670f091b3e43d86ce8f1f21ec3c7482b90f621e23fbc8870fed201644388049043222c41047d991161f623efc7df109d1fd63ef87f48f0320bc3c04777905e1dda0b4c85f02d11e2e42f878a9053220c81d48279106216a367c86b0d9d18f6428863c8b5f21142d74825908216ba2abc82d0aad208e41585569043209c2ab47f79052155a282c8250a091e3e41085048ed7208c28243d18fee0f420b4c78f02d100463b580108ecb1d9400850798dda377e38a81a51bbd41de2ff821d83e208722c2c5730b0941d60b381c38af2070a839c52d0b0f15cc2c3469b8a6e1a6a838c1ab03b205b40e8473d8aee1cf27d8c6f11f613eb62bc8fac840315fc10047638af61d8a818c757206137f638b8dfc801b135400647c38afe1f0a1d6c03f07590cae2c0832a9f8b16047e248158afa20521dfc399077d0f161cc83c48daf136436b40bd83f602f20a1c4db0285)) (q (ReplayFast.packedGroup 6 0x1f743ed814d111a49c2947c31d038916162c28497106e37d4356420b89aa082a946c47f07961162233c56b0176119a945c1e91fbd018603083f907b9200e20b8802a513105c4db51cb83b606ac8e5527b87320e6c2df85b70a6e49ea943c5bf0b6e18bc11a862ca50b0e641ce84bd089141461cc839d20a14a0e29a8634a5030e741cd84af24ff03d4236527d87320e6c2df85b70a76130493dc4090816027c3165279896e498a93bc6171d19485e1cc839d08993ece2db85c90b8a16fc7d95215896e1122108c26304213a3633580dd1d190c9619282329e37236430b88cc9be315bc90b4de7a42a273211ac4c324c508ce11a8df104663c6c11f8de6a4eb0e641cd853f081d49ce83a8fcea4e30694937c37724db1ce4935c50303853ed629f8399073618a47da52698afe135c1cd925d8df64972896c377225945fe1cc839d22fd3c6629c8f18a4cf1c5c2bf9265873a135c0d5856aa4c70e641cd809d0a7e102a930c399073a1994226525f9cae39941478e469be308d46f88f2d045e3cf292ec1710a3946068c081c2a4b705e419a5259937e26cc1d089caa4af0d2c8f75255895e07a42ce44e989d20f12929c53d0f851a061c281c485cf151c2aa82e68cf71a0433d85cea4a30884199482f84420e0a325c64b0b9d07c60f8882e9b4307ec14485c5005936362b7832c9b0f380c7d34d7186e20da45644d679b0e359c1498d709b0f0a4414e8da09ac7358c6c382951b19493e3668300a49b0694827524b88fe487a135c5ed04d60114108523f84be48fa924c5bb0ccd491e21a8be4a48b1ae417b52438ab6156433d864aa46f48dc5a94c8186ee3202920c6cd02720bfa91fc60b00be089a829c15f20a548f602180a680a7014c03f50878de6421a91dc37106de0dac59852398ada0cb2918c055246148de1b98cbca46b015410e523380b2086a918c601043548be2c5858d0a8a13cc22d51678a42459a916c61f0fbe1eea915c05d020548a629e903ca44f01fc3fa8778a44b14f40f587629a7703742438de1038926de1e5847f08b526d64db89b50059349e6938d1f08fe34ea68cc4911a31347623d84811a39346624284971a31349e23c848b1a4d488e1d0848d1f0d19fe33f83d908d5101620285eb008e0f12910c1e721cd487e294858ca43b13cc2808587070a070a89cc52f0c2e44e290dc66b10ce1bcc87951f38a7202440ab8198a01b05540de4f1982aa13b26edc52b1bb616326f1cdf5106d376e8f988369bb32df430b8b72846b376c1208235049637626edcddb048e08c46f14ddb9e32376a30dcb69201a186c6065219808602a290bc52b0922050290ac9cf0c2e26b20c6c18d0145484e4e09213135e12444d15213892e122c4dd49c1939a26b424089c0a30314848c052118942165a7f8c6e71fe218d279dcf311c820a6c79d520f9e260a54763520da00a191c05e856a9e3308ec78c50398a56186481c8588a417098c80452098be64002903c5352079481633086e70e65480e22e92018a8a161a8ffc145001502b628680aca32318a48c851fd8ade161a8fdc56f0922161a8fcc52d093201dc2c6875d214d428e851861ea3ef012427851f5965a1bc458d519980920134276517382ce1bc42958379233245cc2c451e790561d6c8f3503b8a56125c81d87bea3e737d435451f18f421f443cf857923e137e6299861700ee06246fc83f4a3e303741e5878f0a96116a8f7c533030d457e299915ea3cf14cc8f38fb0a3db154422c51eb873e0fd28f4c82b0f81479e32181868f6322443e8886682ef47548ee8fa50356074c0ac81770f61133626784cd001714dc00551e58b7618aa044c08901da04aa072d1d501ca104e8ea81d503a605dc20951e381ce03b40164093835e06b404980890059478616e8ed4a3bf12dc09a483f8e9220fc3a551dd835606f28edc52d0b1145ae8b5861ea2c71c548c150758a1e146420743dba2c641d2077c3db01de11b28eccb2308f22c928ebc5c30dd142062618134836306c484051d582e63e928e9c7771099474620b845c86631b6419851cf8aca1d2a8e6c66b0e79424e0bb909290cf123420b83cb10cd472e07881d2a2a3454438751c98cd21d1a8e3cc7d0c2e31528e2c82b0e1d470e25d859ca38306b4213856aa37f15a40de5175a2ea072238fc289057a1c7c3a751bd86ea0de458e401f8026007a8ddc049237317dc80e51b7802a00940ad4aef8a562bba2dac15f0b6a413a8dac04b205146ce3358abea363151c2c44aef8a4a14cc57746098ae21392303c6090c0e14728d6d1ad08d946be24682189a9f2bcc2968d4ea35b0b1423551ab8bee1ba28d4c6f32307460c2c351a78dda1bc451751a582c2061a8d1c13d02b546861d084e282831c340a08586a33f1bb43788caaa33b14cc415875b0e1e140c0c3519b895a16728ccc5490a8e06828cbc6f11849465625c859ca32714ec81e519187a612a4208518f893a162a8c6c36d02ce462e36f838aa31302841a781711f9d461e25b812ea30b0edc0ac800c9f7f19947df5183911220c28c0c38522cd45fe3328446a2fb0054052517b951a3f0454550998a4642628bcc10108e545de3f98071002145d6868845e9ffb0d347fe51739f4220c28b8c4a308dd45be1ce856aa2db1a143a6516b8fbe00428b4d15d0b11459e2b68586a2cb1a0c2355163870a) (ReplayFast.packedGroup 6 0x45a3cacef910be3c0a075d05301d61e52339c7550d0612b48cd86730b2d4d8e37d87468ff71d543fd535f9bf24d7c9b0c39f0db24a0a9afc53300ee185c0c480e30e154d76257800ea6b71bec1be874ca6b3057c9abcc2720f2311a3c5c7550f89052e3b2878b029518ae378833f0e19179e2f3862aa6ab0b8430c9044a6a71bdc33d4883882e220a180c34b10561d6c3b086cf1f62495c003831706361b3409c8300a68f0dc41b68caaa0230da49a34301860240440f853518e2e0fdc3a8865f0e654d3e9a78c30858f088417782c6a69f3104552934d86963792411c71510464a429a5c09f08214d2662083691861218e353909510c613fc8e24d118dca110a65bcd11196e0dc46724d1186d20ddc688534786da3222990c17526414d162df85c90dfe47022e0c5b90b8218aa311c5b70b7e18aa211c39d08460a12212c0270ad61b5c2128622a687039c1424855835e158c0b892bb23822154142462d8b72170431653418a724a8299fc55108713ee67dc814f267b0884899c335065e1bdc1854fb982e244cc7dc49e394fe01e44f1533b85ba10f299cc3a1091a185c2928579034a1c54823888d111e224444988830ffa37d40a6841507de0fd41e485010b42072251aca49146a185c99653378c320212888c04d22214cd630c932ca66701dc6eb53318156375a997c61d265b1bb438a8377207d4cae41582e919114ca632986ac880f101c318509d89564272845d08b05114c9e0249304a64b30c463c886f15494c8e32982dd01923972990c3d704154c7e802856aa63b185c7c7507b8a1a143c199483990721f026ecc6951bb10ff61fe907aa63717e47cd531981ba116a98bc05d0145376630c8dd8a62b2bd41d08ae0a6273b9c988ce9703023752987c15f21d93de637d874c9ebb3d747bc869f1eed4c3611082c6a61714942978d2ca61305c460f413380de04ca983c47923f94c162f9901ca60741e4609501b908e406a174c79f05d1427e20a84a890df1bb4972478989621a1c84f4603998218745c64397891e0f2c96c42cd8c3a15c41d0886e817302e4166405b89a21824270881f02720e9c02d860302961e241cb53018916124c50e52ff85163ab297ec37721594ab606982cc90270ce440944a989524ab297dc4791a094be60f291891fd91c7624583a10e3a161a80dd01b09e14bde24991fca5eb1b64979c53923ad4bc62b791daa2c70ddc8b152ef8eba476a976c1551f524bae42b8198a5d337d43f352e786962a72972c15f1bbd48ee30b9140968b0db41b48c8e966f48ec59b8b44a5c729540e352e18dd6472296fcedf0b2a3dba96ec371111213dc7f35045834a0da482292d0a5b7062c16c8b68a5b3105c06e81c121a2116a803d0070e1d4b5e17082db16d119467f982fd0ca14b561b886e30aaa0b02969c4430e8d4b460d28369160d3f6e37e83d91fb54b3e0a88159005922263768371071e2c1c3f08555111119461b890470aaa413a327c6510c9e2092966c36b20924a427abcf570b2a3d727ddc36902be49347dd8006a5973fcc17e81c50aaa411a964c53306961c3a829c53320a54b1e0d2886986d24a3a21ec4950192194c21e86ad0fff1ffc43450578ea6415a962c417253f0f2c94f52c38d0a0df416652c18de21bb46485249851216cc80e51c18736135c28e508b835e02fc39281bd0ad613548db4025804a136c8e046a98ca61aa2437c52510dd033e06785e7249141be15582a70e9d3ea678c85392116475a7a8c50f20dd3d0e0768225256d397e286851b0df63ea270bce5f09be385a0b5c16b05360a347a8416b9eca0a547a1414382d6050a899c50d226501b60b7806c9fdb14fc04e8fed226d4afe17992bd896242722fbd209200217dc39952bb83fa07e419952b98a26136418583329faf142c7eb52b787ae01b2943c37106d62c7293ac09d250e49d259bc369166d40a6208840b0bd640a295acbb505b22862959c53f0332066c0508350945b2e1c16f8a2ca56314fc78c815507fe0662441c4d10ae21fda3f6c66b010a1aac279888310c1021637687ec8107020c00080848e171c2c27a8710a55f123430b8218a55b1a1c89e52ab85fa4a42954c96312be0a12953c6ed254b19ac39e87d323a121be4378710a3e73c648eb91f321154a8e0b8809b069e067a40ac37d0df605c41a78fb881f703ec40a48e791ce23a4016408f82de023c0cc52a18e5a475a439c091010e21ca8ebc1550d95168e81e850d0b4513ae2b5839d084e13ac2d991d6a15712ac855529f8dda1c5433590ea907f1c5c3a4883f0a1a3fc294ec2db071143ee29d84a70b311fe61e5841709a215c41d083ef0ff2203441084590e2643ea94dc0f50d2211c2840c2f321014a6616c8388a52f15dc17e881f0a9a411a94ac4af0b32142c287846d0ace073a8d7c571234129e630c861714f12cde1b3836b166d420604f908081130bbc044511583ca403238fc0b90e3d3ff62998ffca16b148c8d750a783b644523dfc5290f7d408e29990b48433148c10c420d8a460832693cd191a4d34762428d1c831b010c0c64d4f95de353a367c5332045134e29990a687a3134c3674397872e0f42274c5f509d1482e022920aa1eb05e487a50978a4215b484b52938a6a13b2914c1e724510ed629b83b48657076c19552918e2a0dac82352718cd647b439d47dd86c2)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc7f8c48d08ee31d46328fdb8ea240927e9cc1f07ee1bc463a8617091a401a7e1c1e51cbe3c647d4839900323f0a068c4c30ea210348da80d10cc21cca7e1c7170a72475c9508ff10dca4b4a560c339067e4c2448446ad86d20e22141cc41144a031c21482830d5a14fc04e8ac102a631e463684d10ae23e04632841721b230c27c0c3d3095640a2560ccb718f244dc19c8439178230c463a8845a522203e01e929c8d5b031c141930b18f21ab40a28c6d189e15c48d0881905fa4a4461846ad818e0794356879586720d2488b8b7a8d5b031c0f2828318f24c2c6368c4f18621ab42688571265a436404d8617082e31d495f8c648d5b313c618932f16f50a0e0f28f1902aa0e644a58c79222a32dc61881ad035e4a4442c8895032e1fac141447d86e21bb496a838b09ee450c3f2443d82e202841a78fd2887307947f68629108910b61a7911682cb3f4488a40c7a69e1e541cb9371018e2a6423e8369034a42fc54b81670dc5031e0638397085a2a64555907909f62a8c2b88a9d1f860592219c2e50c2e4b72216c42d072e2a62216c48f0a5e031c9b883970af2069421c880f087a4a4483c888d111e224427d85011f961ff46fa8a3315e20b9430b86ad07de10b42198822946714bc2b883a109c21c141f7443d87be2bd498a8afd0ae20b9430b843d1529203e247852f08e22bf457886ed252241e496683a110821fee44785010216436a238c2e50c2e411221cd371091e0e5c0b2875706d2069425685971f02142c343847101a60ab40e28f670efa0b6444a92911529031e9b88397018e10e44078a9d15421fec06e8aa705ca2a6423e93868c8714d4321480f8872031c9b88397153a2aac5508faf0dda0dc49528aa68873031c1cb84390ea642e42538a9c8873031c1cb8a990a6a135454e8aab1182230c1da86ed108241e484380d302ba2b0454b40c7872e4dc40638a99034a0da48a98aa082cb2aac55086ed21dd031e247852f018e059438b875308720b9430b936708fb0cfc85f8a968873031c5534165891e2a9c30b8aab15321bb4297929120f2223c280882b0ffa28cc1f740c78eae12b485c40c58ae21494268847d082e15e41e583a122aa203c40888051f961e3c21c91a102c6059406380c502953f0e3768579034a0ddc38a8841208e034c4468fc3082a1fda7e4c37726712b067e18fc90dee3f6a3cad34f212a0e5c3ca8ac113b543662bc81a510452b061cb928b03d24da48e487170ea61f0c903859d0a1a147c23a87470cd22a7486c86171542105c1e5845910221ff456083eea1b32bac5788417079615c41d084591006203c3268fcb21b21cca8e4d28b072e47249c58ae115b21bb41b8847b0cd61cf444887d1110a140483c8abaa71b0b6c354538b872e47242468aa115324b145554795872e1e544ed4ac187422a8a3cac397239207a425785990a1649543a9935d25161e541b48ac11dde03d423882af1da249fe16d8a84958349fc3cac42915762b0430b848d0f29401e32982db200d4db69968aaaa4ff06942bc848d15b62b8426885711046105493f51c9a6d22a9a84ad34f072e10a44ee928b03d24da45658ad30c2e123484a8acf26ba12bc3ca8ad0a12b4a2c565936915a6123430b81e9082e0f2c9c58ad70e2e1d4c3e1936d0a1a472484a538ba5162b2c9c4c48d258a2ae29c3c1a506d229540e253858a76129c2cb52a5892a0374952515381ba454c8aa53838dda4a446ef888f09ee450a9c0d2cb0fc14dce0e390d126e54dfe7f2870ca6fb1924213537b85ca0e429bcc7fd07dd4dde41590cea6eb0e7c1f7479587421e529aec1e926b9081610284e0a6e711f422d5155891e105c8aa5371872e2a6a9b7c2d102554d8629a86ca9fb710847ed85ce80d70e6c035411b891e046a9afc30105d13d761f2878e9bf30d1460a47838f0604625f1c5710c2e46841068fcb09fe21dc3e04a33a6c21c22432d0bf1905218e43a87c0872f0e5c4318df90696057c7438865251630dc50c82e51eb921960af839706963a1c4318df90a662f8c3a9871726be28cc24a82e5072230a430b8864946728cc5038617091a0b6c9b3c86507214d7e3a981e925d33bb495ad0bf06a52f8e6638be30c2e123432982db0d5a4ba41c84df99bf20d2c0af8e87186e4ad47aed367217e304a743c6ed25a937e69b48c3290c74d341cb48438ae2210a1cbc397184d1e2e396864383761b2a2fdc6ed251607a49b48caf0b3232e425787c1196621d44068866872f0e5c1a28c15217e4d621cbd3590e2e1d4c0d2815f0a6617ec3218397143612543c5853b0b2e129c61e841701ba4b640e090d309fe1e7c3d086fb10561f441a9870f23a23a1c30786691eba0ab43a5478b892a057c61c8df9187d0e5e6218faf143606940af878b072e30e2321c5fb0ea642e4321878b10c6129c61e48638ea642e423a815f14364d7c61c478b988619cc61e46438ea642e423a85350bf606943218a1a8bf71c5c3a98533251607a43c592550bf6167428684750e8e19a4621936d187a105c431861718714db63298bb69bf30e846fc464382be14cc06e92d9038213fc3cf882b0eb61c3432191eea6d74cb462353698eae1f129b3c34b02be1bc41b6830126cb1f941c7516d8df60df43a750538df60df48b640e38e22038c0034dc581ba371277cc4950192194c21d485f9fea) (ReplayFast.packedGroup 6 0x514439819880b7310402d833f0952307a02dc14b0db2016c06a80d1188211f460f8167040a1b646188471080108164d689a919824b449a882e51a69058e1748c1e8297016c620814b0de20cfc1b68c4f0a5e1c3444087eb0715052e60f80c7029603541028c408297031c0b8805b01aa10a40a582cd102a2ea42178162859b052c06a805b01a2310406382cd05ca205487b8fc2859b0f941d3414b80b6034462080c704520b7c1f28cc10c06123c29782cd00f21c4422b8cda80b731042548fed095203540688c4100b6307c36c814b05ca10064a7894b26a231d20a5c16702874b44618405b80b6034462082d91781016e063817d01a231041ef84a92022052c60f805b02ce1bc406a937f071e2c1c1f284f30fc2068c4c08983171a336c6ab8ff30faa02848c2815519a6071c18d831707a61a4407d80d3042a0be40a1405b82ce1bc42bc85250ae21c3443a88771fe61f547e581c706360c5c06e805a828701b40a1802c829712a406a80d11882031c16f9011071e1f847f9814b0db24bcc2008cdb2206328a200c6d920220e3c3f2882b0fc23fcc292840122060d0c4c089830c324d44671440192e625c4644904526a21864653414b85be40441c787e510561f847f983e502961c2c644861902ce338c0e380d301ba100466944a9818e0354620820508fb035406382e901a2310406a82df0df630c4822861907ee31d21f2c3e509ee4b42217c34f16f50f961b48caa874f20545c6420586920ba20a5c2df071e08143f284f709e6052a174c81516f5081616f838f26fe1f9428184ff029720ac6ab870b0c321a143488d4881ab31e417480d11882031c0a580d50db24bcc9858205091e0f9419f87051912328c1d083a687cb034462082e9018e12a406a42059982421c64a40d582961bb465b82e901a23104063817d085203541028339067e058c644815d1bbd081623e8c4081ab4c2c102908701aa03646514205a616330406c8cda82970ba4063842902e20f9419c816318da0344102848f07ca10a406382e902e20ce40b1814b0e0a4c2c62083a118620e9e37692911bbe223c2809378840b0ba4627416382aa1aba0a5cc4105d2081206cc48f0dda15c41d084e1103220742178ff305fa4b2c7f081070e720fc42aa85010385035698586ed134e33044d58d2d252221046ef8571111a036406a81631f96138430483a7029508169858c3118da313c9488571074208121f2c2e901a2310406383e509531b64979930b0dda30c46368c4f252221046ef92cd0742123c3fd43e58dda32dc17480d11882031c2149383145a330416f852f171a1c341f2887719b63f2c421442f9032207417e8807267e1ce2215c2df0c3a4b72174cc4105d21b642158fed18f2031c29f8c9c885731e41748d4b0e0e310438283490dda031c29f86d923ae03442bc8c3118da2dec94881a5108213442b8843d01422234448882301ba05147e58df5082a319427183d3095210ac217875918ea16846e04d4b818e14fc17486d9193b475c0688c410dda15e46188c6d034a210496684d10ae20374172882318ca427c63a42e9996e034462080c7193a3fb463c853f05d24e0c51684f709e60b9416f8d5719c62e3466980a12321327664e8c7899574b44281937e993b310406380d1196e32741a48c3116f6352c948843d111a05140aa8fcb0c1231b264ed383145a0b4417282df19c632ac5c64a2d8dda222427b937e85d34d1c8cf853f145a0ba438680a1232232727f8c1671111355e06e841726e5352e29284f718da31e40aa843d16f60b7c1a48888995702841a7862920c90ba69a3919f0e1a4dfc41582e5194e0ba46ab4c9d90ea3fcc64e8cab1a96059c06e81c6993b20ac43a82e92596037464e4fed867e307a516ca2d1fa70d2419f8b86945b4d1c8cf81050e1a4dfc41582df145a0ba45d74dd39bea1e5681586aa8d5f14e47d486ad90ae067222bc87d1e323f848f543e58a7205547d4885702c903460688a2485070b8430c8349208905960b8834f0339034614180c70852079462083e50a7e02740b28e011fa605140a98b7b18da3e041a484d10a4a15c463286ad183e0d44378836d02ce24246e9851b0db2034422b46ad818e10a41f281651fa60274700853f02a63e046328c4116f60d2437d8bc105a61abc3568c308d5f31b42b88525028a10a43f187e71f9637d427286d901a21e5463a40d18e2e1d4406887470d5e1cca7e9c1e51fd938060f281551fd9059606383e5013a14fc62081e5085246244a58c1f0de20cfc1b68167011e31b4268852502ca054c7c08c651c02115e63a8c311782069423d8579253a0b6c3f087e71fe6207c6fa81c908ae1aa2700c62901a105960f29189183e059c1b6809d08722f046188c75034a4a743f08ff3211e0722047c53f03ca05548c2808f02c9034638b80d08f2b186423d932882cb3c641cc816487cb310438b80c70f2a05140aa930b189e31b41d0857109c63f2c43b83e516f60d2430e870f09fe3fc410643e5818e1e540aa8c6d0ae24c2c0a28c4f0742138c7e58877103213442148153078231042bc809b102a307c378833f02ce1c3c3e0881f18ea0f943a88e009f872eb41668d348f2b310406381e50f2a10a40638fc3261607946208717189e397c5e08c3118da0e847e9842d16f6187416986ad0fca20ac3fe870f09fe)) (q (ReplayFast.packedGroup 6 0x18740714a5781a6071251ace09072128b617b92d71da5278606e92c690d30b9406e886890af0eec02743b7876e013e42b9199009d0c7618e81c293bf11dc89549ab888645b24d4c2210df60df419a476f8a560dc4376815f0ca20b9c418876f0341269e1d78f1890b3445429c81551e3206bc0d683bb005a216489d4981875e14dc035808b081525c67f2870a92c30ebc00590a90ff525764ae8d1f0c3a2e8a4aec6190c2e2e6a440c34b0b69210e5b98a1d25ce14e495148238942166240ec53d0b31206640a8b72900f2dd440a8a9e8ff7461499092ce88fb0e2c3f2847d0dbd1fb6315887510fe3fcc3068fad0edf15242c441418a56050206ac4d10de2059c06a47118d561dbc22f47079bfe2202301c6030912126c56c460393be12044f045fb89ee433a247c48f0dc51686348916c89f7051480144c18a064712254c3c92209123e3f2847d89ee4dda238c2e10721115e19f8c1c885f0cfc1f2c34b152d0e9e378836d06010b361a482df071d031e1a88908818b14ac19f918c80b7031c02d853d24524a8410280c5187d081606280c700b614f40f3859908ea48a41669253085e4a8410284af18de31cc626915718c5081621480c700b614f40f392290b32031410283e5085e4a8492982cd189a14bc1d38c6e885f031c02d853d24524a84063805b03ce43ec7ef84290a7a1664062820507ca494c1668c6f18e610bc51143e586720cfc60e8f1902aa0f94200443386d20db460944019e323ea40aa8047032d0f961ff8196840b0b3406280c700b614f40f3859908ea10a42bc8171040a4bb49298c7318de3134376852f185e4a446ef888f09f6140491d43a78c2e0e9c51a8a5a874f0b9482292dd19c108160638171059a031402d853d03ce166423a8fdf21f646249588205074e0f944fe8a5701a229621f2c2cd00b6031c0f38fdf21f6462429e859902e24ac40628205074e0dc43768c6f05ca4a949668cd0874f031c02d81e724a603145d58a5b1aa60b7c30c904519c108161a48b7881b30de464040c5818a0814063805b0a7a079c2cc83a7059a03646218c47182a30e41bc921b184e30f42578fc914350366063805b03ce43ec7ef8205059a03141d392c101b2286c6218c15187a0de495243a7818a031c02d853d03ce16640b883a70672066c0cf814500de0f9426084c508010f96063805b03ce05c429e83a70672067c037819b028a031416683e501b210cc9578c388867051406285710a4a33c48d0881905fa4bf465c440198724abc62143e5859a031c02d81e7018a081487d8c47188630f41f28a1a874f031429280c700b614f40f3859901b20e9c26092a3098a17ec2198c42874f03640638171018a149402d853d03ce166423a92290eae0e9c200814503360d3c6218c2708674cb4215c6190c2e2e4a200c52518862f8c61c43a780b6031c0f39229018a03643ab852521f6462462183a707ca27ec99a8a3087cb1bb49528377184d0e9e6599335172903660628205188d034620b82e10c321fb2062c205018e016c29e81e70b3211d40688349067e0e9c06280d9182e0f9425784c51836455c61043e581a20cfc1028349074e036460b80c700b6079c29e8599018a48a42148757142e132c6108fc918250366063805b03ce14f42cc820501a20d2419f83a7018a11d406c84af254613145bb8b7d22ae2dca06cc0c700b6079c06883390a7a05c40cf806f033605142cc820506920cfc1d380c506e211d4914875701b24abc50e82e50e36086617e9291185103661b8852518a2289c10c870501b1031619c84750a7a05f45c08c2518aa25744b092a302e228ac0cd819f028a01bc957821918fa1c0c25680c518d50e9e02d80c703ce3f7c87390fb05d21bb41b883a72312285c61092a518350e9e5bb89f9254a2df2174cb8123123092068c525018e016c29e81e70b3211d41d384af098a034417483e522ae185c9968c2c87cb031c02d81e70a7a16641d384c1095e03442b884d11896105c86c8c2885d315c42688c67082e436461940d1818e016c102853d03ce16641d384c5095e1304174852509a215e463e8c550c2e03446128c6b02ba1bc406a43a785d21494063805b24520e9c1f28757080210ac21982e51fe2305a1f2c3a7040a031c02d853d03ce28ac2cd83e518f90e9e17482050ae21344063805b03ce439c87d83a7080210bc510841721b22862217c3710dda0b94952888902ce306a200cc21210e30ca1d3cc7d18d628ac61280dd05ca0db40b392e285d3081429280c700b614f40f3859908ea05c417484c1095e4a8c26283a71bb203443768371265a1c3c43a82fd0e7a19ac61640d18a7a079c2cc84c10a4a11d462a895f12c603421d3c52518a231f46338b7d07421bb41e5861d07de3f8c38742e9840a1494063805b03ce0ba41d38a2b080210ae50e8617265a2862200c53d0b3211d48c490fb13f228841709336874f0ba410282e5074e0f9421992cd18510f961028c5508e230da1d3c2e500b6031c0f3918921f60e9c3768371254a4b7430c8b76874f0b9463580dd270e30da174c2cd144e031c02d8205059a05c426e853d03ce10a41748c5118fa0e842158b7d069e066c770815307810ba60f3918921f62df463e8c6705be0dc406e938120250b36063805b0eae48a2102c05b018e052e3a9922881ab0f2c8a840d197c6) (ReplayFast.packedGroup 6 0x21d43e08b8e8cb30d2c04183df01c6219431886378c3a0d6477245db8696057c29785790dda19441b881a110ea1e44827854d0e1e001c7ae879e81c72b0404183df01c61d643188f0d0c2e18745d88bad0ede2a02071c38501062b0407183590a5e0bcc7658a730c3a176c77686950a5e18741698ee50d7e1ac435b8ee31dd23b9c23f848b0c6e196442988270cea4cb454445db95f24cb456140e39582020c1ac80e317021dbc5bd40e39dda057c34a852f0c3a36fc82a80e31dca1bbc36086b10d6e3b2c7748ee705a618dc2ed86710caa20b442e4ac1870a0d640418eed0ea22b0264ac369190f0df47784b45894a4492560c3df0c620e141ac8ee50c2e18745be438586920d2c5394137870a4932041c13701063f7c912858300b6312240cc7591dd91f5e3a887d68d4314ac35047ed8a7e055c1db46a18fc21fa434ec2fd0c1a325222bc1fd03f20cda174c33f182d031e26183f70a36376406340ed856245b2041c13710320274076805b1582020c6188c5b18f2477c16892cc81070ba40d280ed00b604dc40c809d0106115c62d8c1f23be0b446404457a31231d49aa8b7a85d330c4076c1371032115c076869d06720cfc1a4890905d2057483c469d81da0da40df869d07063bdc76f875906a2130c6ab469d81da1fb497c91890d3a38042b6832d17024d5463e469d86d2069404e8fff02f6034c07381c50efa225494892a881db03b419c833f121205c4609447187063bdc21cc371168903b62388439046a02747ff80e701da24ac1424457826e1a8419c833f121244dc0ae817102aa115c609869d1f4d1a8609b8c8701063fc43f68369034a14ac04e86a105de42748098fa710623fcc75b5013983a31bc63191031bc312146f046a186a2380448486a11f4d1a7634e88309fe31fb41b481a5013a4624700856d1f4e1144418838f1fe60b4475bc9f1038938065bc935518dd1fb62958e01011e4bcc8c486d90fda2492671c7e90a92451a643c137010611c25c5c52b171625ec66e8c87090a45b42c686690f2f338c41b44718f2e30bc6198fa7107a1fac238918908660e3c421c2db176911c62388b6e8f2f24ac04746c98e2e1d443e78665097a1e5c2b3844f0bea449c0de468585e61d443428665097a1b2240cc137020a206419f8349189e30a460b8b731086205475b4819826e20646148c4f1d6e4bcc36c938318a93ade62a92391899378e29c815523e606f42b387ce903304dc0418c29189e14ac62893551032305c3f691030db23fcc97988311f4e31323e5cde30d55020e0be81050d2a0bcc87b8dfd0ea21a141fb8eed1db63c5472f8351032208a46eb80830ee61ddc7fd87cb24620bac75b82b304a24bfc7634fbd86d20dc46634ce39bea3342432c757098a167209bc865026e3f7c54e4b078dda41749484865826e3f7c432834b0a66160c02d8c490976050c1688131026a034c0378fbc95bb1d4c974486586d20db41b88865198d13ee13784108287057c583838f03461f940de875b09f504de09b8add154a4c9402d834b18b640440af8ff119c6050a808c09f05de477a671d2d71bca338a573c52b0fc21fa417e860d0b12151c2b7904715cd3eb64d486a19062057434ecff305010e9e9678846826f2b741d3852b1f5a06941b48137200e163434e81c501a6404423a87590d420d64776834914e540462618dea8d3b1df444a869ca00f20c417e869da5222aaa09bc369200e04dc19f8349154e2a5c539837d05de49fc7664137a00e14ac09b80d32022163423a869d06b21a8604f90828d3b0da47768edf0e8a2a9c77486a10d3a4112808c369064504de1b481a5026e0712803c7171fe242f419f8a969f5b0e9c54c422384464ada7a1c0d31f8d334630c82e10d55321638b90bd152d216e1e9929a82f705ec7a143a7874e2b721dac4850ada14ac0af88350eb606248018831101a441c8e884ff00ae037c81c885a874f0d2c6f2876f186e0d2c7f8852b200e163423a91db0a923e9c978834b186612141d383b493570ebc34743a79f5a0e9c3cf43b58e2e057c4bd83b5028a400c3c88ff30382034c6158fc7185925ee64385a119a10ed638b83b5108e002c93d86e5190a25ec4d55007869620f43f58c33176a0b6c1c84d11876a34444234ff18ea23bb4840835895bb313c54e92e715ba3fc40af879f1fe61d6c3f08831031216340378475026a0b441c84ff182be0a046144fed8ea21c5c3cb4add8a5614cc56e4fe59fc220da7f1c3390e1d3f261e5847707e13f0e0b892ec8bdf17c42f78634994730e45b88ca31829205e40b877d038137fe29983450de245426ecc5170a1a18a49a54d4380b630ea43cc4a510f134be3188f0d1987185c30e8b98997f32fc24b847f19a932fe65f84851985348e691849708fe350a691cd2f090a348a6abc09b1a59352e17981349a5b0bd409a4d1f8ace41b47e84cdba3c604aa669c64d24be0a5414d8f3e9983159c7e883bb089132ae28789a8994f0ebc2244ca38a5e447264ec3710ca20a7a64ad1b1208d3226891844899030db40b38b0697c712ec0074bab89320fc25d4c2212585217e42f81c4891f123c1c54093897a024a1d3c15f074d2e8e25e81309737321c0058c83172b125c55749ff828a46720c5c18b25b64b5c4ff4a5b834a44b252cc2d90719024e17a81bd012604d2071c34b00f6))) (q (q (ReplayFast.packedGroup 6 0x2f1a170cc13186e30b40b882e10dda47323cbcc2b25223182074c4290ade4684074832d185d1b266198c7d247231ba275c33f0a5e13ac05d883d0fd620545d984330b6913ae40a8c2088e311c402d84eb00c2050c0448083037e19d436492250eb232dc7768ef7069e0e0a364c6170a5e30ac9968c608ceb016c63a922518b911c62758061028602240df85830eb23bb41a7847089d7050c044808324a619d463a8617186213ac822467582860184041852f0cea40ec05d85030de220c47f98281102a304a33ac14300c202243648c5d12ae254c33a88591f4e31ba364c14300c20224041848b243e19d641e87eb10623fcc04d8c33034a0da40e2838f01a64dba274d2f100b5050e0a1808909d20d2c54c8aa7155635c494888950fd616d454244e982860224041852f0cea2a9c30b936d159213a496e469da00e2b2233acc9d1bca30da328c8311fe618961408c368b6b0b6c1c641438112050a260c4970a5e2aba0a1c0610106050c19c833f06962a9c54c8a970982016c55283e9153d130624b8fad243d050e03082ef0982050c56e8aa4828713040a183531dda3b2c3a985b48287057c260871700c2020c29783df0df6189476d8ecb25a21d4c63a81430c2e38841b28ed30e9e09a43028bdd1d4e179c31bc29d1da9189685f85b598ea13ae16d8bc08983020c26084eb154e40ec3788a9689d71c5c27583df06fa45b476686690d220da45628cbf0c2e1f2c90f44eb89d613a429781a5154e185c24b865089d70da4274cac505b62a22260c0830a5e057c26083531d96462c1b4836d19160b6c5e444c182be1c5c1ef916d0cd21a4426092d1197e380c90f44c19bca057c1ef8cbf243e20d43ad800700de210c1ef8cbf243e20c44068cd5079627c422f43e98ea6470a13dc451071906566e988368177125c2c6408980c2022419c83e9222e051404d82f510ca020c13d8155032a02ec074837101360bd46ab812b08ea034c90f92cb106102ee2bf87170ea236040dc9025025615ac05d84ea87d3219403082f501120cfc1a58c85010614bc5528a9915561bb480388410b1a034c23a813084f712f46ab427390ea1a7443f40e998c244a4639408980c2022404d8865010614bc0df80e904f632dc139919f0706374463c83e907da3bbc25e819487d34cb4995870e84f703a44328685032903a60308089010606fc074827b070610e404d8dd107d20fb4191921e87d314bc260427b81120184139c42d069e026c17a8153044209ec139862520390b861b2933c81d3018404d808307be15e438b87511afe375c1fb850d0dd6397c0748f01009613a48a2873281d314bc1f483eb07c6487c8a088348113022417081bf08720e0c1a98ede812716d4801854925dd02261708865264a020c170806101d21adc61b81a50716379422888db11ba2b9c2b687cf01262bd4044841f259d03a617a836506d20dc46b8815f044203a423a84bd0962487c6678cd910620f9c1e58ff3101a19a4956885081d3057c29783df1a5a01bc003875b106a1634978847f06d20dc44c4898b19b203a466744c18716338c26042e18ea23bb4102d0f706a506561028c5a81c719342c2406185c2038c36482e10c6e020c030867507be18c40ca921f10620bf45b7836925222e045be8617190d18de03082e101c6020c31b86c996f6489402d8b748ca3194490f4637832a487c5be863706d22dba31bc83d0fd64b5c1c74195892e2df2030c0e305c2018433a808307be065431b4675867e2db231bc8651202240c5c68b8700b6421c5d08baf10b21b220cac06101060b840ca921f10620bf431b87d7170118de8b992911705065603087d701060b840ca406181c605c443282e1010601845c08b7b0c6e487c41882fd25222dba31bc3df08fe122c31b87cf08362dda0cac67508fe122c0ca86b78d420e2a31bcb891bc60cb42b68b9e832b2e9c5d2841b0f9d0186071817110ca0b84041857f0e2e1d4437d90250e8e19a433e86371e1a018419c870525763c5c0ca8f05097a2ddc5ba8b7b07cf0f2c90f8831101a441a0cac75107be0fb41f38dd71e0202441cc85f5078e0f12030c1710cea21942978eed00c23c1425e838b0fd218342c6805b174101866c083ed07ce375c780819500c2147231bc3df0c6d19d61b2836906e237f45c84651906220d47f9882b2032070a260c4c107150b8604183df0cea18c432880e3010618742978f0d0eb2160c912805b06921adc96e932d05c2332a35bc349199e4d546a0467590ca19441a480830c3a14bc33a86b70f2e411496e8ce48f2f21941a482d318164cb45ee46b78692187429786b70f36338c1c746efa28e1fa235bc52f0c3a0d2416986b689831b8c26087e48d7f1bb4358870f0a8e452235bcbb5265a2f1a358c6ed207d19d6328836906e230da330c049201118de3a887170c6d19461a480830c3a0f7c32886311dca0d4464a8349010618741ef86510c623b941a8837d010618741ef83490ca218c40718c331dca0d4437d92530e2e1d3c3348c31092e1e5c90f465986ca456a328c7170ea23c3431bc2010c5e19842f4873281c7020c0718ac10ca218dc54186ed07be21945408a790c62160c02d8a7b0ec612ec2858f0314ea1204420911b14f918de04183df01c6219431883490c6d194632c80e310ca2b04041834b02be2e04376865120f2) (ReplayFast.packedGroup 6 0x2162071c065013e10b4304809d07be0d3c13c806102a6053c042c93709f50196304809d0a5e027c0308579198601941a88197028a236c60a8b7102ce1bc41a183e1187d01b624b87ca80cb027c4298061013e027430483e908ea2dc406384a5198614bc5db806502a6065c8df833900da04ac1688c43187a30fc0429167032a311a036c0d30a5e310c61e82d707960214388902b188d019603080c7013a1824661806502560b4407183e9094a11d4297809f126601b40a2812b05a2310c61e8c3f0ada459c41988371f9637d427186ab073e19a43359119188e15948b6406d9fae06f40368fd081c7265c4ce92170ada038a032c3e900c2027430483df0c62027c0918065029e24cc49b91e280cb027c0308ff9037a46fc28481ad201208cc0fc8065126e00b21f4c09f00c202743048cc307be18c4063922507d23c0c24b87d68c13031c25e8d4a89f70bbc66d43e18ada134443a887710fe207c7e5860d09c60f848b3442586fa41bc19a44018c2e16120bdc82f1119039e38b916c80db0894036409d82f6031c21284b7013e49e404e806123be04b42008153202202741a889331212039c7a844018a7e027489b8ff91fae13ea0bdc09f084a031c0308933013a14fc0b88199096e49e4096817b26850fd62428cec818f027c030857907ea1004063852f0c1233ec67c853d24a621942cc84d11a0233f423a84af0dda33dc1e5866b24764312063c3f500c2031c7ef805b19d510061fa809f00c21002304c3f500b513ae1ec851c880314e46208c3b24a621947ef800f188e310c61c8475095e455c61e43f587ea10042c180c707be14ac04f80610af230ec61f8c15091615bc268912902ce1bc42c38145106220d440f882b0796328c61e809b222e0ce43e08c4305ea4af21fac4010b06031c04f80610a5630ec61f848b0ade44a41d08587028a20d4216882b0ffa2dc430e83ef0cea0fd2200c061187613ac04f8583018e0f7c2958061091615bc2c38835105610049608608880314ac2b78583018e122c2c3809f00c213ac41a83df0a56213c20081550a360ce41fb8b9518851826200881325e513ae04f85390b06031c1ef8fc2818f018406384ea895319ac8798884818f031c0308425187615bc04f84a90d161b2c03092c10a56310c2488609188d1b2e04e84c31aae14fc1a88ff9033e1464814804b08151a2e0308c3b0952027c04e853f02e206640a98f810ade14ac0308c47187a1bb423c8609a2c6309a254c061013e24cc047442580c230e2063c06109d6018404f80c7013a30e2063c0611876027c03080c70f2e24043658c39013e14fc2b7852b0e2e15fc0308579188612442c38831106620d47e5882b1086051460a81670de230fc30484a9126624dc36c860f02a6053c387830506721a2c0cf851502de3d447e884248953134427184a9103d210e295856f0922161c41a882b1066201404f8061222e4acc19c8c150de21c3c3079075073e027c29f852b0de21c3c307906300c2210c5db46cb80c2027c0638797120230e404f8155013e14e403091170d960ce436c8c431be21bc44b3808e9203462461c48db86a221760aa81968f2f031c0308c430a5615bc2488587106e37d40308b710c321e5c5db48538a7205547fc485189224bea063c09f00c243dc0638c3890771c54358468b8a1a443a33ac06f09fe3f8c0cb44c189823eac19c8cab08e113a6684907919650fa61ef87591a5d027e04f867486af343c83c8cb4840b33d483c8cae813f0d5c102809f07d2018454d809f202214cc030815f0e2e15fc6208c39184e069405d88311fe6493488181c106ca3054069916d0d161bec163908b0e91027e030809f0b06350a04fc06115360184275852b02be20ec04f84e908ea16344188ff3184e069417789f10381210e61d8c3d0ade194c83044e980c230ec42184e89077018427586951076131c428483b8a56018441d858d10623fcc38b88530a56018441d858d106a20ac4188ff30e2e30e432c86eb0f812146295806110a1214e6fc86fb0cb3309c32c924c90a320ec2c6884390623fcc0af8c27034a070406982ef026120ee24b849119d520be3ed8362905b4a144ce47d78e2e43dc8b68cf10d221f2e23f8d04840b01846218a9b00c21d441028eed21ee37e213cc5c104f1147e3a8871720490d5e1ab806108e20d6434a87cb0b064a2c02d87d70ea630ec3b1851f16e21864238936b184d1f5e31891c312ba3dda3e5c06108e20d6434a881900c211c41ac87cb00c22dc462086950c323b9431884b71dc6121442d8c3c8f970184238835900c22dc434a80610c323b945db80cf1dce194c61d479785ae4ca21abc3570ceb018454d815f00c24d5a302cad30bcf34544378cb888e32a6c1a68b7086af018423885e706ae3bb43a88c428bcf20ec53b8345170911c6030847089d7016c67d4471a1ee310a170c3a11371050e257907e81d30804044c5e71f6e1cca041c33f06962ad2030c061028611c419f80e900b613ac912808307be0ce488b815502a62d14632809b011208a40df86750c2e0b843ac8c79196e3c3477b866b105e3c5417786051fd113ae62d8c190a7a4a8a170d25302c503a60a1806108e20ce488b814f02a605540a2833f0112020c29783df09d61b2405d8831106620f417e8fcb0fd603a43cb8b4505c20da4948879b8b6a)) (q (ReplayFast.packedGroup 6 0x199420d844f075e0d5c1028aed08fe2b82102c52b0b1215242c6815f06961b8c6f282051f790d5e29585890a8e16343b786ed06e20b04973847f1541038602b88311fe60bf4070869d069b057c312420588fe33620dac83105fa03863b792911531015e29580571f4e163407081b50afe14ac02b858d08ea3e9c0428583037e07b4102834d132a265c6858717017612146778d030d1e106c077913d07660ec47e887bd0d110d362bf87350b1a11d426a871706ae0d3405d806d105a266c347841b01de0eec7e8856a86af1c5c37d905b21750d3626a8475131e2634678848519da0d343cb4205837e160c0f68685036b14ac02b858d1f4e0814070c1e501c219940da89a709b9038623a844f0896106c22a80e1075e28ec2438cec81c30384520420580ae14ac2c181bf03da0d5c102852b0b1a3e9c68580bb090a33bc3bf8d02840b081405d8604840b0d5c29580570b1a081427d84e5090a18121abc1bf0b0607b429580570b1a3e9c0dd87cf0836139423f820500162b440af835689cb2b3c0af84e8840b2b2c0af820489bb290424e8d0a836b06d451d849d19e103862438d0280af021441b8df500ae079407084a489831c5c3a887470d0619f42bf84d50a720f1c28e802107b9115624c847f147d0d7e0b8834f24a10b8e2db85c90dd1087e0468164836b126424b8a4281c343dc38b88151886286c5b882e3093a18643ca40dfa2da1a4461e40cd8cca382a049c665096a111a02bc0850b0606fc0f684a500ae037c0498c2715361c5c06640df894a02140df858303da015c38b857f1062203426a8685184e033456980df036a15ac20a841b159e40ac94640df892e185c41a87fd105614ac26040cd8df620c47f9924d06ca1d3c33488371bea20d43fe8831101a3fcc2958c430cb230f430b849707964dd432040579536129441a875b0e2e021437d84dd184e20c47f9924d06ca1d3c33481a502be07040df858303da024c2bf810510663f2c406830d085215e449a8931187230fc6218659096e13442b68c3d090a037c07080570292051c414875f0ef61ecc0668d6b043e116420a82b7836e15aa10fc3cd08aa087c4108e4306be0adc72640938e6a20cc7e5852b097a19947f6844f0db2309c1cf84e1012513762528717010a1bec2bf84d509ba06d42b5839d083e30e449987fa894b311c41882fd25fa309a1f2c7fd105614e47d540578a5615b402b84e4825f03d4252841b08dd024e0d288350eb620c47f98ad11a1e057c0e080d305e62ea40978093172d0d3620d80ef1981024e037834d0311021604980c501260f947d38c3f010a14ac04983e50b1a121405d917309aa13740da879709f630f23cbccf519da15fc38b8dc289bb002c61c43e590623fcc8818c26810b02146214093810a1e5c0f284dd028a30546108093108620d43ad882f152d024e3cb81e5152e02143cb81e509ba051460a8c2107ca14ac3b783e3105e024c3ad8365106a163423a8485182e13ec93d905b194225b441f44dd8f2e07940428c151842137442187cb18251376295800b09ba02ec3eb44dd89ba20d43e587a4908714ac7d3858d01762acc23a848519261dbc64d885b194920be0af92568faf320c9a68ab08f9720f43f588311fe60da42da924d150d1e962958aad06962e6a3cbca17182a021437c852b184212742c6883d0fd610cc1c644e18ada138213dc1a506d215b413d46f985ca0b645e84085810a031404286650df2079425e87cf250a113c20e87970f963fb42fa87a48f97323c9a68ab68f4b30941fb892510351e5e3b78a968df3285c3cb8085037e160c0f686650a56498437c8c251fda0fdc37a86e90bea113c23a858d107a1fac21981948df3135478c92f307721b94612857f0e2e0fdc0db86f90ad6107449285ce8f2f285c04283710d420dc40cac38d05b22eca042c665085230548b98195097a113c6238fed07ee17d40424195943630548b981bf0b0607b462383f70a2e027c3788c27032a30f2380c2d905be2da2365c89309321a2e306858c881314dc20446298c52102233ac41b22e118262be8dc28a1347fc66344fb8836127c65344a381ba43fa027c3bb02b2013a198c00b0d36051419843e38a56185c05d8497106a27fc55740578dba13440af852b0af2400c0c29097069a1c0401b881f07c6015c91383a8885b1fc4425434381ba0d0a1f4c34d20710f8616e86a8878b01dc3d24343a1fa140422f42798836128c22542338f423fcc3e888312402116a071c4870ade161c4188ff3101a038a0cac1a5090e14ac0b3910306e646048f88c3f134e30e2091c5490b0d038e20b80dd221103560e090fd0a9220344189072818f1e847f987d11062480a04fc41b09464592042cc3b126624dc3e7841d1035019604f8061018e01949128c4080cb048c04f8065010e024404e80c700c2021406a809b19860f7c048806f0a5e2d140368c3f187a459c7f2900a81ab0f7c25e86650f9e45fc227841f078a16e41424085813e0194043809100c206f449989371fa1019604f80c7244a018462080d500ca027c0308153029e021206ac065013e445c19c812301c6182404e80c700c206f42b381950466185c06a84a5026a112c137872f1f1d035630b852f0af2305461e80d5187d02164998084846701846214195892e310a091c0c7013e018478c83991266) (ReplayFast.packedGroup 6 0x30f2111c0850e2e015c6138c3b126624dc54d92f110623fcc881924d182a0d948b6883f0d2243dc3348851187a0f9c61c85370f1508666fc8a9a81f70c842c6408581f60794042835700ae31845158c370ade06941b4845114b22f1a07dc08506ae015c2958c610ade1624418869d1fe60d32042c35700ae0dc43508085043207941c5917306e21bb4295834908020f642b78589065a20c450c8c13125e24ac5b782fd2596028421e873d01a603743348223185a0a141e980fa87b345cc1ec8c2b02aa0cb410fc56d18b102161ab83710d4202141c542198ede0f9454f408586ae0dc413986ed00ae14ac1fc81e50802086410f856f260216241969183106620d46148c2f0aaa3f2c3fe8084843f30ac91c821e8433055410c4401a2e605740b8930287f31dbc1dd83e59b1a2a62139c52b04e50f661a48c19087a2dd21ddc34b153d0ee61a58aaa86af015c2958c3b0ade12942c442258956216a10fc52b1992293c68d86cb2521086697988130d5d038619f836d071d021690e8a3280af06ec02b406b90623fcc40682810a022a84553848508b1015e03581e501c2015c042852b0e2e1a148b68691043206941b4934d044a0d5c3f484510c1a15b410f858c86af0e3454282db154d08961be86fb0e2e1d2439792170e5a06dc8b681e50afe13543c584f10ad6483428783b90776107c22b84430dae0c0c01691e3044a0b1c1ac9132843301ac042805701c207943428717061a14ac1ab8219107a1fac6198bb515320b6c1a5839086af1a140f2800b04f330cc54c8c2906960f8a035c35704f2038438b8085037e160c0f681710df615fc02b852b102a0df48b6874908ae1a440978fa70b1a11d4396872f25e6112c2278d230abe0e7420f83b10a7e0ecc221851d0dae0c0c035412f86d20694418883d1fe61fac0e2812f06924d541c782df144d0d5e07090f7010909e6042805701c206fc2c181ed04f23e9c295858d0e2e0c3487b881522da1a4465f89a717150cc620f80c084f30384042871722da19a40df858303da205487b88371bea015c0e1ca191866070c5b7421f95d2121457842199f4e163466e848512f5070e24e8cd082cb135c8b740ef82be0d2c96840e180ae03840f280ef02ca0864515852b03863e9c41e87eb186e0da43cd86c88433059407081e51456015c07781650a5631cc7d388311fe608640d28369038a34ec0698fcd18d508660b28c36840b0b9420041c39aa6338424e83690b1a20f43f585b51811059607780e103ca015c0b283710d421b240e1856d065a2864172838c838714ac6178a2325fa1274345889282cb015c07780e103ca1bb4295816510623e9c2c68c2f144612642438841189a3d0c631416586e21bb429582fd2596411c948873d01a6155450c86691a7619d4616412f93f203745bb40ef810a03840b881e500ae14ac4d380ef02ca3154097858d0176126452f412f934e4bcc36c817102ca315478c839f106a04bc63e41b5893a16320b2cf19073e4bcc36c81550a7214ac0b281b50b1a02ec24c8a26836b0dc4376852b106220d47f982fd10561ff409790470e1a155419c81c3033a289c280806f175505964d3852b02ca163450e849d18a105964d38219106104be24b913881df03840f28057010a14ac077812f0b1a059424c8a2a82cb03bc4d38c54825f021402b80e103ca03bc3328f19073e4bcc36c89a702aa20c441a8ff3101a3154097827918d504be3fe882b0a7205c4295847f07960f941f8861d00de05940ce8a01067217ec86a40efa5e61b9478c839f073217d436c89a702aa14e40b8852b0dda0dc409785890b1a15242a384750e72223c449882b029a1c340e2834901a603bc23f84991442229c20d867f0cf219d2077cf1907760e6497985f5134e055429c84d512722dcc077821f0afa106c33f8fd10e3104be1b886ed0a5620c441a8ff305fa4b2c41587fd208e1cf4069870d0aaa19a419c81c30cea0674280806f01de0fc423f8499144103be62580dd1439038602b8583037e07b407080ef036a04bc57a869d1f4d04be2958205025e3e9c05d8af0825f0dc4376883105fa4a4439e8669158a19ac0978abe840b0dc4376852b040a16247d3858d0a92151c5788adb090a1ce45748893083642ac0a68a56840b0dc4376883105fa4b2c948873d01a62aec5628fc7236506d602b81bf0b0607b407080ef0a561dbc10281b51f4e02ec6a941b5836a015a102c76f0a5606d47d3858d1aa634cc242877f1a8d06d63b7815f0ca103be07080ef155603840778057069606d41f18c7c836b021402b81bf0b0607b4070834b02be03bc29581b50b1a11d462a84fb194e49ec1988c7d0ab21bac24289c312c106d60af8831106a3fcc3ad82810a1220ba077c4d5037e160c0f680570a561dbc3768371036a16242c685490a8e11d439c8893029a07140698205017611fc46b88d515d615f4347841b01de0ee41dd846d1fa20f6438c420580ae0dc429581b50b1a1a843b7820509f62a9c2428aa0840b2b7c2da8a8a81c306fc2c181ed00ae02140708fa7040a1f3c332855f0ab2106c1ab8af5069637946704357897a113c29585890a8e15247d392850ede1bb41b888d115d20684823924b02ba224c56d814d0762071406982f3230e100c20283f90d8e4d4c28e42058a5603842c681bf0b0607b425e80570f9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e41428a4e94af07640b681011f89293e0ec91dc949315cc88392e10f1d10068e78400830b120c852417fa15e05140c181850e0a05fa520c05700c928f607887bc946705b44e18153029e4482500c15f069622224ffc645084d27f61b291ca93e33d440cf49e38356429c0de432f83fa07e419749c383b23f124cdc6ed0e79265602b805a931f0ebc2234565870204043a785650ad211cc28c81d6931b448415c91d481ff05bc07f47cf9de61a5c3e74989834a4a3a4c0c16725a125ee59083a1164d25b60d590f492cf05b43de495d883e0a12494c929187524b620181c89253016c58f490982a606f2480c2d9116d236e02d8d1285af062c5db82d585aa2e6416e89fa85ab0b5416b8a4291ab27b402d8a3c91a338840838dcc90ef15fc92e40b7816e06ac081485b852a3c7242cc41f0995214e1728eda8be314f40f592a2888b1a841c643bf8be211142639159077e012c903872b26c1214613290168fbb0f2c24180dd22e90eae01985d507d6137c1d5842d885a18823a3c2612001119e38b81ab0b0207743e187530a0e1434287874708ce3f1236ac80d05fa221427f87368b7b07a42cc44638e2a06941bb87dc87bb1bbc1c6435f82e20d7c8c4808d061616f426c86d50a3a15ac23183dc909f077481e4843870241c2417c52b21364a4213cc7e104f2114417e84f5218120b60bc86508f4b0dec3d2480f901e40da40dc161068a061a369c33d0da5205e376834b0581168e2d183f51061204e0ee84fa900f45843a747fba59a1a9418747f986962c2233ac47923fa19d4418464b89ae13642af85610c95070e3fc81c300f601d452447f993c62b6a3b4c6cd02721da23fbc01d002a029a084cedb1d02042471945d98bb202ba3bfc3110efd1f5e11680ae8f9f3dfc77a85951f051f3619e91a4896f14c43e64151896e461400583af215205444c092ce8f97041403b93308e7f3f2c39f47bd83b63f123d2c17902021e6e0d581d68f2f1d5c8cd408f8a72023c0f2871923e512a623d84a88f2b11ec953477f9ff640cc91a85a705fd1dee37691968ebf249c49291208e9b14e40ab92ea8e7f41ac26e4739834a059c1b981c88e3b07a4903471983ca2162371c7170ea200122ebc5d703e20ea43f887b28dbf09b40c980a28d9713dc28083f2817302e4144417f8a6214040bf83f2876f14dc1db46c985ca3f9a357c58124c90c3e345830f25211a76318861b05ee3d7a345c52b0b191a2640682fd0cb11a16299834b0e19074e0d581d28cff10bc7d146798ade124c2c546758aea15bc89a44f98e2e1cca229c4f908a61fda32cc45f08ba13fc86144e981e613a22a9c519039d11862308739111e224c3c7814d0a9e0722230c5550a9a3fbc0e443d990620bf494888350dda05841b7830087a7121c1a1883107b20f4a0e2c1c7038a140428185530aaa11843e9873e824720c4091465183ba3e9200bc017002a0a242e1830a8ba700c42e9843507d60ea2320c369034a14ac7dd904f01de3fcc0898b6a8c4b06941b481c486af0dc41ab46198d22039a302c3690675168e0d28715206a16321abc2fd1fe60d5a279ccbd0cd632e2091c1c7038a13dc0914343901a3fcc1a140c78f42031c3e884f308bd0f4e2c5858d0a8a0f4a2acc81b07ed1426243833b810a20c419d44fb8ea6168a21cc439166d13a60f1929489c3148427044e58a564c2a26ec523235d12f62979140894b0d148f3445788f6455a22ac489222510f63a8914a8807120c8f8420788ee081a200d0f90e9908ce294823287f313fc39f42338932037411943f5834a0bf47f9871524dd0f9e8818cac87cb0dc433582c686770374243833b0b1a15242a284f3038a434498c43d389ee0f4a1ecc5490b150f4e06e881708b908ce1e5823284070dc410143b5890e02121abc1c5038e155427e434d8932487a1a0c1e514450cee243858b010a20c2163cff305fa1cec39e855524d509e61b887e10fd21b7c17e860d044b46c427e42238056006c0ad41c393fa01dc5ce41c18bda3e6a0cac4db09b20c22097c33b071d03ee39e84ff24e101b607d806d19e103ee24b83f481bf01d406f40e38c1a05348ed8549209d037e1a08188810b20347f980dd038e0714280908480d7127407d405780d6079406f80850e2e015c07190f70a5620548b686690d2206542b78589106e04bc6fa81c2832b05f46158c5d0506201a071c4330a56038c2b78589107a03143f58195142d038e0628c1880d7038c06f81bf0b0607b408280850e2e015c8b690f700d504de0a2884680d719a4348852b026e15bc2c48831106a3fcc3ad806b02be0d2c0e08281186630bc4968929185a12441f383b480d714ac2b7858915322a8420b806a8383057c4178281028a24ac4978d1104f104de6158c5d153e315c1b48de12499038e06f80c500ae304c60c8a97086604dc97840df810a1c5c02b852b038207941118c271876286c0d280e301bd088e02b852b184e30ec60a856f22d1070604280570b0606fc0f68223069a0f7c61381a5020a1c5c2bf8c3b126a24c454d8c3f02be4bc44188ff3249a440c0e08365182a034c112916d1bfa30f43348c43076a0ce423889a9058e1454906434d984e069438b852b0af230ec4998937153630fc61c856f25e2057c38e848b10621b648c08ff306ca0dcc9a88c1518861bec30b86590ff2) (ReplayFast.packedGroup 6 0x2ce149829d1c3d013609c924e805f403c8dd91b9045200bc0268045042229f42fb8851049e09841d68ec31d2e3bf45578f0726263acc0f980b3072a17fc02a80810ee63fec414923502720c3411c8edc875b0a547488ebf1d823af475783eb0ba6060402a87f50ef20202108c2291c2629ec7168e271b76214412782610bba38ac70e8e2307d617fc02a818101021dd43bc81ad8fe21f7c1d486530c3d01fe03f85d1052206b203fc07f075a084490585f79baa0a546e5421180fe0eb42f982110e5e375a108c0450421174675282950bed01fe03f85d1052a0a442fbcea90e5e3ab22e8c07f1d4a06b614e8ec30e5e3b1a067c62123a6020203fc3ad00fe033c2f986bb222201bc39881ad1dfe3bec7cd87471d2a065c77081810e0a17420d6c3ad00fe1aec99381ad0bed033e35c8265019d17de3978e988ba32b9406489e4835b17cc01881ad0e8e3bac0c0885124123c2c114824f07d63ad402a80810ee611967fd81f0835b137c0d6407f875a1aec468806f10a2294c2e885f900fe119413083591ff214fc2fb82951d223b147608ebf09be10d41f58d1a8bef3c4477e8aaf1d2e137c68d80c9144501fe4288031009217dc8048229049e10b414a8f071dfa2abc75985ff00aa1884425884d0fe21ddc1d480c900fd10b67618ec11d7e3abc2e983eb0bfe10b2232c06f032e1192529c85100de3e6c3a3901d032e0134232c465052a3a447628ec11d7a0604525c705155111960cb84651e224c4c77e8e9709be2bca35dc6bb0e622346396920e8d771aec1d688d114a6406c545932710a214dc2738a4b155e0a5421a8ebe955f3c1c1f58efc91a303244684a8ba0364c6c31a48d1a0363e6c2fc86351e3214dc57280771a411aee1d6901b0bef17dc0248f9b0bda17cc804826108c917de02482951d8a3e6c2f690091d8209843828ebc88cb3c4488f8f06875b2a0c01c85f70be611947cd804d008a0eb41468e911d7e372c08787311d8a137c80d8a22875b2a0c1d687311c610eb601c85f708ca01146dd804d1c4e2a0c2f98f9b1c26137c35d8a2305ba044c71483ad18dd1aee36c85f31f36406a2fbc5f71c3e0a2c70d45f7852e0a347524465a60a2a0a1d6c6bb1c6500e654180391d7106b651180c918b100e671082911d4e17cc7cd81bd035a46fc74980390e5e17dc398901d0452406c76c8013009a01147678dcd09be17845118769019223440888ec9075a39ec76883050fde02dc23282211ff63b5c9188eb0950729f453d4a8189be00fc3b44a7d94fa0a6c14a8eb894fb3b0c1468ed494f73884716828f1c3d03ae0af85330696185c24d807701d612da53cc6f1060107ae0f580648d971b2c25b4a7782c21292174c50f05d10b1e1b882c6903b3ea41e0479d83ce207232cc77d112a1e843e880dd0cd6196227ec88d0f3a1c5427e828094eb04046324a5780e645da52ad0b30379293e02691f6946743d42b490d6936f03c486f492da12614723afc1e500c115461b4833f14aa440a1bcc1670de60de4496454583b205b47e280ff149e054c0a784a7129e252c89045258796120c22f44a79086129c527814f02a607640b68fc512c6257c89044a7936e15142928475090e129c3af855124c622a23afc1d902da3f1407888a68aa328cc5274525949e05540a7815303b205b47e28551149e053c0a981d902da3f14838916710620bf41b290e50ebe149481b892e8a4b15b429087350a4a448438a892a93c71e1c3f5838f13c604624dbca4f029e054c52b81d902da26dc7e249e3867201bc7e74545949e053c0a98a5703b205b47e28545136f250c4a091208a8b11fc5278155029e054c0ec816d1f8a15148b38551928e25148904545a0e207640b68fc5149e054c0a7884301a620c440689b70a8a154423f852906ca4394292875f2352258a292d0e522421d7c8d4895e894f24ec49c81d9090e278c50e42e981e23f120efc56d105d03fe0ec814b103a03fc4b1895f03be31ac25084a701f1077e07f814b12c6257c53a857501fe052c623853d03b2166c63e881d12c6257c0ef8a2b05ca29e463984d118fe11d4838836518aa471c1e590e50ef6309425e833f26c903fe0ec881d0a4a03fc53b8a7909420ba46314a79a45214f49504a7781fe149429e816d03b24bb44a3894501f103fe29280ff03b220740b68fc501a641c41b290e7101243ec9588c6f18b21e54631452583b214944048a79127a29da53cc1d902da14f40a5852521f620ec87380ff1f8a034c838836514ea254c3ca894094ef07640b6853d029620ec53ac1d902da3f1487280f701fa0a14959483b8b0243949a2452594ae03fc29281d90a7a41c41b2859b05d2312c6338c3d0c2e439460d8c2d067e20ea174c53d03b2166c07f881d08ea05b47e280d320e20d9453a8891112a1f443f58a770f2a19ac22f83cb187231249128a1d05ca30e41b290e505d20e2253bd07101fe14f40ec859b14ea22543f5881d06ca310c4a9895703be289c8728c21067e4a645e14a758dda0d94823873d0e2a19ac61940ff83b2207423a853d02da3f14069907106ca166c63d8a75101243ec62f8c69082e19ac07f845c94eb14f40ec859b18f625644ad881d08ea05b47e280d320e20d9462980f9094231a433583cb08be03fe3e888910e761c5461a40f983b2207429e81df0b3605b47e284cb01fe)) (q (ReplayFast.packedGroup 6 0x2952193c327176e2f140af834b1d0d0c9e19381dd16150c9e8728b0a864b079c8728b0b03ce02c41ef853d0b362edc0b8837106be170419283270332008400c891f03d6029a2e0c1e701620f7c30d879d245218cc5b48bb702e214f40cd819f0b82054c043805f20120bdc0c58f3d1e5a08b47ac432783ce02c41ef853d0b36186c5db837102e20ce41928199064e07ac297818b1fcd0c9e0f380b107be186c3ce92290c662edc4908c0d10e628b2192c1e701620f7c30d879d245218cc23a81710a7a15ec0a2815502a60644804832503d648940f98326864b2da45db82f703160c9434e4327980e2fec1d0820d1b663dec1e483270a3917060f380b107be186c0b8853d1ac2066c0cf814500de48f40f59225181a301c85a8bfa86bf14f40f38171069e067c046819b029e054c11085f10b3602c43ce857b0b064ae41af86fd0cb21704250864f1fa2248402d89168b8302dc4858fd1123e0f7c39a85c70b82247448c88a10d2649da32cc08d03ce02c41ef853d0b361e7423a92290af6160c39281650ad6105432c84a1083e0a1448f891d12324a7c48746598996108c327c91f00b6245231ecc0d00b62fe21afc171069e066c0a7819f10aa0d7a31cc58313ce153c8ca8a108c431bb41a588391335184e0f480648bfb05e44d445f99f42218a2fbc1610de21b3c83e84d285db0e048e542c7858e0bb2212c6fb084917763c884b68baf076c17980f11745174607987bc87cb0fd438d41c78912174a07dc2fd101a19ac24480fa81ff0b9419f88888163071c40480b10b06052c1f28bfd0ba203fa1f2c0b1038e2edc87d928b2442202407f879d08ea0f945fc8a0d0ba62fca1f2c79d08ea052c2c1805b181a160c1f28c030ba70dc40e245d180b630422a7ca0d00b6284a07fc0ff16150f965068a07142a284c507805b06d61e544f380d3078305b44e141c7976e02c429e81c70b362fb20e3c0b1038e03fc58841c781621e7423a814b17e22fbc2c1806100b60dc45058be509422f9c0e2c66b0cb203740e240b197722a141e088090a762edc2c1928b21f6166423a87c301620b940e38bfb17fa0d2c9668bd8838f2edc23a80b105ca071c6018c0506964b345ed41c7976e11d40588bc7038e0f9437686f30ba5071e0af80dd06e219640e343e587ca1f8433582e50ba222443e891d101a6153c1c7834b067a174e58b90e517a5153e1b2836b0a9d174639b873d0e2a0dbc5e490e5161d0f96335880d05fa0f9434486d5110a034c38a84ff0e7a0d942a7c1d3161d02c65068a0f1426285402d86ed0cd6279c05882fd0d121cf4069836503a502c650a86ed176e0d2c43a886125921a1405885058e2a281a058c6130c222edc50a866b19a2279c37684171146227c85b90eb111e224428083cf0ec21f448e880d31f8a074c0bc8365140a0c6c18b86cd0162193c3d9821a816319ac20b92330f661ee44128781016218f2216c34b178907c6504873a831f063c0f843c1a1ce2f0a1d6c6dd0db6428a1d4ca8d00b62a4a1cac0751bd90de606e83788687100c3c7854f21d90a1e1bf8f7884c7037424183cb02be43a425b4201a33246e2044c717040240f48c9850d110e1acc044423b8a6201dc8704233962a2c5c30b8b108247037411983b50245089e23481d68427010c0ad41f380960f020d6c161096d037e296816101bd02d6543816714c102ce0378fba80d303741a1878280a7014c23f8bf680a72fac23c8be480730f2c2824037816601a414a8e1b005e01a414a8fd51c4d00be03482950166386c0178069052a38ac03482950c9a214453d402f816601a414a8e1b005e0fac0348295051e38849058dba805f01a414a828f1c4201a401b80390bba0a5431c864d005e402490590011c62004c0248dbb0b62384c01f87ef1ff6405441381f11c3a0a9c15582a9044e38947178e0f21be1a5c2fe8671016a0a1c1b58212807301a414a80b31c3500de0348295016600e401b8e1b00a60a541318dba80a70a541478e20807301a414a828f1c4200e42ff8069052a08ec05980390bfe17f41ca403980d20a541478e2103e601a414a823b016600e40f98e7905523a8a01cc229035a17740348295051e02cc7fb83ad109621343f88777075210a401c8e1d049e386a01cc22900d20a3c0598ea71d6200e4129810500a637321d6c2290bba187c34b8e2104760e5675182ab1d5508ee1278e1c835b17743d981ad0f7507ce11481f300d20a5414780b31b7638841318e1a83e717fc1f580370bba175c0f88653245901a60348ebd075a3afc0f980b31d4a1934017823b04c22a0a11dcec50bba0f7c8049001002601240228e1f0b6217b47488dcb086a3b0426f803f0fde40cc762839504763abc113830d063e490475d439596ea1a6c5bc4069875a07cc0598ea5067201a48049001009201142f68e911b9649cc760824d030229ca034c229075a3afc2ee80b31d4a19341ca802f10a2482c1278ec51d82372c382842d1c3d00fe01f8068875b02cc7ea8ea4827304e43bf41f381663a940f98fd51d7d07ce32680b31d4a07cc1ca83ad04c209947608dcb07d63af40178ec50e0a314a1d6c39501663a941d688511d810eb60598ea50cc207cc6e580b31d4a083c75f83eb1d2240248078ec509be293c62643958c9a2a0a0f9c64d03e62a0a108c045201107ce059920b1d49) (ReplayFast.packedGroup 6 0xd2c38b87510e960d941c540a78afe0e7426b8717056d01e64a785f9128614a49838831101a20d43fe82fd082e10a423f83cb126e0e6400d80230992035c05380792522036c44e861d06020fbc03d83a111323c6451140db87964c64703890711be000c421855b117d01e645c890500f2000a06bc529260e20c4406928905fa035c06988b90246499c4eb903720d225d206bc529260e20c417e847f2522035c45d92670ea2226c02b8f0481af14a4983883105fa4a4440689df0cd220d43fe8417085211fc1e5839907261724015931901ae23ec17886af01b61c8c363860f06020fbc03b92591e32237206dcf6705b2177206bc529260e20c4406928901b6035c23f83cb082e4c644ef8669107a1fac41a87170ea236d47c4874b26c629241d1836506123db40fa813b07161d9419f834b02d117e6930893e8bbb2484187892285970e0407882ca8247273c47c89b1090e0da409140a38146102a2edd29323764a0a2e9c3391351027602b809c844b12242978617079608922e3c399073614ec25f8628815b02b4427459b834a057c96c455b80ee01d447e454f834a4c3a282c399073a485227dc39d09ae06e42b5433b916e273419d88f688c325ac23089be87f31df444a87a10fa219ac1bb83f908bd12de1b58454894f07a43b1446182c2453c81b44558e2a19ac39d4403834a0f6a0c3c077030d0ea625c917e86bf0e6478c435b8b0205e48e043258ac2156c28e43018a524132174ce391c8e0a4c732423b82be08ea14fcf4d06b63daa01fc5d507d600fa112c4552015078e72b8e390516391a0c3c3cb0742105c7e4902108b5050e3358f1481632edc4fe80b0821319ac36a40ff80722f02058c03901622f02075c6af0e52485a058c1ab037a051407580ff067a02c207fc52d07161f843f287e905fa1d6c3068225030d03ae2538a84816326dc5d94039807203ac07f9031178602c40f182e90ec502c60f18301021202c42749031176e0a7c0a1836f18210a7e19f91cb06ca0a7c5e3430183c613ea14fc52f0f82185c43a86b1101a0bf438a855517b5050e6088c0d1806486c5fd40ff864a00e4075814303ba15145db829f01621d4c3ab80ff15262a54548852f06de185c3588715151103fe5db829f0a6203fc5098a1514220dbc30b85050d61050e1928039176e07740a140ff81fe042414f8161096e032c31c879125562f7a07fc29f15263034608816105ca0dbc07f429f867a0cfc549423386de058425b92970f21050e80f863282131bcc3788c1081d70c945d94039961600e419281e91406079c0f480eb1766160c0848a9107521d5c3d1850d15120fdc8438bc682132edc0848bc31f5e2ee2084c167067a0db407dc793096d03ae5db85830d2a03ec02d8109140a2a1c37c8bcd01d628045e58bd502671d4c7e041098b06016c34a8bb7067e04243a981330a9e3f040748a0b0c2e0d4c7bb4133867e0db40b3808905ca0384968917b14f21f92084c33f0de20db40b3810905ca038496888890fca0c0454a41098de20db40b389d9142a421c9af40fb94060b9407d8bb281ff0e3c70484b681f7059c542833d25a22f8205ac2e506de03ec6f74039864a02c41ef803910ca042458b8b0d162a08cc378813316322edc19f80ff0f82298405a887482671d4c0748f0c821301945e98109152604cc8e18753176e30442e3833d1f420a7a099cbb717f602c40848a930a622f4c0b38865181a0db419e814318223e8490d87e10f22300c1c78189095e03d4168813282871d4c319410990ca30345e980b124a614f49128bb7182216645fd85c7095e486c60140ff82c21bc419f87c110ea0bf4406852f06de18842aa92970cd22c4c1e48142816b0bf44068865162a2c5c05892530a7a2c642cc8555095e2c4a01cc325007214f42cd8bb724a602c405a8a1313ce281450a91a714220cfc2fc40b58a7a166423a859b176e494c2c180b5161a30845ea8bd30ba6016c5e784a1179902d629e859b176e494c05883df016a2c5c58c8b15046614bc19f836f0d9102d629e85990b362edc92980b10b8e02d4608908717c102d60b385790b0614bc37880890c7a303c2508c010796037423040898de20cfc17287c116aa038201cc32506be00e45498a61150e02d404487570ea62edc54880ff152902262c18a9300b62a3437880b10a5e16742508a8f1512100c881403986be02c41ef853100ee022458b8b0d02c2134c81186f10ee208cc3ab87971b0635fc01c8b1281130d7c058807707be176c3e58dd7021202245e98c0d0bba3bb41368853176d177619e8bb681130d7c2ed80b10b3a01dc2ee863901123c345db86171f762f7a2eec0b10bba2eda2edc0b10eae1d4c5db85dd0c710d7e05885831426279c4ec854f140a14bc1a2864f0b3a1d5c3a98bb7142218e42ed85c70c2e0d7a327c15f0af2284c1a286f1016212e42508a11141e185c3e083cb10ea37fc7d08d7f0ea628522eec5dd184203ac5e945dd82be3e8419e85dc8c7330445ea8a15152a457c607463386a619fc77645c786da0dc45ea45c18a1a0fda192c3250b8103a638b80e88b8342fc5e345558796120433591ed216d0c9e0808fcc819701dc30b849b0f8221f443f8fe101961b2a192c325064e2a121afc5550d61042605883df037e1a543ab93690f2e18e403b87cb1bae0bc4084805d016e))) (q (q (ReplayFast.packedGroup 6 0x36e03790ca816f06ac0b6907103b2073c1b280d313c502961b3840280f3213c39086ae80c31c541b5866b03e100be49b8943005e02940308079016e273c4d8852906be236405d88311fe60bf42d684b711f2499c4eb40b780c20d7c49b802f014a018406d80b681d723d402d89b881b7250c03c852b090a16344a18079106220d47f982fd10564a4406d88cd11ba03ac0ae85030f7e0ce419f8349118a26a445f40eb8502499c45e40db869616b41f180ad827623ba03cc9af13a62734297847f06be235c187858d13aa20c47f985ad24ce23da030c02f12ae029401780612426131c49b80ad09ca188c4a180db0e2e03ac3348169135a01e493388ee82d30e6430b8f85035a07d48fd83a1106a20ac8b6816912dd07d600d802b004e008c4da916722da20d44b5882b02d31bc419f87be81d703ac90984c709ca188c4a18399003600ac013802302d2185c7c28f8d0e8a1d0c7be836906ce06b40fa88f1136a25ac8b3835b106e15046fa881519a223fa0fad1fb221a277a0d6c2e1138905a690989ad134a268c8b388371bea05a2075d213098e188c7c78de70c2e26944d19167106e37d40758169a71a244a075cf8f0b8a16dc34b86671f21036e90984c712860e642e285bf0d261d647c98f890cd64962030c937005e02940568623128617142df80eb134a271c30b80610d261d6406d89ca80c3250c49b80a5005e02b427280eb24ce27144798369034a34ec0308a2281d724dc01780a5015a250c07589ad135e12140b4807911dd05a68b3883105fa4a4409dd267136503ae0528937005e02b42728943016e15b423f8587106220dc17e8df5252203ac09d8169030f499c4ea416985fa4a444a1847f0c2e485c2e280270c9a1614353828905a20b6c33482cb124504ee31184cf24ce1d6498e89d481d724dc01780a5015a250c05b847f09ca161c41e87eb07320e7407584cf088e193409d8369034a34ec19d85b5114904ee47b8205113503ae03088f70c2e485c326858505b62382030c05700c102de052802f0c4624dc6f380eb24ce15fc38b88f502ca02dc3af934d11a502de4e08943004622d405b84cf01ba3a22075c5c50b7e27344a189d10d261d6406dc66b1f2d02b64a189cf13a627242429167106220f417e87eb096e275c93388f906d216d449040a782c237fa052c02f126e029405380ad01b6250c4d889d7096e22443e8886701d626f206dc0ad0c46250c35785c50b6e03ac333803901b631844d986530c2e1c947ca40db85b64a4433588911bea036c4d1847b0d51036e2408d5e815b250c2ba8399135e274c4ea83cb0a5e4a44376888f1122224c41587d1015a03ac4dd841708ee116c06987b50f7a30840ae862b0ed61b642689283138d02b64e989d50dda14bc4a183cb03ba439445b8c21067e08cc46b853d01b5029e0528583005e24dc4a180a711ee274c4ea929100b6224c4dd814d0d1a235c9128a5b116d029e05289371286029c4d889d711f20f2c24084b70cd6224444987d1029a117c433868d01ba26f446c92251171029e2e2802f0b7e02943498623126e250c05388ef11f6120430b92910cd64b1444788911f1a23c43fe87d11bea12ec112889a814f24dc2e2802f0b7e02943498623128602b429786170c2604ec1a580a7265a22ea09dc6171286009c01181030276237474688988277185c0f38f091cfe19ac06e88ba815b160c02d89b313464a4444888930fa2053434688cd244a1e7445884750945029649d8937005e02940f485b70e2e1d4c81e871d23861434443863f05c61cca052d2670296008c4a1802702060292053c5ad0f421e140af81a506d2120c03b80dd0fba3eec87081190d3e274a052c01b004602942bd8623073a135c38b87530ad6068c0538899117a235c06e8f1b1d1d029e1e583990a62029c1b485ad0f3e20ac3fe80ad117222dc1a588810c2e12040a283ef0e164a4c26f8a22815b01dc6e240a791f2226c47b80770c2e3832017c9371286006c1ce84d7004600bc2bd893b26d204ec0a580a5015a0ea438b80390ad6068c0c38169069606b40fa889b00ee03240538dba83eb11dc1e5859b1151061e44c88bd119e120c16c836901ba032442f40ad8eaa02b209dc75707320e7409d84b9089104ee4a1813b24520f2c2c18899119e236446e8483082e4a4402d8891117a1f440ee884f08b6143c0698fc48277250c09d8169069606b423b8186835b22cc13188f0830f160c0c3805b1135061e1e5859b11c905a61e589bd117223e423b859a827714c44a181dd21ca213c2ce92070a1e11d47e280d3027626f445c8187139104ee29883cb0aea04ec22d854b082e118209dc34b10221f443ad8891252222ec0d6897682474a1446740db82da20ea06bc369034a037406482d910bd00be017893a80f314ac1b481a500ae34ec03088b0805f253c2fc89430a524c1c418880d2512034c17e8ff30ade24dc03c802f01ae25d41b3903713ae499c88088f881af035c47c81790f79035e19690f713ad00be294930710620bf4948880d2512034c41a8833005e076c3de89670a1e05740bc81ab24ce1cfc4e58977094a2372017c529260e20c417e9291101a277c334883d0fd620cc402841708fe15bc1cc85c5004e035c03088fb0e2e1d443a58f01051223841b2802f1d8e0e34146843a81af07944ca88fb117a) (ReplayFast.packedGroup 6 0x135400490330f4e000483b821d1b3a167c3eb8041006a36642028d5a800308b426a800100aa1f5c2ec8d5b0bca36742028d988013365c189822d0f1a365c189822d0b4e06546c982ff0012085a0cac5130672145410a833503291186669925f051a3d32229ccd31eb5111e223829705360a347914447888e38f41458e4e888f0a3c14c8e3488770a5c14d8d8a88170d245804409859615aa201c34716fd100626a856a87df051426e43e1953e298c02d8aa8878b385c72d41e383c60f14794828d1e3d0f1614b82911e7d09e61b88278876b0da42d143a98a561afa1d1c53310350e4e2f08a80870b0794484435f824a1b7a0a8c50502a10b2e26d82ca802f005c924435b8ea2222a19dd281001902fe05f937c8647414400643018a5e0f12098c1db02610b8e24a83e085c3190c90342cb8a2a4ae211ac571213102ee29480ba844b0e1423840d986e20362102c7370fa614920e2c05b165d01ae172831d071a13dc035413d85ca32041c785490fd218348c7408183020202025c13d09ce012c0ad41ad85320a6c70d41439ce63e4414e8f3682671a442b2412387021a4408084010aca1d0440341158e2e1d443a540e18a1a221a06dc811111e155206ac4890389031e01b8ed4816f032473740b5907a1e1c08a400d801a24ba059c399073a12ec22440a382be037424380c701a9024e26885210ce900be38a90cc801b00340498fb3005e24dc4a180a3016602d44a780dd0c4a1df444a9291034a0da42ba8399073614ec05b81e701b6275446b86fb0a663eec0af888100de0514205929308ea12cc2ca89c7137613442b884170aae1c4c86940db81ba18943be889525220b9402d80ef11ba04cc46740b79012016c4dd8c6105ca052c07788ce816b028c05a90e511c902d605a80b30146024c7d9893703ba079c47b88bd05ca0d2c96690bf11f502d6006894e8167028c00680931f6600bc49b89430b8a16fc05b80b3016a23d445a863b03b61a4c4e88759028502d693e87b5113502ce1cc839b00b6038429d927d1166202425981e7081602cc44c40a3801a024c7d9802f126e250c05180b500b6038493e88ab210e036a070c8b50a0a26e206dd27d116604cc45d40b592ae03743128ff30fc20da417285b501c22432051c00d01263ecc0178937003600ac01380230146308447389730a7649f410288ab118a0b941a592cd0245028e0498957126e00bc7d98093001a028c1b3833f128602d404e87e510561d6c06d81ad0a76213c39286ae81b70e641cd88f511f614ec0a588bd0d9e036c26940a3816e028c47a927d1135028e05187e105fa4a4411292671175089693e81ada4ce274205bc8b724fa2732051c3670b6a22a493e891a813b0b941c7400d81263ecc01789371286006c0158027004614ac051809d044a003429f82050b1a20c441e87eb035a02dc47b88e7113607d6172833f071d06b67f9836922060ed4455400d844a14ac2c688311fe600342d6910311890036295800d0b19048e00d802b004e008c165409d81463ecc2958937012600bc1ef8943013a1414091800d0d164c1c24289ba801b0e64418883505fa20ac3ad9291046a06b429b800d0c6a051436c867f0bf6495c0fa423590620bf4948801b0056009c01181f5046a0b2e473926712ed08d61a5823386ce0ca20d6c8f324ce272a091c54511c902de00d802b004e008c1b2836720e2239a051c0931f6600bc49b8943024614fc93480b703ca028a05bc52b044a1634187883d13aa22ec17280b70c0a23ea091cfb3126e024c4a18123044a0c3c0d681f50c0a22620d6cfb30a5624dc4a18093044a16344188ff3061e0d2c2d681ac844b121c24288b6835b024c0d68187830e23da0d6c8e51f6614ac49b8943090a163441e87eb24ce4dec45d41239f6600bc1ef809d0246076c4724123928624dc0178fb30a0a08941ef809d0a56024c09184850b1a20dc6fa81ad0c7623c438b916d0cd24e3447041ada1ca23ea091c8f712da2752051c53f254649d2049cfb3005e24dc4a184d7073606b40518123012614fc43b83991e3208cc51181df117508ce7da852b090e1634187883d120e1c043f582cd016e0da447d4093928624dc0178fb3035a028c09180931132121c187860503e9024e4a18937005e3ecc0d680a3024608cc0bc834b0a561a541ef857507320e4c1ce86e301261abc11287131176225c6308487082e15bc9838831106620d4406882b0eb60dec3cd80d308ba116c28084ff079a0f3c2299257000e3ff43878685034e06a401985d522d508ce49b8fb3269a028c49b8fb3128600bc0d681231136121c18790f711f5048e9428235044a43dc942852b0246318498388311fe616b42d488fa844b0c3c23c893e8247048c46e8479061d028e01780a3035a3ecc017893709ae0e6c29f92211f6a08d443b8903116a27441a482df259906b67d9802f126e06b4051853f24423ed411a89731fa6240c45a82df040a260447a42058b0205b483883812689028e4a7928b014506b67d9802f126e250c4938399073a06b4102848708f2024c459420586ce0cfc29583230b1907d645e926711b907c629b8634835b0cfc378852b0732006c015839b004e008c94284c302d21f943f4882b0c1a1c3c7d393070c1e10244da416986ce04ee19f838a81470e6400d839b004614ec2e384bf0145)) (q (ReplayFast.packedGroup 6 0x93e8f480da849b0b94701407f80fe045a125c2fb067a4122124c2df068e01d41c682c10fca140c27a904a848f152c87541e186ee11520b6c53d03c205b40cc424383b6090a122c2951bf5033e0678f4d05d20a4479942438d0e03cc258846f0f56159c2a94241844a2aa42018c4482cb00342be8164847f0e6c1ce846b0019014e0298bff17e6122c5f3423d84e6189a11cc687001a19ea11bc575110508c62e586f7005a0c0c36b422f806e3b9a116d121082508ae0b88fb8835b08ac0d68ea9052e38b2115cea70c6e3882092c447024907fe7ea81fe843b01141299008842f3a7414d8e14842b3d1c729829b1ea9083e982820188c2114a0ffc2010c69070e14582971ca906560ca8f30824b04940e1829d10b5070e71b82931c890676303862e832b3d241488e6083273904798828d1e4d063e1688f3b05320a5c73b40e181c240f209cc6f1259104a60d59058816b02d48b34125888e3cbc7a282911cb9047e0a283a2817b02f498f411d823a047c79082951c75047e14e82931c9104767348f3505223d3a067c2e9052a0a7478f40af83763e9204ac6eb09fe4242045d28310f64d82040ca35031101f65268d2b01ba2d6202fc0371c5a3b0c1488ea880b3353c57785210a4e2bda02ac5ef0d8a17ac2f48634808f195c2198b1c807f05e407881d6806700cc3b440318942417a004c3ff214100060008d85006209ac0008d85006201142af84d5008e36646b2803f1b4a00240c982671aea40b426f8d9f089a10d462c400980aa00046c2803f1b4a36746ca8705001236446b280471b32157c2f98d9f089a0a6c21a8bfa80ab00046c28031008a407201fc4d909aa46aa018c0011b0a00c46ca803f04d2405a01fcd9d000236146ad85110a0e3f546cc840f07d6015439893271b4a00fc6ba40559b3235940048d910abe367c226829b248d00fe6ad80011b0a00c46ca8fd51b320fac0048d910496135426f803f173a1fbc1288058806300046c28fd51ab600c46ce80011b0a0ce402a8d750302141c28a819d0a22366420783eb153900c66ad80011b0a0ce402a8d751aca00c412a8001202e361202ac4d509b61454283804902b606ec0cf40319b1e015401880091b22043c124818100fa1dcc02f81391b25017e26c84db061500ee08e9316801300046c28009201e00ec6ad80011b0a00248dd8d75006608a4127826104ca363c6ca8d9d00aa17fc0238d9907d602043b98ffb043a0c3418882391b25011e0008fd51b09002601d80011b0a3694004804704c209946ca8d9d0e0a4c6c6ce8d5b0a22141c6cc840f07d6314a023c0010cc23612004c0011b0a00246ca80471b3a17b43a340479aea00046c280091b2a09841078d9909be00ec6ad85110a2a141c30783eb081e011c0cc8d6509aa2fa42af805f1a36112422681290d7a0bda02fc0c90681011e28885070076183c2078d5b1b320fac2af84d5038635dc0948d651b3611242188d1a801300ec6ad8d75006600046c284d50a2a141c19c8181033a0024114824f04ca363c6ce80550bfe175438283ab1b3221b41ef80ce801300ec6ad8181000236140fb85610abe13542888513041e366426f8a7f046e09346c78d9d0bda0aa430582ab20de00246d1847315ea2bc43358ae8807700049058d8480131ae435a864a800300046d3805f007100060008d950012022c12b8d8f04de367404a8d5b0076178c01a8047031e02ba045cda7008e022a04ac0471b4e00240008d9504da022e5b4805f9aca0a743978d9e808f011c1148da70012158c2b0855f09ae136c28986c10c6218b43ac82f720de363c1178d5b0116047c04a908c808f369c3978d9f007600046ca855f09aa367411882471b1e356c0c98d7500be011c6b28d99089a0a7426f843517e9017e0008d9500be0494004419389aa136c0c88212824b0d7c6bb403b9b4a00ec3958da68083063c2ec403b8076367c14e8d64807736946cf85df09b2135437485e90bea367401d8d990082367400480011b2a2da47cc826d04ae1e9c6ad805988ca363a01dc0011b2a08a412383591ab6064c6bb40098076364400482971ac900266c8800916d200e40008d95176e178c0ff87a71ff601646ce827104ba356c6c78055178204941868216824b13545df84d909b60c245d98d93062a0ca202cc5e31b2200240ff87a90f8e1ebc3ef876d0f5a409c6d3872f1b3e135435186550cba16942d584290c3e1b841ef83a11b3242846b28d5b021e0baa004c0011b2a1354120822b047e36746c78d5b080a48fc6cc831f1b260e4c10a40018002363c0ca8d7500b2356c6bb81251b2208f41168d9d001236943828d65052e2f12116c4d504be10145bc8d9909be00ea092c0591ab606546ba80011b1e0ce412c8125045a367412280091b3a40bc6d2422d84b20aac0fc85630ac2135428a860b080a48fc1549245084a366432582a70bd2365c0eb8da509be30fc593837118e501660ca8d750002363c19c85150a0e01bc1218181033a29cc004805904b636446b28297150901666d28a4b1b3900263968da6800300041888d9309b20c3426d8308800300243d38ffb000208b43c682170c0201646d182c51ae508566ba8195837635da01dcda70e5a3692004c03b00110006000803b8bbe178c6cf87311b49000600087b30f5200263eb803b1ac900066cb8313045a) (ReplayFast.packedGroup 6 0x14640b7856b200a04740fb8fd5038227c4211840f10b116fe16d83890fc20bf47d08c132522308a1bec1e70a7a15ec1be8b2b0c2631ea1bec37d02e206640cf81b9069e198416b84f585ee125609290050ad636246d7829d1ad10df66108b2b09ea0cfc63d41c5838a125439787250072171c2df430986fa0c243799037239a335a2e3c5c70f6a3e8a2e3c1ab03ba15ec2a685768b7f1d5c63d85bd85b61d4c2d5c5ab0b6b2cb40978c348b572d9c18e8ce88b472d7c0978cd6892b0714554424f8dda093a0e2c5a30eae1cbc3928753007207142b084948b53401406745618ac216122c8ca2b0b4e28622c2c5850b222aac2d38a988b0b2a9c2b0c34b0af6161224ac7570ea60eec3098560888709dc1ac43bb8ea6160c22183bb092a016c2b0c561165d12561a582db18c2169c5008b3c87770eec02d8a7107d2169c53243bb98c22af41dd85a68887160c24a87530b52016c2b084428b5329446a082d90ac51256536805b15c507163a9858303ba15840e240b7892a194c05b45a786d621122a0c36b0a81168e3a985a28b4b069443445a38eae1cbc39280390aca14fe1dc87250e5e15ec555853f03ba16160d58584863b057c18e459f94320dac94888950fd64a74513459b85b22a641b59291112a1fac1c48591a1ca19fa2c7c7250e5a15ec29a863526c21e2c2cc843f037210022b2c57b0ac207740d585650ad20d2c2c2c57721ca0d4a2bbcee71af24c7c01b4569807a276a2b2c1dd0976113c25e8fd500bd00f654c836b252200f452c45618ac20d2c584856305b20b6c51b86131681158e1a58b0914022c722b0c56105b20b6c4ed861314d9158654c812f14c5156e376805b25ca32c22abc0771871155616c831c89cf317c2738c528aa716f42878a3c8a9b1ed41a9454b8e7e22322a0ca09252107160e28c608a7f2cbc9a68c368a5f2d4c02d8d00898f131c53342459b7a09146f4451d83ba19442878598810314cc1a5815f010114466ea8dc9053a36ea23bc359044a37746fd829d1b790a4623b8293052239d2086c10d1c22044474545059ea6394414e8f2488ef3ce414a8e3e821b04340838e70860b349c69a8d3f08ee352209fc13f060913ce68c84f286170e6c1ce830a803b00748be4299855a1d9a12ac5c9073a0a6412a45018b0224b2160d0931f8905d684981d6820705d419940678582142c90840638206018c03344ff83d2470a0f6c9011339018e03181028397072c0f642558736095227ec3e9165913de9738c528107020c57b833d195113d60b386f325a913ce68e8d25091a34e2275c1ab0245139e8aa8c6889cb057c02d834b1d0e318226ccb5916ae1fe459d40fb82c20cf407d431d834a0c72267c8db19f9131e566805b15a912fe4f789f70c2e27d225ed005089512c665d80651671129665d8cb9195e32cc11bc2dd0861078638a8237111a0782251d2110e5e00c2123ca45147e28ec1238a4289172d445a58b47048e2d3a240ca1d048e28820f5cd0d03d6288a23cc415229901d603a89fb00f628ea03ac07700ea2e4a239c4f3196511c620d898e87e730f41438c38821740dc53b888e81b7185c297849b0dda081406d83cb08621ff408583f2848f1bb433584710796091a238c6ed0aee185c06d83cb09790dd660a8375184d11be3718a2688932cec2248b3c88db1204218c617086111ae85f89ea88d30b6416d8a5e88cb107c6444461902a2c0222bc6f1067e1156383870c88a742fc50b444988ae2cfa221c7570ea62d9221ac5350732003419186350e564842218c66b0d56218440682fd0aa910a61c58b550d090eae1d58a1a884b0ae438f4239873608e2070c75301c104a60ed8128807f0dec01f43258a720c92209c67d0cee1a0c00685ce880b14cc2fb417f8a5e05fa180c49b06010fe638a83f8872f05f41cb440386ee13f21f5c1fb131908ee241823a87d30d2c53143e5801631821efcac906d229c21d8c33f16350eae19f8a1687273f542ed427784420bbc13b437d9842326464f8c97195a0c44646435f8afa1bf427542398b6e172411c434796be0f2c5ab434185ca04ba19ac39b073a0952197c381107d0c761b4831c827b0db409e432582ae215a18fc37d22da0cbc14c431589361eda189c6d105310c461b587b108a90c2e236800c86130dbc1b58c8c86071a1c16042ff86d60dc45a1412f86e20f92028c051025d08e611c839d22f2003217dc66d0cde1fca175c86d089d0ba64bd8b2283130cf40c442e386720e1a162c44f08960ec486342c189424222155c2db05ca284a097c2d3025d08b61b383dc83ab1bec1bf925a82670e0409991d5001a08b2099c3810266040428d81d4854f1c5c3a742998d220034221429786da059c18e40f381e621e2146c33d0f261f32145c2e30ffe3be2143c49b01b61ff4138c53300ee371a113c37f02f21bec2bf84b3044e43d451981d50ac615a423480050b1e1472113c37f02f21bec25985950b2200141438569044e0c92135c7991001099e27f90dc84cb19ac03442058cd6081204ec52b0139097e8ae81b484bb0fd441881b509ee13d46ef425b821e3b2a12ac4730019092e7fe850307d106261b7852d0716095436941138a5a0bec19e824b02c2223c449875b0c1a0624089858c84ab151c377409d836a0c8404e425383ba1672128c2e5055a3b6a123c54d048d)))) (q (q (q (ReplayFast.packedGroup 6 0x49201ac1a503c1000e05c8003251607a401a833900fa1d5c2bd85830e5a1cbc3928753176e012c06c84d526ba21749b0808b02a606e42d88c3d18763f64329812c81b34a2c0f4833901b2043c25784e9021a08bc58f86530c264c446298d0d03e6488a087c33901b2054c94581e90af6160c0878c3d1876194c9888d7d037246dc2b589ff025b3c3c335803f0221043e56a8ad7159a2b2c9c48ace81b307a409a80630961012e03e872f000607a401a83390976129c91281c5089e44c4286850f025a054c0de804b05520cca001c0b901b206ec0ee81e70b26165401a807d0b061cbc3a98039143602dc1bc8a1b0072128c2278fd502b230f42448003021e060470c829d1d35043e70281811d41036603e80350672036408790e502a505661228ad681b305bc01a833900fa1d5c2c1872f0e4a1d4c08880d902b2131c58f855b188905be0cc8809006a0ce403e8757176e1cbc3928753006207ac0878c4302de286c1f98c4683d72edc19c80d902b2310c0b79359163d05be4ee8ad715962b3c301823681b32edc19c80d902a60e0c0b7419980fa31120bdca1f00b627a20acc53d227d054e10c8fa2829f299c0328ad4826b14f40f3910a80bf0a8402f410f8a7a442a086cad50c26299a01ac753006901260ee825b02f60b44151837501ee01243284035806a02e603e8757188502161488504806b00d4086872f0e4a00e42a681ab03ba06f435790710782054c0a783eb010900d6086807d0eae1cbc01c810f006a02e401a81e900fa0434396872f0072043c29a800f0b1e18d49799361072605641fe8442817307a4258928b0b06018c1ac80b904c204d40958475095e12ec069819902222c7c309815f06ee072468340b983d24a2c01c82ef0256049415e82b9056a02e413b40638b06489403181118a5e345a031d225045e1e7425784750a7a4a2c0f481050916184c0f581a503c2341a01ac75700fa0434396872f0e4a00e4087857b0b0600d42ca859303ce06dc1ac816514360b7405b8235022209bc12b806306f103565a4855b19fd018e2bd80310896107c20e855f200a311c58f8a1b089e0c2420883b30a2e0f541eb80630d2608c416782c506ca03544c9424585d60d52088c111263e049211ac3591faa09a4227840d048a131a088cdab1aba04446b44199846a2b5201ac75700fa0434397872500720b8c087819906b2095c130826f0452286c01a8653053e14421bcc4c719fe2d242ad8d0086a34014144844d0b66449a171c0390e4a1cbc396857b06a24d841c981b905c604921a8c72f007201f41a88fd5143647843298379037a159c2268c3a86f300e4397807d021a1d5c392810f03320d447ce91b705122a0a1a8c1ad007106662bd853d02e20d3c0cc82d705ee06e43308494821f0d4c1c180d90a7a079c08784a7045e194c77940b9817216cc8f2410f86a61e7423a81e706a2286c06c8383021e09bc130811d054a1f3c77843479b5e10ec6b743158cd630f2087c38301b23b34712810f1ba1010661f8c27182a30e461e8523034a0de201acea91baa3c1c75980350081091618a8cea838300e42bd8401072616a2086c10d035607742bd872f0e4a15dc01c417b9b9e388c0838e7c821b070403e872f007204341f3817b148e345c3098b52821b00e4397807d0b2a07a450d82dd06fa0d1c15782a1055a0914067810d10a21a6434b8f7282f71cbc01c83e702f508be67f8613169105ee01c872f00fa08bc0bd420191aa29120bdc365040209f415c812b148a27b451892fd034a1c540bd43e785ba0dd6765822f854208ba1aaca6701aa2b3a102c503040901260d581bd019e07dc02490928383070403e8c47105a07741ba8ede84b7373c12d8e22838301f40e081e9188e0d5496f8df71cc6044450d40d981b248dc648437d9eea37ec0888e64868f37b47ab81111cad0c2661c8c3d04c62a6a171d005080105be2bd853d02de1e720e4c1a507f207220e0c07d05c5036606c81c085c72c7c61382e3188d0bae55c837714cd0b8e1bb8ede853f30ec54d88090aad093e17580ce846b2b5c565824f159d083614f8f70838b12ec09a41c1a37a2cca0cfca39063a27da0cbc9e115d905b650c8b1d038e30b203ec1c50eae1cb43978725007201f40b6907107821abc0a9814f0572021689082ad03ee049203ed2f30296070463e82db00fa48946308653165e052c9128c610f3a12bc945847503ce184c6aa8ce91a6e35342b883690742105c21b8235101605143f582e3032d01f60a581c1165e07040f3853d00fa05c40cc819f069e198417b81ac80fb052c63e82db0f3a11d40f3853d0af610e41c1816f06720e243f087e51fe620ac03e83e719d101f67f984390b06016c6308809006230dc04286f10e721f0403e4085945e021465041c1a5e61e7423a81e7029614f42bd837d05b60704912928b095e0c240b885f10332067c0a2833908922c141f78b61068e2d741068b5688934a2c309837107121f843f1880d05fa3f2c22484b71a52351426e8d3c8893335c666886719890c2616d843906121d7c1d883ef8b4e1122184c309111a22547e587eb07120ce40cb8c7118be0fbc62941c185b607040b88199033e06e41a7866109e9070616d8439070605bc19c83890b7e1f8417e81c1206e2c720e0cb3125222cd20b7c197033e054c0dc84fb0a2a) (ReplayFast.packedGroup 6 0xe422782d91faa01142d140638ac60b6401c405f89b213dc64e8c528087345c0218cf4808b120c0a1404396a6007c684404180060774129884f0a1e06ac0e781d10a0e15ec01c82b9006e3c4c01ac4410cc500a616e8df2804b000c908850b0605007e1e584830aea14cc0af80dd04c608ec85887030685003e34880668013126c9bd80cb0c2e099c3f2400380124a2c0128003008a003c00f80911f521e7425784c508ea022c0a5853d03d2160c05c8613099e018c65d401fa5162b2c56681e90b06131c56a807d09d20d9456783cb05da13a45678ad70dda12a43ab8ad28013009400780450006160c004814b098e23240ee81ab21e204ca004c0292682000c014879d004a002402285830e5e1c943ab8bb7003e24cc01a82011876032458f84cf00b6194c6798d0d074239aa01ac6af01f1007e0228bb70eae1cbc01481e7004a000c2c180a121f60bdc2a28201022230ec00f9323099d007e5a58b4d169e15c400f4025801e011401281e9244a12ec2a9814e804b003c022802502962a6a014c00f008a2a6a012c757001e0114001857b0e5e1c942c78323004a2a6c29e879d03ce208c23a84b3188600a45228d1719e632ec683871506ee037410281c88053310c23a8035005206e4623808703222edc12384a5034a4bf41bb888d0fb6056413e811d024a0bdc12c82af011a0b2c042856b0cd6107c4c98284806b311c02082468053310c0df8bb700ba0b5417b87f7080e10ac9158e831436037461e4025808a1d5c0078003004a14f43ce81e7104611d42598545017100960258a66802732ec02f8d06801f05f402280030af6004c396872f0e4a2edc01281e9251600a401a84d50a6a003a01ad28b03d201145db87530e5e000c2c190a1008608bc08884b10ca62c7c3098d0d19e60e8401a848d1a0e12bc7c3404381b2000a014c757008a310a012c045176e1d4c39780130eae05f42c180250402026c08880d50ca603247168595016d007e20b866b0515004e0be8045000601a40f4928b094e2f8c25d80b300261434021846523461cbc2278351003e056c5db8fd5015200a408781250672054c12c810280d31d5c0be8045000601bc025872f0ea62edc03488090062026c05e8a1b05ba034465e805f1a11034661e848904c902f65a88b5313da2d2c1438b468137344c2f38b4e80d301145db87530e5e000c0be804b00de16542c9844b0946113c8028fd5088e286c6218b1f187a122402f847300d1017e2a78ff50179012e0ee8809003901160018045009603440f4805f021a1e7404d81270e5e059401c410d8ea62bfc3098a7080bf1d4c001804b011603440f48757008a2bfc39787250b0a00e2009c1bd00be159c0098c8881a30344022875318fd03463a98003008a012c0688613165d03461a581e900de06ac03e836507161f943ad906b0305025e9a68a1880971d4c3ab80450b06012c29e81e7012e00e423480d118c22cbc02d8c7e81a3208c5978a2b186e278463540978a8a012e0128757008a00e404b853f0095025e57e8d5919ce4d345b2404b808a16f457f402583ba000c00e90fb001a1cb4392802523b901163ab8045009600e463d82db0b69017e0de85671a3e006464440458006011402f808b8f3a04841e0405f808a06ac02580030e5e1c943da80d91f460d4c0e040458096000c2bd872f0e4a1d5c01c810d0a7a1e740f38545008a0bdc9058097011a0bfc02f811d03f6401415182a5066a3f44045404585fe034439a80450706034417f8045025a06e402e8165842206b20acc71506c504b60b281bd032204b409281f70422087404380a1011a0b2c26584230ad504b680282b3081101167b08e59025a0a7414a81af1e563d040229248821b012c3ab803901a21c943968735000615ec08681bb09f616d4012c0430af6007429d90fb101216641ff83fb0c6a056c8db802909b6009428085bb0b861ed437f412d9b5239647b0856b052a40147a0410d80961d5c01c80d1021a47742da410d80961d5c01c80d103ba16d2068c2ab05b22972045cd7b0ad5021e02181f70422021c046895c810f3f54982844c80bb05c41a7819a8097000c2bd805d021a1e749a0804b2516184c04d8091010e13140938631160a0cec39787250072084409281fb200a3f442b583471ada0a6c6d6404b821a017400185830eae00e4025808b01a2016c0bd8c5d068230aa068c9e9164e2c8c1748b2b16c615c499d408b8f3a11d40f38583014243ec0c5808b00b60dc4068834916e903461c487e105fa4a44615408b881603441b5808a81a32cfc59e8b4101a22c0a025c0390eae1cbc086879d08ea079c29e805d006212cc0258371025a4a4444a87eb14b21204513412d82da30ca025c9e916422c940258b2a81174a4444a87eb0b4e4a644fa404b85b211b2007c1ff001e012c045410d80ba043401c87570c260fa409681358b4e2caa096c6131639043e94581e9000612ec898844f097a06f47ea824f003e48641368124821b017439787250eae00e42b283ba80bb151439a81ab0006017439787250f6a03641a9867f038103660d581dd147a06f40b9821280bb0774001801d21ce1cbc39285610071008610781e2803b06ac00e802314a900760d58a55003a004c010805d0581012e09385b3009502f624481ee8173122c5a9407d83a6048428e404b817a)) (q (ReplayFast.packedGroup 6 0x3d4045408d893a2d6a045c5b704a902261d286dd09c1021e0918c3c810b11ec084408186d2296203fc36f022501f6217821880eb19fc0a9406989e60c12025c6e70095019e2e6823880c70d3c115405f893609c2028c101001a4482025c3bd09e101261a58d8680870dc40214033a3de134c7d38032808b06540e1819280871f8413c8ff305fa15242a3926c80830da4028865a807b3a7c7b284df1ed100e62e8851901e500c603b817e80530b641ee4013806e3c4a007c49b00ee20ac3fe875b02fe0c02003c35302a6033a001c00f0026000c00392291536119c61d8b1f072e3112007c03900261c5c00192290af6003c903853505c207fc0db87310802401485f801f86a619fc067400f801e004c0038467000648a42c183e0801f007c0188003000e004c01c800f008200f42338583008616b43d087d1005207a492a80e10cd2016c62989df18d1010600180070026119c01c800f007a03a459589e916420ba45b1865303d249542468f8f1f160efc7ca403d88ce317416d803c801f004c003846726d219cc511852709a227a45148a21143a28641e5800f08a500c600f80390026001c233858325163ebc014ca2705b600f44f4805b1451007e01c8013000e000c02082d908ce48a42c1801f007a0324014804306d216b43d08ff30f0a1f8401884f7070d010e02d8c3480532cac59680091641007e16c867300520324021801f06d216b43d08ff30fa21f84273834b070d007e61a8c2d003e30a2021c67300522cb45938b2516420ba4299857100ee081a014c1050052317a020c0030a76165c23a938500720b64009800708ce160c01e804100b631a406b8c34808300e400380032452004c23382d9007a032427e92b51ccd00f65918c5f01de30aa01ac69126b500a66248b23143e2a7c00f8c56804b09fc2d7401d8a6209ac7e440138006001c00e80130f8a49540f4871d0b3a11d401c8c7f2516317c0128d0d1a6235446a2831119bd00969458c5f0ae2314c63d8c69074219ac32983cb1005004e0098a29003b004c0038003003a00e491480250f8a184c5978b1f09fa04d458e40258b0605ea00ec003109e07740d5850f039e03c4001884f0a76001c29a80131456286c50f8a230356077450c8a1d0a964a42009c0032452009462280251536009400380030af6004c5db80c9003a481c1c981b7037639049b087310e4e39dc2008293200a395200ec3970b060074494884f0a7600a461c401d820a2d3442781dd0a7600749998cee80532edc0648077074237048508e6c804b00945548025000600e416c80290b5500c603b811a8053041442781dd0a7600747f58dd6804b009401c803d1555009601c82d90696001c001858309ca0e443f38785004a018c5974025820a094c42781dd08ea143c3288fc501a60ae403f40139876001e0019229000d003e2bc81670de23fbc8814007800613fc00380131435001e00989db002628a400980250e2e017c51184d10052003c0018fc1000e025c4f789f3097e15d41e580a708d5001e1a5871700be00e40018fc109721e8c3328fed0a1a113c36c905710da0d940a1818f08520e2c4b885030fca1d6c00383ed143900a640980258026009401c802900620b6c0cf834b0b2100c663d89f5269a28da014c03900063f0425c86652172113c25e8a2b10da111c2b1819e804b004c001857b04a6213c0ee81ab0972141c28781d11f8a009401a82b9055a00e416d80c6804b297c52e834b0b3e2842009c013153600a40018fc1002600943018695008203a4018804300ce2a8417280dd00924b1c56340438d2a3f7427e92b51eed010601480031f82004c012860300720b9403480410086012c0228abe8087010c5354069807200a417280030af6094c42781dd0356141c28781d1006a3f1415c82ad018d019e56c85a51575012e17281c701ba0f7c4c48ac88083010456c40498112185c17283cb01ba1c4433485a526b62ab2021ca71086229ba020cae1038e29a2014c03905b200940148013006201045758ac513c229b2020c003008500c6012800d0072000c2bd8253109e06ac02582270a0e19fc1a98035009100a60098003004a00e416c802900620104022c2d9025e065a020cac70ad22b22018ca6f14e21504532402984a6077425c8afd0b362bea012c0030af60092009c0030af6004c012c4a1083648442ce8507036e198c0184013804a01045db82dd0052011403b8b1f0026007c61e404580060112014c003109e143c0d581dd03a2073c0258041004a019c03b8bb7055a00a2033c003008201167e08c3880830114020802500122cb400482e5063a30d2004c0770a620d2c00440458082009417280031f82011202fc0030af642e49038535036e06ec200843f09d90116590831d185101060128003109e143c0d581dd03a209440e7402580063f040208025008a017c6788b4f001e341400f8d12801f000c007405f808a01040018fc118a201dc63d803905b20204595404580060094021c5c10f450096020802518fa0104012809b007231ec16c8a010a822d02012c003004a3f040228043008a000c7e084b9217231fc1a586650072113c25e82d91faa093c0ca82f106b101160228c45000612e485c8fc10cca00e42278871097a3f543998125225e0bc4864807508ed01160018fc10972009402f80630cca) (ReplayFast.packedGroup 6 0x31ec2bf8c43154e14b44aa89510146121c595858d02f220c441a879b101a20ac06982c30a4a117c22e8095045231441e483cd08324b24342820b075a31ba011cc430a8a2cac0138c7d18660da438b8c7b1482289c01185091842168463340238a8a2cac61981a506e6440c1ed8ff318de20c433c834d0045009e6198715034a310c101832d106215bc2b68c5d18de009c553876f18f5009e00689530e32269c513834d18a1008e62889a718b9006e0f2800318ee01942a28b28802705841a28032801b24dc006895b006a004c4a7843500da2392009c00d129e00d41cc853500f24a0a006c03507323c64461895b001a006c0158027004600dc5208013048600b201bc0451151004e4ad834b002602a45208037009220bc2b7893e809300d44ad80ad07c6061a009c0450b06256c2e285b7115a02a452088eb24ce076c0338012808b24bc4ad80450db201241a5852b160e256c024864111ca499c4b14049806a0e6478c88c2808b00d41cc8f19118600d41cc84f1028a07c44ad834b12760d3403b9042806f00d4053800c806b00340228035095a01a201ac037008a160c0248035001a01644eb89a1131622ec4ea805b05ca26fc07784a10f3a237202cc037008a160c0068059133e25e4376805b25ca264446584a10f39016601b80450b0601240068059130e22b44c2805b05ca25f450084a10f3a231a02cc037008a012402c83f50fc2020402e406d80b624fa02cc583001a22e497e805b112622cc0a684a10b5a1e7444c4037806e006c0158027004600b2022c037006a011447c88ed11e623ac47d81df11e9011601a8963008a265c4bc9239133101160248035001a0e641b8806d00b23efc022808b116a0d044c1408b876a24ba02cc03700b2032a036c00d073a0e6c23a830b047e46b434382b10eb23d8c05b805c80b3026c196897912fe02cc16388310cd202f41ab4049815200dc01a804903d20794065805901361624418806d130e2904475406d85fa01b447c88ed252223ea036ca4107ea275a024c00d073a1e2405480350b8a16dc19d80138eb2199c00d802b004e008c02e8da1002501164e98985139a0c3c4ea40378d5e1c940d5800d0afa0e7426b8663006e0764001801b00ba16dc80e818f118624dc4a7895b0092251a01bc1ab037a151411140358b9a024400192670e2e00d43a885cd00ba02dc0368045011603b4069803711f223b447988eb11d214ac2b6822c806f017405b8037258e261c4c288ad12ca0cfc09e406d8b9a26644c188f5018a4b1a022c0350ea2017405b80230056009c00d8da10e2e0114006857d09ae0e7415b40458e5e031a01bc05d016e008c0158027003636844cf899d12f222bc295805704be127401b89692056376a01ac717001a15f426b839d0ad60e6401a8fbf0d1e017405b8045036e3b6a022c00d0b9a1a4414c808a806b1734048800324ce032c00d85c90056173401385b7004600d40368413066a045402e8da1055a40740224035801a27244c388f9133e029401a897480db000c93380cb001a006c01580270046034444d88ed11ee23ac04680b3107a1fac036803511cd03460019267019614ac04d8717001a15f426b839d0ad6068c2e68691011608fc3b380d308ea0d943408586819703ac4e740c581a6022a05ec0d3066902de0f682dd05b622ba059c09b0b1501a6343823e80bb2f1402e8bb300d2151458580ff018a2eda02ec0690a8a2c2c02e8bc701fe1bec5db8bb5034a0da45e28a41140601ac2848bc306b62ef2034cbb701fe2a142968bc5176a4d34216806917660d9c0b486f106520a343f287e908522efc0a2882b0eb6183436c88470d9e134c2c683ed177101a6585805d178e03fc3718069178609347cf40b183b602ca036c36703e901a6585863b1405017605b8069017a01b45df80ff14062f148b98bb3176e010c1b8876f059a2a145b4853902aa0172034c0b100d102f60588b0b01fe29045e240b980860e2a05bcb0b016302dc0ed80b0816f02dc0d5806d177e2a140ec900c8143199405040b781fe14b40368bbf176e2f1437680b706ca0dac1b78a071222243c5e481790f4a1e6c5ed80fd01ee121c2c6883510561ff43ad868500621b6405c40b7978a2edc1a586ed01fe1a8413983a9071e1a1436c80b7176902e61d38bd6816f01b45df80ff105e0c3c2b786a514062eec5e18499090e1a6c1938c4a80ff14b403f83d9236102ce09480e480db03fc290856d0b1220c417e8bb7176a4a445e2406981fe2c2c02b8bc480a7121c296868916d5007e3f087e9101a18349174007803e001a025c06d1881006663f8043165900560ab84ef0e621c9c396800300961fb426a81710a7202cc1a78053033a1b943a683250036006400a808f036e100405c85cf0c8a108426486c300d20bdc16b8f6680a7055c277853923321fb419280bd0b761cb4398857d0aba15ec00a83850512132405b80531b6d02f60b880b3069e055c02587ed0c5e006427786e50036173c2be855d0af614e48cc83250e5a1cc41c284c9017a191c36182f705ae36c205ed243016e186c6dc40b98b760d7c21340b79ace358a059c53902ae1ab2016c8e311ca00b2055c15f05ce0682054c3990d1e0032053c4ab24f5028624f8470807702ac01d818d076d026e2b7821e811b124c04640979f3e1d741254091801a))) (q (q (ReplayFast.packedGroup 6 0x76c02b817912da419c3de85d106ca034c635838b0652007c6398485000e008a009c02d145615144ed8013142e0dfc0bc80af00ae11bc02e871705b600146c3872d1446211c03240139432015c295816106ce1bc4146816908520ca40a287e10fca1fa436c8a23108e1f54415875b0c1a287418b81390c2a004a016c057005a01642a2803d250e02e2016c05703121dbc584803d1432304c0bc802d20cd016602b8b091531015e1a580570356151403a8059007e276a02cc0570a8a0d2c02c8aab15320dac3508a5900b9016602b854500ea05e42e9824080af00f41a4833f0a56009c02b8a4100c601d41d58b6d00ba10cc609802905b206942b6844500d63074612802302aa0162031c03d1482015c1a5833900c601e40428a9913b6017404085550086057403640859ac2205402e8085144628ac0ef8a18810b14ac16c8029088a15b4639407986920ce4295824113f201746b080290ada2de2031c03d00ae0d241a5836506d22a640318b6e80db26a41dc40658a5600d44ed83e31439014e01385450006439402d835300ea0e0440c4031804e1514003803121ca016c03a8365070231fc5558a2b184a14ac3bd842901f60a3436c813718a900c60038545037601748208c7f14560ee404787e90c1a0d3433c83e518a9005e00b9041188d005e6228007184e151454d852d143606ac3768055182a05e43d2837b03ae30f406980f7090e014c3458669106a20ac3fe875b0062189c3848339044a183c11082f110d609d400b82c880ab042c8fc8537187100c636c85451536286c0d590e30f4a06ec61e8847090e30e40188c44806f1c548fd883105fa021481b8c3d006e3052008c3cf00210146290852d154501262eb8022807b017458e804914c601445978b2d163e00f40b8800316524a44449860d0a82009c16c8fa713d201e459340518e2e00f485e804914c62c7c02e8023165a0b6c01e8003165214ac028883d0fd60e441a4846080a3009c7d391fb036a2c9c591806913d1012658f805d007a05f4024883d0fd6014459790f700460b6c27e839080a32c7c58e92870e2a0142024c00316522c7c2968fa70b12163459385470ade2c8c0248b2f250e014640b8b2c809311d401e80031652009c2bf87170df601b4590834d017611fc4f480231fb62c9201ec003165215cc58d805114c614b458f833d03122cbc0248055008e1f843f287e9051a0ca4415875b0c1a051459385890016150c01e8b2c80a3017458d80031652009c58f8051009201949798069134e1b644f48b2105b214a422b8b2c80cb000c5948b271f4e20f43f58055963e2c6c58e8169165901465978b1f163a2cb41d88b08809301745918049163e000c594856f00460b6c2488b2d0a560ec42c3883d0fd6011c1c44049963e2cb41d88003165214ac8fa8717164615bc013875107ee011c02880290e6627a436c851f23b2050201ec40516410086024803c800f009c00681ab222a04a42eb81db0656090c2c081bd006601942878179039a026c26180070802030417982bb0e4a1c9c02a83c30c69001e05f805d03fe01d41a980070d7a008204dc027001a076c0d581bd0066073417981308107000c0418c4081230cb42b6856f07ea342c67e8831134e0d34678408f85b20e42006c00d01610236006817481170034197407f801a156203cc00d011d01b6006896080d3003438c4067801a4d42032c00d259d016e006817680b3003421e4051801a197a026c00d078d012602682150092137c10b404d851e0a541e2404982d6392a022c027015e06c40284033801a0cac0d992ce804f009c499402d86ca1ada015c52b06e208f2013c027125600b44af836b0056238c1969087008615b4492894507160ce401988c11ac2015c4ac4033925600b44af802b11c621bc4ac402b806615140154033804e24ac016895f06d60e2c3508958805b24ac019804511c600b42a2892511820d9c19e838a808b00cc495802700ba02044538a4112b100ce495803311c60da40224033a08200ca022c00d004e1fa43068fa7128a1f847f9892b0066069407182810cb61144460815d124a15bc9798f190df624f41d784c0806f05e42e84033925600dc019802712be008c47183b5065a09742488485092e15b4453893d128224e44d58944806f24ac019802712be008c2a2871506d62304296895906961fec3584035849a06d2019c023125600cc4ac8027006a238c0168545124a19fc1b3809d05da229a01ac0270a56290402b8369114e0274320825f067223046b08924806724ac4ac80230e2e009c4a2803311c600b42a2842f04662492019c0270b9616e45208369014a229c492809d06720c7a016c6fb03f207f41bf8179066d00ae4ac834b1181009e001894a8047008c0018c748047310c0118aa7005631f40138b2b035600b4513803f03123082016cc7b005631f40138b2b1886008c553807f18421e946338487061e30ca015c023154e310c63d802d144e00ac5958641186500ae0168a271886008c5538c7b069614b42b981ab0246319c243858d106220d43ea882b0eb600ac610816107463ec426986f123f21b3c06f81450db201c462885d5108e31bc268881f079a187c4248ffb2066086c18c831b06ce0132015c1ab0246319c1c0802d144e008c38b802a805b31ec52082ed165500ae37d82a70cd2) (ReplayFast.packedGroup 6 0x40018c410a8a2a94006834b18ed003e000800318820afc63c400d801a41040008003188230c463c8b0918ed00360008003188215140119069183e020c0038a2505ca00346188367070e1f943ad800e801b00040018c31000600048348c1f0002000c6208545000e289401182e5061a0d9c0088c77259a0032009c0c900b900461a98e85020e398a007c0030002151455284d318ed00361c08c78800f003400180010a8a03c43de81790106076c0ae8aa50bae001c1218c5b18da31946f584c3189e0e8400e806f00f604ac17a8b7a801b01740118003000231040ed854518620bb48e590e518f20d9460f8083101d00060098c27002a00f402e8c45001a30fc0078c4705da004c6138015007a0174622800d187e003c62387171f4e20dc6fa883d0f0e20d43fe882b106220342b685451536286c0088c3b002e30f424390410702008c16e809700be2dc461c80190002007c0698117052a376c33480e70ece1d3c03e83530e5e1bd4183820c803f1c5c1c080190a8a06ac013879b100e146c0bc813f0e9201f41a983310e5e1cb4067808d04120c4a000c0230a8a06ac2c08027000215ac20a841f003e116422e86ab0792034c307879b011a143c04c83b3081d007e0118a9b188a19a40738767182a01f41a9872f0d9e1a5c7a6401983561604802856b0a2a144c212879a802f0054275803c8023004c6138c45002a00f402e800d187e003c62381ab010e004c6138015007a0174622800d187e003c6238fa7106620142b684171df2010a007cfa710663f2c41882fd106a15b40098545153624c449a86ed0e2a42b43e4873706ca30548e587a502f2286c61e879b090e19b433780d3001e30ec0648093011202d40d381a906ba295c36d83d0801f20c417e802f0046121c38a88331f9620342b684d10a5624c449a85730cca003c61c80cd096a0e7c22584e309c210540a481470db61b74410845b05f606a4008400f906a1ff4418880d00ee06141e5847907e100360098015007a31142958c27004e000c0078007001a008c1b282ed188e00dc8568c3b1126054401c860d00961a2a007c4d50026005401e8c2700ba151454d81ab0b0231142958a1b002e311c38b856b082a00642c48833106a2014820800f00463be461d401989aa004c0d58017188e1c5c50d8545153615bc61d8609187a121c3458835001f009c820808b00461cb4007869b1871005e0098a1b0a8a2a6c0d5871500aa305400c856f1876005c87187a5004606ec61e800b01b630e200cc7150dda004c295858910620bf400b87a50e6e0c5401140158026309c6228015188e290450d801906ca0dcc60a86fb0e2e0fdc3a7801f0cd20f4c61e4019802631145208a1b184e0054623852b0a1230f400f801918764bdc4188ff3220643dc60a401f8026311400a8c470a56008c12f86191829006604f851706b500560d280130dda4bf41bb80ab11262a6c3068a411436210412e8509012219e40698c3d1f9a30ea009c01f007a004c02e801900460b6c00a8c7104f630d200ac05d0032008c16d801f007a004c0138c3506d2069418e806b052e2aa45148c231e320554034801525f2207200cc027003200a43988066805300a400c87510e2e4814013857f0026007c01e8c3500ba13e4026888726b601fc2868c2303fe01045bf82f1024a06b432481b70801006600f803d002600a461a81a50056017400c8c7f071a0e2c231832d0806421c169833905f215bc3ed8c2316fe317c0ac82210cca09f483d81ff088d00a600f803d002600a463f8c71247230d2014c01f007a004c3a88c71186a02948298c22803f007c19c8028803f007c2a2802900ea17f412040298a8a00a40288013005a28a401a80232082007a016c2ed003d00a600f82ed00261514554852d003e1cd40138a290702016c01481790f3600b419c80350062008a016c0fd02f228a455481d513520aa45bf824100760b7c1ca4029802628a400f81ab024631a424380270702016c0dd8003186a1514611807506a60d9c7b78dfd0999007e0098c7f003e004c2a28aa8803f06ac009852d0312007c2b78c3518460dac02e8029007e28a200fc189002600b400f8179184500b62968013186a317c638836b00ba15b41ee802905b60124514401f8026009c00f853718a630d41b5805d005a28a41a6832114b100b60d5802c803f06ac013801f005b076c01981bc803f004c62f81890a5a004c0278c35184628a41b5871500ba092452c802916fe1f843f485490fb218340ac83611f3e09f417c802306f60bc4022930c8027015c2958013006a008c00f8047007a46343b7934d005a304a023c0570a56004c01a802300ba0b646c383910fd218341a686790d16121c0238c2d185e30a40508c2a808f004c02b805d05b214ac6c3803500462c24820803118e5007e00f85451532007c2a2801300ae2c24555852b006a010e8208022803f015c2958013006a008c01e918d0056007c1c58a97008643dc555401f807a015c295918d002600d4011801f0db24bcc015838b0652010c60e90f718e500ae01e8371008d007e01e80570a56004c01a80230056007c023c369008e00b687b8c36803f14ac23e401380ae004c01e8a4114320da46f281a50652276c24792f51445004e009802d00ae007c02982ed184a30dc1198c7280a7076c0038052803f)) (q (ReplayFast.packedGroup 4 0x31dc0038aa5269a30c2003c001000631dc003802318820014594875f144a0b94618812f0aa20a0c0b18c78800f00040018c4118ee00240038aa5069600040018005165231046f28c3080130004001800526922ca2003c0090fc20bf40008003000e307c87b8001000631dc63c90ad186100260008003000a2ca4620805d003630c40408a24800f00040018c41000a2ca40b380070fc23fcc1408c30800f00040018c77000a2ca4620836d027500160018001001a29d400680d30002000c6208545154a001c512800f00460b942448c3100c231e402e871718ee14cc1a5800926f6313c3f087e7101a1e1408b801318b600440dd81cb0016006404a8c6d08aa1b6400a80e7000a0ac439781251faa008200ac001000631dc007802318821514552834b000e28949bd87e51056003406987e1101a0b94618806118f21c5c24480110396025496486110012313c3f38785022e004c62d81bb001631b429984550db61b7402e80190186046403880730eb625344a48c1f06a60d9c1d18f4b028e0092008c0030002001c5128c41001e008c1728545154a31dc1a5937b0fca1d6c618806118f206ac4b681bd023e307a007d0410002000c62085450022307c0418c7906de30c438a800e802300040018c410a8a2a9463b834b0dc631e45848c30801b) (ReplayFast.packedGroup 0 0x2000c0028b291882))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29571 : (runProg 6 (evenMask 217) (s29571,get4 s29571 0) p29571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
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
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u26 26),Z4798,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1877,(R Z5490 u86 86),Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z6868 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z165,Z3864,Z165,Z165⟩,⟨(R Z1063 u23 23),Z4948,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2055,(R (R Z5653 u93 93) u96 96),Z2055,Z2055⟩,⟨(R u87 Z2820 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4294,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1279 u26 26),(R (R Z5195 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2223 43),(R Z5767 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3056,(R (R Z7382 u16 16) u64 64),Z3056,Z3056⟩⟩,⟨⟨Z579,(R Z4534 u93 93),Z579,Z579⟩,⟨(R u87 Z1618 87),(R (R Z5351 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,(R Z7807 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z967 87),(R (R Z4831 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1930 109),(R (R Z5594 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2652,(R (R Z6920 u16 16) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z187,(R Z3990 u86 86),Z187,Z187⟩,⟨(R u87 Z1176 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2077,Z5692,Z2077,Z2077⟩,⟨Z2850,Z7279,Z2850,Z2850⟩⟩,⟨⟨Z386,(R (R Z4360 u86 86) u124 124),Z386,Z386⟩,⟨Z1389,(R (R Z5238 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u43 Z2243 43),(R Z5793 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3185 126),Z7415,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z617,(R Z4588 u96 96),Z617,Z617⟩,⟨Z1742,Z5392,Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z6436,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,(R Z4862 u96 96),Z1002,Z1002⟩,⟨Z1972,(R (R (R Z5612 u26 26) u90 90) u96 96),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4070 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1192 87),(R Z5006 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2093,(R Z5720 u93 93),Z2093,Z2093⟩,⟨Z2884,(R Z7327 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4442 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,(R Z5264 u93 93),Z1421,Z1421⟩,⟨(R Z2294 u124 124),Z5834,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3238,Z7570,Z3238,Z3238⟩⟩,⟨⟨(R Z746 u16 16),Z4656,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1026,(R Z4922 u86 86),Z1026,Z1026⟩,⟨Z2022,(R (R Z5631 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u126 Z2771 126),(R (R Z6981 u64 64) u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z318,(R Z4196 u86 86),Z318,Z318⟩,⟨Z1219,Z5028,Z1219,Z1219⟩,⟨Z2176,(R Z5742 u93 93),Z2176,Z2176⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7355 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4467 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1489 u30 30),(R Z5300 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7663,Z3320,Z3320⟩⟩,⟨⟨Z810,Z4744,Z810,Z810⟩,⟨Z1838,(R (R (R Z5461 u86 86) u93 93) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,(R (R Z4803 u86 86) u96 96),Z925,Z925⟩,⟨Z1884,(R Z5498 u86 86),Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z173,Z3880,Z173,Z173⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z4955 u86 86) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2059,(R Z5658 u93 93),Z2059,Z2059⟩,⟨Z2827,Z7158,Z2827,Z2827⟩⟩,⟨⟨Z356,(R (R (R Z4319 u26 26) u86 86) u90 90),Z356,Z356⟩,⟨(R Z1304 u90 90),(R Z5205 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),(R Z5773 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3073 u64 64),(R Z7389 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4550 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5365 u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6302,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3413,(R Z7822 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R (R (R Z4835 u26 26) u90 90) u124 124),Z989,Z989⟩,⟨Z1943,(R (R (R Z5599 u26 26) u90 90) u93 93),Z1943,Z1943⟩,⟨Z2673,(R (R Z6926 u16 16) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z191,(R (R Z4000 u26 26) u90 90),Z191,Z191⟩,⟨(R u87 Z1180 87),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2081,(R Z5699 u124 124),Z2081,Z2081⟩,⟨(R Z2864 u64 64),(R Z7303 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z399,(R (R (R Z4425 u26 26) u90 90) u93 93),Z399,Z399⟩,⟨Z1394,(R (R Z5242 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u43 Z2247 43),(R Z5799 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7424,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4602,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1754,Z5403,Z1754,Z1754⟩,⟨(R u49 Z2497 49),Z6462,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,Z4870,Z1006,Z1006⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5617 u26 26) u90 90),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),(R Z6963 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z263,(R Z4082 u96 96),Z263,Z263⟩,⟨(R u87 Z1196 87),(R Z5011 u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2097,(R Z5726 u93 93),Z2097,Z2097⟩,⟨Z2890,(R Z7332 u16 16),Z2890,Z2890⟩⟩,⟨⟨Z474,(R (R Z4449 u26 26) u90 90),Z474,Z474⟩,⟨Z1431,(R Z5269 u96 96),Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z5843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3260,(R Z7577 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z750,(R Z4684 u124 124),Z750,Z750⟩,⟨Z1784,(R (R Z5443 u86 86) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6764 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,Z4928,Z1030,Z1030⟩,⟨Z2041,(R (R (R Z5635 u26 26) u90 90) u124 124),Z2041,Z2041⟩,⟨Z2787,(R Z7012 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z330,Z4208,Z330,Z330⟩,⟨(R Z1223 u23 23),Z5036,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2201,(R (R Z5751 u93 93) u124 124),Z2201,Z2201⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7359 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z533,(R Z4476 u96 96),Z533,Z533⟩,⟨Z1575,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R Z6054 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3326,Z7683,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4771 u26 26) u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1850,(R Z5475 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6808,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R Z4809 u86 86),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1888,(R (R Z5507 u86 86) u124 124),Z1888,Z1888⟩,⟨Z2633,(R Z6898 u70 70),Z2633,Z2633⟩⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,⟨Z1101,(R Z4962 u86 86),Z1101,Z1101⟩,⟨Z2063,(R Z5671 u96 96),Z2063,Z2063⟩,⟨(R u87 Z2833 87),(R Z7175 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z366,(R (R Z4328 u86 86) u93 93),Z366,Z366⟩,⟨Z1362,(R Z5213 u86 86),Z1362,Z1362⟩,⟨(R u107 Z2232 107),(R Z5782 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3078 u64 64),(R Z7393 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z605,(R Z4560 u96 96),Z605,Z605⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5372 u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2479,Z6402,Z2479,Z2479⟩,⟨Z3432,(R Z7839 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R (R Z4849 u93 93) u96 96),Z993,Z993⟩,⟨Z1956,(R (R (R Z5603 u26 26) u90 90) u93 93),Z1956,Z1956⟩,⟨(R Z2679 u124 124),(R (R Z6930 u16 16) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1184 87),Z4993,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2085,(R (R Z5709 u93 93) u96 96),Z2085,Z2085⟩,⟨Z2871,(R Z7308 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z403 u70 70),(R (R (R Z4429 u26 26) u90 90) u96 96),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1408,(R Z5247 u93 93),Z1408,Z1408⟩,⟨(R u43 Z2251 43),(R Z5804 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7433 u64 64),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4612 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,Z5414,Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z6492 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨Z1017,Z4879,Z1017,Z1017⟩,⟨Z1996,(R (R Z5621 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2746,(R Z6968 u70 70),Z2746,Z2746⟩⟩,⟨⟨(R Z272 u14 14),Z4098,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1201,(R Z5015 u96 96),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5732 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7337 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4453 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R Z5274 u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2309 45),(R Z5857 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3292 126),Z7614,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z773,Z4708,Z773,Z773⟩,⟨Z1807,(R Z5450 u86 86),Z1807,Z1807⟩,⟨Z2522,(R Z6771 u16 16),Z2522,Z2522⟩,Z3557⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,⟨Z1035,Z4936,Z1035,Z1035⟩,⟨Z2047,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2047,Z2047⟩,⟨(R Z2809 u23 23),(R Z7024 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z334 87),Z4224,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1234 87),Z5043,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2206 u110 110),(R Z5757 u96 96),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3009 43),(R Z7372 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4494,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1582,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6088 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7744,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4776,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z5480 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6824,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z958 u23 23),(R (R (R Z4827 u26 26) u90 90) u93 93),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 Z1904 45),(R (R Z5590 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2646,(R Z6911 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z183,Z3976,Z183,Z183⟩,⟨Z1108,(R (R (R Z4980 u26 26) u90 90) u93 93),Z1108,Z1108⟩,⟨Z2067,(R Z5684 u124 124),Z2067,Z2067⟩,⟨Z2843,(R (R Z7187 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z378 u16 16),(R Z4342 u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1384,(R Z5221 u86 86),Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z5789,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7399,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z613,(R Z4572 u96 96),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5378 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u110 110),Z6422,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R (R Z4856 u93 93) u124 124),Z998,Z998⟩,⟨Z1965,(R (R (R Z5608 u26 26) u90 90) u96 96),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z6936 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4040 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1188 87),(R (R Z5002 u93 93) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2089,(R (R Z5713 u93 93) u96 96),Z2089,Z2089⟩,⟨Z2879,(R Z7320 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4434 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5258 u93 93) u96 96),Z1413,Z1413⟩,⟨(R u107 Z2272 107),Z5818,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3234 u64 64),Z7483,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4632,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1774,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z6688 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z4890,Z1021,Z1021⟩,⟨Z2017,(R (R Z5626 u26 26) u90 90),Z2017,Z2017⟩,⟨(R Z2758 u62 62),(R Z6974 u70 70),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z305,(R Z4112 u124 124),Z305,Z305⟩,⟨Z1215,Z5022,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5737 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7341 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),Z5284,(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5870 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7647,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4736 u86 86),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1827 107),(R (R Z5456 u86 86) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6779,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨Z1039,Z4943,Z1039,Z1039⟩,⟨Z2051,(R (R Z5646 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2816,(R Z7053 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z341,(R Z4244 u124 124),Z341,Z341⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R Z5762 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7377 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4516 u93 93) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,(R (R Z5346 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6254 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R Z7767 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4786 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R Z5484 u86 86),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R (R (R Z4800 u26 26) u86 86) u90 90),Z906,Z906⟩,⟨Z1878,(R (R Z5491 u86 86) u124 124),Z1878,Z1878⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z166,Z3866,Z166,Z166⟩,⟨(R Z1064 u23 23),Z4951,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2056,(R Z5654 u93 93),Z2056,Z2056⟩,⟨Z2821,Z7113,Z2821,Z2821⟩⟩,⟨⟨Z348,Z4296,Z348,Z348⟩,⟨Z1296,(R Z5197 u93 93),Z1296,Z1296⟩,⟨(R u43 Z2224 43),(R Z5768 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3061,(R Z7383 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R Z586 u16 16),(R Z4536 u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5352 u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2435,(R (R Z6291 u16 16) u64 64),Z2435,Z2435⟩,⟨Z3392,(R Z7816 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z4832 u26 26) u90 90),Z970,Z970⟩,⟨(R u109 Z1931 109),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R (R Z6922 u16 16) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z188,(R Z3991 u86 86),Z188,Z188⟩,⟨(R u87 Z1177 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2078,Z5693,Z2078,Z2078⟩,⟨Z2853,(R Z7293 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z389,(R Z4368 u86 86),Z389,Z389⟩,⟨Z1390,(R (R Z5239 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u43 Z2244 43),Z5796,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3186 126),Z7419,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨Z1744,Z5393,Z1744,Z1744⟩,⟨(R u49 Z2492 49),Z6438,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z4864 u96 96),Z1003,Z1003⟩,⟨Z1975,(R (R (R Z5613 u26 26) u90 90) u96 96),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z6953 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z250,(R (R Z4072 u26 26) u90 90),Z250,Z250⟩,⟨(R u87 Z1193 87),(R Z5007 u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2094,(R Z5721 u93 93),Z2094,Z2094⟩,⟨Z2887,(R Z7328 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z455,(R (R Z4444 u26 26) u90 90),Z455,Z455⟩,⟨Z1422,(R (R Z5265 u93 93) u124 124),Z1422,Z1422⟩,⟨(R u45 Z2298 45),Z5839,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,Z7571,Z3242,Z3242⟩⟩,⟨⟨(R Z747 u16 16),Z4670,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z6742,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,(R (R Z4924 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2023,(R (R Z5632 u26 26) u90 90),Z2023,Z2023⟩,⟨Z2772,(R Z6993 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4202 u26 26) u90 90),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1220,Z5032,Z1220,Z1220⟩,⟨Z2177,(R Z5743 u93 93),Z2177,Z2177⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7356 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4468 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1490 u30 30),(R Z5307 u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),(R Z6044 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3322,(R Z7666 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z812,Z4745,Z812,Z812⟩,⟨Z1841,(R (R Z5463 u86 86) u93 93),Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z6794,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4804 u86 86),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1885,(R Z5502 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z174,Z3881,Z174,Z174⟩,⟨Z1096,(R Z4957 u86 86),Z1096,Z1096⟩,⟨Z2060,(R Z5659 u93 93),Z2060,Z2060⟩,⟨(R u87 Z2828 87),Z7160,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z359,(R (R (R Z4320 u26 26) u86 86) u90 90),Z359,Z359⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (R Z5209 u26 26) u86 86) u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),(R Z5775 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3074 u64 64),(R Z7390 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4552 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5367 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6334,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,(R Z7826 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R (R Z4837 u26 26) u90 90),Z990,Z990⟩,⟨Z1944,(R (R (R Z5600 u26 26) u90 90) u93 93),Z1944,Z1944⟩,⟨(R Z2675 u124 124),(R (R Z6927 u16 16) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z192,Z4004,Z192,Z192⟩,⟨(R u87 Z1181 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2082,Z5701,Z2082,Z2082⟩,⟨(R Z2865 u64 64),(R Z7304 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z400 u70 70),(R (R (R Z4426 u26 26) u90 90) u93 93),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1395,(R (R Z5243 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u43 Z2248 43),Z5801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3195 126),Z7426,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4603,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1755,Z5407,Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z4873 u124 124),Z1008,Z1008⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5618 u26 26) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2731,(R Z6964 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R Z268 u14 14),(R Z4084 u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1198 87),(R Z5012 u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2098,(R Z5728 u93 93),Z2098,Z2098⟩,⟨Z2893,(R Z7333 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4450 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1432,(R Z5270 u96 96),Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z5846,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,Z7589,Z3261,Z3261⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u43 Z1789 43),(R Z5445 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z6766 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3837,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4930,Z1031,Z1031⟩,⟨Z2043,(R (R Z5637 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2795,(R Z7018 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z331,(R Z4212 u93 93),Z331,Z331⟩,⟨(R Z1224 u23 23),Z5038,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R Z2202 u110 110),(R Z5753 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R Z7360 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),Z4484,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,(R (R Z5324 u86 86) u124 124),Z1576,Z1576⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6078 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3327,Z7693,Z3327,Z3327⟩⟩,⟨⟨Z821,Z4772,Z821,Z821⟩,⟨Z1853,(R Z5476 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4810 u86 86) u124 124),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1889,(R (R (R Z5587 u26 26) u90 90) u93 93),Z1889,Z1889⟩,⟨Z2639,(R (R Z6901 u16 16) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,⟨Z1102,(R (R Z4963 u86 86) u124 124),Z1102,Z1102⟩,⟨Z2064,Z5674,Z2064,Z2064⟩,⟨Z2834,(R Z7176 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z372,(R Z4336 u86 86),Z372,Z372⟩,⟨Z1365,(R Z5215 u86 86),Z1365,Z1365⟩,⟨(R u107 Z2233 107),(R (R Z5783 u96 96) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R (R Z7394 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z608,(R Z4562 u96 96),Z608,Z608⟩,⟨Z1678,(R Z5373 u96 96),Z1678,Z1678⟩,⟨Z2480,Z6406,Z2480,Z2480⟩,⟨Z3434,(R Z7841 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R Z4850 u93 93),Z995,Z995⟩,⟨Z1960,(R (R (R Z5604 u26 26) u90 90) u93 93),Z1960,Z1960⟩,⟨(R Z2680 u124 124),(R (R (R Z6931 u16 16) u64 64) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1185 87),Z4996,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2086,(R (R Z5710 u93 93) u96 96),Z2086,Z2086⟩,⟨Z2872,(R Z7316 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z404,(R (R (R Z4430 u26 26) u90 90) u96 96),Z404,Z404⟩,⟨Z1410,(R Z5248 u96 96),Z1410,Z1410⟩,⟨(R u43 Z2252 43),Z5806,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7449,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4620,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6634,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R Z4880 u124 124),Z1018,Z1018⟩,⟨Z2008,(R (R (R Z5622 u26 26) u90 90) u124 124),Z2008,Z2008⟩,⟨Z2750,(R Z6969 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨Z1212,(R Z5017 u96 96),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5733 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7338 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4454 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z5276 u96 96),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u45 Z2310 45),Z5859,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3293 126),Z7627,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z774,(R Z4712 u124 124),Z774,Z774⟩,⟨(R u107 Z1815 107),(R (R Z5451 u86 86) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6773 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3559⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨Z1036,(R (R Z4939 u26 26) u90 90),Z1036,Z1036⟩,⟨Z2048,(R (R Z5642 u26 26) u90 90),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R Z7026 u64 64) u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z335,Z4232,Z335,Z335⟩,⟨(R u87 Z1237 87),(R Z5044 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2212 43),(R (R Z5758 u96 96) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),(R Z7373 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4496,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,(R (R Z5343 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6118,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,Z7754,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4777,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5481 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z6828 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z959 u23 23),(R (R (R Z4828 u26 26) u90 90) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1918 109),(R (R Z5591 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R (R Z6917 u16 16) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z184,Z3984,Z184,Z184⟩,⟨Z1111,(R (R (R Z4981 u26 26) u90 90) u96 96),Z1111,Z1111⟩,⟨Z2068,Z5687,Z2068,Z2068⟩,⟨Z2844,Z7196,Z2844,Z2844⟩⟩,⟨⟨(R Z379 u16 16),(R Z4352 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1385,(R (R Z5235 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z5790,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7406,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z614,(R Z4574 u96 96),Z614,Z614⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5382,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u110 110),Z6426,(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z4859 u96 96),Z999,Z999⟩,⟨Z1967,(R (R (R Z5609 u26 26) u90 90) u96 96),Z1967,Z1967⟩,⟨(R u49 Z2694 49),(R Z6938 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1189 87),(R Z5003 u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2090,(R (R (R Z5714 u93 93) u96 96) u124 124),Z2090,Z2090⟩,⟨Z2880,(R Z7321 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4436 u26 26) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1418,(R Z5259 u93 93),Z1418,Z1418⟩,⟨(R u107 Z2273 107),Z5819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3235 u64 64),(R Z7485 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4636,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1775,(R (R (R Z5435 u26 26) u86 86) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1022,Z4893,Z1022,Z1022⟩,⟨Z2018,(R (R Z5627 u26 26) u90 90),Z2018,Z2018⟩,⟨(R Z2759 u62 62),(R Z6975 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z307,Z4118,Z307,Z307⟩,⟨Z1216,Z5023,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5738 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R (R Z7342 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1477,Z5288,Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z5978,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z7648,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4738 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u107 Z1828 107),(R (R Z5457 u86 86) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1040,Z4944,Z1040,Z1040⟩,⟨Z2052,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2052,Z2052⟩,⟨(R u87 Z2817 87),(R Z7056 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4252,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1275 u26 26),(R Z5051 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2218 43),(R Z5763 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3044 107),(R Z7378 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4522 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1615 87),(R (R Z5347 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,Z7798,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4789 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R (R Z5485 u86 86) u124 124),Z1870,Z1870⟩,⟨Z2575,Z6844,Z2575,Z2575⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z907 u26 26),(R Z4801 u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1879,(R Z5493 u86 86),Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,Z3868,Z167,Z167⟩,⟨(R Z1065 u23 23),(R (R (R Z4953 u26 26) u86 86) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2057,(R Z5655 u93 93),Z2057,Z2057⟩,⟨(R u87 Z2822 87),Z7129,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z353,(R Z4304 u124 124),Z353,Z353⟩,⟨(R (R Z1301 u90 90) u93 93),Z5199,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2225 43),(R Z5770 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(R (R Z7387 u16 16) u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z587 u16 16),(R Z4540 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R Z5353 u96 96),Z1630,Z1630⟩,⟨(R Z2456 u64 64),Z6298,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3395,Z7818,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z979 87),(R (R Z4833 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1936 109),(R (R Z5597 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2667,(R (R Z6924 u16 16) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z189,(R Z3992 u86 86),Z189,Z189⟩,⟨(R u87 Z1178 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2079,Z5697,Z2079,Z2079⟩,⟨Z2859,(R Z7294 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z396,(R (R Z4422 u26 26) u90 90),Z396,Z396⟩,⟨Z1391,(R (R Z5240 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u43 Z2245 43),Z5797,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7420,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4600,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1748,Z5396,Z1748,Z1748⟩,⟨(R u49 Z2495 49),Z6442,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R (R Z4865 u96 96) u124 124),Z1004,Z1004⟩,⟨Z1981,(R (R (R (R Z5614 u26 26) u90 90) u96 96) u124 124),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z6959 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z251,Z4076,Z251,Z251⟩,⟨(R u87 Z1194 87),(R Z5008 u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2095,(R (R Z5722 u93 93) u124 124),Z2095,Z2095⟩,⟨Z2888,(R Z7330 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z459,(R (R Z4446 u26 26) u90 90),Z459,Z459⟩,⟨Z1423,(R Z5267 u93 93),Z1423,Z1423⟩,⟨(R u45 Z2299 45),(R Z5840 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,Z7574,Z3246,Z3246⟩⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z6747 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R Z4926 u93 93),Z1028,Z1028⟩,⟨Z2032,(R (R Z5633 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u126 Z2774 126),(R Z6997 u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z328,(R (R Z4204 u26 26) u90 90),Z328,Z328⟩,⟨Z1221,(R Z5033 u124 124),Z1221,Z1221⟩,⟨Z2178,(R Z5746 u93 93),Z2178,Z2178⟩,⟨(R u126 Z2978 126),(R Z7357 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4472 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,Z5309,Z1572,Z1572⟩,⟨(R u109 Z2325 109),(R Z6050 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z7669,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z814 78),(R Z4748 u124 124),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1847,(R Z5473 u86 86),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6800,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4805 u86 86),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1886,(R (R Z5503 u86 86) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1098,(R Z4958 u86 86),Z1098,Z1098⟩,⟨Z2061,(R (R Z5660 u93 93) u124 124),Z2061,Z2061⟩,⟨Z2830,Z7164,Z2830,Z2830⟩⟩,⟨⟨Z360,(R Z4324 u86 86),Z360,Z360⟩,⟨Z1360,(R Z5210 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R (R Z5776 u96 96) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3075 u64 64),(R (R Z7391 u16 16) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z602,(R Z4554 u96 96),Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5368 u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6336,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3418,Z7834,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z4844,Z991,Z991⟩,⟨Z1949,(R (R (R Z5601 u26 26) u90 90) u93 93),Z1949,Z1949⟩,⟨(R Z2676 u124 124),(R (R Z6928 u16 16) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z193,(R Z4008 u93 93),Z193,Z193⟩,⟨(R u87 Z1182 87),(R Z4991 u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2083,(R Z5706 u124 124),Z2083,Z2083⟩,⟨(R Z2866 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4427 u26 26) u90 90) u93 93),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1397,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z5802,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7429,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4604,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1756,Z5408,Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6474,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z4875,Z1009,Z1009⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z5619 u26 26) u90 90),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2734,(R Z6965 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z269 u14 14),Z4088,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1199 87),(R Z5013 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2099,(R (R Z5729 u93 93) u124 124),Z2099,Z2099⟩,⟨(R u49 Z2902 49),(R Z7335 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4451 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1433,(R Z5271 u96 96),Z1433,Z1433⟩,⟨(R u45 Z2307 45),(R Z5851 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3262,Z7593,Z3262,Z3262⟩⟩,⟨⟨Z767,Z4696,Z767,Z767⟩,⟨(R u43 Z1801 43),(R Z5446 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),(R Z6767 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨Z1032,Z4933,Z1032,Z1032⟩,⟨Z2044,(R (R Z5638 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2801,(R (R Z7021 u64 64) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z332 87),(R Z4216 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1225 u23 23),Z5041,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R Z2203 u110 110),(R Z5754 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),(R (R Z7361 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4486,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,(R (R Z5340 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R Z6082 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,(R Z7722 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z828 u96 96),(R Z4774 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1856,(R Z5477 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z4812 u86 86),Z936,Z936⟩,⟨Z1890,(R (R (R Z5588 u26 26) u90 90) u96 96),Z1890,Z1890⟩,⟨Z2642,(R Z6904 u70 70),Z2642,Z2642⟩⟩,⟨⟨Z180,Z3886,Z180,Z180⟩,⟨Z1105,(R Z4965 u86 86),Z1105,Z1105⟩,⟨Z2065,Z5675,Z2065,Z2065⟩,⟨Z2840,(R Z7181 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z375 u16 16),(R Z4338 u86 86),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1371,(R Z5218 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R Z5785 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R (R Z7396 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z611,(R Z4566 u96 96),Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5375 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,Z6410,Z2481,Z2481⟩,⟨Z3436,(R Z7845 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z4853 u93 93),Z996,Z996⟩,⟨Z1962,(R (R (R (R Z5605 u26 26) u90 90) u93 93) u124 124),Z1962,Z1962⟩,⟨Z2681,(R Z6933 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z4997,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2087,(R (R Z5711 u93 93) u96 96),Z2087,Z2087⟩,⟨Z2873,(R Z7318 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z405 u70 70),(R (R (R Z4431 u26 26) u90 90) u96 96),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1411,(R Z5255 u124 124),Z1411,Z1411⟩,⟨(R u107 Z2269 107),Z5807,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,Z7464,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z698 78),Z4626,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1771,(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z6669 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z4882,Z1019,Z1019⟩,⟨Z2009,(R (R Z5624 u26 26) u90 90),Z2009,Z2009⟩,⟨(R Z2756 u62 62),(R (R Z6970 u64 64) u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z302,Z4106,Z302,Z302⟩,⟨Z1213,(R (R Z5018 u96 96) u124 124),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5734 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7339 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4455 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5281,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z5861 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3298,Z7628,Z3298,Z3298⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨(R u107 Z1818 107),(R Z5453 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z1037,(R Z4941 u93 93),Z1037,Z1037⟩,⟨Z2049,(R (R Z5643 u26 26) u90 90),Z2049,Z2049⟩,⟨(R Z2811 u23 23),(R Z7031 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z336 87),Z4236,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1246,Z5046,Z1246,Z1246⟩,⟨(R u43 Z2213 43),(R Z5760 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7374 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4504 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,(R (R Z5344 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6182,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3352,Z7755,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4780,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5482 u86 86),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z4829 u26 26) u90 90),Z960,Z960⟩,⟨(R u109 Z1924 109),(R (R Z5592 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R (R Z6918 u16 16) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z185,Z3988,Z185,Z185⟩,⟨Z1114,(R (R Z4982 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2069,Z5688,Z2069,Z2069⟩,⟨Z2846,Z7215,Z2846,Z2846⟩⟩,⟨⟨Z384,(R Z4354 u86 86),Z384,Z384⟩,⟨Z1387,(R (R (R Z5236 u26 26) u90 90) u93 93),Z1387,Z1387⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),Z7411,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z615,(R Z4576 u96 96),Z615,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5384,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u110 110),Z6430,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R Z4860 u96 96),Z1000,Z1000⟩,⟨Z1969,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1969,Z1969⟩,⟨Z2705,(R Z6942 u70 70),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1190 87),(R Z5004 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2091,(R (R Z5716 u93 93) u96 96),Z2091,Z2091⟩,⟨Z2882,(R Z7322 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4438 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R Z5260 u93 93),Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R Z5820 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3236 u64 64),Z7507,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z4640 u124 124),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1777,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1777,Z1777⟩,⟨(R u113 Z2512 113),(R Z6721 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1024,(R Z4898 u124 124),Z1024,Z1024⟩,⟨Z2020,(R (R Z5628 u26 26) u90 90),Z2020,Z2020⟩,⟨(R Z2760 u62 62),(R Z6978 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z309,Z4120,Z309,Z309⟩,⟨Z1217,Z5024,Z1217,Z1217⟩,⟨Z2155,(R Z5739 u93 93),Z2155,Z2155⟩,⟨Z2960,(R Z7349 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z512,(R (R Z4465 u26 26) u90 90),Z512,Z512⟩,⟨Z1478,(R Z5289 u124 124),Z1478,Z1478⟩,⟨(R u109 Z2321 109),Z5982,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R Z7651 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z807 78),(R Z4741 u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1833,(R (R Z5459 u86 86) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6783,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,⟨Z1042,Z4945,Z1042,Z1042⟩,⟨Z2053,(R (R Z5649 u26 26) u90 90),Z2053,Z2053⟩,⟨Z2818,(R Z7058 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z343 87),Z4280,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),Z5053,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2221 43),(R Z5764 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3045 107),(R Z7379 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,(R Z4524 u93 93),Z565,Z565⟩,⟨(R u87 Z1616 87),(R (R Z5348 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3373,Z7803,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4793,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R Z5487 u86 86),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z908 u26 26),(R (R Z4802 u86 86) u93 93),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1882,(R (R Z5496 u86 86) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R Z1068 u23 23),(R Z4954 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2058,(R Z5657 u93 93),Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R Z7136 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z354,Z4312,Z354,Z354⟩,⟨(R (R Z1302 u90 90) u93 93),Z5204,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),(R (R Z5771 u96 96) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3068,(R Z7388 u16 16),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4544 u93 93) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5358,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2457 u16 16),Z6300,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3399,Z7819,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R Z4834 u26 26) u90 90),Z986,Z986⟩,⟨Z1939,(R (R (R (R Z5598 u26 26) u90 90) u93 93) u96 96),Z1939,Z1939⟩,⟨Z2670,(R (R Z6925 u16 16) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z190,(R (R Z3998 u26 26) u90 90),Z190,Z190⟩,⟨(R u87 Z1179 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2080,Z5698,Z2080,Z2080⟩,⟨(R Z2861 u64 64),(R Z7295 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z398,(R (R Z4424 u26 26) u90 90),Z398,Z398⟩,⟨Z1393,(R (R Z5241 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u43 Z2246 43),Z5798,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7422 u64 64),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u45 Z637 45),Z4601,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1749,Z5402,Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R Z6446 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z4867 u96 96),Z1005,Z1005⟩,⟨(R Z1990 u110 110),(R (R (R Z5616 u26 26) u90 90) u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2720 113),(R Z6961 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z260,(R Z4080 u93 93),Z260,Z260⟩,⟨(R u87 Z1195 87),(R (R Z5009 u93 93) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2096,(R Z5724 u93 93),Z2096,Z2096⟩,⟨Z2889,(R (R Z7331 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨Z463,(R (R Z4448 u26 26) u90 90),Z463,Z463⟩,⟨Z1430,(R Z5268 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z5842,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3258,Z7576,Z3258,Z3258⟩⟩,⟨⟨(R Z749 u16 16),Z4680,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R (R (R Z5442 u26 26) u86 86) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6758,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,(R Z4927 u96 96),Z1029,Z1029⟩,⟨Z2038,(R (R Z5634 u26 26) u90 90),Z2038,Z2038⟩,⟨(R Z2783 u86 86),(R (R Z7000 u64 64) u70 70),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z329 87),Z4206,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1222 u23 23),Z5035,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2196,(R Z5749 u93 93),Z2196,Z2196⟩,⟨(R u126 Z2989 126),(R Z7358 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4474 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1573,(R Z5311 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2326 109),(R Z6052 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7677 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z816 78),(R Z4769 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1849,(R Z5474 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z932 u86 86),(R Z4806 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1887,(R Z5505 u86 86),Z1887,Z1887⟩,⟨Z2628,(R (R Z6885 u16 16) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1099,(R Z4959 u86 86),Z1099,Z1099⟩,⟨Z2062,(R Z5662 u93 93),Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z7166 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z365,(R (R Z4326 u86 86) u93 93),Z365,Z365⟩,⟨Z1361,(R (R Z5211 u86 86) u93 93),Z1361,Z1361⟩,⟨(R u107 Z2230 107),(R Z5778 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3077 u64 64),(R Z7392 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z603,(R Z4556 u96 96),Z603,Z603⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5369 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2478,Z6350,Z2478,Z2478⟩,⟨Z3427,(R Z7836 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z992,Z4848,Z992,Z992⟩,⟨Z1950,(R (R (R Z5602 u26 26) u90 90) u93 93),Z1950,Z1950⟩,⟨(R Z2678 u124 124),(R (R Z6929 u16 16) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z194,(R Z4012 u96 96),Z194,Z194⟩,⟨(R u87 Z1183 87),(R Z4992 u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2084,(R (R Z5708 u93 93) u96 96),Z2084,Z2084⟩,⟨Z2867,(R Z7307 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z402 u70 70),(R (R (R Z4428 u26 26) u90 90) u93 93),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1407,(R (R Z5246 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2250 43),Z5803,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7430,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4608,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1768,Z5411,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z6478,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3800,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1016,Z4877,Z1016,Z1016⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5620 u26 26) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2737,(R Z6967 u70 70),Z2737,Z2737⟩⟩,⟨⟨Z270,Z4092,Z270,Z270⟩,⟨(R u87 Z1200 87),(R Z5014 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2100,(R Z5731 u93 93),Z2100,Z2100⟩,⟨Z2916,(R Z7336 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4452 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1447,(R Z5273 u96 96),Z1447,Z1447⟩,⟨(R u45 Z2308 45),(R Z5854 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,Z7608,Z3263,Z3263⟩⟩,⟨⟨Z772,(R Z4700 u124 124),Z772,Z772⟩,⟨(R u43 Z1802 43),(R Z5447 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6769 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1033,(R Z4934 u124 124),Z1033,Z1033⟩,⟨Z2046,(R (R Z5639 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2804,(R Z7023 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z333,Z4220,Z333,Z333⟩,⟨(R u87 Z1233 87),Z5042,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2204 u110 110),(R Z5755 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3007 43),(R Z7371 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4492,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1579,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z6086 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z7742,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R (R Z5478 u86 86) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6823,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R (R Z4826 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 Z1892 45),(R (R Z5589 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z6905 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z181,Z3970,Z181,Z181⟩,⟨Z1107,(R (R Z4979 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2066,(R Z5677 u124 124),Z2066,Z2066⟩,⟨Z2841,(R Z7184 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z377 u16 16),(R Z4340 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,(R (R Z5219 u86 86) u124 124),Z1383,Z1383⟩,⟨(R u107 Z2238 107),(R (R Z5787 u96 96) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7397 u16 16) u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z612,(R Z4568 u96 96),Z612,Z612⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5376 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2482 u110 110),Z6418,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3437,(R Z7847 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z4855 u93 93),Z997,Z997⟩,⟨Z1964,(R (R (R Z5607 u26 26) u90 90) u93 93),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z6934 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4036,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1187 87),Z5001,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2088,(R (R Z5712 u93 93) u96 96),Z2088,Z2088⟩,⟨Z2877,(R (R Z7319 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨Z406,(R (R (R Z4432 u26 26) u90 90) u96 96),Z406,Z406⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z5815 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3232 u64 64),(R Z7478 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4628,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1772,(R (R (R (R Z5433 u26 26) u86 86) u90 90) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6672 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1020,Z4883,Z1020,Z1020⟩,⟨Z2015,(R (R Z5625 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2757,(R Z6972 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z304,Z4108,Z304,Z304⟩,⟨Z1214,(R Z5020 u96 96),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5735 u93 93) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z7340 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R Z4456 u26 26) u90 90),Z500,Z500⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5282 u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2312 45),Z5865,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3304 126),Z7646,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z776,(R Z4728 u124 124),Z776,Z776⟩,⟨(R u107 Z1819 107),(R (R Z5455 u86 86) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨Z1038,(R Z4942 u96 96),Z1038,Z1038⟩,⟨Z2050,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2050,Z2050⟩,⟨Z2815,(R (R Z7033 u64 64) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z340 87),Z4240,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5048 u124 124),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2214 43),(R Z5761 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,(R (R Z5345 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R Z7762 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4781 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R Z5483 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6840,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z962 u23 23),(R (R Z4830 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z5593 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2651,(R (R Z6919 u16 16) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z186,(R Z3989 u86 86),Z186,Z186⟩,⟨(R u87 Z1175 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,(R Z5690 u124 124),Z2076,Z2076⟩,⟨Z2847,Z7234,Z2847,Z2847⟩⟩,⟨⟨Z385,(R (R Z4358 u86 86) u124 124),Z385,Z385⟩,⟨Z1388,(R (R (R Z5237 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,⟨(R u109 Z3145 109),Z7413,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z616,(R (R Z4580 u96 96) u124 124),Z616,Z616⟩,⟨Z1731,Z5391,Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,(R Z4861 u96 96),Z1001,Z1001⟩,⟨Z1970,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1970,Z1970⟩,⟨(R u113 Z2708 113),(R Z6943 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),(R Z5005 u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2092,(R Z5718 u93 93),Z2092,Z2092⟩,⟨Z2883,(R Z7325 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4440 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,(R Z5261 u93 93),Z1420,Z1420⟩,⟨(R u107 Z2277 107),Z5828,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3237,Z7568,Z3237,Z3237⟩⟩,⟨⟨Z724,Z4648,Z724,Z724⟩,⟨Z1778,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6725 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4900,Z1025,Z1025⟩,⟨Z2021,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2021,Z2021⟩,⟨(R u126 Z2762 126),(R Z6980 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z315,Z4192,Z315,Z315⟩,⟨Z1218,Z5025,Z1218,Z1218⟩,⟨Z2175,(R (R Z5740 u93 93) u124 124),Z2175,Z2175⟩,⟨(R Z2970 u26 26),(R Z7354 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4466 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1481,(R Z5295 u124 124),Z1481,Z1481⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩,⟨⟨Z808,Z4742,Z808,Z808⟩,⟨Z1837,(R (R Z5460 u86 86) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,⟨Z1051,Z4946,Z1051,Z1051⟩,⟨Z2054,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨Z2819,(R Z7063 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z344,Z4284,Z344,Z344⟩,⟨(R Z1278 u26 26),(R Z5055 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z5765 u96 96) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u124 124),(R Z7381 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z573,(R Z4532 u93 93),Z573,Z573⟩,⟨Z1617,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3375,Z7805,Z3375,Z3375⟩⟩,⟨⟨(R Z904 u26 26),Z4795,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1876,(R Z5489 u86 86),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29571 ok29571)
