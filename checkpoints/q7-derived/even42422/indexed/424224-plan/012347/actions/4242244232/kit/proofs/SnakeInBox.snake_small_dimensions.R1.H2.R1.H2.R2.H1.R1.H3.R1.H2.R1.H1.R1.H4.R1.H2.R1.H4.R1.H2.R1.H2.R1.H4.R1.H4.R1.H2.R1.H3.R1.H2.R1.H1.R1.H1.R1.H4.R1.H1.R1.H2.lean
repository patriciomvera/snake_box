import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31095 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 66973415) (lf 8316453383075878) (lf 3589)) (node (lf 9998691925764108) (lf 99886) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 7664854567) (lf 24204306476) (lf 7664854567) (lf 7664854567)) (node (lf 32939281045) (lf 29977243698) (lf 32939281045) (lf 32939281045))) (node (node (lf 9808654857) (lf 197903) (lf 8317006091683900) (lf 9808654857)) (node (lf 31052354215) (lf 24196966416) (lf 31052354215) (lf 31052354215)) (node (lf 8201198109) (lf 27428165686) (lf 8201198109) (lf 8201198109)) (node (lf 113307) (lf 11288262494216) (lf 113307) (lf 113307))) (node (node (lf 6316368399) (lf 213303) (lf 6316368399) (lf 6316368399)) (node (lf 14641550861) (lf 26883428376) (lf 14641550861) (lf 14641550861)) (node (lf 19172871) (lf 29966233608) (lf 19172871) (lf 19172871)) (node (lf 27576869) (lf 7330050516997132) (lf 27576869) (lf 27576869))) (node (node (lf 11416119827) (lf 221537) (lf 11416119827) (lf 11416119827)) (node (lf 5478632320136138768) (lf 41442334) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 10892383759) (lf 16795911120916) (lf 10892383759) (lf 10892383759)) (node (lf 17074804271) (lf 8315626333429780) (lf 17074804271) (lf 17074804271)))) (node (node (node (lf 83595) (lf 33355371) (lf 7331291494119466) (lf 83595)) (node (lf 59063953) (lf 17480969944128) (lf 59063953) (lf 59063953)) (node (lf 8739122713) (lf 8740315924047916) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 31730751544) (lf 114393) (lf 114393))) (node (node (lf 27017945737) (lf 217369) (lf 16799526607976) (lf 27017945737)) (node (lf 14107824679) (lf 8739899849088016) (lf 14107824679) (lf 14107824679)) (node (lf 50687647) (lf 7191381591232576) (lf 50687647) (lf 50687647)) (node (lf 24422941) (lf 12937530994696) (lf 24422941) (lf 24422941))) (node (node (lf 14175577117830) (lf 205117) (lf 14175577117830) (lf 14175577117830)) (node (lf 31855040165) (lf 17065010286620) (lf 31855040165) (lf 31855040165)) (node (lf 28104297097) (lf 15346760174604) (lf 28104297097) (lf 28104297097)) (node (lf 27577895) (lf 6909074999375884) (lf 27577895) (lf 27577895))) (node (node (lf 28635900549) (lf 199029) (lf 28635900549) (lf 28635900549)) (node (lf 5516420955310679586) (lf 28495620126) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8389164117101710) (lf 29973598244) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29151793) (lf 11429472128036) (lf 29151793) (lf 29151793)))) (node (node (node (lf 37032581) (lf 65145) (lf 16241447170096) (lf 37032581)) (node (lf 85667) (lf 65111672) (lf 85667) (lf 85667)) (node (lf 5624718865320136728) (lf 54041646) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 23374409) (lf 14527778299972) (lf 23374409) (lf 23374409))) (node (node (lf 40704651) (lf 199973) (lf 40704651) (lf 40704651)) (node (lf 23800924809) (lf 39860248) (lf 23800924809) (lf 23800924809)) (node (lf 17070641) (lf 30117249096) (lf 17070641) (lf 17070641)) (node (lf 59095761) (lf 8599298724896776) (lf 59095761) (lf 59095761))) (node (node (lf 9575653213215756) (lf 214345) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8316454742348940) (lf 17066620905500) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 105037) (lf 14522126978062) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 6626088460504078) (lf 28628523) (lf 28628523))) (node (node (lf 48049799) (lf 221567) (lf 48049799) (lf 48049799)) (node (lf 15719492147) (lf 7893828866436136) (lf 15719492147) (lf 15719492147)) (node (lf 25469513) (lf 16246160021542) (lf 25469513) (lf 25469513)) (node (lf 32302643) (lf 6626916047021092) (lf 32302643) (lf 32302643)))) (node (node (node (lf 18619911) (lf 204035) (lf 12943168139314) (lf 18619911)) (node (lf 30783396517) (lf 11564211523600) (lf 30783396517) (lf 30783396517)) (node (lf 25416263339) (lf 26890768436) (lf 25416263339) (lf 25416263339)) (node (lf 65385161) (lf 16799283079276) (lf 65385161) (lf 65385161))) (node (node (lf 4830535838627795972) (lf 207147) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31590274699) (lf 7049264343574552) (lf 31590274699) (lf 31590274699)) (node (lf 5840188786643076100) (lf 34150087776) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117411) (lf 8313701114325004) (lf 117411) (lf 117411))) (node (node (lf 28097979021) (lf 214357) (lf 28097979021) (lf 28097979021)) (node (lf 90673) (lf 55617564) (lf 90673) (lf 90673)) (node (lf 31863445133) (lf 16797520160782) (lf 31863445133) (lf 31863445133)) (node (lf 28613165) (lf 8387368662370318) (lf 28613165) (lf 28613165))) (node (node (lf 14863981684872) (lf 17480959458328) (lf 14863981684872) (lf 14863981684872)) (node (lf 25414690469) (lf 8740315387177000) (lf 25414690469) (lf 25414690469)) (node (lf 15421268400272) (lf 16385210637354) (lf 15421268400272) (lf 15421268400272)) (node (lf 32943483573) (lf 16239836581924) (lf 32943483573) (lf 32943483573))))) (node (node (node (node (lf 34323) (lf 31779433) (lf 8390120662685734) (lf 34323)) (node (lf 19666394952718) (lf 47220276) (lf 19666394952718) (lf 19666394952718)) (node (lf 10915271776429078) (lf 24472742956) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 8599858840176788) (lf 28366655538) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 4758337233298133510) (lf 215313) (lf 8599305704218684) (lf 4758337233298133510)) (node (lf 15828072088710) (lf 6768200607888400) (lf 15828072088710) (lf 15828072088710)) (node (lf 11122667827517468) (lf 33333768246) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 108235) (lf 6626087655197704) (lf 108235) (lf 108235))) (node (node (lf 10615537167) (lf 201017) (lf 10615537167) (lf 10615537167)) (node (lf 8200149517) (lf 8740313239693336) (lf 8200149517) (lf 8200149517)) (node (lf 60661447) (lf 14527762571272) (lf 60661447) (lf 60661447)) (node (lf 30722629) (lf 8596687921632268) (lf 30722629) (lf 30722629))) (node (node (lf 11416121877) (lf 199017) (lf 11416121877) (lf 11416121877)) (node (lf 25950507665) (lf 8738252460682270) (lf 25950507665) (lf 25950507665)) (node (lf 6020685853485730830) (lf 15347303339044) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587598) (lf 12939141607444) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 6836920372497540) (lf 66975419) (lf 8597928898754602) (lf 6836920372497540)) (node (lf 59081369) (lf 17481641819208) (lf 59081369) (lf 59081369)) (node (lf 16255315481) (lf 34136456236) (lf 16255315481) (lf 16255315481)) (node (lf 108231) (lf 32804497464) (lf 108231) (lf 108231))) (node (node (lf 7047339141565572) (lf 212253) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14105727525) (lf 8952243033784336) (lf 14105727525) (lf 14105727525)) (node (lf 66942647) (lf 26893914176) (lf 66942647) (lf 66942647)) (node (lf 58043085) (lf 16373517938696) (lf 58043085) (lf 58043085))) (node (node (lf 74257) (lf 213313) (lf 74257) (lf 74257)) (node (lf 23801973389) (lf 12530044393500) (lf 23801973389) (lf 23801973389)) (node (lf 14320680929416) (lf 15348102357004) (lf 14320680929416) (lf 14320680929416)) (node (lf 64872167) (lf 8386818638116876) (lf 64872167) (lf 64872167))) (node (node (lf 14592727393412) (lf 209269) (lf 14592727393412) (lf 14592727393412)) (node (lf 25146254995) (lf 6767241756432424) (lf 25146254995) (lf 25146254995)) (node (lf 21274189) (lf 16385209064484) (lf 21274189) (lf 21274189)) (node (lf 55913) (lf 7330053738222628) (lf 55913) (lf 55913)))) (node (node (node (lf 39131781) (lf 65089) (lf 12942911240240) (lf 39131781)) (node (lf 7125357093) (lf 8736188997316624) (lf 7125357093) (lf 7125357093)) (node (lf 8202769947) (lf 65073198) (lf 8202769947) (lf 8202769947)) (node (lf 31769177) (lf 28374519888) (lf 31769177) (lf 31769177))) (node (node (lf 44899979) (lf 208165) (lf 44899979) (lf 44899979)) (node (lf 22726396040) (lf 11565285265432) (lf 22726396040) (lf 22726396040)) (node (lf 99005) (lf 28507678796) (lf 99005) (lf 99005)) (node (lf 54885) (lf 5991120222297100) (lf 54885) (lf 54885))) (node (node (lf 38084237) (lf 211277) (lf 38084237) (lf 38084237)) (node (lf 6589011471) (lf 48788508) (lf 6589011471) (lf 6589011471)) (node (lf 10891856397) (lf 15348102881294) (lf 10891856397) (lf 10891856397)) (node (lf 62773995) (lf 6274931931766798) (lf 62773995) (lf 62773995))) (node (node (lf 7656974857) (lf 13770105589776) (lf 7656974857) (lf 7656974857)) (node (lf 8202250789) (lf 7894516061208616) (lf 8202250789) (lf 8202250789)) (node (lf 28105874121) (lf 14523476500522) (lf 28105874121) (lf 28105874121)) (node (lf 8813030826419378) (lf 12941289091108) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 52236935) (lf 209815) (lf 8316454993688626) (lf 52236935)) (node (lf 8033879178167428) (lf 8737288508952592) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49108635) (lf 8740316997789748) (lf 49108635) (lf 49108635)) (node (lf 63069) (lf 6202088480577544) (lf 63069) (lf 63069))) (node (node (lf 27560057483) (lf 201009) (lf 27560057483) (lf 27560057483)) (node (lf 8245948021818506) (lf 6767926803721240) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27567426181) (lf 29979878972) (lf 27567426181) (lf 27567426181)) (node (lf 118435) (lf 6625950753114124) (lf 118435) (lf 118435))) (node (node (lf 54878865) (lf 210263) (lf 54878865) (lf 54878865)) (node (lf 8737021481) (lf 11566090571806) (lf 8737021481) (lf 8737021481)) (node (lf 29717011085) (lf 14522665423892) (lf 29717011085) (lf 29717011085)) (node (lf 31871060172) (lf 6203739358644244) (lf 31871060172) (lf 31871060172))) (node (node (lf 15480339) (lf 14177439090206) (lf 15480339) (lf 15480339)) (node (lf 32930883237) (lf 8952246255009832) (lf 32930883237) (lf 32930883237)) (node (lf 43603) (lf 29976719408) (lf 43603) (lf 43603)) (node (lf 8742593090398388) (lf 8315216432485414) (lf 8742593090398388) (lf 8742593090398388))))) (node (node (node (node (lf 75397) (lf 33484826840) (lf 7330466860392490) (lf 75397)) (node (lf 81559) (lf 17480967322678) (lf 81559) (lf 81559)) (node (lf 64843443) (lf 26888671276) (lf 64843443) (lf 64843443)) (node (lf 45591) (lf 16385212734514) (lf 45591) (lf 45591))) (node (node (lf 27015844487) (lf 214291) (lf 8390123615475772) (lf 27015844487)) (node (lf 6587436581) (lf 8738937776406544) (lf 6587436581) (lf 6587436581)) (node (lf 13219555535020) (lf 25818595386) (lf 13219555535020) (lf 13219555535020)) (node (lf 104091) (lf 6626362533106696) (lf 104091) (lf 104091))) (node (node (lf 4866635143709728266) (lf 210235) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 14645746213) (lf 34131213336) (lf 14645746213) (lf 14645746213)) (node (lf 9816541705) (lf 29966258184) (lf 9816541705) (lf 9816541705)) (node (lf 62245573) (lf 8315625259687948) (lf 62245573) (lf 62245573))) (node (node (lf 4974933052512019460) (lf 209257) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25816289424) (lf 7472302250819614) (lf 25816289424) (lf 25816289424)) (node (lf 32132931215) (lf 28362960932) (lf 32132931215) (lf 32132931215)) (node (lf 34154073294) (lf 8316450967156756) (lf 34154073294) (lf 34154073294)))) (node (node (node (lf 9703941) (lf 130687) (lf 16378081366058) (lf 9703941)) (node (lf 30115183768) (lf 54101582) (lf 30115183768) (lf 30115183768)) (node (lf 7664325145) (lf 13219120837678) (lf 7664325145) (lf 7664325145)) (node (lf 126687) (lf 15352409923644) (lf 126687) (lf 126687))) (node (node (lf 7048439728771716) (lf 220445) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 7663276553) (lf 11565283686424) (lf 7663276553) (lf 7663276553)) (node (lf 34141729974) (lf 7895893671979072) (lf 34141729974) (lf 34141729974)) (node (lf 65119) (lf 8316449356544008) (lf 65119) (lf 65119))) (node (node (lf 6581132809) (lf 222127) (lf 6581132809) (lf 6581132809)) (node (lf 31856089741) (lf 24172846108) (lf 31856089741) (lf 31856089741)) (node (lf 20748875) (lf 29967306764) (lf 20748875) (lf 20748875)) (node (lf 60657319) (lf 16236615356428) (lf 60657319) (lf 60657319))) (node (node (lf 14430743) (lf 201607) (lf 14430743) (lf 14430743)) (node (lf 8527424074368146) (lf 14178781256744) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 25469519) (lf 15348109172774) (lf 25469519) (lf 25469519)) (node (lf 55857) (lf 6274934884556836) (lf 55857) (lf 55857)))) (node (node (node (lf 51718789) (lf 31769153) (lf 8317004481071152) (lf 51718789)) (node (lf 5263726380768838660) (lf 12526286288912) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11052023936472090) (lf 7190143030029364) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 31765017) (lf 16795926849616) (lf 31765017) (lf 31765017))) (node (node (lf 72205) (lf 204071) (lf 72205) (lf 72205)) (node (lf 7931188747) (lf 8948395816800280) (lf 7931188747) (lf 7931188747)) (node (lf 35395) (lf 28508203086) (lf 35395) (lf 35395)) (node (lf 58987) (lf 7328126371634188) (lf 58987) (lf 58987))) (node (node (lf 46473871) (lf 210255) (lf 46473871) (lf 46473871)) (node (lf 14911036943) (lf 15418957791260) (lf 14911036943) (lf 14911036943)) (node (lf 5984586550283113540) (lf 14525079779342) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65920747) (lf 8385994272825358) (lf 65920747) (lf 65920747))) (node (node (lf 9857679021583380) (lf 11565290770456) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 15718443557) (lf 8739490753450024) (lf 15718443557) (lf 15718443557)) (node (lf 28105872017) (lf 14525087119402) (lf 28105872017) (lf 28105872017)) (node (lf 6705586425683814452) (lf 16789594468388) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 52252295) (lf 198921) (lf 14318905096248) (lf 52252295)) (node (lf 7394316839) (lf 23123220496) (lf 7394316839) (lf 7394316839)) (node (lf 8740173365) (lf 34138553396) (lf 8740173365) (lf 8740173365)) (node (lf 42523) (lf 8313150821636104) (lf 42523) (lf 42523))) (node (node (lf 11839114384516) (lf 199987) (lf 11839114384516) (lf 11839114384516)) (node (lf 8200149547) (lf 7049676660438040) (lf 8200149547) (lf 8200149547)) (node (lf 8036632798268098) (lf 15343537888264) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124611) (lf 8385169370662924) (lf 124611) (lf 124611))) (node (node (lf 13383187) (lf 212315) (lf 13383187) (lf 13383187)) (node (lf 17064495) (lf 22590017566) (lf 17064495) (lf 17064495)) (node (lf 31867640461) (lf 29969379348) (lf 31867640461) (lf 31867640461)) (node (lf 16317982808236) (lf 8385170444404756) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 12803069781130) (lf 12529536101416) (lf 12803069781130) (lf 12803069781130)) (node (lf 32932981397) (lf 12530044394540) (lf 32932981397) (lf 32932981397)) (node (lf 108227) (lf 15350796159024) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 8315628749348902) (lf 31780407) (lf 31780407))))) (node (node (node (node (lf 75399) (lf 65400024) (lf 6626916852327466) (lf 75399)) (node (lf 41759377) (lf 14044996081728) (lf 41759377) (lf 41759377)) (node (lf 8739122741) (lf 27425544236) (lf 8739122741) (lf 8739122741)) (node (lf 36375) (lf 28374507576) (lf 36375) (lf 36375))) (node (node (lf 22720877189) (lf 208149) (lf 8390126299830352) (lf 22720877189)) (node (lf 7663276583) (lf 26881331216) (lf 7663276583) (lf 7663276583)) (node (lf 25819441324) (lf 28502960186) (lf 25819441324) (lf 25819441324)) (node (lf 25475669) (lf 12112896221192) (lf 25475669) (lf 25475669))) (node (node (lf 27824824975) (lf 219451) (lf 27824824975) (lf 27824824975)) (node (lf 23801976461) (lf 12529507520540) (lf 23801976461) (lf 23801976461)) (node (lf 14114132489) (lf 16795907975176) (lf 14114132489) (lf 14114132489)) (node (lf 60132005) (lf 12938067865612) (lf 60132005) (lf 60132005))) (node (node (lf 28628560531) (lf 207213) (lf 28628560531) (lf 28628560531)) (node (lf 7395894803) (lf 27421874206) (lf 7395894803) (lf 7395894803)) (node (lf 32132402831) (lf 15350793013284) (lf 32132402831) (lf 32132402831)) (node (lf 29153873) (lf 8599300335509524) (lf 29153873) (lf 29153873)))) (node (node (node (lf 18094597) (lf 66975479) (lf 6626917657633840) (lf 18094597)) (node (lf 20003) (lf 58803808) (lf 20003) (lf 20003)) (node (lf 16257413657) (lf 50364462) (lf 16257413657) (lf 16257413657)) (node (lf 126615) (lf 16247776401468) (lf 126615) (lf 126615))) (node (node (lf 19667467) (lf 217375) (lf 19667467) (lf 19667467)) (node (lf 5335924988247821320) (lf 12527360030744) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 34140155038) (lf 8952249476235328) (lf 34140155038) (lf 34140155038)) (node (lf 130783) (lf 8387367857063944) (lf 130783) (lf 130783))) (node (node (lf 10876099081) (lf 204101) (lf 10876099081) (lf 10876099081)) (node (lf 31859235469) (lf 23580) (lf 31859235469) (lf 31859235469)) (node (lf 53843595) (lf 14519711049742) (lf 53843595) (lf 53843595)) (node (lf 27562537) (lf 8601223407130636) (lf 27562537) (lf 27562537))) (node (node (lf 41759383) (lf 213375) (lf 41759383) (lf 41759383)) (node (lf 7664330277) (lf 7049266491058216) (lf 7664330277) (lf 7664330277)) (node (lf 21273161) (lf 14526159816742) (lf 21273161) (lf 21273161)) (node (lf 27566641) (lf 12116666900516) (lf 27566641) (lf 27566641)))) (node (node (node (lf 3936775) (lf 199939) (lf 16241447194672) (lf 3936775)) (node (lf 30781297317) (lf 37763088) (lf 30781297317) (lf 30781297317)) (node (lf 11056284544029722) (lf 25011713076) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 56994457) (lf 32002333800) (lf 56994457) (lf 56994457))) (node (node (lf 10342375949) (lf 197931) (lf 10342375949) (lf 10342375949)) (node (lf 5372023466279846922) (lf 8737564460603416) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 104131) (lf 30120394836) (lf 104131) (lf 104131)) (node (lf 118501) (lf 6202638773266444) (lf 118501) (lf 118501))) (node (node (lf 23794621065) (lf 218447) (lf 23794621065) (lf 23794621065)) (node (lf 14910508559) (lf 17069842143260) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283110412) (lf 16246153730062) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 61707947) (lf 7331287736023054) (lf 61707947) (lf 61707947))) (node (node (lf 40185493) (lf 13770107686936) (lf 40185493) (lf 40185493)) (node (lf 15719492117) (lf 27424495656) (lf 15719492117) (lf 15719492117)) (node (lf 30253882001) (lf 28364558378) (lf 30253882001) (lf 30253882001)) (node (lf 33484564149) (lf 8386821859342372) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 9802355207) (lf 198925) (lf 16792815695928) (lf 9802355207)) (node (lf 5299825684777029154) (lf 37772304) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8202770973) (lf 7261199237939254) (lf 8202770973) (lf 8202770973)) (node (lf 6237280849675981850) (lf 7328125834763272) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 14041895736452) (lf 211253) (lf 14041895736452) (lf 14041895736452)) (node (lf 6051088909) (lf 8738938850148376) (lf 6051088909) (lf 6051088909)) (node (lf 8036632797480068) (lf 14522662278152) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 6204150601765900) (lf 117349) (lf 117349))) (node (node (lf 47000211) (lf 213345) (lf 47000211) (lf 47000211)) (node (lf 8737018385) (lf 7189452882466846) (lf 8737018385) (lf 8737018385)) (node (lf 8318658068976780) (lf 15352399437844) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 29150799) (lf 6274932737073172) (lf 29150799) (lf 29150799))) (node (node (lf 9996488740972556) (lf 14041901471788) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16792832795796) (lf 14591636560940) (lf 16792832795796) (lf 16792832795796)) (node (lf 15727897109) (lf 16247773255728) (lf 15727897109) (lf 15727897109)) (node (lf 65400551) (lf 16240104992806) (lf 65400551) (lf 65400551)))))) (node (node (node (node (node (lf 5639) (lf 66973367) (lf 8386822127777830) (lf 5639)) (node (lf 81439) (lf 12531146714164) (lf 81439) (lf 81439)) (node (lf 15986880051) (lf 6556823253969964) (lf 15986880051) (lf 15986880051)) (node (lf 8600134121530564) (lf 14525089216562) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 4757210232804084740) (lf 206095) (lf 14318911397948) (lf 4757210232804084740)) (node (lf 31052353159) (lf 6767925729979408) (lf 31052353159) (lf 31052353159)) (node (lf 5694805928496355356) (lf 27696602166) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 114379) (lf 6625950216243208) (lf 114379) (lf 114379))) (node (node (lf 10611335695) (lf 214327) (lf 10611335695) (lf 10611335695)) (node (lf 8200149541) (lf 8950594840072216) (lf 8200149541) (lf 8200149541)) (node (lf 54366919) (lf 14525078206472) (lf 54366919) (lf 54366919)) (node (lf 30726757) (lf 11701128811532) (lf 30726757) (lf 30726757))) (node (node (lf 11422411283) (lf 197987) (lf 11422411283) (lf 11422411283)) (node (lf 25950509737) (lf 17475986545694) (lf 25950509737) (lf 25950509737)) (node (lf 6020685853485732934) (lf 14522132745252) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17074789935) (lf 8385995078131732) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 99979) (lf 33355323) (lf 12942105933866) (lf 99979)) (node (lf 59081375) (lf 14045667956808) (lf 59081375) (lf 59081375)) (node (lf 16257413687) (lf 28499290156) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 31733897272) (lf 111303) (lf 111303))) (node (node (lf 27022140041) (lf 218393) (lf 8601373730987116) (lf 27022140041)) (node (lf 14103629321) (lf 27686640656) (lf 14103629321) (lf 14103629321)) (node (lf 66945719) (lf 7261750335934528) (lf 66945719) (lf 66945719)) (node (lf 24418845) (lf 14311925772296) (lf 24418845) (lf 24418845))) (node (node (lf 14177456430730) (lf 207165) (lf 14177456430730) (lf 14177456430730)) (node (lf 31859235499) (lf 44060700) (lf 31859235499) (lf 31859235499)) (node (lf 29180138121) (lf 14522663326732) (lf 29180138121) (lf 29180138121)) (node (lf 29150759) (lf 7331287467587596) (lf 29150759) (lf 29150759))) (node (node (lf 12389946041476) (lf 200053) (lf 12389946041476) (lf 12389946041476)) (node (lf 5516420680164066322) (lf 30106239006) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 107089) (lf 16246159497252) (lf 107089) (lf 107089)) (node (lf 56913) (lf 6204153822991396) (lf 56913) (lf 56913)))) (node (node (node (lf 39129733) (lf 33354337) (lf 16378886647856) (lf 39129733)) (node (lf 87715) (lf 66668158) (lf 87715) (lf 87715)) (node (lf 5624718865319612440) (lf 17482429013038) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 31765077) (lf 28371374148) (lf 31765077) (lf 31765077))) (node (node (lf 44898955) (lf 202021) (lf 44898955) (lf 44898955)) (node (lf 12117354301576) (lf 6555171302161432) (lf 12117354301576) (lf 12117354301576)) (node (lf 17068593) (lf 33338486856) (lf 17068593) (lf 17068593)) (node (lf 59093713) (lf 16236078485512) (lf 59093713) (lf 59093713))) (node (node (lf 9575653213215752) (lf 216393) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8316454338906252) (lf 47212572) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 10354461197) (lf 15346760698894) (lf 10354461197) (lf 10354461197)) (node (lf 29152811) (lf 8314938333350926) (lf 29152811) (lf 29152811))) (node (node (lf 6414433838244998) (lf 99875) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7126927893) (lf 24471694376) (lf 7126927893) (lf 7126927893)) (node (lf 13040390673) (lf 16383598976038) (lf 13040390673) (lf 13040390673)) (node (lf 65923827) (lf 7330603494040612) (lf 65923827) (lf 65923827)))) (node (node (node (lf 37556871) (lf 205711) (lf 14317562916914) (lf 37556871)) (node (lf 30783392389) (lf 7048438636105744) (lf 30783392389) (lf 30783392389)) (node (lf 49112747) (lf 8739767241971764) (lf 49112747) (lf 49112747)) (node (lf 56988313) (lf 16799551514734) (lf 56988313) (lf 56988313))) (node (node (lf 4830535840238408708) (lf 208171) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 12804953031818) (lf 8738114216421400) (lf 12804953031818) (lf 12804953031818)) (node (lf 5840189336398889988) (lf 34156379256) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120551) (lf 5992632050796556) (lf 120551) (lf 120551))) (node (node (lf 46473865) (lf 217429) (lf 46473865) (lf 46473865)) (node (lf 6589012521) (lf 58769436) (lf 6589012521) (lf 6589012521)) (node (lf 31864494789) (lf 14521860114452) (lf 31864494789) (lf 31864494789)) (node (lf 12814616116631596) (lf 8388193296097294) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 8141339) (lf 28505319452) (lf 8141339) (lf 8141339)) (node (lf 25414690453) (lf 28498241576) (lf 25414690453) (lf 25414690453)) (node (lf 15421268398224) (lf 16795916888106) (lf 15421268398224) (lf 15421268398224)) (node (lf 17075377129684) (lf 8390120394250276) (lf 17075377129684) (lf 17075377129684))))) (node (node (node (node (lf 4650039322884967428) (lf 31779385) (lf 12117459623978) (lf 4650039322884967428)) (node (lf 19666394950670) (lf 51210292) (lf 19666394950670) (lf 19666394950670)) (node (lf 10915271776422934) (lf 25009615916) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 8600133718083732) (lf 29977268274) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 4758337233298133508) (lf 216337) (lf 16243057807420) (lf 4758337233298133508)) (node (lf 8104935117636742) (lf 25002275856) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25953662637) (lf 34139077686) (lf 25953662637) (lf 25953662637)) (node (lf 128723) (lf 7329775102217224) (lf 128723) (lf 128723))) (node (node (lf 4865508142411944966) (lf 202041) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14645748269) (lf 28494047256) (lf 14645748269) (lf 14645748269)) (node (lf 54365831) (lf 14311929716744) (lf 54365831) (lf 54365831)) (node (lf 30722597) (lf 6626775386841100) (lf 30722597) (lf 30722597))) (node (node (lf 11422413333) (lf 201065) (lf 11422413333) (lf 11422413333)) (node (lf 25816291496) (lf 24469072926) (lf 25816291496) (lf 25816291496)) (node (lf 6020685853350202382) (lf 14523474927652) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34154075366) (lf 14313536385044) (lf 34154075366) (lf 34154075366)))) (node (node (node (lf 68101) (lf 65922747) (lf 8317003675764778) (lf 68101)) (node (lf 59081361) (lf 14595960645708) (lf 59081361) (lf 59081361)) (node (lf 8739121705) (lf 47212590) (lf 8739121705) (lf 8739121705)) (node (lf 126675) (lf 14526165583932) (lf 126675) (lf 126675))) (node (node (lf 7048438653193348) (lf 215325) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 7661177353) (lf 33323806736) (lf 7661177353) (lf 7661177353)) (node (lf 66942623) (lf 27430787136) (lf 66942623) (lf 66942623)) (node (lf 114271) (lf 6909074462504968) (lf 114271) (lf 114271))) (node (node (lf 2285640201) (lf 215361) (lf 2285640201) (lf 2285640201)) (node (lf 31856089765) (lf 12804923349020) (lf 31856089765) (lf 31856089765)) (node (lf 14870436743304) (lf 29967282188) (lf 14870436743304) (lf 14870436743304)) (node (lf 62770887) (lf 8597924872222732) (lf 62770887) (lf 62770887))) (node (node (lf 14592728181380) (lf 203659) (lf 14592728181380) (lf 14592728181380)) (node (lf 6556824359486610) (lf 7189454224644136) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10892384785) (lf 16795915315236) (lf 10892384785) (lf 10892384785)) (node (lf 28627537) (lf 11704350037028) (lf 28627537) (lf 28627537)))) (node (node (node (lf 43326085) (lf 33342017) (lf 8316454725253168) (lf 43326085)) (node (lf 5262036981152760836) (lf 20438855696) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16524801579) (lf 66649134) (lf 16524801579) (lf 16524801579)) (node (lf 25473561) (lf 29985132624) (lf 25473561) (lf 25473561))) (node (node (lf 44906123) (lf 197927) (lf 44906123) (lf 44906123)) (node (lf 23666707592) (lf 7470652178059288) (lf 23666707592) (lf 23666707592)) (node (lf 98993) (lf 30118297676) (lf 98993) (lf 98993)) (node (lf 58981) (lf 6202226456402956) (lf 58981) (lf 58981))) (node (node (lf 23794622093) (lf 212301) (lf 23794622093) (lf 23794622093)) (node (lf 14911036971) (lf 13769684058140) (lf 14911036971) (lf 14911036971)) (node (lf 14651005453) (lf 14523737596942) (lf 14651005453) (lf 14651005453)) (node (lf 65919723) (lf 6626775655276558) (lf 65919723) (lf 65919723))) (node (node (lf 11960332821) (lf 14044983498768) (lf 11960332821) (lf 11960332821)) (node (lf 8202250773) (lf 8738940997632040) (lf 8202250773) (lf 8202250773)) (node (lf 30253883085) (lf 15348110221354) (lf 30253883085) (lf 30253883085)) (node (lf 125557) (lf 14315683868708) (lf 125557) (lf 125557)))) (node (node (node (lf 43851399) (lf 220075) (lf 8386823738390578) (lf 43851399)) (node (lf 8034428933981316) (lf 22586347536) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 65894059) (lf 28501387316) (lf 65894059) (lf 65894059)) (node (lf 47643) (lf 6624300948789256) (lf 47643) (lf 47643))) (node (node (lf 27552717445) (lf 203057) (lf 27552717445) (lf 27552717445)) (node (lf 16105366963338) (lf 7471614250740760) (lf 16105366963338) (lf 16105366963338)) (node (lf 28641168005) (lf 31999188063) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 7329638200133644) (lf 124651) (lf 124651))) (node (node (lf 7330463521249416) (lf 214359) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 6589010449) (lf 6766965536346142) (lf 6589010449) (lf 6589010449)) (node (lf 31864494733) (lf 15348104454164) (lf 31864494733) (lf 31864494733)) (node (lf 31871060140) (lf 11289873106964) (lf 31871060140) (lf 31871060140))) (node (node (lf 49102491) (lf 42810398) (lf 49102491) (lf 49102491)) (node (lf 32930883221) (lf 33330098216) (lf 32930883221) (lf 32930883221)) (node (lf 58963) (lf 14525088692272) (lf 58963) (lf 58963)) (node (lf 16868812368052) (lf 12116922753062) (lf 16868812368052) (lf 16868812368052))))) (node (node (node (node (lf 83589) (lf 65400052) (lf 12117472206890) (lf 83589)) (node (lf 81551) (lf 48842298) (lf 81551) (lf 81551)) (node (lf 48058007) (lf 7262022529488940) (lf 48058007) (lf 48058007)) (node (lf 42567) (lf 16795918985266) (lf 42567) (lf 42567))) (node (node (lf 22722974343) (lf 198933) (lf 8601229849581628) (lf 22722974343)) (node (lf 7661178405) (lf 25807585296) (lf 7661178405) (lf 7661178405)) (node (lf 25819444404) (lf 26892341306) (lf 25819444404) (lf 25819444404)) (node (lf 128667) (lf 7330049980126216) (lf 128667) (lf 128667))) (node (node (lf 4866635143709463558) (lf 212283) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14641547789) (lf 17063668104220) (lf 14641547789) (lf 14641547789)) (node (lf 14114132549) (lf 16246152157192) (lf 14114132549) (lf 14114132549)) (node (lf 62245541) (lf 8385994004389900) (lf 62245541) (lf 62245541))) (node (node (lf 4974933053048890372) (lf 199021) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 13217941246096) (lf 7894514719031326) (lf 13217941246096) (lf 13217941246096)) (node (lf 32132404935) (lf 29973573668) (lf 32132404935) (lf 32132404935)) (node (lf 17486886587598) (lf 8386819711858708) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 18092549) (lf 33355383) (lf 8390121199556650) (lf 18092549)) (node (lf 30115183760) (lf 55658068) (lf 30115183760) (lf 30115183760)) (node (lf 16255314457) (lf 48788526) (lf 16255314457) (lf 16255314457)) (node (lf 114327) (lf 28369276988) (lf 114327) (lf 114327))) (node (node (lf 71179) (lf 210207) (lf 71179) (lf 71179)) (node (lf 14107828777) (lf 11840162641944) (lf 14107828777) (lf 14107828777)) (node (lf 17480565746846) (lf 28504533056) (lf 17480565746846) (lf 17480565746846)) (node (lf 48671) (lf 8386818101245960) (lf 48671) (lf 48671))) (node (node (lf 10876100105) (lf 198981) (lf 10876100105) (lf 10876100105)) (node (lf 25412586125) (lf 25786604572) (lf 25412586125) (lf 25412586125)) (node (lf 5948486421909898250) (lf 16246153205772) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 16936995753126) (lf 16374054834188) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 14429715) (lf 213919) (lf 14429715) (lf 14429715)) (node (lf 8527424342803602) (lf 15415736556584) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393745) (lf 14523743888422) (lf 13040393745) (lf 13040393745)) (node (lf 28615217) (lf 12116654317604) (lf 28615217) (lf 28615217)))) (node (node (node (lf 51726981) (lf 49729) (lf 14317300785200) (lf 51726981)) (node (lf 5263726381305709572) (lf 12801165244432) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11056284680610858) (lf 8738255413472308) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 59093717) (lf 31730751592) (lf 59093717) (lf 59093717))) (node (node (lf 3896777227) (lf 207143) (lf 3896777227) (lf 3896777227)) (node (lf 14376787499) (lf 11840163174424) (lf 14376787499) (lf 14376787499)) (node (lf 38467) (lf 30118821966) (lf 38467) (lf 38467)) (node (lf 54851) (lf 8383657542163468) (lf 54851) (lf 54851))) (node (node (lf 54862479) (lf 213327) (lf 54862479) (lf 54862479)) (node (lf 6319525391) (lf 50364444) (lf 6319525391) (lf 6319525391)) (node (lf 5984022775292528652) (lf 15349713500174) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772939) (lf 6626913094231054) (lf 62772939) (lf 62772939))) (node (node (lf 5047131659050690568) (lf 13422886408216) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15718443541) (lf 26887622696) (lf 15718443541) (lf 15718443541)) (node (lf 30253883025) (lf 15349720840234) (lf 30253883025) (lf 30253883025)) (node (lf 13096641922902068) (lf 7331290688813092) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 6977933276680327) (lf 201993) (lf 25260226616) (lf 6977933276680327)) (node (lf 6319001095) (lf 13213483686928) (lf 6319001095) (lf 6319001095)) (node (lf 8740173341) (lf 25012237366) (lf 8740173341) (lf 8740173341)) (node (lf 63051) (lf 8383519566338056) (lf 63051) (lf 63051))) (node (node (lf 14038137640068) (lf 202035) (lf 14038137640068) (lf 14038137640068)) (node (lf 6588487181) (lf 25004373016) (lf 6588487181) (lf 6588487181)) (node (lf 7473132551373956) (lf 14519709476872) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124579) (lf 6203875723856908) (lf 124579) (lf 124579))) (node (node (lf 4938833749578622995) (lf 218459) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 12869137) (lf 8948396622106654) (lf 12869137) (lf 12869137)) (node (lf 8318658068976836) (lf 14525081352212) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31869474988) (lf 8596276678510612) (lf 31869474988) (lf 31869474988))) (node (node (lf 3899402765) (lf 13770111881256) (lf 3899402765) (lf 3899402765)) (node (lf 32930876053) (lf 12804923350060) (lf 32930876053) (lf 32930876053)) (node (lf 124627) (lf 15352406777904) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 6626916315456550) (lf 33353271) (lf 33353271))))) (node (node (node (node (lf 83591) (lf 65399000) (lf 12942094397482) (lf 83591)) (node (lf 50675353) (lf 50364451) (lf 50675353) (lf 50675353)) (node (lf 7664855593) (lf 8950872402335788) (lf 7664855593) (lf 7664855593)) (node (lf 60951) (lf 29985120312) (lf 60951) (lf 60951))) (node (node (lf 22722974341) (lf 211225) (lf 8601369972890704) (lf 22722974341)) (node (lf 6587436553) (lf 8950593766330384) (lf 6587436553) (lf 6587436553)) (node (lf 50689719) (lf 30113579066) (lf 50689719) (lf 50689719)) (node (lf 25475661) (lf 6626774849970184) (lf 25475661) (lf 25475661))) (node (node (lf 27824823943) (lf 198973) (lf 27824823943) (lf 27824823943)) (node (lf 31856089771) (lf 12804386476060) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877872708) (lf 15343538936844) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16799287838884) (lf 18817773580) (lf 16799287838884) (lf 16799287838884))) (node (node (lf 28635900563) (lf 209261) (lf 28635900563) (lf 28635900563)) (node (lf 7933290003) (lf 8739901728136222) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252632262) (lf 14527769911332) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29153841) (lf 6203878945082404) (lf 29153841) (lf 29153841)))) (node (node (node (lf 9710085) (lf 66975471) (lf 7330605104653360) (lf 9710085)) (node (lf 22051) (lf 58769475) (lf 22051) (lf 22051)) (node (lf 16255308313) (lf 52465710) (lf 16255308313) (lf 16255308313)) (node (lf 8670640303869078) (lf 16383604743228) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 11279883) (lf 218399) (lf 11279883) (lf 11279883)) (node (lf 23800925861) (lf 12802238986264) (lf 23800925861) (lf 23800925861)) (node (lf 98881) (lf 33336389696) (lf 98881) (lf 98881)) (node (lf 114335) (lf 14311932076040) (lf 114335) (lf 114335))) (node (node (lf 10884489741) (lf 206149) (lf 10884489741) (lf 10884489741)) (node (lf 6626779844921484) (lf 12531118139420) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 61710027) (lf 15344344770574) (lf 61710027) (lf 61710027)) (node (lf 6489412817325690920) (lf 8384070127462414) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 40185479) (lf 215423) (lf 40185479) (lf 40185479)) (node (lf 7664330261) (lf 8738116363905064) (lf 7664330261) (lf 7664330261)) (node (lf 10891858449) (lf 15352404156454) (lf 10891858449) (lf 10891858449)) (node (lf 41521) (lf 8315628480913444) (lf 41521) (lf 41521)))) (node (node (node (lf 10228231) (lf 201607) (lf 16378886672432) (lf 10228231)) (node (lf 24337795717) (lf 17474107488272) (lf 24337795717) (lf 24337795717)) (node (lf 49641139) (lf 8738942608244788) (lf 49641139) (lf 49641139)) (node (lf 59093705) (lf 32804497512) (lf 59093705) (lf 59093705))) (node (node (lf 10346570253) (lf 199979) (lf 10346570253) (lf 10346570253)) (node (lf 5372024290913567754) (lf 23125317656) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 100933) (lf 33341632596) (lf 100933) (lf 100933)) (node (lf 120549) (lf 6624851241478156) (lf 120549) (lf 120549))) (node (node (lf 28089588361) (lf 221519) (lf 28089588361) (lf 28089588361)) (node (lf 10628985224973326) (lf 53516316) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 31864494795) (lf 16383592684558) (lf 31864494795) (lf 31864494795)) (node (lf 8812479994762410) (lf 12938347837454) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 40185481) (lf 14594741413912) (lf 40185481) (lf 40185481)) (node (lf 15717386773) (lf 7895478133890088) (lf 15717386773) (lf 15717386773)) (node (lf 30253879953) (lf 29975171114) (lf 30253879953) (lf 30253879953)) (node (lf 33484557013) (lf 8597928093448228) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 5509489161) (lf 203021) (lf 16383181627448) (lf 5509489161)) (node (lf 5299825134215644166) (lf 17474107497488) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740170285) (lf 8738942876680246) (lf 8740170285) (lf 8740170285)) (node (lf 113363) (lf 8383657005292552) (lf 113363) (lf 113363))) (node (node (lf 14041896524420) (lf 214325) (lf 14041896524420) (lf 14041896524420)) (node (lf 14641550885) (lf 25809682456) (lf 14641550885) (lf 14641550885)) (node (lf 101959) (lf 15348101308424) (lf 101959) (lf 101959)) (node (lf 28627557) (lf 11701116228620) (lf 28627557) (lf 28627557))) (node (node (lf 7400970914441363) (lf 215393) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17064489) (lf 7893140329486366) (lf 17064489) (lf 17064489)) (node (lf 8318657665534092) (lf 28358791188) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 33349199) (lf 12114506833940) (lf 33349199) (lf 33349199))) (node (node (lf 9998687764228108) (lf 51206188) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 16791892478100) (lf 17065547160620) (lf 16791892478100) (lf 16791892478100)) (node (lf 15725791765) (lf 16385212210224) (lf 15725791765) (lf 15725791765)) (node (lf 65400503) (lf 6909078489036838) (lf 65400503) (lf 65400503)))))) (node (node (node (node (node (lf 9735) (lf 64868023) (lf 8387371883595814) (lf 9735)) (node (lf 10069194215795726) (lf 47212579) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 10911011033336854) (lf 7190141956287532) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 7755433910044820) (lf 15349722937394) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 4758337232222555140) (lf 211217) (lf 8317830725410876) (lf 4758337232222555140)) (node (lf 12529537205382) (lf 8738250581634064) (lf 12529537205382) (lf 12529537205382)) (node (lf 11122667829094444) (lf 28501911606) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 128735) (lf 11288275077128) (lf 128735) (lf 128735))) (node (node (lf 10615529999) (lf 219447) (lf 10615529999) (lf 10615529999)) (node (lf 6588484109) (lf 27420301336) (lf 6588484109) (lf 6588484109)) (node (lf 60658375) (lf 14526151952392) (lf 60658375) (lf 60658375)) (node (lf 28625477) (lf 8315212942824460) (lf 28625477) (lf 28625477))) (node (node (lf 3898878469) (lf 202083) (lf 3898878469) (lf 3898878469)) (node (lf 23801975441) (lf 8738115021727774) (lf 23801975441) (lf 23801975441)) (node (lf 6020121941324106766) (lf 15346766466084) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288293583) (lf 6626913899537428) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 83603) (lf 66975475) (lf 8316453919946794) (lf 83603)) (node (lf 50672273) (lf 14595423774792) (lf 50672273) (lf 50672273)) (node (lf 7664849433) (lf 30109909036) (lf 7664849433) (lf 7664849433)) (node (lf 126681) (lf 31999188024) (lf 126681) (lf 126681))) (node (node (lf 27022144137) (lf 220441) (lf 27022144137) (lf 27022144137)) (node (lf 7663276581) (lf 28491950096) (lf 7663276581) (lf 7663276581)) (node (lf 66945695) (lf 7472856570040384) (lf 66945695) (lf 66945695)) (node (lf 59095765) (lf 18280902664) (lf 59095765) (lf 59095765))) (node (node (lf 14177456430726) (lf 209815) (lf 14177456430726) (lf 14177456430726)) (node (lf 31855040141) (lf 23097530396) (lf 31855040141) (lf 31855040141)) (node (lf 14871377054916) (lf 15347297047564) (lf 14871377054916) (lf 14871377054916)) (node (lf 31247911) (lf 12938079401996) (lf 31247911) (lf 31247911))) (node (node (lf 14588969297028) (lf 202101) (lf 14588969297028) (lf 14588969297028)) (node (lf 5516420955041973266) (lf 33327476766) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 10892384841) (lf 16247770109988) (lf 10892384841) (lf 10892384841)) (node (lf 56881) (lf 11704337454116) (lf 56881) (lf 56881)))) (node (node (node (lf 43324037) (lf 33354305) (lf 6909079831214128) (lf 43324037)) (node (lf 91811) (lf 66684542) (lf 91811) (lf 91811)) (node (lf 95803) (lf 55617582) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 16246167885892) (lf 23374361) (lf 23374361))) (node (node (lf 53287563) (lf 204069) (lf 53287563) (lf 53287563)) (node (lf 23666707620) (lf 8736602387921944) (lf 23666707620) (lf 23666707620)) (node (lf 21998972465200) (lf 34143796296) (lf 21998972465200) (lf 21998972465200)) (node (lf 15491736383696) (lf 5780013988191244) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 9575653213214728) (lf 221513) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8316454742345868) (lf 17066889341980) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 14649955853) (lf 14522663851022) (lf 14649955853) (lf 14649955853)) (node (lf 32298539) (lf 6204150870201358) (lf 32298539) (lf 32298539))) (node (node (lf 78361) (lf 13422884311056) (lf 78361) (lf 78361)) (node (lf 15717393957) (lf 25008567336) (lf 15717393957) (lf 15717393957)) (node (lf 21271057) (lf 16385209588774) (lf 21271057) (lf 21271057)) (node (lf 64349875) (lf 8386134664569892) (lf 64349875) (lf 64349875)))) (node (node (node (lf 39654023) (lf 206083) (lf 16379155083314) (lf 39654023)) (node (lf 6345029317903492) (lf 7259544870211600) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 49112731) (lf 27427641396) (lf 49112731) (lf 49112731)) (node (lf 65385113) (lf 5005819820644360) (lf 65385113) (lf 65385113))) (node (node (lf 23257750155) (lf 216367) (lf 23257750155) (lf 23257750155)) (node (lf 16105367230114) (lf 24199063576) (lf 16105367230114) (lf 16105367230114)) (node (lf 5840189336935760900) (lf 28363505190) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124647) (lf 6203738284902412) (lf 124647) (lf 124647))) (node (node (lf 54862473) (lf 218453) (lf 54862473) (lf 54862473)) (node (lf 6589012497) (lf 65073180) (lf 6589012497) (lf 6589012497)) (node (lf 28105345677) (lf 15346493835284) (lf 28105345677) (lf 28105345677)) (node (lf 31871310509) (lf 8599299530203150) (lf 31871310509) (lf 31871310509))) (node (node (lf 15481371) (lf 83484) (lf 15481371) (lf 15481371)) (node (lf 32932981427) (lf 8741140020903976) (lf 32932981427) (lf 32932981427)) (node (lf 15421267873936) (lf 15348380230704) (lf 15421267873936) (lf 15421267873936)) (node (lf 17075377129652) (lf 8601226628356132) (lf 17075377129652) (lf 17075377129652))))) (node (node (node (node (lf 69253) (lf 16271069753) (lf 6626779413372970) (lf 69253)) (node (lf 41760407) (lf 47793718) (lf 41760407) (lf 41760407)) (node (lf 10915271640894486) (lf 7190829151060012) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 45639) (lf 16246163167282) (lf 45639) (lf 45639))) (node (node (lf 20573393543) (lf 220433) (lf 16380497285180) (lf 20573393543)) (node (lf 15829951136902) (lf 7050087903559696) (lf 15829951136902) (lf 15829951136902)) (node (lf 25416264365) (lf 7050093540704314) (lf 25416264365) (lf 25416264365)) (node (lf 108187) (lf 11425714031624) (lf 108187) (lf 108187))) (node (node (lf 4866634042318787590) (lf 205113) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 14642600461) (lf 30104666136) (lf 14642600461) (lf 14642600461)) (node (lf 8106588688450694) (lf 15352396292104) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 26511909) (lf 6908250365648908) (lf 26511909) (lf 26511909))) (node (node (lf 11416119813) (lf 204137) (lf 11416119813) (lf 11416119813)) (node (lf 23801712784) (lf 25005945886) (lf 23801712784) (lf 23801712784)) (node (lf 32132931275) (lf 15348108648484) (lf 32132931275) (lf 32132931275)) (node (lf 32139496654) (lf 16787446984724) (lf 32139496654) (lf 32139496654)))) (node (node (node (lf 3412485) (lf 65918651) (lf 8317828309491754) (lf 3412485)) (node (lf 25811300496) (lf 53577292) (lf 25811300496) (lf 25811300496)) (node (lf 8739121689) (lf 13218583964718) (lf 8739121689) (lf 8739121689)) (node (lf 108183) (lf 15350799304764) (lf 108183) (lf 108183))) (node (node (lf 7048439726935172) (lf 217373) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14107824677) (lf 34129116176) (lf 14107824677) (lf 14107824677)) (node (lf 66940575) (lf 7895481355115584) (lf 66940575) (lf 66940575)) (node (lf 49759) (lf 7331286930716680) (lf 49759) (lf 49759))) (node (node (lf 6581132813) (lf 217409) (lf 6581132813) (lf 6581132813)) (node (lf 25413638797) (lf 17065547159580) (lf 25413638797) (lf 25413638797)) (node (lf 14871377054856) (lf 14525079255052) (lf 14871377054856) (lf 14871377054856)) (node (lf 62770855) (lf 8316999649232908) (lf 62770855) (lf 62770855))) (node (node (lf 77335) (lf 215971) (lf 77335) (lf 77335)) (node (lf 8527424343074466) (lf 23129511976) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21274185) (lf 14522670142502) (lf 21274185) (lf 21274185)) (node (lf 28627505) (lf 8315216164049956) (lf 28627505) (lf 28627505)))) (node (node (node (lf 51714693) (lf 62049) (lf 8386823469955120) (lf 51714693)) (node (lf 5263726381306497570) (lf 10877012555792) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 7932237339) (lf 6556824327711796) (lf 7932237339) (lf 7932237339)) (node (lf 31765065) (lf 16383609986128) (lf 31765065) (lf 31765065))) (node (node (lf 53302923) (lf 200999) (lf 53302923) (lf 53302923)) (node (lf 23666706568) (lf 8737289582694424) (lf 23666706568) (lf 23666706568)) (node (lf 50690737) (lf 33339535436) (lf 50690737) (lf 50690737)) (node (lf 54887) (lf 9776970865676) (lf 54887) (lf 54887))) (node (node (lf 28089589389) (lf 216397) (lf 28089589389) (lf 28089589389)) (node (lf 6589009423) (lf 14182002491420) (lf 6589009423) (lf 6589009423)) (node (lf 14649952781) (lf 28357193742) (lf 14649952781) (lf 14649952781)) (node (lf 62248651) (lf 7330463102296078) (lf 62248651) (lf 62248651))) (node (node (lf 9855475836790792) (lf 42803216) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15719494197) (lf 25813876776) (lf 15719494197) (lf 15719494197)) (node (lf 28105874065) (lf 14523744937002) (lf 28105874065) (lf 28105874065)) (node (lf 16271059509) (lf 22038999076) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 52240007) (lf 222127) (lf 8597929972496434) (lf 52240007)) (node (lf 8034429470852228) (lf 8948394743058448) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8809037429298330) (lf 30112006196) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 42571) (lf 7327988395808776) (lf 42571) (lf 42571))) (node (node (lf 27560059533) (lf 207153) (lf 27560059533) (lf 27560059533)) (node (lf 88621) (lf 8738251655375896) (lf 88621) (lf 88621)) (node (lf 30791801541) (lf 15343269451784) (lf 30791801541) (lf 30791801541)) (node (lf 120515) (lf 11288811948044) (lf 120515) (lf 120515))) (node (node (lf 75283) (lf 217431) (lf 75283) (lf 75283)) (node (lf 12869161) (lf 7259546749259806) (lf 12869161) (lf 12869161)) (node (lf 31867640517) (lf 14523739169812) (lf 31867640517) (lf 31867640517)) (node (lf 16317982808236) (lf 6625951826855956) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 49100435) (lf 51199006) (lf 49100435) (lf 49100435)) (node (lf 25414683285) (lf 8953895522463784) (lf 25414683285) (lf 25414683285)) (node (lf 42515) (lf 15349722413104) (lf 42515) (lf 42515)) (node (lf 17075373451444) (lf 6626778876502054) (lf 17075373451444) (lf 17075373451444))))) (node (node (node (node (lf 99973) (lf 33484826840) (lf 8315629286219818) (lf 99973)) (node (lf 41760399) (lf 51213370) (lf 41760399) (lf 41760399)) (node (lf 64843431) (lf 7473128763594796) (lf 64843431) (lf 64843431)) (node (lf 42519) (lf 28369254456) (lf 42519) (lf 42519))) (node (node (lf 27022135943) (lf 202005) (lf 16245742162000) (lf 27022135943)) (node (lf 5513169417) (lf 7895062595801104) (lf 5513169417) (lf 5513169417)) (node (lf 25819444396) (lf 27429214266) (lf 25819444396) (lf 25819444396)) (node (lf 8811378329097370) (lf 11700591940616) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 27821153931) (lf 215355) (lf 27821153931) (lf 27821153931)) (node (lf 14645746189) (lf 41434140) (lf 14645746189) (lf 14645746189)) (node (lf 10890807817) (lf 16383591111688) (lf 10890807817) (lf 10890807817)) (node (lf 64342725) (lf 8597100238495756) (lf 64342725) (lf 64342725))) (node (node (lf 4974933053049678340) (lf 200045) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 91699) (lf 25811255326) (lf 91699) (lf 91699)) (node (lf 27836386959) (lf 14525085546532) (lf 27836386959) (lf 27836386959)) (node (lf 29153897) (lf 8597925945964564) (lf 29153897) (lf 29153897)))) (node (node (node (lf 5511685) (lf 33355375) (lf 8601227433662506) (lf 5511685)) (node (lf 30115180688) (lf 55674452) (lf 30115180688) (lf 30115180688)) (node (lf 8739115545) (lf 14594320924718) (lf 8739115545) (lf 8739115545)) (node (lf 126663) (lf 29979889724) (lf 126663) (lf 126663))) (node (node (lf 3938827) (lf 213279) (lf 3938827) (lf 3938827)) (node (lf 14105727497) (lf 20413167640) (lf 14105727497) (lf 14105727497)) (node (lf 34141729950) (lf 8741143242129472) (lf 34141729950) (lf 34141729950)) (node (lf 115423) (lf 7331836686534664) (lf 115423) (lf 115423))) (node (node (lf 10884489743) (lf 200005) (lf 10884489743) (lf 10884489743)) (node (lf 31859235493) (lf 28476202012) (lf 31859235493) (lf 31859235493)) (node (lf 54368971) (lf 16247763818508) (lf 54368971) (lf 54368971)) (node (lf 31773257) (lf 16786373267468) (lf 31773257) (lf 31773257))) (node (node (lf 14433815) (lf 210303) (lf 14433815) (lf 14433815)) (node (lf 92725) (lf 44063784) (lf 92725) (lf 92725)) (node (lf 21274129) (lf 28363485222) (lf 21274129) (lf 21274129)) (node (lf 53841) (lf 6626778608066596) (lf 53841) (lf 53841)))) (node (node (node (lf 6907426824589445) (lf 197891) (lf 8317829114798128) (lf 6907426824589445)) (node (lf 24338846373) (lf 13213483677712) (lf 24338846373) (lf 24338846373)) (node (lf 11056284680610842) (lf 24474840116) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 56994505) (lf 31733897320) (lf 56994505) (lf 56994505))) (node (node (lf 3896777221) (lf 208167) (lf 3896777221) (lf 3896777221)) (node (lf 5370334616419582986) (lf 7470927055968280) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101059) (lf 33340059726) (lf 101059) (lf 101059)) (node (lf 58947) (lf 5850795049756684) (lf 58947) (lf 58947))) (node (node (lf 28097979023) (lf 215375) (lf 28097979023) (lf 28097979023)) (node (lf 14910510631) (lf 17480549957660) (lf 14910510631) (lf 14910510631)) (node (lf 5984585725245949964) (lf 28357218318) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62772907) (lf 12938336301070) (lf 62772907) (lf 62772907))) (node (node (lf 9857679021583368) (lf 13424765463576) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8201194005) (lf 8950596987555880) (lf 8201194005) (lf 8201194005)) (node (lf 30253882057) (lf 14526160865322) (lf 30253882057) (lf 30253882057)) (node (lf 13096848483985460) (lf 12941300627492) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 70153) (lf 206089) (lf 16243057784888) (lf 70153)) (node (lf 7394315783) (lf 15412515331088) (lf 7394315783) (lf 7394315783)) (node (lf 8202775085) (lf 7050093003833398) (lf 8202775085) (lf 8202775085)) (node (lf 38427) (lf 6202225919532040) (lf 38427) (lf 38427))) (node (node (lf 7189451020506244) (lf 205107) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14642600491) (lf 7472301445513240) (lf 14642600491) (lf 14642600491)) (node (lf 8036082504795268) (lf 14521856968712) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 100003) (lf 6626088192068620) (lf 100003) (lf 100003))) (node (node (lf 39660179) (lf 207763) (lf 39660179) (lf 39660179)) (node (lf 8737020433) (lf 11840968480798) (lf 8737020433) (lf 8737020433)) (node (lf 7754883078391948) (lf 14526155098132) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 122479) (lf 6204151675507732) (lf 122479) (lf 122479))) (node (node (lf 8194894349) (lf 44123688) (lf 8194894349) (lf 8194894349)) (node (lf 12943601780884) (lf 13217241783340) (lf 12943601780884) (lf 12943601780884)) (node (lf 108179) (lf 29976743984) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 12941557526566) (lf 65400563) (lf 65400563))))) (node (node (node (node (lf 99975) (lf 128635) (lf 16240641863722) (lf 99975)) (node (lf 59063961) (lf 50415168) (lf 59063961) (lf 59063961)) (node (lf 7664855577) (lf 27693980716) (lf 7664855577) (lf 7664855577)) (node (lf 6165082517612825622) (lf 55365688) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 27022135941) (lf 213273) (lf 16386939738216) (lf 27022135941)) (node (lf 14105727527) (lf 8739762410133520) (lf 14105727527) (lf 14105727527)) (node (lf 50689695) (lf 33334816826) (lf 50689695) (lf 50689695)) (node (lf 25475613) (lf 7330462296989704) (lf 25475613) (lf 25475613))) (node (node (lf 10877042234502) (lf 199997) (lf 10877042234502) (lf 10877042234502)) (node (lf 25412589221) (lf 13216704909340) (lf 25412589221) (lf 25412589221)) (node (lf 5912387943877872648) (lf 14521858017292) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 118375) (lf 16236615331852) (lf 118375) (lf 118375))) (node (node (lf 28628560517) (lf 205711) (lf 28628560517) (lf 28628560517)) (node (lf 15450531347) (lf 27690310686) (lf 15450531347) (lf 15450531347)) (node (lf 7825252091006094) (lf 15352403632164) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 56937) (lf 11429459545124) (lf 56937) (lf 56937)))) (node (node (node (lf 18098693) (lf 66973423) (lf 12942899703856) (lf 18098693)) (node (lf 26147) (lf 58820192) (lf 26147) (lf 26147)) (node (lf 5622748059043647512) (lf 15420836846638) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 111193) (lf 16385215355964) (lf 111193) (lf 111193))) (node (node (lf 19682827) (lf 220447) (lf 19682827) (lf 19682827)) (node (lf 22726658697) (lf 13214557419544) (lf 22726658697) (lf 22726658697)) (node (lf 8740172337) (lf 34141699136) (lf 8740172337) (lf 8740172337)) (node (lf 115297) (lf 8317823746088968) (lf 115297) (lf 115297))) (node (node (lf 10884489737) (lf 209221) (lf 10884489737) (lf 10884489737)) (node (lf 8316454742348964) (lf 13218315528220) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 54367883) (lf 14521858541582) (lf 54367883) (lf 54367883)) (node (lf 120427) (lf 5992632319232014) (lf 120427) (lf 120427))) (node (node (lf 48050839) (lf 217471) (lf 48050839) (lf 48050839)) (node (lf 15718443571) (lf 24203257896) (lf 15718443571) (lf 15718443571)) (node (lf 25469517) (lf 28363509798) (lf 25469517) (lf 25469517)) (node (lf 124531) (lf 8597103459721252) (lf 124531) (lf 124531)))) (node (node (node (lf 6036999) (lf 201987) (lf 8390122004863024) (lf 6036999)) (node (lf 30783394469) (lf 8736601314180112) (lf 30783394469) (lf 30783394469)) (node (lf 49641131) (lf 25817022516) (lf 49641131) (lf 49641131)) (node (lf 65389273) (lf 16386966215788) (lf 65389273) (lf 65389273))) (node (node (lf 10346576397) (lf 203051) (lf 10346576397) (lf 10346576397)) (node (lf 25144153739) (lf 39869464) (lf 25144153739) (lf 25144153739)) (node (lf 11428729413) (lf 34146942036) (lf 11428729413) (lf 11428729413)) (node (lf 124645) (lf 6906326220285964) (lf 124645) (lf 124645))) (node (node (lf 46473869) (lf 211285) (lf 46473869) (lf 46473869)) (node (lf 10633245968061454) (lf 54041628) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 28105348749) (lf 16385203297294) (lf 28105348749) (lf 28105348749)) (node (lf 121453) (lf 8316450161850382) (lf 121453) (lf 121453))) (node (node (lf 40184457) (lf 42807320) (lf 40184457) (lf 40184457)) (node (lf 5552520258781471764) (lf 27692932136) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 15421268400328) (lf 16246161070122) (lf 15421268400328) (lf 15421268400328)) (node (lf 33484556981) (lf 8317827504185380) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 9804456457) (lf 206093) (lf 7331843665856572) (lf 9804456457)) (node (lf 5299825683971458054) (lf 6415944567515152) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740170269) (lf 25817546806) (lf 8740170269) (lf 8740170269)) (node (lf 113355) (lf 7328538151626760) (lf 113355) (lf 113355))) (node (node (lf 73231) (lf 219445) (lf 73231) (lf 73231)) (node (lf 8199099917) (lf 8950045084254232) (lf 8199099917) (lf 8199099917)) (node (lf 20746823) (lf 14523736024072) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 6626363069977612) (lf 30724709) (lf 30724709))) (node (node (lf 76309) (lf 217441) (lf 76309) (lf 76309)) (node (lf 12866065) (lf 23126890526) (lf 12866065) (lf 12866065)) (node (lf 8318658068973708) (lf 16246155302932) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 33349167) (lf 6626776460582932) (lf 33349167) (lf 33349167))) (node (node (lf 9998691925767188) (lf 24445217838) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16792832788628) (lf 45112364) (lf 16792832788628) (lf 16792832788628)) (node (lf 6128138514200037396) (lf 16797529073712) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973427) (lf 7331290957248550) (lf 66973427) (lf 66973427)))))) (node (node (node (node (node (lf 9739) (lf 127609) (lf 8388196517322790) (lf 9739)) (node (lf 19666394952726) (lf 47269428) (lf 19666394952726) (lf 19666394952726)) (node (lf 10915271776429094) (lf 8738254339730476) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 8600134121530516) (lf 14526162962482) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 4758337233296296964) (lf 213265) (lf 8388199470112828) (lf 4758337233296296964)) (node (lf 15829951401634) (lf 24465402896) (lf 15829951401634) (lf 15829951401634)) (node (lf 11122667829094428) (lf 30112530486) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 114331) (lf 11425701448712) (lf 114331) (lf 114331))) (node (node (lf 10611334663) (lf 198969) (lf 10611334663) (lf 10611334663)) (node (lf 14642600485) (lf 27688737816) (lf 14642600485) (lf 14642600485)) (node (lf 52792967) (lf 14311926571016) (lf 52792967) (lf 52792967)) (node (lf 28625445) (lf 8385581687526412) (lf 28625445) (lf 28625445))) (node (node (lf 7121154581) (lf 207203) (lf 7121154581) (lf 7121154581)) (node (lf 25950509713) (lf 24200636446) (lf 25950509713) (lf 25950509713)) (node (lf 6020685853485732878) (lf 14522669618212) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288291535) (lf 7330601346556948) (lf 34288291535) (lf 34288291535)))) (node (node (node (lf 99987) (lf 66975467) (lf 8386822664648746) (lf 99987)) (node (lf 59060881) (lf 52528712) (lf 59060881) (lf 59060881)) (node (lf 16255315497) (lf 33331146796) (lf 16255315497) (lf 16255315497)) (node (lf 111255) (lf 32002333752) (lf 111255) (lf 111255))) (node (node (lf 5921439234722948) (lf 211229) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6587435529) (lf 30102568976) (lf 6587435529) (lf 6587435529)) (node (lf 49114783) (lf 8739493974675520) (lf 49114783) (lf 49114783)) (node (lf 59095757) (lf 16236078460936) (lf 59095757) (lf 59095757))) (node (node (lf 14177456166022) (lf 211265) (lf 14177456166022) (lf 14177456166022)) (node (lf 25413638821) (lf 12392604915740) (lf 25413638821) (lf 25413638821)) (node (lf 7614145052117128) (lf 14523468636172) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 27037223) (lf 8316449893414924) (lf 27037223) (lf 27037223))) (node (node (lf 14592728181394) (lf 205173) (lf 14592728181394) (lf 14592728181394)) (node (lf 25146780339) (lf 34132786206) (lf 25146780339) (lf 25146780339)) (node (lf 13040393805) (lf 16383598451748) (lf 13040393805) (lf 13040393805)) (node (lf 29139505) (lf 6626366291203108) (lf 29139505) (lf 29139505)))) (node (node (node (lf 51712645) (lf 65121) (lf 7331292299425840) (lf 51712645)) (node (lf 84517) (lf 5921439209238544) (lf 84517) (lf 84517)) (node (lf 8202774059) (lf 58769454) (lf 8202774059) (lf 8202774059)) (node (lf 25473609) (lf 16383606840388) (lf 25473609) (lf 25473609))) (node (node (lf 40705675) (lf 207141) (lf 40705675) (lf 40705675)) (node (lf 12117354301576) (lf 21246262296) (lf 12117354301576) (lf 12117354301576)) (node (lf 50690737) (lf 27702369356) (lf 50690737) (lf 50690737)) (node (lf 52837) (lf 5850382732893196) (lf 52837) (lf 52837))) (node (node (lf 19499129481) (lf 203083) (lf 19499129481) (lf 19499129481)) (node (lf 6589011495) (lf 47737884) (lf 6589011495) (lf 6589011495)) (node (lf 14651005509) (lf 15347297571854) (lf 14651005509) (lf 14651005509)) (node (lf 28087851) (lf 6626363338413070) (lf 28087851) (lf 28087851))) (node (node (lf 7656975893) (lf 13426105548816) (lf 7656975893) (lf 7656975893)) (node (lf 15717393941) (lf 7261197358891048) (lf 15717393941) (lf 15717393941)) (node (lf 25469457) (lf 16795915839526) (lf 25469457) (lf 25469457)) (node (lf 64874163) (lf 8597240898675748) (lf 64874163) (lf 64874163)))) (node (node (node (lf 43848327) (lf 208131) (lf 16791473516594) (lf 43848327)) (node (lf 8034429471640226) (lf 7892863572529168) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 65894067) (lf 27696077876) (lf 65894067) (lf 65894067)) (node (lf 47691) (lf 5216926054750216) (lf 47691) (lf 47691))) (node (node (lf 27552717451) (lf 198961) (lf 27552717451) (lf 27552717451)) (node (lf 16103487915146) (lf 6556820569615384) (lf 16103487915146) (lf 16103487915146)) (node (lf 28642218693) (lf 28364553770) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 11288799365132) (lf 118467) (lf 118467))) (node (node (lf 28097979017) (lf 221525) (lf 28097979017) (lf 28097979017)) (node (lf 12869165) (lf 66649116) (lf 12869165) (lf 12869165)) (node (lf 31867642573) (lf 14522128550932) (lf 31867642573) (lf 31867642573)) (node (lf 31869737645) (lf 8390117441460238) (lf 31869737645) (lf 31869737645))) (node (node (lf 15482395) (lf 99868) (lf 15482395) (lf 15482395)) (node (lf 24340417173) (lf 30108860456) (lf 24340417173) (lf 24340417173)) (node (lf 108115) (lf 28366106672) (lf 108115) (lf 108115)) (node (lf 17075377121460) (lf 6626366559638566) (lf 17075377121460) (lf 17075377121460))))) (node (node (node (node (lf 71301) (lf 31773241) (lf 6908254392180778) (lf 71301)) (node (lf 81563) (lf 51211318) (lf 81563) (lf 81563)) (node (lf 48064167) (lf 25814925356) (lf 48064167) (lf 48064167)) (node (lf 61017) (lf 16383602121778) (lf 61017) (lf 61017))) (node (node (lf 22720877191) (lf 212243) (lf 16792815718460) (lf 22720877191)) (node (lf 86569) (lf 7190825392963600) (lf 86569) (lf 86569)) (node (lf 25953659565) (lf 7190831030108218) (lf 25953659565) (lf 25953659565)) (node (lf 128715) (lf 8314937528044552) (lf 128715) (lf 128715))) (node (node (lf 4866635141830415366) (lf 208185) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8199096845) (lf 33325903896) (lf 8199096845) (lf 8199096845)) (node (lf 102985) (lf 28355645448) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 7330462833860620) (lf 64346853) (lf 64346853))) (node (node (lf 11422415381) (lf 207209) (lf 11422415381) (lf 11422415381)) (node (lf 25816291472) (lf 7050089782607902) (lf 25816291472) (lf 25816291472)) (node (lf 32132931271) (lf 14523743364132) (lf 32132931271) (lf 32132931271)) (node (lf 34154075342) (lf 12939153143828) (lf 34154075342) (lf 34154075342)))) (node (node (node (lf 5509637) (lf 17488499299514) (lf 16240641888298) (lf 5509637)) (node (lf 30106267792) (lf 17482178690124) (lf 30106267792) (lf 30106267792)) (node (lf 16257413685) (lf 47737902) (lf 16257413685) (lf 16257413685)) (node (lf 114375) (lf 14527776202812) (lf 114375) (lf 114375))) (node (node (lf 7048439728771718) (lf 218397) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14103628297) (lf 10878086297624) (lf 14103628297) (lf 14103628297)) (node (lf 25818655902) (lf 27699223616) (lf 25818655902) (lf 25818655902)) (node (lf 48719) (lf 12937542531080) (lf 48719) (lf 48719))) (node (node (lf 10876100109) (lf 219457) (lf 10876100109) (lf 10876100109)) (node (lf 31859237549) (lf 45111324) (lf 31859237549) (lf 31859237549)) (node (lf 14871377053832) (lf 15349712975884) (lf 14871377053832) (lf 14871377053832)) (node (lf 64868007) (lf 8388193027661836) (lf 64868007) (lf 64868007))) (node (node (lf 8139287) (lf 199555) (lf 8139287) (lf 8139287)) (node (lf 8527149196461202) (lf 13216704912424) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10892382737) (lf 15347303863334) (lf 10892382737) (lf 10892382737)) (node (lf 55889) (lf 8385584908751908) (lf 55889) (lf 55889)))) (node (node (node (lf 43330181) (lf 62017) (lf 8597929704060976) (lf 43330181)) (node (lf 5263725831013024772) (lf 19339425808) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16524273195) (lf 6767930561817652) (lf 16524273195) (lf 16524273195)) (node (lf 23368217) (lf 16385220598864) (lf 23368217) (lf 23368217))) (node (node (lf 7118946179815563) (lf 202023) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 87595) (lf 22588444696) (lf 87595) (lf 87595)) (node (lf 99907) (lf 34144844876) (lf 99907) (lf 99907)) (node (lf 58983) (lf 6624438924614668) (lf 58983) (lf 58983))) (node (node (lf 38084233) (lf 218445) (lf 38084233) (lf 38084233)) (node (lf 14911036967) (lf 14594320924700) (lf 14911036967) (lf 14911036967)) (node (lf 14654151181) (lf 29967806478) (lf 14654151181) (lf 14654151181)) (node (lf 62248619) (lf 8315625528123406) (lf 62248619) (lf 62248619))) (node (node (lf 9857674860046344) (lf 51191824) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7664323093) (lf 8950047231737896) (lf 7664323093) (lf 7664323093)) (node (lf 30253883081) (lf 28364533802) (lf 30253883081) (lf 30253883081)) (node (lf 13096848487663668) (lf 16377276035108) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 43855495) (lf 211867) (lf 13494268229688) (lf 43855495)) (node (lf 85543) (lf 6556132301101072) (lf 85543) (lf 85543)) (node (lf 96829) (lf 33333243956) (lf 96829) (lf 96829)) (node (lf 63059) (lf 9639007623176) (lf 63059) (lf 63059))) (node (node (lf 27560057477) (lf 197939) (lf 27560057477) (lf 27560057477)) (node (lf 6588487205) (lf 24467500056) (lf 6588487205) (lf 6588487205)) (node (lf 28642216581) (lf 14518904167432) (lf 28642216581) (lf 28642216581)) (node (lf 120483) (lf 8314800625960972) (lf 120483) (lf 120483))) (node (node (lf 13380115) (lf 210267) (lf 13380115) (lf 13380115)) (node (lf 8737021457) (lf 7892865451577374) (lf 8737021457) (lf 8737021457)) (node (lf 31863442061) (lf 28358766612) (lf 31863442061) (lf 31863442061)) (node (lf 31871047852) (lf 7329639273875476) (lf 31871047852) (lf 31871047852))) (node (node (lf 49100427) (lf 26216520744) (lf 49100427) (lf 49100427)) (node (lf 32932981413) (lf 34135407656) (lf 32932981413) (lf 32932981413)) (node (lf 109267) (lf 14526162438192) (lf 109267) (lf 109267)) (node (lf 126583) (lf 12116935335974) (lf 126583) (lf 126583))))) (node (node (node (node (lf 71303) (lf 33484826840) (lf 8597104265027626) (lf 71303)) (node (lf 41758351) (lf 13770118172736) (lf 41758351) (lf 41758351)) (node (lf 16929599868054) (lf 8739766168229932) (lf 16929599868054) (lf 16929599868054)) (node (lf 60999) (lf 28371355704) (lf 60999) (lf 60999))) (node (node (lf 20573393541) (lf 205077) (lf 16383181639760) (lf 20573393541)) (node (lf 14103629349) (lf 8739487532224528) (lf 14103629349) (lf 14103629349)) (node (lf 25416001708) (lf 27697650746) (lf 25416001708) (lf 25416001708)) (node (lf 113245) (lf 8315212405953544) (lf 113245) (lf 113245))) (node (node (lf 27821153927) (lf 217403) (lf 27821153927) (lf 27821153927)) (node (lf 23801976485) (lf 22560657436) (lf 23801976485) (lf 23801976485)) (node (lf 14112033289) (lf 16385201724424) (lf 14112033289) (lf 14112033289)) (node (lf 64342693) (lf 6626912825795596) (lf 64342693) (lf 64342693))) (node (node (lf 24333593235) (lf 203117) (lf 24333593235) (lf 24333593235)) (node (lf 7933291059) (lf 26885001246) (lf 7933291059) (lf 7933291059)) (node (lf 32132404879) (lf 15349719267364) (lf 32132404879) (lf 32132404879)) (node (lf 56941) (lf 8388194101403668) (lf 56941) (lf 56941)))) (node (node (node (lf 9705989) (lf 13449173917031518) (lf 12255703884848) (lf 9705989)) (node (lf 18979) (lf 58769443) (lf 18979) (lf 18979)) (node (lf 16257413673) (lf 17068231524398) (lf 16257413673) (lf 16257413673)) (node (lf 102039) (lf 16246165788732) (lf 102039) (lf 102039))) (node (node (lf 11278859) (lf 215327) (lf 11278859) (lf 11278859)) (node (lf 14107824649) (lf 12389920552984) (lf 14107824649) (lf 14107824649)) (node (lf 34141727902) (lf 30115151936) (lf 34141727902) (lf 34141727902)) (node (lf 114383) (lf 13487298349064) (lf 114383) (lf 114383))) (node (node (lf 6581131785) (lf 202053) (lf 6581131785) (lf 6581131785)) (node (lf 31855037069) (lf 33317477404) (lf 31855037069) (lf 31855037069)) (node (lf 61709003) (lf 16385202773004) (lf 61709003) (lf 61709003)) (node (lf 31773225) (lf 8390117173024780) (lf 31773225) (lf 31773225))) (node (node (lf 40185491) (lf 211867) (lf 40185491) (lf 40185491)) (node (lf 8202250803) (lf 17477328722984) (lf 8202250803) (lf 8202250803)) (node (lf 13040392777) (lf 14525086070822) (lf 13040392777) (lf 13040392777)) (node (lf 53809) (lf 7330466055086116) (lf 53809) (lf 53809)))) (node (node (node (lf 69127) (lf 199555) (lf 8388197859500080) (lf 69127)) (node (lf 23264053893) (lf 17061789054992) (lf 23264053893) (lf 23264053893)) (node (lf 11056284680606746) (lf 7049680418534452) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 65385173) (lf 31999188072) (lf 65385173) (lf 65385173))) (node (node (lf 6047408653) (lf 216361) (lf 6047408653) (lf 6047408653)) (node (lf 5372024291182269986) (lf 7893139524179992) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102083) (lf 34145369166) (lf 102083) (lf 102083)) (node (lf 6381115388755739682) (lf 5991532539160588) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 38083209) (lf 216399) (lf 38083209) (lf 38083209)) (node (lf 14910510607) (lf 52465692) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113484) (lf 29967831054) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65918635) (lf 6909075267811342) (lf 65918635) (lf 65918635))) (node (node (lf 9857679021582344) (lf 13426107645976) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 15719492133) (lf 8739765631359016) (lf 15719492133) (lf 15719492133)) (node (lf 28105347729) (lf 14527771484202) (lf 28105347729) (lf 28105347729)) (node (lf 33484564181) (lf 8316453114640420) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 3359904263) (lf 208137) (lf 16380497262648) (lf 3359904263)) (node (lf 5298136284355380230) (lf 17061789064208) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8202775069) (lf 7190830493237302) (lf 8202775069) (lf 8202775069)) (node (lf 63003) (lf 6624438387743752) (lf 63003) (lf 63003))) (node (node (lf 14041896524426) (lf 207155) (lf 14041896524426) (lf 14041896524426)) (node (lf 8199099941) (lf 7894513913724952) (lf 8199099941) (lf 8199099941)) (node (lf 8036632260609156) (lf 15346490689544) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8530729332999330) (lf 8385306809617420) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40708755) (lf 211297) (lf 40708755) (lf 40708755)) (node (lf 12868113) (lf 6556134180149278) (lf 12868113) (lf 12868113)) (node (lf 8317833031813260) (lf 14527765717012) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29152847) (lf 6626364143719444) (lf 29152847) (lf 29152847))) (node (node (lf 12489861645) (lf 17480963652648) (lf 12489861645) (lf 12489861645)) (node (lf 16792832795812) (lf 14041878649900) (lf 16792832795812) (lf 16792832795812)) (node (lf 109141) (lf 16246162642992) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 22307434534) (lf 66974455) (lf 66974455))))) (node (node (node (node (lf 75403) (lf 33355379) (lf 6909079025907754) (lf 75403)) (node (lf 50675345) (lf 51216448) (lf 50675345) (lf 50675345)) (node (lf 16255315509) (lf 7895890987624492) (lf 16255315509) (lf 16255315509)) (node (lf 111315) (lf 58511416) (lf 111315) (lf 111315))) (node (node (lf 22722978441) (lf 214297) (lf 16799258171496) (lf 22722978441)) (node (lf 7661178377) (lf 27418204176) (lf 7661178377) (lf 7661178377)) (node (lf 66945723) (lf 34140126266) (lf 66945723) (lf 66945723)) (node (lf 24422989) (lf 7330599735944200) (lf 24422989) (lf 24422989))) (node (node (lf 7258857692533894) (lf 203069) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 23264578189) (lf 14591099686940) (lf 23264578189) (lf 23264578189)) (node (lf 5912387943877871624) (lf 15346491738124) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29151847) (lf 16786373242892) (lf 29151847) (lf 29151847))) (node (node (lf 28635902613) (lf 218023) (lf 28635902613) (lf 28635902613)) (node (lf 5514450355327091730) (lf 8951007962242078) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164252632206) (lf 28362985508) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29151825) (lf 6626091413294116) (lf 29151825) (lf 29151825)))) (node (node (node (lf 18106885) (lf 17557085609182) (lf 23649611824) (lf 18106885)) (node (lf 84643) (lf 17484863044704) (lf 84643) (lf 84643)) (node (lf 5624718865320142888) (lf 17070110579758) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 25473621) (lf 16795921606716) (lf 25473621) (lf 25473621))) (node (node (lf 37558923) (lf 198949) (lf 37558923) (lf 37558923)) (node (lf 23800925833) (lf 17062862796824) (lf 23800925833) (lf 23800925833)) (node (lf 17070649) (lf 28506630216) (lf 17070649) (lf 17070649)) (node (lf 12391577405141072) (lf 8388192490790920) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 9573450028423176) (lf 213321) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 8315629705185420) (lf 14042952394780) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8247326714725514) (lf 15346492262414) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 6625951021549582) (lf 29153899) (lf 29153899))) (node (node (lf 48053911) (lf 219519) (lf 48053911) (lf 48053911)) (node (lf 8201201189) (lf 6767928951204904) (lf 8201201189) (lf 8201201189)) (node (lf 21273105) (lf 29974122534) (lf 21273105) (lf 21273105)) (node (lf 30729779) (lf 12254093272100) (lf 30729779) (lf 30729779)))) (node (node (node (lf 10231303) (lf 203659) (lf 8601228238968880) (lf 10231303)) (node (lf 24338844293) (lf 21244165136) (lf 24338844293) (lf 24338844293)) (node (lf 49641115) (lf 8739492364062772) (lf 49641115) (lf 49641115)) (node (lf 59093657) (lf 16386969361516) (lf 59093657) (lf 59093657))) (node (node (lf 4829408839209325572) (lf 204075) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31590275755) (lf 6767789364766744) (lf 31590275755) (lf 31590275755)) (node (lf 13576213061) (lf 33344778336) (lf 13576213061) (lf 13576213061)) (node (lf 117443) (lf 10189300312076) (lf 117443) (lf 117443))) (node (node (lf 54862477) (lf 212309) (lf 54862477) (lf 54862477)) (node (lf 10633245968059406) (lf 17070915889180) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 31863445189) (lf 16795909548046) (lf 31863445189) (lf 31863445189)) (node (lf 28625485) (lf 8386818906552334) (lf 28625485) (lf 28625485))) (node (node (lf 56963721) (lf 51195928) (lf 56963721) (lf 56963721)) (node (lf 5552520258781464596) (lf 8951009304419368) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 14390073069712) (lf 16383600024618) (lf 14390073069712) (lf 14390073069712)) (node (lf 33484548789) (lf 8388196248887332) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 9808650761) (lf 208141) (lf 13494277670972) (lf 9808650761)) (node (lf 24606232199) (lf 7049263269832720) (lf 24606232199) (lf 24606232199)) (node (lf 8740166173) (lf 26891292726) (lf 8740166173) (lf 8740166173)) (node (lf 128733) (lf 5851894024521736) (lf 128733) (lf 128733))) (node (node (lf 6312697351) (lf 210231) (lf 6312697351) (lf 6312697351)) (node (lf 14645746219) (lf 8739488605966360) (lf 14645746219) (lf 14645746219)) (node (lf 27038279) (lf 28355620872) (lf 27038279) (lf 27038279)) (node (lf 27576901) (lf 6907838048785420) (lf 27576901) (lf 27576901))) (node (node (lf 3898878483) (lf 220075) (lf 3898878483) (lf 3898878483)) (node (lf 17064465) (lf 17063668112414) (lf 17064465) (lf 17064465)) (node (lf 106063) (lf 16383594257428) (lf 106063) (lf 106063)) (node (lf 29138479) (lf 7330463907602452) (lf 29138479) (lf 29138479))) (node (node (lf 9998691925767180) (lf 83502) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 93751) (lf 7190004517333036) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 28366630962) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 12941569062950) (lf 64874167) (lf 64874167)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313879a756899a24c4c4f760901a1478c4e0ae81e1313ce4200f817e73ca14646590ae4d083522fb8fa92bbc89211fa1562259cda06185cd225ceba027889211f81a22bb9d2643784da13288968778dba38c8e2e15d862a75a8a8a7568a9a8769d827519d7640698c67459d3e2008c4e62850df2bb9d260278892751876a1f687ce1f99d5a74f9d8218a847a3df8e0643796f24cbc51e15d9d1675d88024068f9e4d090ae46591de43eca5e0028745437dd8274f81a23ae8892751847e75a8a8a2a690de13485767459d76200901a602982e313cff620b8c4e40b50df2249d4611f8db236d84ba75d97561509d162cbc5122bec02e1734aef05b8602225967e1f69d59225c1a23ae809e2249d4611f84da36e8e3238b9d6a7608a9a2259d5a2a297fe1de9d3e0bc88b61d84a8b2be8cfa2bb48971e69801224c47e1768656193865218b9d7a7569cda7498e8205b981a2cb9d6a38c8892135851e15d870a1c19d167519d76390889673e8a8a0d48df626a8bee3009d821e6901a3ea93464d290b642f93164cb8e763b18a1e2a089e92a2c4760b682f274f888e20085b646e93561db91e61cf489775d8df675189aa7369d5a17682fa0fa806a1e588962a089ea27c8caa2968c6e86696621a99cf21098459225c16e3a090dd224cb2e75a8e321959d7a1939d5a1949cda18b9d26606816e3a085da1da967e73e982674f87d27608e067609d4673e806a0fa816e3a084761769a166839a1260d90ae46c85b622588922a290df3b181c64cc8a9f4ba90f92a2c3ea26a8a822a78a8a27a89f233c8caa4b78c0e4378d4a4bba1be52c870e25f96a586fd6c6094a1be560a19a265842211961bf0e58d7d60dc06a0fa89aa43c912648d934207189122a089f22fb832a21c8fa9609c06a0fa89aa05b847622382de16d91b242b90f244981c60c98a822fb89f159fc76a3a084761f387e67519d3e760888e3818f7e16d91b246e90ae42f92364d091e62428f9e21187412cbc652736862e749816e1959d7a3a084761939d5a1768e0a2a68b2e4c99d3e22385b659f91b14c9c07226887ce1f49cfa76083ea2fd81c627290f649bd35649b4b2f1949cda01c865675e8a9a38289a21939d5a18b9d26606816e3a08476176847e2cb84d636e8e2e7608ec64c9932e42b90be46c926e16d89ca222888e2fd9d3e8759cf92cbc652736865675e8a9a382864e18b9d263a085da11f851e15d870a7459d4675d8e422cb967f42b93263b14b2f75e9cda2a68e0a26d89a205b8e8211d9d5a46591b24c1a14616c85b636b9cf21aa888a2238f7a75f9d3e1d8803200f82f20909cfa2cb83ea1e58aee59f581b05b8e8211d85da11f802201580a612f809e75a9cfa2688e0a2a683ea07190f243d90ae42f91b249b85b6272888a2238bf674f9d825fbcf8a1d844c70279cfa0259cda015801e268847e36d8df23898e2e1319d7a7608a9a2fd89ca499926e42b90be46c90f61739d2611d8e8205b860216d81c622283ea24b9d595bcc47e0298e32134429705b9cda194817673c8296265871d4fcd7ee4fc86aa1ac9d2673c96f206485c55bcceaa75f8eb268685c25fb96f26069d1686f9d3a2319d3e87b980a254a1ea60d80da3c18b3660961ef2009d45461d35646161eb253a1e70a88239606ceaa3ac97ee5bc85c237193f2035851a03588ba24d894e7569d46606823a25e82a274e56f375f9a1a73c8b3e6098f06084983625596f1878ceb206685d1877e1de73e9d461e587761e99d5a74f9d822308e2e3e2876200884d9877c09e1368dba38b9d46760879a1de9d5a74fa1db230a1d70bc87614c2d0be4c28dad86fdd164fc86c25fba1be1a6869e73c9d7e064a1d33aa85cd3b9c8b61d5875a0088dba1364edf3b78db63b9614711d80be1a984f5850d10a092d36e4594247091802e092613f756897e7515d6f75ba1463cba13d75be1468505cdf75b9d862a69cdd873cf5275e61cb02d8e4213d61473d48f3a85161c70648e9e17561c33968e923c952874cf928586fdd1674e868e74961bb35a8bde3298c7586dcd6a2e58a6a2ce61b3061863207861af3aa8f196f7dbe26f78c7586ac8c61d98dd617548233e3848a208876623188ca06761a735c896d416c8da415d05a4158ded297ce4213e4a532978c4629461a326a8c0238a89f13a9cea63a88d29867ca7634a8ea22d0619b33183c1865d3664af61933508bfa0fda18f4b0a18b4d69155861d1524d992f14acca622a950d743592b185fccb635a8b9e85f8cfa362618335b8a0629a8b922ce617f2818d6a2e78b3985ecd4a5d0617735a8baa3538d893c8ceaa1754f1f3c88dc63c761730eaa16f459936e44d537f45d92fe4df616b0f288ee22a61671bf8b7e06c8281858cd660f1a15d63dc72e20458b731a8c4a0528a55629c72e23887b9576d5da62998f620e98b5576d5f2576883257158a72168842629615f0da840d856c1820628d29855cdde36d809e13661530bc875d853c46e127614b02481e5) (ReplayFast.packedGroup 6 0x85157532518f1559fcdd63c550ab42a80154fcce9e173534f09687014d1cf6e75d533711c88021d050b342c80154cace263b553273ab8d2927cc9aa2b789f14c6c9a23848bf62724adb11f809e1f684d92afcada2af8d29499c5da2688ee23848bf62a090ae27251df4d791dd452c3aa436d0da45251eb3478af1478d1e64d591b9467c9aa27c51270388c75437d0163e750c749c90bf4ce934d42bc2de3df847a499927242b90c6477912e4d387463e888520c850b703585113b9d3624744edb142850e00b8dc61754e9b4349335381d35e4654df311f80a638c84d52ccd0be46740db26b80da2cc8e562864a5f3b489233a58e9a34a489700f85ba1d8489311f8e2e3e284da008875d0a5c47e2249d462259cfa0a5876a1dd87961e99d3e7569d8238b84da00888b65fb487346684c74d891b50a5c89673e8892751847e0a585765bc9d6a1318eda2cb9d2624884d2006850a1ff881e75d9d3e37f82de21c888e75687de7608bf64068f7e297874521cc8920a58b2e749857611f8922134801a1448e5a75f8e86142881e74f8096736816e1ff8eda13196f275a889673e887224487de4799d5a42f85fa46e85b5248c89673e8e2e76088920a585765bc8a524ca9d4675d901a37c8db22cb9d263b69d6a01e89a211f850e14480ae0359cf205d881e74f82de3df80163e8892242a4b2f15d847e38184d236c8db62cb4edb15d84c6224847e11d847a7499d3e38184d236c8db6143874e1724e07006801e1448dc617344c722496f275a847e13384c61324a5f3e891de248d35e4d0487373e9d822fd8e1201e89a27519d3e1fc82de3df891247790ae44992664d083260c889ca3e881ba21d88722669751244c2de1cf490f43191e910bc3ea05b85fa24185aa46c92350a5c90e7609d1611c889673e8892751891275e8922756842e74985fe0a5805602580a67369d6a2a283ea05b8e0a2a697fe4c981c674f90f20b7880222390ae477873d0a5c90e76089122489d5a75e842e74985fe3a08e2e74584722259cfa2249d4611f84da1f49d3e0b78802223873e47990be46e829616d442f2439d8224489227568e2e74584722259cfa2249d4611f8e0613484da14787d275d9d3e0b7880210b8166064818673c9cda02f806a297919a42d90b2478801636a874510bdcfa74f82de39084726849a1a17385c63768eb23aa888a2349d7e1cf91e242d919a13c8a5e1ac80ae73c80520bd8c6e10b8b360934e0775e847e007809602985ce7369d6a2a28eaa2a6862a4fc9d7d248dd7a38b889211f87de136801e02580a67369d6a2a28a9a5ff860274988ba17149132439d8238b9d1611c889673e8892751847e2449d5a1f7898e13384da248851e006801e22288ba22d9d767499d3e39082de200873e47890b6466a14673c842687949132439d8238b9d1611c889673e8892751847e2448c4e74985fa736809613484da1f49d7674f8e420b78802223873e47890b6466851e8518e067519d76407890e7608e2e74584722259cfa2249d4611f85fa736809613687d274f82de200888e1cf887e477935e483491322488de2439d8284f8e2e2449d26313ce9e3b549132659d162248c4e73c86a65fa490f745931a75d88924379d3e1ff890e11f87c23b9490f751901a37e889673e8542390891239d8a1e4ca8faa4d390c649c934a42f923e4379d3e2438ed94ccc9aa0298e3227a4edb224a1ce3898eda3a48f3a75f490f2259cfa2a0890e75a89a201e89c9243c8922259cfa11f8e323d49d7a2438dd63b5532b2fb8bf675a8f7b26a80a638c89ed244c892751901a37e90de74f889673e847e4c590b648e932a4d18faa3e78bee2fd8da23de9d6a26a80a638c89f21368a821f09d5a2439d7a3b1862a17f8f2a7369d2675f81862318f21243dd5a1ff8ade73683ea84f890e244888a17e8766749803e3a785d14c6dd164379d3e2259cfa2249d4611f93321479d7637e901a390967e2fb8bf675a89aa0298e3227b84da28787c239d931a431921a84f887d59fdd164cc9d762249d464068dfa147847259f90ae4658a5e02f9cf25d5921242d93463ea5757751887e25d8c4d59fcdfa4d08fa94ccc89673e889275196f275a8e122fd9d764068faa150934642d921221f89761c551b34d791b14cbce9e3b650df11c889673e889275182de3df88021d191de42b934243796f275a8e122fd90163e850df2249d4620084723df889673e82de1d191e242d919a47790ae483851e75d901a297887e02f8e0725d9cf2313c2a21c74897224847e027889675e8e2613484da1da87ce1f99d7674f9d8237e8c4d2bbd36247848970278892751847e2259cda2bb876a1f687ce1f99d5a74f9d8211e8f7e3818c4e1348db236d9d764068f9e4d090ae46591de4379d164cb8742222888e7498186174532f1ff850d43ec47a00280ae1d187fe14550df11e854220090f9313cf7e11e932e7514aef2259cda0278892751847e13684ca37c8e2e15d9d767609d162bb9d26)) (q (ReplayFast.packedGroup 6 0x4cf9299445d33e44551af4cf91ad447d35a44742e74d682e547dd35a47d51234d99121433d36643352974d992954a3d36e4a352234db9221492d24a4c8527b4929279441d2ea44150eb4ba90e9486d33a486512f4ce912d36bd35e36b50ab4d790a9440d35e4404daf4c18dad4b5d30e36b4cf34b98cf14a3d2de33c51234b88cf130ed2da30e511f4b58c39299d28e29942e744882e5433d11e0b940174338015430d0c200550bb42e80158dcce4213ec47213e440f359840d8dbcc9635fcd5a35f4c0732a8d52301636b332a32d4c6c07a4c6519711d919542dc48242d61d3121a1d1871c48687148931f4889186bce5a86b4f231218f21136c47e13644d711f84d5278c9aa27849ef26a89ed3e4cbe63e442f72fa82f5133c47e13344d311f84d1132c47e13245171208515146c48214645c712185c5362cd6a36245131208511143c482143450b1208509305cbde3054c0b2f78c09304cbde3044a7f26c8a7d279c9aa27949eb26a89e92cecd6e2ce4a1b26b8a19175c48617545cb12185c9174c48617445cf12185cd2cfcd6e2cf4b3735b8b352d0cd6e2d0507f35c907d1d8c48a1d8476712287651d7c48a1d7475712287551d6c48a1d66153122a151878c4868784b2f18b8b2d85dccb685d63672828c758d8c40a33a8b098d7ca062e88a5987bc3623258d5a0eaa27a87b635b29a8af18d5c08205363530b2815d8d3c362205634b35b8a0631d47b71e987b67e463473fb90314a7d2fe4a763433e5902549fcf9640a4a3749f8a358cfca6a8cecd4e2e58ae58cdcbb2116631f359835e103622f350831289652834d6928145dd17688b8989498e31e26251634989161479d3564796333455a2760e6622323b872e81c522788892258cbcff640c632b411a2918c9c1d60144bfb2f48bf98c8c1b20ff621f0c38d423e6a21d8c7d152494631b27e8a39472d33e47286bd8c5d2a244262bf351a2bd8c4ccca40a62130c7a2118c3cfee40a630b26e8a358c1c31e0fe630345b920620550cb00592ea43262ff0d783a18bec0f60ea62f72f482fa2ff615f359a15d8bcd15244352cb4bf92c9446d26244662ef0e6a27644452a34db92a14fcc08207843af12193f10e6c3ae30883998baccee33483f98b9e27649562e33088c1e20562df2f48c860c78f9a3508bfd301cbde30162db06c8b560a061eb2f7a1e98a5cc8a8a562d78008a9677a62d313888158b3d33e47262cb0c483f9303cbde303618b89483a144fcd4606c913e86283f50cdc3420cd80518b1ce6a28e62c30f288ee0c383f98afc1b20fd62bb29a8d298adc31e3508f9a88462b32c8824504bc12e04680518abc8128aac8aa480d2028a9d36648951ff4db91fd8a8c9fa4b4d36e4b48c39400cffa4008ded8a7c72a204537b4de92af4cf92ad8a6c0fa0ea62970c483a163dcfe220f98f58a4c72e85a4c0f0cf8c0d8a3c74e1fc628b08ca1818a1cff640a628303e839d89fcc8e2e18d7d74fcbde74f517b4989179481d35a481627b4bda2774d6913d89ccff23fa8ded4d2d3564d262370d8a27188ccd5a0f38d7e4bb936e0d7a231459e23645962733258d5a0f3a24a103626f413904a37b626b1aba099899cbde3548c0d898cbde3034c072738c05897cbde301625b0f288e60fe62570fea2534549139893c3c60d7a202103624b85b83a1058c35e4af415f057801a05862473ec8fba37b62430c4a2132f4a21188fc72e45da16a4bf923188ec83a20462374db92ed88cd166103621f3228bd2887622f4bf925d4dad36e4da622b09583f5889ca0629652bf35983ce103527f4af936649f52c34d692c1888d3664dc621f2ff83a2886d2be4d99139885d2be4d99169884cbfe4b0935a45583f9883cbde3ed8ea637b620b4bf9175454d36645462070f1a162880c3fa87fd1664db914d87ecfee87dcfbe87cccae40a61ef3258d7d127c07e12761eb35489ce30261d3061a1d1879ce623978c75877ceaa3c561db3778dc6033851107cc09207c51474bf9145875c18607861cf477917d86fc5da3b561ab3878ed53b9cee646061a36868675855c19634a581b3a785c907dc48a60641ef07b801e07d613f3718ed5760c34a0e2888575eccca0f04afb3968eaa2be851975dcf8e40a51b738a8fc9465ce861ab817616c4d8f02f86a611b919613d8d8e366849a73c9d69465c46e465919a4d7936245f91b61268d9275a52434ce9241484c46e380901e126887e46093624845d6b05d86a616c5d47109895d74fcd4a3035d27330902d745c48a207876686a8dca00b851973ec9a22a689c973cd1b245f5cdb006823949dd2ea49d5a1b2b08ae234a5a170bc9a0f0248345628ca0e01458372688bf627157ef1a481765fb58271228dc6375851a00c8765606c02e00f851a3728765602c46e38587ae12657ff05a825a06f57ef11b85de16a57eb32a8c754d4c0a23008351434c0a286850374349351409d02631290354d1ce923b542970a5934674e43df0f783da014575746e8b32) (ReplayFast.packedGroup 6 0x77465478279e2a17ea02d950c09e94fce2e136639f0d7a24a8c74a3734f8a6228d8f528e7640303ea40194ec36a0d8958994dcd3e2ff653334c8bfd94bc35e892652b34f8aae8e68bfd949ce2619b84d9948cd7635c8971947c3620e8651b26e8bf9945cf9a540651305d869216a650f19283ad942c7061a252cb4b291f9941cf9a58552030d8872e3f9a32a4808811940c4c647464d39348a49937c30e93764ff0d7816245b901689da2950d5d16692f434f0d580220d354df53798458e5e16e90655af0078151537d5b6607965e56b94de111a3965be90825378456538984e88a8f96901ccba8a1622b0d783c63228312350a37a2ff92ba4b3824a458a22a1026397607894661458070f18c8a0c48d4232e8ff640a8f962ff92ba092a31d5f9c40e8858bfd537d5b63508bd211184560c48c8a5f994de53896fa6048d660f1835e9028fe244d913a09292d2454840a27d83f607e820606c983a86d98315f9cc8a0c48d4253896fa60483c60d78fe6858916a45b915289d83f60e781b28e5983285d9821537d84e32e98523228312350893e3fb94de90190295bbe16e85854df4ae824a53796fa9069811537d6ee60194de0d797e592ce4b2453401706c81a6270927a00564fb02581e193aca864a355af56ba4f55bdc6e60a155af61195b693a981e56ba4fa25096f593ed81e4239852924c94a5be55af93a95ae597984a0c48d4260798125be836210f94e22e3a4be4bc92f6865a2762ff839e3e580fa9248cc260864eb93aa4f54cace9e4ca64f7929984993ad84659795ae56d981e93a894693c64eb607a4ea24fa4f3614a4ef423984993ad812612835e93aa41a60564eb0c48d4245a916e092a19689d92ee2ff8bfa0e7a24e3e589b603a8b8287b9821939e3e22c464e333e8d89937c83a0e862fb21da2f9936c18617364d747f9135934c08e46764cf26c8d29932ce2e3f164c70848409930c9fa0828b1192fcd3235f64bb09292ee4bf64b71b982020a157e792ba41a5f964b3092a41992bc20210564ab89b907d929d09a61364a30f38411927c096136649b0928161925ce1e3a48ded924d84a426908e613a30e6146417081a4162c3583f081840956bd5ae56a8c9660f55af3228c7e56b648f49e9191922cf0e3c28ded920d07e3baa4822c464870f1840d286ca1a31d64834ad917a104641f907840991fe2da3cd8aad91ec24a10463972f48d660daa15e45aa39645b64774c2923d91ccf863f2646f05f81e191ac2d22cf64672818b35918c3c60fe645f049837675e645b02689e5915c09a914ce2a27b644f27ea27d912c9ee3888af1911c0d614664434598d7d90fcfee41f643b1078d2990dcc4631b83c190cce32467619b052a19990bd2ae4be64279098bfd90acbfa909e196908d2f235f641f30c8b09906c3ce857641733a8409904c0ce162640f45483f589ee27a893640b0d888528a54aa726d8aa5901cf962ff64030d782060e7a3ff89d93658fec9fa081a3fa4d9637b8de8bfd8fed28228e63f726d82fa30263f33478af58fbc08e05463eb03181518f9c15200c83458f8d2ae45c62f73e5a2f58f7cae602689ed8f6ccea2a963d702481e18f4c08605463cf00f83458f2c0822ba63c73728fc54d9d16e4aa93658f0c08207a802e05463bf29c8ae98eec36221483a98edc08e27963b3387902d8ebca6e34a63ab32e8d898e9c35e0f184098e8c146330a35d8e7c9ba2fe8aa28e6d29a4b14a3734f89ba28d8bf98b1c9fa8b16397865911e2888bf98e4ce2a27a638f29a8b353f6cefe2c44fcf3f68dba3f3638b33a8b098e1ce5a146638330593321fe621335183128a589ba88452d743292d58dfccb6362637b886839d8ddcd4a3298d898d8c0a638c84d989fca622c1624f34ea36d890cc6a40c623329a8b39884e21a2fe620f42a920d87bccc22958c6a40b61cb0f1a31d869cab634a619f3538d89864cef62c15d6b212a1ed745c0860238c0973ec3820348c75629c9da897581b2a88b064a89291499c77a499536f3eba20d4d9cd5e8d85363350a2114d7cd66893535b350a24142bc77a42b5213156921143ec48243e442f11d842d4d5cbd2864533f3f9a2d14cecc9688c532335ba19d208c03e208530f35da1a54c1c83262947b71ec87b54bfcd5a89f449f386849d4bac8c67454edb1218ed94b9c48660652e311c9d694b7ce0a73e4afb1218af9225c042225491311e89114b6c5468724413359841113bc47213b474711e87451d0c47a1d0474b11e87491cfc47a1cf44f711c84f513cc47213c45b311d85b116ac47616a45b711d85b516bc47616b49c326889c1271c9a227149cb26889c9126c46e12644a711b84a52c2cd5e2c24bff2f48bfd102cd661024417359841541bcd6241b4b173578b152c4cd5e2c44b073578b052c3cd5e2c344a311b84a1125c46e1254cf34bf8cf1457d2fe45750bb4d590b944ad35644a50e74d590e5485d35648550b34d890b149ad36249a523b4d89239460d362460529b))) (q (q (ReplayFast.packedGroup 6 0x1b0846e176867a19d9a2e69b8f2616b858e5328e9235b8d7235a8f1238e9b0a4b68f726dd8ad60af8bc1532da360a494ca5fb5a37094827a5fbcd7635b817e08f80ae3a48d7235a8f1238e84f66dd8ad695e45af35b8d7235a8d766e280b613b84f61ff8d9a16b888a25989761c0825209e9a353c9cd6e35da65635c8d763c99c7a6ae82625fb8702222888e25d9c22207896569bcd6e35c9bc26ed92da8709b5d68bcd6e35d9a420a48245676d4c231786c299399da19e9a2e19d5a4335b8d72690a1c269b9a8e1a39a8569bc6921a69b5d690dbc21a49ab968bd88668b82ae35b8d6a72c8f7268de5ee7274f273a48d6e35c8f25676d4c231781ca176876a99b864a69b99da6988e02126917e381a67268da6526905a3735b8d7639084f602b80be68d8192093667335b8d7235da1c2690869a68d819299c666f530a66e317667b25e9c4d99dcd6e35da673031824d99bd8866dfdcbe3d69cb16c2db7e6c29aad999ce8616c6657035817e09354c33d28c5f072876a31794c245f8e06995863618c9a6a9999a429948f2e69b666718c8d6e35ca66668da63a99ac0be1aca661999c63235b8d7235d8192091824e1c380ae25b8f1e1ff9a6e39184f9995cc5e6fec9965c14c5f072a64e176876a35b8d766949bda6fe867a6e58c5e45f8e0646c98866fd91966a4817e09380d602b9b621aaa6616feda5207285da1929bf97e1c0ce0145bfb6f69f861da9bf2383849a46292420619bda6fe9bf23c88f2e6fd5f8725f9bd16fec88a2425bdf9948589602cf2a6fa4c5f11b8c5e3188c66310849e125980a6f780766fe8ade4349ad5530c5da1268e0238394c16c2c0be13d54c372a866269841cb9939a3e9958d7235d81ca5308d7235d9a7f24689695c1cd7235d94c35c1930d072db1235b8d7235d897624781ca1c387060918f1e69f9b521aba63e53041cb6c485da35b8d6a35d9b1a19e98866d48e861a581ca0919a7e05d9f8609aa5ee6ce41cb1a58e861768d6e35d82520729f861c0800605d91d669f8b3209380d66c2a66339184f5621cd6e35c8f1d5c1e64225a54f735b8d7235d9706621820653d665f3b28ded996c17e08f66579939a3e18c9b1a192a6566d2665335b8d7299466573d69b41994ceaa3c954cf0648f21532cd6e35a94ca2d894cd990cd0e342a641993c4aa991908e992cd6a5f366173efa615991cd725f764bf31fa4bd990c74e236663f35b8d765b482065d84f273968f2598ecf1e69b5f877e1870198dce5a42d663301b84956c9cd6e35d8192035824d203c80e70f9bd21549b2598bccca40c662b1e5879e7ed480f2039bea1569b19203c54a1599b41202c80e30d8809989ccc23328159988c7ee30087e9987c062853650303880d62ce60c73a48e5a2c88f197e5c06e8535f8794085b17d8d27a43b5f1705b868e16c520320e92017b7dede7c59f961e1a0c57c3c79e1dd9f617b7dede7c3879e7e15edf1dc87767b7661b3a48ed1985ccca8a1618f2ffa18e8af66133068c3235f9166103660f7859f6a189a095752c5ca17581861a253373df9335746c2ae0b28ae9742dd1a7e69f4214f9d09746dd4a14985567465d4b752852a7fb577339a9771736dcda079660b982a0467ea85de824660b98285e21819f55982df7217ba025981c0860565dd77759fa617c9e45775c5fa17b9dd5780e042780861e7d466031fe82f21d965ff2fd97c1972e5fe9729dfa17d9dd1972c60297265ff7939fae17ca04997ee5fa17e861e7d665fb78285ee77765f7007803e0d265f300680320d265ef2b58bc197ac3ba053500300d803a40065e7022a5e338984d1909cc7e90965df4079e31976e41a0d5cc7e0d5536323b9361975c1b20a265d32e58d89973ce2e13365cb1899f4d971e15a8f56423454a421970ceaa17265bf16084c992ccd3a92ca461862c362325a18996ec03e0d46447321a2b5100ce5a91143f30fc8cd610065b72c38cce35f65b3059805196bc09a05f81e596ac09e30565a702780a630265a36328ec26004cdb3368b05967d1724ab916e359820627e911e3368b09903e40e45a659745a81b2351a40d964cca20e861533298d4a9648f8a854a595966c3d611765973f28e2a3026593898a25e0bc80a20d161eb32aa1e9963c0920268c09047c1320478051949c096949658b05f824189ee27a8a56587285822e2ce658392389c1005c1aa00547bb8b7831e23b872e1ee657f43a931d862c30e34ea18a8b0657b2c88bc195dca622c365734209551958e562956a419864cb7229889fa864624b0c48c8a0f1a2498aac72e8aaa561939c9fa939656f420955995ac8ee63962a3357a2a1959cca203ea3b9958c36a63d655f29f8d29956e20a48264e7084a4039398409892c36a892a15d4b2c9fa90047bb4b287b9955d18643d654b952a55a955a01a1879df1956c5de182860677e655717b85f2785654b9529f6a77285fa7d1654b9529dc61849f4d954c5de1838606812654f17b85f6825654b17985e2) (ReplayFast.packedGroup 6 0x156880e1fa863618c873a03380861448dce0149caa6989c160b68e0e01b873e87384a53c9cbba4c34f03671909666f4ee761c997a3c1995d39fce5a1434daf625988e42198912eec12e1da8d6e35c8d6a2ee8dae6a99bda1c38f1e71e8e7e6e986ae3b94e7f35b8d723c79c7a176862e18d863239f9b2d36bcbba25d812e14785da1da8dae2659a922039bd23c09bf66fa856e67d80ce1428f266e586423ca9bf1439ca9e4914f2746591be490890a223881e6f24f032658bba6a48dae04b851e35b8d769948e5a6e5850e990881e6f2888e64b986608497193b1cef66204e9b3cb9b4939fcd6e35a8f027119a5639f8e0e01b84a64648e9a3b18a822a58bc270d4f0335b8d6a1569a6272a806e39f8e0e12991923a68ec62a08a962f09c9536bc99636b4ee753d8ef6423987936bc12e6f49b621509be92eec12e35b8d7607e82461c38bb9343c0d61424bbb35b8d762ee9a920919bea6f4856e0a799f52eecbba6ab85666a74bbb35b8d76091829e3438bba6884d0f15a856270f4bbb159856a680473b1ce856e1559b411ceda2215699ed0b8c06a0fa979d07fc0ce14441cb033850904bc1ca3c981fe04b873a36b8ee63438d6e35c8d6a0b88f1e6fd8f624239cbe5d9864269042e335b8d722ee82e25db4daf0728f2607f812e1ce8dae53582a643981ca07f812e1ce8c6231096460fa8f026b58f766bc50e73c9812e6f68f767184f031f9902a35aa6465f590865f34daf35b8d760948dae0918ee76a98ee61f993ee69d4ee76a78c623109ac240a94c904bc99604b4daf5b6a63d1cec1fe04b89763c981ca06885da35b8d7235d868a19d873a091a1c6064824e99d825222288c636b8ee61c08f1e0b882a63dd9c9d0b8cd6e35c82e13b9c0ae09489761da91d64749186439923a98c9b2e67b8906016810604283ea0e29aca0a9a5f21fb9b3a3008a2a6cc4daf02b825225d876a6c69bda67d806e98c918a463924243a8906041810a0fa838a6b582a697c87ee6f98c0228a9be11cec1ca07f812e176876a35b8d721ce8d0e36b8f1e25d8d6e35a8d763b9908e5b782125ed4daf1ce8d0e5da8d6e3c197b9343cd6e35c8d765b997be084976d2eecefa3bd97611ceda926ab98863d09ab90b8cefe34341ff04b8f2607281a2176876a12a870619d9bde5fb81fe6ae8f4a6a441ff0b881fe1a88f6e72c41ff0b8816a5e5a63246390ea2a7918a490917e381806e0688d6e35a8d766fd9bda99a9b6207f99f609580b204281c20418a1e2a0838a1178bba0b541ff6fd816a01b846e25d8d6e35c8d766fa93de3808e3e24181be222820208281fe948973e4f4881e3c090aa6f2873a36b42e35e5a63246091d246390ea2a7918a490806e25d8ee64d39bd26f682e26fa93de241888a94887fe48453df6fa83ea6b583ba4f742e34d399f609580b2041838a0b857ef6c9819299d85855e5db526c68f426d04ee73b99bf55e4c25602c81054dfd37e41b56db35b8d7608282025b656d75f7908e5f354cb40597d54fbc3ea5914ee76d49aba98c8ee64d353df35a8d7611782ca3cf9be50b8c2e26a499e209b87010b8cd6a35d845e05a81a235b8d6a09482d61c081c267d8a8202c810a2878bb904bc2e23c981ca068812e4f793ee341870a429a6494fbd79a4fb870a34153ef0b8812e3c981ca06893df19d864b23186490b8c2e235a996e0b88d724bad08e65e42e30b8930d355ce163df8f9d343cefa5ef42e30b88f26702897e70042e335d8d7225a888a3c997061ff812e07285da1da8d563188c661fa87ee20b82fa6c9a65234182523439b2e6749aa601ba63205a917e46391de2a787421cf81c206f8f820b88a8235183fa434914e93a9c59343cd0e25f89826f44d0f18d897e7118f2e7134d0735a8d76119412f5b5864a12a847e3c981ca0688d0e342812e23687ce1d48d0e3418d6a3198d763108462119838a0f082520a7819e53293ed04bc64a04b88c63e4cc6235c8c6635d882e25b412f342812e3c9864a16e85be12a84c212f847e3188d7235a8d764ba87f23e4896e4f78dce14180520cb84614f7c51200e8ded4bac7524ba412f5b5864a22284aa11f8f2607285da1da8d0e3428c6235c8c6635d87d21f988da18b85ba25b87fe20b9b2699497923438c660bd8d6a35d8c425e59bda6a9846211986a20f093de04b579735a8d765e59bca6b59a920b7873e119806a0fa816a47b82525e7ca9e06f579725e9a9e6b886a20fa962d5e4dc7a99e9bf55b5c64a12a8f2635b8d0e3428c6235c8c6635d96d65e7978e5e487d2236975e25b82123c1882e6c9a6526ae579312a8d6a5e48c4235c979e318908640a9795532cd6a42597cd4fbcd723198c4253695a24fb812e0f054c302da661422c0ce3968511072c1ca3c9c91a2478649317d0a642499c1192cd7235d8969072cd6e35c94c298e8d6e35c8f1e07245af02d84f9163d08a42899c1072c5da31794c2676876a0728062125917e3819182474a64e46c858e1929b7d163c0ea)) (q (ReplayFast.packedGroup 6 0x818b566f9840a309a4df4489169926cb9e36264731fe8e1e6b5646343291a56fdcb520849bf590ccb52084840a8f89bf590ae0f21ea9fa1909c51a2848e5a2d0641387985157e2cdb27e25a6f3788dda26c9a6d690cdce26b8dda26c9a418eec0c608e6397029a4318e0ce9e175633b219885262a44d702784d58c8e6021fb62fb05f82398aac2f21d8412b713812a16661cf142850e037a1e5870e12682f86067f261873299d3e8e4940127aca4274589e984bc19a1754ab311f848619d4aab2aa8cce2ac612b12aa5095dcce6e5dc60df08086e60a0608b38984d57e7ce9e3b45f8b3718ed17c5cdb63758fc97b2c2062c25eaf3e1905e36da47178ac0c60535e0336d8dd63f153df38b86524f75dd7207876576cce2a026919d727dcaa7275d4b0d7983d72fcc4234a5cb33e29c2172acdba3758ed1727ce1e3f15c978e59b5138fce3e4c257eb35b8a065fa5c7b13f8051713dc4e1665c6363f80fa5435c5b5ef84aa713e4120545bc36f0a05d711c2021b2828170fc206920422b281822970dc0ce0555c2338b8fc9705cb3e2d08a062f25c0b8988caa8e05c0311f87e96fec2021045bf73bfa5756fcc01a00782396faccb62e7a2256f9ca62081840a8f88b096f8df766cba0296f7d8ba3e699656f4dca63d09cb96f2c4aa1615bc380e901a81a4ebf1748db6136437726b8be231d42f71d482f50dbde2a2fd9db10bdc36e0bd40e70dd80e534fc48a120882d2a8cc562f9876220b4117822a09e2fd9ef9044cbd234f9121000c112000811526fcb723af89be2a85bb71fe87ea3e287656e2d3d64f680516dfcd3e9465b770f3a2a96d8cd468c85b5f0d8a4dd6d4cca28be5b4b1799f156d0c08697a53371de93356cecd329095b331e9a6296cbc5de9535b270daa4ad433cca28ee4bdb34ea4610b9cbda0b94a672f690cd269c9a62995acb35c9ac9229ce2a2295b1b353a5d16c4c08a96f5b0b32ea30d127c46e12752df01c92dd6bccc7e34ca429500cca65005ae31f9a5415facbde5fa4b2786e8e562c98f19606ca626065ad71fe87ea3e28fc55bdc0fa5bd5acb2f889ae3328fee31d5ac383a9e322a6a0dd6aee05a82a85e284253f74fd8ec25165aaf0819ec96a9c9aa26ca3396a7cca6352a25d695c9b237689ae3738ba66955a9326a89b23538bb22b95a8f26a89ae32d8bb62925a873fba62d69fcef69005a7726a8de236f8cb2302a25e0cf8fc969bd05e34a5a6b1758675698e12a8298f3684b5a573c58b35690cf162d05a3f16084d168dddd67805a2f92692b9688c48e972862297e5a032348d2967ddd4a19e57e735097e5674d006674580b8229eae1a4a03d5e5cdee5b79796429908e602948250f948a3fba1f651a99f63328cc24ef944e2e09a0225293d9680cd3224f933a50a59f735c8fee2f889ae31d894a4f6946a24f942a35c99f611299da4e7941e2e3a5d967dc04e00e89460e159ef0f29359602d79642390a637b96de60259e332b8c09676ccca2f889ae3fd99d30de8c75602cdee50f980a522587b23b83ca0fe580b602948210d844a35c8be226b8fee3328c7640a837a0ec941624f89aa4f6939e4f3942a3f5941e0f18d3a23b8c0a9068d5245a945a454a321602d80a10f939e50593be4f3893e2e38d3a50aa24e861a2c1602c93e4f6942a50593be4f388ee0c38d3a4d743570d5840d5f9c31e0f197e55fbc3124d757bf12a870616657bb33090315edccca8c3579f5e797b67e7877e83b57b71dc876e7ec579f7e2a0ca1e4a0d55e5d47a37b56df426947929ec91a12a87ed08ac22a29e8b395b6e61a3b48e9641f54033528c09229cc0227b48a32298cee228535b32293594ffc1923a6ceaa173464b04b864a3a651d308484113a6cd726148d6a93b464b19291d23a697623e4cf924ff9ba61819b114ffc5e25b74f936f69b1a17b9b953a6d6da3a686061889bf13a6db1a1859b4927cc09a38889f1341d08e64f4c6703a8289192c64a6fe4c4f4ff940237b464b265864a3e48996192812e319981e2cb87ee34182ba3138e995dbc20a5ce4e9b3a69a5e68f862269a4c4f3878c4d5d8c186943573f3ad8ded4b6c4724b6570787387495b9c0ce05356df1779b2d5b6dc726f6860e6cb54f7025a5e1532cdb613453ef06185c54f7c09613453d373ca6314c3c5865d6523b0a88245475cf7e1d251d34749a52697860668f51d34749b1a1849b2d474c60a1879bd9465c08a1344e9b3a686261879c71425d18e43a81053c9d0ea4634e9b6cb862a6d24c6735c8d6a3174bbb4ba996d203d0865b3473f212a2490b6ce8216c412f35c8d7604b891e69f412f0b6873e1b6812d1cfcd7235a873b625908e62342db3188c662ee8f265c1864a20ba6520b69bd271386363cb9c450b6cbba5c18f263198c62192882e99482da18b86426fd980a6fc42db0b68bba5c18f263198c62192882e994812e2039b5218d8e990b6cf263198c622ee9706192882e1218d7635c896a16e888a1ff812e14785da1da848e) (ReplayFast.packedGroup 6 0x4b857073648da25c184a55cfcbe22f98d12345973d431ce1243159732a38a2a27050c72fd98364318fa93e8cbf660d90c63e84f0346e9186479a63d163cf02163909a42099719dcce8216d676f0f1a3019dad89262390a261c47271978725055c02e007815595ce572421955997ec02e007814d972e5ca97e862a17f9dc59d9cf7e1d1674b00b85119a9ce02128651f200a7498efc526128637f210a51d8a6cbb68df58a3327a2990cccfde44741434a8824a0f1a6a502ac1423318d52273a1ea2eb80aa293833262881ce8ef41eb011802a07a67633308cba2f24a7729d8b419d7c402091895a3c74f033c099759d6c2ee0f8675742697d59d4c47e1208585908cd4666557db06485d55f4cc9234ea4222f657cb5f497ca42397d95f4e75242097d19d4d0865f7674f166858a03385199d2ce0647785ae36787457d8cdfe28b80027d889c199dc5aa21c84f1983e08a1a084c993fd09a63660db06485c5833cbea2f783517e8dc3a4059cb53e2cf8a1d65f8f0f3a675135c7e61355dd302c805a09581094b6cdfe4b689c249a919968be60e7744c333088c3228e4c0f32c8c0d3f2cc8a350a4fe68ba6991dfc77e7e3a0da1e4a0cd1dfc77e7ed877283c477f1db877e7e84ebf2cd8b3e2858239230cfd66788fc9174c7c218e88c2174876200f8ebd9d1c06a0fa81bd9d0c16a07044f702f869a13d673f7d99f9a14e9f39983e73e98386061829e4d983e73e788861e983673f18886261839e15774e73e7749dca18aa60d774c616774673f7dd9dde1849fad286e1e6286673b3ab85c9907c30e4d762db4a8824a9074b0f2988b560828b0e8c5a2d99cdc2ee0d1634b2f7a7355fae34a5faa7372f98fd55bdcb8a5bd67333f8884e8b4672f25490061758eae41f537b105841230c8c3633a8cee2c5937a41b647f2988b560818d4606c83c6102a68245a91724a5911691f672b414907d174c02200788c218e85d237587619c9c05a37d8a9a9c8ca2e2705f132318f211d5c7561d6803237285197b5df127c687ae7b5671f0c7890276d53630f293613acceb2173671b0c4a39d932e4ca1fc67170de8ff634f65b720c8989905d2a2092a41594cd17296d92ae3068b11629cfb632b98a584bcc7e94c5b7f3209b7d609ceb284b41f720788c607d9826175526701c926569fc36a69f618f350a18d28dcb5a28d659f2d7a59d884cc8a884637b322a37930bcc2e41b6243311a24161fc206080987d9a0c2069a08b0d9c4c95263e670f414a43d9c2c6de08086bd472c2021b584e24729171282ca0a292670742999659c0d0a66574cd70848cd59bfc3166ce66fb42399899bdc85a20e98f99bce1ea6615dd31869dd17a6cff240c5da3768826e7a666ef53480fa5e866eb2fa8be61d766e742398e14cfc84a4cf66e342396219b7d08e67166db2d882123bfa5b6105578f5d782125e359472e099459b5cb9a0b543ab03d83a9899ccae8995d6b0409d690eac84a0ea638b4a8824a08184161048c328e2589f62795be20f95d1974c202974422b2e88229933cbe293366d391c86859b3e1ea58064cb93287e9546cb822e395199b2e12681485ea8275c031229c019b1ca6a2cf66c303a83c18aecd6e8ae49df2778c099afc21255166bb1b982023be86b99adc1a283766b349a9315905c2069058c322c466af08096f59aac3ce6fe4b9329a8b92919642f10486ba8b39171335d07e3baa5b61048cd633a8d7e90b8b0d9a9ca62907c20690765b745c824a4ab92ee96d59472d899459a8c0a2293669f3bd96999a6c3122ff621f0d788668876697009804a0d14a872a18111898e2623058caa4cc59432e08b7a6506393388919d229c09e0d4433b02888a50cbcc0a8e4a2610bdc32e0bd40ab331833a02a66930f1830e8e7668f14d94c1991c8fe99162d30daa2d19a2ce22387a25d8c0c36a85784e28c0668702483499a0d2b645e840999bcb5a27e821299b667f12a870a1a2667b2e6a2312a9ca622a966770da840999ccdde3b5666f3bfa4013f6c9fa3f661730d7a172102666b2eb89ce2ba66570318051994cb3e641664f0d7836a57743db01884a10bdc3da0bd644b9128ae9992c6e21bf94f1333ccce0ff645b2b2a459991cd4606e83fd532c096061863e53285cd620d88208194f1942e50a104664338084a598fc74a36584a5559d56612a956198ec1ae0ff662b0358239275e58e07940ab2759d16963a5a602a644f2d2a44d048c9ce32a98a20488a4d276c9da6a7660323e969191ee47a49351b730291b6898651b26da51997bd1624ad50d7435925d21bc86e21797798d9d11a4b3500b402a365278ce2227865eb084a4818c2cb728c265e332da49929fceb229f52b32d592b1974c6de0a060fb83e8a9a79165bf315907d953cdb23c65d3f3299d3d950ccb62818b9e29358a326b98a1627c866214989d946c2fa50064d3329a58e86163ff27ea3fd6facb9e2818cb69349be9943c0ea6fa650b850828193acd6693a64ef401907d93aca62)))) (q (q (q (ReplayFast.packedGroup 6 0x28b9835613c29e109a3b9611ce826d2583b25284461ce566323ba2920c7a2e91ecc3ea1ec966160cc84221195b1608dcfa745814d605c52681f581300784d95fec9b64ac56fb0d8872e88e4c130cf8c11597c33e9f455b703e8c9a0d7a3fa4079811538c3126df506b41a90825fe985141ad06a613a4f68ff8446605506b61396fa41a983293d9092607965e0f198466058cba353a1766c68d8a11598222d194e256d983a6f9c9fa3bda40156dc35e56d4ce3967911e338983d611e4f6926981541ad81641a984660784565385847424a4f5600c85a0c5a2fd41ad65e8a0835e0f1906a45aa48541ac1b22a091526d8a2be9f288de0be830e60598466008d4a3ef9c09309cd460f18d622988b566f9983e9a08c2645a906a44843370f183368af649b114a3ff424981d8a0e4f6424981ea1995b5766cc9e8a057fb418a4f65fea81260757fb418a4f65fe984d604c2060d78b8a8ff98a15fee85e538981625296fa60489765fe8202a1ba17660c965e07b81b27668452537a49a091686f25296faa1794e208098126088c9aa1995b603ea1720f1965da1ac35e884584b0d782026128409a19c4526056863312907d604d812418a4f661358136058946604885211495b5a17c456605685b9cd801e9d66857350a2c9a14ccbe6c6683f92b897e5fb68271098245286d126286680b25589298d9c31203e9b7e8d9a5d59a5c3c6080a83d98fc3c64d664f793d9851973c0269a5a18593de77660564f30f18bda87f840d489cfe6411a32a489906d929e63e16c64931f7a5cd605d81693c63e7894839d4cfc3624cf618b20ea189888c0868f9584b85096f51eecf9a20f87b9605d84a888a82692498169298b820489821605c93e605a4be4bb824a90689466046223a02981e251a80a607a492611a8526119812a15965e600a4f63fba1f2a02981e112893e26489965fe94e26058f8a1b9a221a15c406118a85624f9815a15d84a56d965e34e9846906916a454a2c2600a85387ea4f5a13cd3a0f1a442857684b210a8470d8a22f88ba843894a2959c8c0669c8683f1b981b2942683b302a8373ef8345a0cc03a01383860dd682f2129fd5a0accae40c631703e89fa0828b5e0a1a3162c462e78b998a17fbdfee1549fd5a09e80a607682310292eea07cc2235f67d72eb8af19c6dfda7a586a6806655b35c8e7e9f5a1cd92bc3c6322a7190eac3620ea62d30d8933e956a4ad7e3e2d29569b25482d20a8829f8da06e20a906676f3f9a76d933c04601383e2933647b91e8989a05c3ce85c57ef35097eda04d09e613680f2ab8c1a3cb8b059e4c0fa9e4680b4299849a01c3c68e762af307a2ada00cd3635f4ebf3c18b0d10ac77a9d9418f10a818e3af82459ffc392017810d9fec2c22b281ed9fdc88a1d951d742b91d6272583701e9835947c2de947534338193419fcc1529fbc02e07867eb1ff8765475ca8207b4e170b791d50f6ce1628b855e0f6918a46490be4928f9e3678e7568fc08a68f657f3758fd55acce7695f810d54ed53a06b81b65ac67e79f9953e06e94b19f9c1ae06d96b554ed53a06e94ad9f8c5da3b7653f17681ed8b6c7de94f46eb08183c606b86ea0a08ccf442910e8b6915233364e35bc8c118b9e2e6262646732d8b9e938a46533bd37245aa4ae6fe8efa30d8cee41b648f330a32d271ce1a271a48e12765ab029a5a9892c84289267df3508312239935d105cb8a92d82024429112092928230c84159eac36a3f9a7a99f6c9fa2d78b119f5cd1690f5caf3cd8f5a72b4bfb0c48bf99a6ccae8c3652b350a69933accea94a63330c3a3320fc618f0c48c8a863649b3528ca692667d33efa2659f3c02e07967cb35083120fd65d33fb9d258bce2f20fc52b335181b24ac4c0f3ef8c0d340c31e84b49d36fea1429744337050914d075c3168e74123330a34502ac1d63488d022eba1ea99a80aa0bba73607381220cd41d73488d022eb89d20758ae99f1ca6a8608a062ba828e29365af2b2a5ad9f0cb223c744d738b84d59c8cdfe9c8400f0038006200874636784f99efe0467ff86a67ad67bb1b68efe1af67b742699759ecc182079586f54886e661b67af1b998719eae59e10267a73758765674cd7267467a31809f4584fcdb284f679f780a1a9945d55694595496f7dbde65d43db38583d99e6cc9e8df67973fda1f59e4c9fa3578c9e2f48312350a37a0e78f9644d92d23f7902d90ac9529cea5c241f5b2f90aa5526cba01990adf6a7eb85ea7d3611f322835e0f1831e907a39e1e697e57dfd01e8475ed77fe85267e947b77b587b690a47af1eb9f7d1e0c7821df5f839e4877a1e89f819e4df921e2a0c1847d016847678f27e8b5e900c2069006307350a30548ec42648e66b30178dfa28b8bf6271a6b239d678b38386267e5678712a85899e0e3ae37b677f2e5a6c59dec0e2144677732ea3450e8c36221483a198fd0ca470517720c917685757573168c3e0f041df3529d1686141d31308ece19f81d207780514b8d756) (ReplayFast.packedGroup 6 0x668a7d3acc19a3ac545f35498a5515daa601354531c19c59005c9a2005412b006812928dcc8228d4aa33168aa1512cd5299a5447352a4d1272c07e272544387f9b61449e52214680de449542b3fca62d507cdb23728ff24f1e82a3f5411334e81114f0c8fe98e53bf68b93b71a290694ecc392043449f386a58212753ab4eaa5569e253ab01b8a9609781c14e4df9a1519f39277cd52277538b4e4938a9cf85321509f714e4d3927fb854a1569fdd4e4df3a7cd85667d0538b148852e60553877538f2e75452cb36da57d383ce0e9874deb37aa0121a89e8537ac69e1a69ecd305c61a305869e1a69da5305ddee1a89d8d292dde678986b276545177f8a0ba1ac9e9d0c6c4aa16641ab23b872e0f3836a20ea41ea018cd28ab40f335081aa0c683f5013c04e03c909e50f40f329284563788dbe013900e37a89aa3f194020be80f269d8d4a329893e3628dda3738f12145803a101804608f804e518802a4b28baa054a56e0818c163bd937273d4c1751493c23268c154b2cb464f38516013946295b8336420945d37ad3ce03c85165188dea6a3939e24da176507945a0daa47d37ac9aa6a7946a4f380f2518804e14589363578bd2321944e27e941e3f88c270da911e45ba161305cb5e4b24c0b32f84592d2c1ae0a04a4b5b7804d267e25e1f98c091ecc7ce1f48c15013c04e145da2237a404f51f80f201385166a49441145c04e03c893e522404f03c947e88e9a22520946200a8dda0138046373803a4188c263528d4e4ea899e2928b4a08f81e61148d820d289363c489921ec938a1458ef600a803a0549d7e83da00e14f93854e2cdbe3768ed284a8ef64fda1311eccde236f8fd63bd9ec67979f2e843a13608487b14e1d3864e24b4b88e84564ea4a4b88e8c265208cba26a89ae3608a49267ccba26a89ae2d184562928b4a2678b5e5114b4b2d58b4a4e453ab51f943d309d47e50f948288e8cba51884561148d8a9008b464ea93c655293b60f1835e309a1766f99449309d3c630994554ead3ce88e84564e783c600aa23a5208452013a4020d28cba3628b4600e9a22011845608f94624ea945a05081b2453a7ca4ef53ab51882060f1906288e94823768dce85d8f1250a93b26f98c829ea835a8fe93a950ac2060c48ef679d40f303c942951fc0f250a947e6a4d4823768dce3fb8f1a9ca5a6f0f184114dfcfe64dfa161688da2203c947e2559429688c0f250a893a50f59db0bea6c15bdc20a5bd583f39ca31950ccd52678542f0c4a37d4f9e23a26a89b23768dbe2ec9a9235393e62ba53db0d783c69314b6734e83c62d9820694ca416a084eef0da835503cc0f23bb94814e9cd3a8b24eef4e994625b784524f389aa3bb94028dd82fa4ef84461158b4632893da4e7835e91f92ca516a1765134eef42093be522946a328894a0c493da115939e88a8eee405a52d4f9c1da3b553af810a0221819f51331ccc667453a703c943e42794814e1d3864e953975009ae26a7538f0f3a66d4e1c0fa03d93e54dcd3be03e944d4dacfbe301437708190462da83753bbc3ce7524c2f4da8c3641b4b4f41a9a2297247af31890291bac77e1ba87ae7e046eb1df879a7e04113910a48503ce23a03c943e114a40251a86ea00a804e011803a6e2946203c943e2d393ce32e894a7c2a2822988d5e0f281124dc948a5078ef63f9906d2d3c0f250f888a51684463bb46eb03c94621ba943e4ef845635a8b4e1018c2d2d3c046013840622283e20f38be27c29a6e34b8b4e4e74c2f32e8d6a30b4b4f0d7a4e91bac3ce10180f222294622d382065168eee4eb835e2da983e45c92ae445a1761ba4eef3538cba35a8be201380460f89a6e30bcfee251a8312d3d45a32e8d4e2d3a22e4e34b4f115939d267d43211593951bad42e27e80fa2c48f4a0a1437745e938245c92ae3bd8c2e2c440f30dd93be03ca23a35a99da50740f351883762d38dea88e93be93d836a32e8d6a0f3888a26793864f3945a239a1621138d4e85da19e45a91724e7a4ce5138b468a9911608186fe1ba903a9e388ae22aa50a0a18efe3bb873605b81aa03ca4a593dc44e0da93ce91f939d88bcbb23625f0b41194892d3c3764ef8b4e51fd0925224deb00e804600a804e6e24b4f0dc9ac90ddcde237a8dbe3768dce2d383765e554231cb9f090ddc38a900837651a8cba8a0a22d0ddcd7a0d683620dd8fee4249421505c9aa00a804e32b8d52a0ea25d2d3c38a4f68b4e90093ce9f794692d3c16209292ee0d7946251e8c962d3945a4f388e69f78d3a93c946a90782fa9f494152d3cb4ea00542351f94220dfa3f9926e49a4d6622f50793ce210a22d926cf966c2640326a802a0139402a0d9a9d8ffc3c6895a2fd8fecff60dd63bb2548956a0c4c133ef8c1169dcd4a69d62bf247a129304ccb2304437735a8cba0dd62833fd8d760df837588ecde237a8dbe3768dce5e5607f0f1a5969214d0b3458d0a31d5e3f2479069124c4927d95cfb78f901e79a5c0b0af81ed614cdfa)) (q (ReplayFast.packedGroup 6 0x6eea7266ec40030158bde0d3838a2fa835202199f215580a26ea8e1a0249a4601b84a2462921a001918e43a8a9e0008931001c9764058885000d32a6a28bde176865e6e4826e04180020018a2a0709bae26e9f41015c76a1e787a21dc9ad26f19b9a6ec855a0249a462fa93520e59baa01599f1024c09283340577229bba6ec8a2e1899a01003c4de003876a1e487727a18aa26e888b66e6400f7b3832609f8526015918e43a89e66ea807e0039a460a388026e6848a0c99e7667c80b60a6817e2f987fe2fa876622d9ba2137848e6e4858618185ae5d6867a1098ad673643270039a460c982ae015828e2009b9a2f987fe2fa876622d9ba2222918a49087c66e4897a18189091f1c0560a388026e68be61ff8bea1d988b66e8888a46292421f5432701589e66ea807e6a280be0a388026e68be61ff8bea1d988b66e8888a0039a4646390ea462924267c83261f182626e487d7265871e1769e5d1f1c5264259f0a04143271498bde2fa825242581066b4838a9a1428f0039a46015917e381852612383260a39ba116bd9f26ea8c5230f9bae2938a2a09e94c50a6c2520a6810a28a9bad0a3c4de3158c5a6ec8e428dc85ae02f99f26a29e760a38d3e4f8858a263865a1c74327237800e6918056462921a45f8e06149897e21e838a7779ad2501839267c9e766a280be8dc9bb1003c0562799baa01f918e462921a44b917e4778e06149846e1f1800e1f59bc60c987fe25f901621f43271f1846e1498056463917e38191de462912e2799baa01f800e237848e1f58bea2f983266e6875e1fe80862f79e191f5c48e149805645f8e06477918e2799baa01f87c611b918a44b800e18783266e692422f98bea0e587d66b487fe0fa8766222897e24147d71238526015917e38191de46389e66ea807e1f1846e462912e486800e18783266e681a22f783966b483ea1f5897e237848e21f887a403838a9b494dd1f5c8de2f98cf6593868638788c10e5cbde2fa80861f583510c9c8de1378d1a3458bde2fa8c56316872a200882e23683264379ad10e3c08683343272378bea0be83ea6ed9675003dba203a89a249d99ce2f98bce2fa89924c39ad200388b67e087666f187fe4c68bf67d881b22a4832a0c9838e0e5800a13ea3723938e4a30e928628e94f5003c4de3158c5a20b9b9a200800e0b78912432888a02f9d466a25f832f98bea22d87ca1d85f632f7931a2fd8a9255282ca6eb530f2f78bea437c08678647c701589e66ea807e46390ea2a7918a42f85261378bde67c80b67ce9096041810a6b4838a4c3834e1f887c66f19b9a3df90dd4c3d9f228a9bae7ce81a201f848e2f79ba2187930e0b4827e5529a8a26ea7414c3c6764c35f430a995497b9c68641a49e746390ea2799a467d08bde7b99f6267c8a428ed9bb22b18f526ee5f6301b85262f78bea02d9f3a42581066b4838a0d25f3b0959f397d0c52602380a267c9ad202d8392425932a7cec26e6a2827e6e45ee76eb8f6a6ec49e7464924a14989e66eb9ee66ec5f374ec9f0b0e29dde6b449e70268bde2b29bb276c89e63909bc6287901a39d5ee72f789f23d59bb9015c0567b3ce026ec40578ef8056018807667c9e266b45e871da87729ba9b9979dc0822f88bea05fa655797c97e2425e272f78bea786c3ba0d254073158c5a12284827008d3e6e69b5a2009405779c62217b9bb9777cbde2faa685771dae60e49a0572fcc3e72f509714a80621e78392425a3bd763e51e4385d531789e4d752dd4a7549df217f9e15754c62a180a019752de2280a85fa8255cf773d860a18685e67d65cf773d9dde1779e0973dc5ea1839dc52cad88a35b9741063cb360638b29722ce1e8d25c5b36c8db63c55be72a59c896e2dfa24079c5148ec03a011823925bd092671427f26582a2109845a25b84260a8899648e86c207e846632f9b1a5ca952661c96a665583c606c9bfa94291722dd9116654a50e09f5167459a6a96a9c0faa05496f10982a248e8996116846632f9b1a25b9aa56cccc6a41e8b3525bc96e40c5aa742796ca66695565d29a936248d6f2dfa6952cacd6e3148b2a34a47b71ed9a8e6cc9eda1e89f291dfd95226e99651bac6ea7e0877d1e0d8de42798b91bac7821ba5a8f1ed9b321e4879a7b94f2701884963c9810d695e2b2362496b257a4ee25a5a032a6849d530ce861aa94c125bcff63fb896d530d4c221c85b1235c8d66805a4315f90891d5c81e1d542f30bc8349688c6fe1b894e90dbc36e786597365ca0b63d4a0b965ccf2e3cea0b1620d882080a6bd2d2c6ee2d258a721f890a1ffa7f5090c17e0a68b220358241431c07a4315837350a11d4b6c0664b657930199f6128dc9fa28d449f01f849d4cac05a5e443a332883a1271c07e2714bfb3228bf9077cca60774e0b401a429355ce0a65c478b1e28d552a8cbea2a849cb38689c9385c6424ca478f1e38e15605c29a96b56df322a52953dce1260d547f34ea42151ada420135463695804d29fc66e53d419b) (ReplayFast.packedGroup 6 0x67c80026c3806615d9b5a02d9bb201784aa1478652691805a1959bba1938d1a3458be62f78bea2369f3a1d787fe8dc919a469926a43aa7260429baa2878f79019c0026c3805e1959bba1949a460a399f23448cf60199f3a53582d26eb8af22a597b1019db9e0a3839667c405f0a399f20009b0e3168c3e0199ae26b4805e92493de6e89a460fa9b9e0f083920e59561017c28e67c80026c380666b89ad2017851e15d9b5a6e79bb202d8e420249baa28b93b24388e0613e87fe20088926e6409302d80026c39ae26b4805e2f78f7a8d88a1e1da87d24ec9d8e6e640670a380026c38bde3148c5630f9bc60f6809214785766d69b9e6ec902e37e901a019a3963de8e322968ada2b18aca6e89bba691862a41a40676ec8e4267c80b60009b0e3148c3e6ea8a560198a2e39d93124c78e0643a84fa043883a20098be1f39b99024c0026c39bc667c8c523158c3e5bc9baa6e79bb240b8a56406856e02443db6e7828e67c9ad201780026c38bde3168c3e0e483c20f6851e15d9b5a6ec80b63908dfa406a6b26ea8f7a28796b10f6c28e67c83920009b0e2f796f26ea8bf6565839715b9bb10a3c27e6e780026c385823158c3e0f684d66f1828e68f8db26ec902e40683965f5428f0009b0e16083da1359bc66e7808a11f8d1a3448be22f78bea33d865219386560679ba2014879a033828e6d69bba6919b9e0009b0e3448c563168cf66ea8af62a698ca1f3882e6e6880264043db6e780026c3808a160847e3468d122f88bea6b483da194864e691819e6e883ea01480ce6d696461509bb10f6dad26e780026c385822f78c5630f9a3e5bc8db238b9bb26ea9bc640b8bf640697c20e5c54207f9b590a3e3963de8a422bc40a339084f501dc69e9a340572f784a1003cbf62a69829001ca2e4b640036e780066e480026e88606123800e19e9069003c00e2f7807e01b9baa27c9a45003c00e6d680a267c80ce0019b9215280560009ba21819bb2380849a4638a9e1208be22f78bea0a3808e01d8a428e489f20149bae2a09a460598276070428f02899f20019b920009ba21819bb21239baa0a3829b19d90690a3c00e6d680ce0019b9215280560009ba21818e02126918a48680820ab9e266b4828e28781520e282990a3c0066e4854a01580026e88606380849a46392760039b5a1208be62f88f4253d9bbe6f18e5a92540a36ec80066e4854a0009ba2181848e2f780ea166975a0e5867628b89f26ea4007015800e6d684822f98be20289bbe3969a4267c80063a48dee3878e226ec9bc66ea901a0f6400712380020039b5a0289bbe69099f201885560019ba277980561259ee646290be490921a25d828e2f98bea6ec87266ea87926f1901a1e298a66e647932f78c3e76c809a2b2a22691447270039b5a0289bbe69099f2018805615580026e89de6125918e43a92766ee8a2e9c98d566919bae0909a8a02c8725001c0026e8897e0039b5a0289bbe69099f239684822f98be23148c5630f80063a48dee3878e226ec9bc640b9baa295901a28b994d1c9df363c9428f0039b5a0289bbe69099f21558e5a0009ba225f85ae779906a1c9979a1c2828d1c9c70639f89463c745af3a48f190a3d8726579526082a75e6a240a33ce9bb1000c002028865a0ae899a1c740a30008056691806e0a399f21559bb29a9918e43a80a26b483924ca85ad028dbb267c80a216bc27e6a240a32f78bea774932a28b838a6ea80a20d2428f00082c62669bb20039b5a0009a426ef857e3ca87266ee40036e480026ec828e3dc9bad0a3c28e04144a32878a2e28c9baa9169bad0e5c062015854a125918e43a800e6d68f420e59bbe98d9a890e5c0b209881090a3c6722b59c09000da4601b80566e4854a1828496462921a6ec80020a640770238bde27b8e2204140036ec9b9215280021238bde2fa8c523158c3e0e2807667c859a0e49ad21f8834a6f1902e028901a6ea8a56024ca2e5e840770e29a460039b5a1208d1a3448be22f78bea03380760249baa0238052067829e8fa954a29082766eb4093691806e015854a182849646392760039b5a2f789c64b78a266ee9bae0b2954a0969a8a831828d01dd30e6b4838a01b8056152860a125918e2a783125ff9a8a0a7809201d428f3d09bbd024c4266fc407701b8056152860a125918e2a797fe6a2800e6d680ce1208be22fa80528fa816606f81c63d082766ef9bae290a0c66ea8a9a6ee40030158bde3158c3e0009ad201d9bb20249bc640b901a63483125a040930249b920a39bb10c9c67e41a407700080926e4854a6b480760159bb29a9918a4869b926ec829b4078986221409302499f2015800e6d69a4215f9bbe6ec855a0a69c8a3ca9bb90a6dbb23158c3e6f1902e40697750a3dc8a041cf5a6ee40930009ad20158c5a30f80ea0e483c20249bc63158c3e6ec902e40695c5024dc8a001dbba3d49bb1000cbde2fa80920d4808602899f20019c8a0009bc5001dbaa3868056691806e15584a24639276))) (q (q (ReplayFast.packedGroup 6 0x6e6877a63143972f98bde3158c3e38b87de128428f0009b0e2f98bde3158c3e0a383966f18e2e128d0323f443970e39baa015930e6b48bf63e5828e6ec8bde3158c3e6e7902e128428f01580660179b9201e9a464c39ad20e39baa01c9bb237f80026c38bde3158c3e1f787c26f19b9e40b9b9a2fd856640690ae5f0931a12a81b6610407b6ec838e6ea8dfe0009b0e015808a01986668b69bc60a387da1f083966e79ad26e682522fd807a47544a31e9901a63443970009b0e015808a01986668b69bc66ec838e6ea8dfe2f7876a1f687c26e79ad26e6901a2fd807a3df954a3e882b62899bad0e3dbb20009b0e015808a019805e6e4847e2f78c563168c3e3de8e322909bae0e5866679da49e134a2da6a287c215e81466f1902e09a838d0e5cbde0009b0e3de80562909bae38ca3966ec808a019805e6e48d123158c5a33d8c3e6918af209d866a8d884d28b687c215e81466f1902e0e3db9e6e6882e6d6901a2009509015c0566e741072a69791015d9f201980026c38c5a30f83966b483c20e49bb212881066918096199838e015a2da57087a66f141071289bb20009b0e019805e6e484d68d8866a04144d70179b9267c826e1289bb20009b0e01983966b4839230f8c5a0f085623149baa295979228b8a9a5709bba1e99c8a6f144a36ec99f20009b0e01983966b4839230f8c5a0f0805e6e485622f78c5231587de6f1902e40696125668bf612a9baa56ca3963de838e2969a462b1861a6ee43972f78bea02787da0d440932f98bea22d8761019c0026c3806602484a212a83961a79bb10e5c0920009b0e0e5809678944a312880026c39b9e0249ba20179b9229f9bba18584d5128c51e6e8805e6e480026c380660e59b9e25e87e66f187ce6e68f7e02480961da8bde2fa9bb237e901a3e790364879d810e5c4a20199ba20179b920009b0e1939bba1859b9e25e981e12a805e6e483965e6469f67c805e6e480026c3856a015838e5e9464f02480026c38a7e12880666e8805e6e48c563169b9e25e864e1f49b9a1a7857a6d6882e20098f91a7dad21289ba20179b926e7897a3168c3e67c83c20e495f5193dba20179b926e7897a0248bde27c9baa0009b0e29f84a26b48c5a30f9bc61938bf638495ea1d783c1128dad20009b0e02480662f78c5a30f9b9e12887d26f1864e1a79baa2fd8e121c98a7e1d783c2585475f1478092019876a0179b920009b0e11f9e7615e9a8a6ec9b5a40680a24d08fa91c9dad20009b0e01984a21f49bc6193869e6ea8bf66e8805e6e48bde6ee8616585906a11284aa55286fa5f1469f0009b0e024805e6e48bde8e589f22b29bba3d99bad193dbc66e780920179b920009b0e11f8bde3158c3e0e499f279d82ae6a2864e6ea8f7a2909bb240b9bae406826a555464f024839267c82ae0e29bc60009b0e02580666e8805e6e48bde2fd864e6ee861641a84aa05397c603385326d6464f0179b920009b0e11f80920e499f279d9a8a0ab8bde2fd954a09a9bae0e280661da866e2b5a3c26ec8a1e40690c5128c0662f98bde3158c3e40ca4c9024c0026c380920228bde2fa9e1a0179b926e79bb215984a26919ba23158c3e6b483ea40c901e59044d70179b920e59759128c0920179b926e89a4618480660009b0e3158c3e12a857a6e79bb21289ad20fa84d61f49bc640b901a59644d76d69b9e3158c5a6e6882e2009651128dbb26d69b9e0009b0e3158c5a30f87e61f39bc640b9b9a20b901a200980d024c05e6e49ba2691861201980026c380920f6c4aa41a409369199f20179b9209b80926e8861201980026c38bde2fa8c5630f83da12f9b9e15884a21f99bc66ec902e40694d21128349128d9f20179b926e785626e89a4618480660009b0e3168c3e6b483c20fa839255943db0179b925d685626e740930179b926e89a4618480660009b0e02484be607897a6e740932f78bea024834a0f6449b0a79e290f6c0920179b926e89a4618480660009b0e11f8d1a3448be22fa9ad20fa9b9e25e981e55e84aa0e4963a67c85326d680ce014814e0eec29e06740936e89a460249ad20fa805e6e4861201980026c39b9e25e981e12a963a0e5c5666ec409369183ba0009b0e019805e6e49ba21849b9e25e981e12a99f21589799019c0026c38bde2fa88a66e88bea2f98d163468066236875e24d828e691805e6e49b9e25e9ad21e583ea59e40672f98bea1d880660a39b9e6919b9a6e8805e0009b0e3158c5a1db882e02499f2022857a9834067019828e691438f2f78c5230f8a562968aca8e5428f0179b920009b0e9499bba3d69bb1019cbe62fa87626e69ba201780026c381a201999f2022a60e15e9b5a6e788021db9ba20e39ad20fa9675019cbe62fa87626e69ba2019809303a9ba20009b0e3168c3e6e780926b483c20fa839255b40932f78bea22940671db9b9d017c0026c38be62fa828e67c805e194864e6919ba201985761c284aa6d69b9e02487622a89b9a1db88027ce94f9024c28e) (ReplayFast.packedGroup 6 0x1da832a0049ac60b7819e6c1868e200876224387463688d9e6d288721c9419f004832a1ca819e10adb4e3d09b3d067c5e616786c2068819e03383260f6ceba3a48499067db3e1599ac61b08c5a30f99ea0f0859a0e4a636564869269e40130ca872a179859e1b081a22f98be23168c3e11f8012131819e0f687f271d8e2e3968dee19a8e920f09dc61a095a50f6c32a00484c6067876a1f783da10a8e5a128866b15e81fd128c19e17984a2264898641a84aa5d744a31598562687442b09685e605b8bde6bf9cc601a8f7e10a85b246e91c24d28a9e0708a828e59c8e3848bf63e9442b3a084a272e43db1f7832a00484c6067807a226889e22285e605b8bce2f7874a0f699d66bf9cc60b7876e1ff842a24391be0b685b272e8e8e109866a5ba97f29288bf2937474b1f7888a1ca85e605b847669c9ab66af806a0b78e5a1d287fe10a890e46f87960b685b213f8e7a126419f11f807a222872a179816e16784760688d1a3448be22fa86921db87fe1e387de1e4819e69c9ab66af806a0b78e5a10a890e1e584b671e479769c8c5a30f851207f80ae0f099de43085620e493a11e4cd160f6899210989690f6c5e60f6a6351e3c47e2f98be21fc9c7638b8e5a37b8e921e2dc663d69c6d1dbc74a71d84026a8474b1359ab60f68e7d131c07a222872a3158c5a20b84c61a386926db87436a084d72649d45131c32a1ca8c56316882e004876a135853220087421d28762243a76600282de13b9afa46684c6611476346891be1d7c7263669b491d2c74220085e616786c2068876a1d287de1a097e11d2c8026c09cc20b7984646e91e62cc874636787251d0c80211f872a179876a2f98be238987421d28e9237b8e3a1c9919a2bb84c66d28da21d182de6b987de6c0474b71d87de73147433e587f219a8f963158c3e40b980e4069fa1135c5e66db84d63d69b79004c32a179816e1a5805646e8b3200487426db84a23cd9b811d0c5322008e4613c472714c880213c469f1308eea11f859e3148c56399869e19a973d004c0121a7866a3d08f367294013004816e179805647091ba3a1975a5bc856605b84761da9af67199c8601a82de1f7872672d401312a857a5d580121f7869f3d09c65004c5e605b80561a791ba3a184763158c3e40b98320048f4272d40134798f7e10a80120b79af637e8e3d1a7cbde537432b179816e11d876a0ca9b221a78e8601591ba4709ade70a806a0b787de71483da1c99c2e5bc866a3cd9c411c9cf7e47989a238490ca4c28e3a43e469f1a785e605b84761da9ade70a9c4a01a82de1f78e5a71483da144850e02b87fe9d991ee24390ca46f8da616c469f1208be62f886961a49c4a6a68e5a98d84ba37b9c3a3a486673d69c41193cd1696f432b0ca9b210e3c53a6cf432b01e888a1ca85e605b8c563169c2a20b9b6a1a3832a0b684a2710432b1a39c2a05b91c2441899225784061099a9a09680be085407b179816e01e832a0e39b226b79c2a6da87de1a39c521e391e216a438f01e85e605b876a01b838e0b79add0cac07a179816e1da832a6b79b2201a82de0e3d7063c085b50cac07a6b7848e01e872a179816e01a82de0ca890e46f80561939c490cac2de01a85e605b84761da878e1d2891236a8da216d91ba42e832a12a84b670aa2da714432b1ff80ae142407b1ca85e605b84761da807a0ca917e0a3838e01a82de193878e1d2891236a8da21ff880216d91ba42e80ae8e18091193c47647b890e46fa77216d85aa39e8da61a390ca02b849a6db9b06135db82128c66a41a449b2f98be21208e5a1448dee12e87f63879b450e3c76a179816e01e832a45f828e2f98be26b99ac611f87de0e3890e46fa77216d85aa6be8e7a1a38e266b383973968ded0e3db023df876a179816e0ca917e0a39ac64738c5630f93361d09ace1ff840239f9a7214784aa1a4934e40b88465fd432b46c91de16d85aa9448da21a387421d287fe0b79a721009acd01ec07a179816e1da9afe71d82de0ca9b4e0a3917e46c91de16d8da21d2432b179816e1f79cc61e3890e46fa77216a9cba19a89921b8981d0a3c06e1528495024db6e6e387de6c1407b179816e0158f4246e91e6461876a01e9af67199cb601a82de1f7874a6cf8d96152a14d01ec78e3d09af501cc1a233d89b63448af62f78bf656a982a0e48a9a710400f0688cf626d8d122bd8bde689800e67940671799069017cbf601c800205b8bde0fa805e49e94f628780669d190f643c912a46c832a015838a8d49c99019d63e1b59669017c16e43f913247197fe0ca80566ad838a12640571a5a665000c0026c3806601583966f1828e0e39baa01e9a4601c9bb237f9b9e01780921f687c26b49b9a2fd90ae7d8405f0009b0e01983966f19bb26e7901a0179b921598c3e315902e01e9a460e39baa3448cf63899bba2bd861a2a697ae12c982d024c0026c3806601583966f19bb26e7901a30f8c5640b807a691838e6ea808a3448cf6136866a6ee8af60248a9a)) (q (ReplayFast.packedGroup 6 0x10382221b88f1621e895a0c4972101ddb463d69b3d019c00a0008012017c8ba970401300280021b087ea970874e2be801218286126ca4013162938a5d6400b0478076004800a1f0808e01780661a384a63db9b79019c7c20198f6e6cf40671f085e605b86c21da8be62fa828e152917e4638e0646c8a9e16a85b22228d9a3a28e8e1d987fe13c9e3e01984a61629799019c8de2f386fe06f83ee0f988aa48c8cf212999c9002c00a017cf6e6bd400b01e81a2047805e01d848a002859e1b08be62f88bde1f4806612a84c21a08e9237b8e5a06783ea0719cb66de853258f8bf67218ac68e541c730f8c5640b8566590901a6e2419f30f8c5640b8bde71f819e7199c56406856697f419f2f7a3962b18789047cf6e70e407b179859e071405f01d85e616786c2068807a1f0805e0c9408f01b806a6b1405f01d807a1f287c2122800a179816e16781a21da8d122f98be22f78c5633d8c3e3a4902e067806a10b9c926cd9c3272882e2154a642406918e4648a9e49d924a047826e68483ba7208e22017808e37ba44a38e8a1e39d43bb4c68bf606c96bd047dc9201a81a23468d122f88bde2fa81c22a0805e7208bf6614954a5f09a120ee811d017cbde3148c3e017442f179816e2f78c5230f82763dc9b3e70e828e4638a9e0708a822a4805e72143231599b210b8ce0237e9b5501ec07a067daee3dc9af501ec5e616786c2068807a067429b2a49be501ec076179859e3158c3e01e9c5e72483ea07187d270c902e7288566406965a12a9641071c6c2068829901ec076002807a0fa81c501ec07a071cf72719407b05b806a09d85e606f8a9e47681a241a848a3a4859e1b08be62f886761308dee3968f7270e9b7a25e85321a3870101dc0123db9c11017e392278808e29640572a08a9a7068e1e986400b00485e605b876a2f78c5a01e847601788de1f087de7079ada6d99bfe70986963a1805601a8e4614c91ba53092e22cc912a67e9a96998800a264829e109845a0e283222fd9c0e3dea19a1a79759017c0120b8847601e85e605b859e1da8bde1f4806612a84be126842e6b79c4a6da9c5201a83ea01591ba4708b322a780769d181c667f82762a0805e8e59c2d10bc07a11d849a01984aa10b9afe6e183ea1a3853258b442f01e8f426de85e6126897a1a5816e0158f4246e8b321da8be62fa8e4614c84f21ff8766222842e6bd449b1269c6511dc07a00485e616786c2068876a13184760a644c7179816e7079b666c7805614893d111dc5e605b876a2f98bea11d9b4e6c89b061a5805614c8e4646e8b3213c87fe22d876511dc5e601b84c645f828e11d8495131c5e605b8be62fa8e0646c80567129b86152868e6d285aa366888a9fa84f101ec01201e82e2179816e1da84c613587261f29cc671486f26d54727179816e71d9c2a6ca86f30159cf20a344d71f487c271f44c7004807a0b88f6e13187c271944c70048f960b887fa129cbe62fa88b6775449b3d09c750b8c4a6707407b004807a25e9ade6ff897a71283ea01a897a23785e605b859e1b081a21da8bde1a580564708a9e9d181c609d826e2a082e21f4a39667f9c5270b857a022805d0b8c676592407b004832a01e888a12682e2129cf42704449b2f98bea126407b0fa806a23785e605b859e1da8d1a345890601e842e48f923649188da1d386961a4918646c8a9e6ad85b69d18d0e364826e1299a2a15e9b4d126ddd670742e32f98bea77540131678d1a345872a00488de22388da01e82e20cacf4a6bf42e3004888e34681a22378d16167872a236807a6b79c021fc85e605b86c20b88e3a3969af66b385661a3880299d42e3128819f1a0906901ec8de179816e16786c2068876a0fa965619d84aa58d807a1b586d29d190e6241407b179816e16a842e47086f20b8401301e8012123872a179816e16786c2068876a6b787f60a3917e38191b20159afe0679ace12084c5067c68e1d7407b004806e179816e1da819e01e805646e918612582db1549c3901ec19e004807a0b6888a1ca8c56316832a70a9a9a20b84d50cac32a11dc5226da432b179876a3639b690b6c19e0b780121da8d1271284760b69c2a0ca9a9911dce5a147854e07f99fd0b6c69207e8e5a01b85e605b847698c917e46c91de16c8e7a3698da242a87463c680ae1ffa425067c2de004806e123807a222872a179816e11d876a2f98bde3158c3e0a387ea1fd917e4638e0646c91de2a78056067849a0b685b23698da242a874602b87fe8e19cba38790323f1449b1a4807a222801201b848e1ca87ea1fd876a179828e45f8e0646c918e2a7816e0678482015859e1b081a21269ab6131ce5a0c984a32f98be2925449b004848e1ca87ea264807a2228d16109896a0cac4262648c5a33d8c3e0ca829e0a983c236284610cac42633d8c3e6958465067c72a3158c5a20b819e1a386921d0419f1ca8c56316882e05b85e601582da16c8d9a1c99b866e08e1e067825a1d0419f179816e0708a829864013) (ReplayFast.packedGroup 5 0x158eea017808e184806a148876a125918e2a7917e381910201d9a9901ac61269e97fe43d8b326cf853a0284067015800a000806a019407705a825a1a680be13d97fe07084ee085821e393a1622988b528f88b0501adc2a1918f627104067019805f00280020159c3a6b7805e70a86120fa806a190866501ac05e3aa84862f98be24ffa5c25929a9a231869a1fc9b6a38b8395017c63a017405700280023aa8c5631680561238076176861218693fe97085ce22e88c600b81666b99c6e6a89c6670183da01a856611e82de6db882e1a680be02888024fea46101dc056002800201d863a41a4077015800a0008eaa1218be62f880763968dee12e84c238b8e7e8a3a5c101dc05600280023aa84862f98be202b8dee12e84c201d975902bc05600280021da819e22280ae6db9ace6de811e0fa806a4918a9e5ff9a824ff864205b40af0678e3a015906a01d800a00084861da8be22fa864212a84be16e805202b80c203181be0888c3e31683c20688d122f78cf60fa9c6671b9a06771826e041948e71582a62bca39506fcc3e31683c23159562231882e58c88026b6839267e40c322282221e280c20fa923e2cc84fa1ff88c606f419f01d805600280023158c5a533a5c219084aa06782221e283ea58b869a6aa81c61f4882e06f42236bd8f5a6be41bf58c962e200869a6a5419f6de816f3d69b8101dc5321599b79015c05601d87ea00288c6000411f6db9ace030c97a02ec3ea24140771b0800a000848601587fa01981a21a284a2396938a1628e3a176808e1da8bea5339bb61ff80760a3917e4638e062a780ba13d97fe6db83ea6b340bb6a89aaa25e921101ddb2a6b19a7a6c183ea1a6962d015c0561478532158854a6c1908a67a4057019891e01d86c2162805612987f501ec02e3c840772619799015c00a0008066246891e19185da02386c21da87ca015858a4e280763158c5a20b8002533828e45f918e3818a9e02e816a09681c201e80c26d980a270440c32a08bde2009b822a69b723c88e2a007919d02ecc56316882e6a59a82200807b261977d015c00a00087ca019891a533891e19185da023876a3968f2200b8166144851a14780760159ab23d69aa9015c28e4638a9e0008eaa1218be22f98dee38a825a070829a02e807a0159c0d02edafa2a69ae901ec28e4638a9e5ff825a070918a486917e477910211b87fe0008eaa2378eea2f783e60b789121d18daa3e090ca22b80c202e922e48c92ae882a27e))))) (q (ReplayFast.packedGroup 4 0x176800e14d852214c851e6c8a5e667f400f003851e00280022f99ace015848e01c85da184861a5bc9b6e0249b826dc85d23a78e266d992666da407300380726e080123cd9b8501cc056002800201ac64241a405702b800f00380560c89b3d015c54a0b6400f01a866a01d800a000806a030851e04180566819a2668c863a18696f20039a09015c076041800a000806a03080561478c5a30f856270a863a5bc9c520f09c4270b861a01c41071f79a061589c2901dc00a000806a015851e00480760fa84869d2810668a90b659c86a267741072f88bea0229f85030c4862f98be23a78e2637b406b01a8077158856a70e406b01a9a1e15999fd01acdb2147800a000808a1348642019c05e7298566710405f0049cad015daf61599add004c0120159add004c056002800200493fe533891a70a80120fa8982017800a00084861b093fe06894ce246868a015808e176888a01a8066028876a241807648f40a3148838d019c76a0199b06125918a4908982241406b39684a21fe4067147a63602b401301988de0fa806a028805e00280021b081a2030868a00440c312187fa1288e5a02bdb061549b79028c612017808e015876a6a697fe43d8077461a6326c8406b) (ReplayFast.packedGroup 3 0x671579f3d015c8e298040132e58a6a8f7a359003c72e830400b01580661b081a201c93b601c80120028982126400b004832a1da800e015808e019806a125918a4908012002888a02e8499002c76a0028002004800e0198056023806a1258e9e4638a9e87185d60598076096a74612640770048f4a6ad4073019800a00080723d880126f4406b015801210a406701580121828429017c61a71b405701780126f4800a3858001003c00a0008056019806a00340731919069003c0a2003405700385321869c42)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,3699591022661129),(2,14524141822477),(3,3392973869116583477),(4,2180831015188402379464),(5,472901975265379155712518),(19,105667),(21,24981568053),(23,4258834878076049933),(25,1736990110541903318025),(30,32126883463),(42,3844293517493483153),(54,32130567823),(57,6977933679333511),(60,9998206727889413),(68,3418942152129046),(69,2254040225876890908720),(72,66974409),(74,6204085130829959),(75,58550957),(80,7442766773364734481),(85,13766481745545),(87,13766483845257),(88,38401752601),(99,2310138190942297464975),(102,27702433451),(106,1064788298824954388),(114,24471752329),(116,554657903113474080143647878),(117,1588261595874341913),(119,7931148401453193),(122,14044990873741),(123,27425579149),(124,14041897835146),(125,47011495),(127,30914203273),(138,27835835019),(144,16452050296461),(145,27690344591),(146,211743),(159,90767),(165,14315832778760),(185,14816060118673427),(188,14592593963652),(189,25146241683),(198,12461893046920),(203,3970782161138690180),(204,7592758783861361686),(205,1443936741721647121),(206,32935873173),(211,28501422229),(213,3418735993697302),(219,2254039801739206746124),(221,10106652781723153),(230,19248976242696),(232,19257708261908),(234,9857678891561489),(235,31854777994),(247,6838640511356036),(252,19524392069132),(256,32125832847),(258,19657937923086),(259,38394410006),(260,38394409998),(261,3664197535408648),(292,3176308230108240425),(295,2678969353654309),(306,12392635386500),(307,15692245061797),(308,15691170269828),(310,15692245060228),(322,24471752326),(323,30917873831),(324,30914203270),(325,2199420146695682416687),(326,30917873286),(355,34156429504),(363,32140283086),(365,10492234943190538),(369,25009673866),(370,31455795371),(371,31452124810),(373,31455794826),(402,29979929252),(403,66968787),(442,16792832002101),(462,66699310),(463,2994456709839385),(469,25011775143),(470,16655125670067),(473,16655125669522),(479,7472856568203840),(480,33336420404),(491,33484291800),(492,7755225462302373),(493,16792828323893),(494,4263158111562269),(514,21310568424486),(515,34123072028),(520,8704445302511755),(539,12392086143545),(548,16860746438821),(549,8527011621721739),(552,21585984250922),(560,4422057950488651924),(565,7826077127374507),(584,8354875116201114),(602,17211863430302),(603,34156376129),(615,7755433906367141),(617,13940306100655626),(623,11688164568896585),(624,11406618723912196),(626,22276404709925),(628,1443442098927313420),(629,3970782161124006538),(630,16798347274957),(631,14872049166469),(634,2106899606564699736713),(642,15903244784324),(646,2272956331818542517910),(653,5851778945556),(658,2198338929291841003020),(660,27970078856),(663,4277449768890374298),(665,14675322630318099),(669,16386830994574),(670,8597861671983785),(671,31853726349),(673,3848347209169083053069),(674,16245767637132),(679,207629),(681,5987717959399545356),(682,11688643994617868),(684,12942929381004),(687,4511953607518947994),(702,16448427742887),(706,11757088458443790),(707,1984368699292531217),(708,11759150178274318),(709,11759150042745870),(713,4439967208874284694),(714,7469955854645777),(715,23801450149),(717,16383207118022),(718,14321487285390),(719,16383207117966),(720,16383071587470),(722,9575652813709838),(723,8316454204688524),(729,3876957330356753),(740,31998188233),(750,34150121536),(758,9999035523676692),(766,11969020128410137),(767,11970670340647444),(769,32805067465),(770,15491057925264),(771,17140733536921),(772,17139789556377),(773,2198157940740216610349),(777,1090054355677905436189),(779,28398221581335),(780,11547631627283976),(787,16661580728366),(791,66699329),(793,9579574526485004),(817,8986473002528409),(819,1289945344837040302727692),(821,1206513731101948720733727),(822,11759150581194310),(824,1018473647945519507741355025),(826,548792224456107522533388),(827,28604360310289),(832,11970671010933277),(833,34140111418),(834,17281662946454),(835,24471752335),(859,5297716083217),(863,24202299093072),(866,30256771280),(875,34156429358),(890,4295741783590068783),(892,26488164517),(897,199463),(898,34273581227),(899,10281332988987913),(901,62215845),(927,32125833383),(934,32123213450),(937,8425243860378778),(940,53303467),(943,2290613473953724945),(945,27682201134),(950,12806295212199),(951,62232748),(953,17482446331456),(955,3418735999991322),(967,66707150),(968,32126883466),(990,28506688165),(994,16861284100275),(996,7859057904404525),(1010,4263158105258521),(1011,33350330548),(1014,11757088458169870),(1024,17556679805063),(1026,4169151857939541654),(1033,127732),(1045,8847113526539938),(1046,1088250721305268557792410),(1050,88108),(1051,26267917806702),(1055,34291182830),(1066,7009925527627107332),(1068,7081983121665035268),(1069,30914203279),(1070,7154040715702963204),(1075,19257708261896),(1076,32936921749),(1077,171841),(1078,221977),(1082,207625),(1088,199439),(1089,207631),(1093,217873),(1094,221969),(1095,7588219999861902358),(1096,7516303143849202714),(1097,4439649310554549415),(1103,9892103855810577),(1105,219929),(1106,15240887951174664),(1108,213789),(1111,219933),(1112,221981),(1113,24265906470417),(1117,1173050752139017754),(1118,221983),(1120,201509),(1125,15691170269833),(1131,217897),(1133,4476100595728869524),(1138,5174006439041318417),(1140,19664385883674),(1146,8847524773337740),(1149,215861),(1151,211767),(1152,4472477100292633),(1153,215863),(1154,21379690544654),(1157,203577),(1158,204601),(1160,211771),(1161,4475982331013661),(1166,26213949583),(1170,208745),(1176,19593790779440),(1178,201541),(1179,203589),(1182,208709),(1183,33484812405),(1184,215881),(1185,217929),(1187,7444245549811274778),(1189,213837),(1190,217933),(1191,219981),(1192,211791),(1195,217935),(1196,11686650724760081),(1199,38401752598),(1200,215893),(1202,32945055924),(1204,7444104811786046486),(1205,276136600307031751799606276),(1209,31858448555),(1210,34141684288),(1215,24202299085329),(1217,5552520602782034452),(1224,4241138670512977038),(1225,4241209726855632538),(1226,9291426235685385),(1227,16317171194027),(1228,27432946341),(1230,3419217037377049),(1231,10915890115400217),(1233,32140282028),(1237,1588262417285523468),(1238,4087236378506265),(1239,3241089569141268),(1240,4087445900257821),(1241,7568867561991580686),(1242,17139791925941),(1243,603204246493442935081223322),(1244,13770107658761),(1246,10071472575626766),(1247,4476813809827357),(1249,16386946527240),(1250,23665920041),(1251,2784589848002070),(1252,5851883287889929),(1253,15490522110117),(1257,5119507910001701913),(1258,1006808269162559576586),(1259,1921854294739407362602),(1263,16243075664012),(1264,5119330611738457105),(1265,8777846588295348),(1270,10068165572442649),(1273,53839505),(1275,25009673869),(1276,11839114384521),(1277,27431622765),(1279,32123213455),(1280,30254925972),(1285,17139791922840),(1287,33484558004),(1288,1737205717281556687380),(1290,65392281),(1291,5047133657292880409),(1292,17139791923348),(1296,10103214249882641),(1297,7931148401453197),(1298,7508385912398476),(1300,1848157566565825454212),(1301,31734471363),(1303,33480354509),(1304,34150385297),(1306,66684558),(1311,30118296093),(1330,22995356301),(1331,32126883471),(1336,11968538019641881),(1350,7050087910122048),(1358,8739762410117645),(1387,7047339142091398),(1389,2182562408059122193),(1398,4474338760936452153),(1431,17139791915673),(1432,5666519342739384861),(1439,34155126502),(1461,34150109224),(1462,17556546373836),(1463,23380213643801),(1465,5922471102452356),(1467,37729615389),(1468,26486067365),(1469,9575587857052177),(1470,10915272179083801),(1492,16455422280375),(1496,62215821),(1499,7258844643729935),(1500,7049266503930420),(1507,3717733045866872335),(1508,1894190602793263113),(1509,8530729333014690),(1511,8386823752571957),(1517,34290919577),(1518,65400009),(1519,13287197856392),(1522,17488091893800),(1524,2183160609359280660),(1526,31455794831),(1529,2092772300120930838),(1530,2273371085609177016470),(1531,5849216727577),(1534,11694759893809681),(1536,5047133657292357145),(1537,4493514299661892121),(1538,1811173830294194124847),(1540,15692245060235),(1541,28103220877),(1542,1016519721563463126084),(1544,305071053644831502460243746953),(1545,53310635),(1549,5848277203481),(1550,50675246),(1551,5911824444034404872),(1554,2571693145469457),(1555,37557385),(1563,8738937776406577),(1566,9998691797842452),(1567,8739896604500495),(1568,27686616591),(1569,122591),(1575,3465180459479367737),(1576,9856648229432337),(1581,17000739984025),(1597,10915478337514006),(1616,7191381596742208),(1617,7261750340919872),(1628,32005775408),(1652,8986886527348377),(1654,14863981619721),(1656,17140733544596),(1659,4087236386372121),(1661,4259644135578884772),(1667,12389946041485),(1669,12393570708109),(1670,4511953607518925965),(1672,15412515340849),(1675,8316454739974189),(1677,3753621256284446765),(1679,15691842407049),(1680,32124522121),(1688,8390126317129808),(1690,2161662319954899310730),(1691,38394411534),(1693,17072685155993),(1695,1172812184944463590414),(1697,66974361),(1699,8597928101837365),(1700,8733980958145041),(1703,32808217284),(1705,812973870064823706126),(1707,2254254776045591608849),(1710,2180469422367125315629),(1712,4258307123239483448),(1714,17556937978518),(1717,4475607460997318804),(1720,32928516757),(1724,6677218756628),(1730,34290919649),(1732,12393307523721),(1734,30255718093),(1737,19661164658193),(1739,4258024827678390317),(1740,17556672978634),(1742,7984500744212),(1744,11564908352134),(1748,9859944751049745),(1751,9857678894709273),(1752,9997661133616145),(1757,2202018058281445919),(1759,23376050819604),(1773,3393263744272378002),(1776,8601227434973226),(1778,6380489240038536),(1783,8740318624148032),(1784,2180108711771348426797),(1786,8037527227046089),(1789,22962928639519),(1790,19660086719505),(1797,4295322396969738382),(1800,17075377105061),(1805,7048441742037636),(1807,1206513730503194565162001),(1809,4902734380209545740),(1811,3609083787027226756),(1814,66707173),(1816,7049400704053769),(1829,1117092803933618056209),(1831,17075375810764),(1834,63822540),(1836,17075360851621),(1839,17209454072986),(1847,4258303824174815752),(1853,8315216172442157),(1854,16786374584332),(1858,11429480550441),(1861,15147331818117),(1862,7754676515709577),(1865,33484826825),(1871,32808217236),(1874,4258024827672092717),(1876,2180107440857894114828),(1882,1750639125022396953),(1883,32811636852),(1885,17143962644659),(1886,17131724417160),(1894,9856644067895313),(1896,1921636923615767436297),(1908,9293627406424585),(1911,28359862925),(1920,33350342356),(1958,65392344),(1963,8954112449541300),(1970,6019629290723229201),(1973,1921853942472090087977),(1975,7330603511881781),(1987,3212766661833941013),(1988,32125048458),(1989,33350342324),(2015,16792817006649),(2018,62246604),(2019,2127673134846066193),(2021,10280714513697293),(2023,31869474987),(2079,2711330852710417),(2082,16310719302276),(2102,25009673871),(2103,9575653082669580),(2110,1921998830070982023740),(2123,23380216818196),(2127,62246572),(2128,147217),(2129,10351220562611727),(2130,14038809516682),(2131,10280714513697284),(2132,4475501975794968216),(2133,4511425704497862283),(2134,8811378329066123),(2135,38400704026),(2136,38400704029),(2137,9575449339634190),(2138,11056284544820253),(2139,147225),(2140,1587239527471389704),(2141,59087561),(2142,15491585845278),(2143,30253355662),(2144,27836912270),(2145,7931148401453188),(2146,3416945937627673),(2147,2092666194026312209),(2148,22969371630153),(2149,213845),(2150,13835337804948),(2151,30255718605),(2152,310059090965809306228620871834),(2153,2310120247737570400922),(2154,32945591468),(2155,32132126375),(2156,12186336434820),(2157,15489719176334),(2158,16935246204054),(2159,31871060013),(2160,2254760801819425822765),(2162,38394411545),(2163,7825802244214951),(2164,32123213453),(2165,11842739051140),(2166,31585291913),(2167,34154073259),(2168,27295045803),(2169,8142874722520726),(2170,28642218644),(2171,17143951624328),(2172,33484826837),(2173,33484810933),(2174,34290903733),(2176,10104245042033684),(2177,3241092790893076),(2178,219935),(2179,5640831240906476548),(2180,1533938094002418198),(2181,174879),(2182,174873),(2183,4263157299952153),(2184,7049264363806857),(2188,14321488071822),(2189,1749476389053805076),(2190,114883),(2191,10106306498947613),(2192,127687),(2193,4494221511301360290),(2194,2995145783654937),(2195,24202295917081),(2196,146201),(2197,9893138809500692),(2198,9998692604721684),(2199,16797136956100),(2200,8600133716494996),(2201,17143954774676),(2202,2198555448270330287631),(2203,8989294401258658),(2204,8777913827689634),(2205,215833),(2206,1750392832129249814),(2207,11759150178277958),(2209,33484288183),(2210,14252499091089),(2212,11056284545346077),(2213,9857472864203286),(2214,30256763537),(2215,10919471986273814),(2216,7444104398663094806),(2217,213819),(2218,16655125145237),(2220,16452047937679),(2221,2182844293613632026),(2222,8811239547181722),(2223,8316799010820748),(2224,9998691797842457),(2225,5912986078204957192),(2227,217903),(2228,2289766986495570449),(2229,2180108357854895044646),(2231,23380884744733),(2232,21314997874214),(2233,674479209510580005905),(2234,19532855917076),(2235,18767939905544),(2236,18768477825036),(2237,11979542804607061),(2238,10877042236038),(2239,9857679023157780),(2240,2127673134846066202),(2241,9998210895723034),(2242,5912387944550011462),(2243,34290919640),(2244,33484826777),(2245,1984368424414622225),(2247,38394410009),(2248,4404040798633028260),(2249,1894291770786889143430),(2250,11056628142729757),(2251,65384631),(2252,1082837881437034504),(2253,7930873655671960),(2254,12531135705625),(2255,16248049867460),(2256,127605),(2257,66974424),(2259,10915271776422937),(2261,5921439235773062),(2262,8318658069502604),(2263,14871242809992),(2264,26488166565),(2265,785430489233037210129),(2266,65367705),(2267,24202299088921),(2268,10351428197436934),(2269,59091664),(2270,2092913033848825864),(2271,9857680237408788),(2272,31858448010),(2273,32125832838),(2274,28391902035473),(2275,16383207119558),(2277,28507736741),(2278,174925),(2279,3100077202092564),(2280,17138985554577),(2281,19657938711054),(2282,33479309520),(2283,4511883240118262426),(2284,17144229513944),(2286,4602342260217837208),(2289,17075374246100),(2290,3970500136136675973),(2291,12389946037892),(2292,7047339814490758),(2293,11839786261130),(2294,5984022775290934796),(2296,171807),(2297,10033596720490504),(2298,7047339143139972),(2299,7050432593597062),(2300,8847524772546700),(2301,15147331783189),(2303,850137609374258180628),(2304,17141404632728),(2305,33484292791),(2306,9859950664497689),(2307,10104240880494604),(2308,2051487103507484191878),(2310,38401764895),(2311,3241092522457625),(2313,7297070828166278),(2315,1983275921363973134),(2316,2784863111099414),(2317,26749511816),(2318,8811378329097375),(2319,34291184366),(2321,4263158245243418),(2322,2032968233056112547972),(2323,22967089928777),(2324,16864778488452),(2325,16864778488461),(2327,17133872687239),(2329,32002907849),(2330,8388132647281294),(2331,11839114910340),(2332,4475924120346118292),(2333,5714582643904906274),(2334,1173050820182946830),(2336,1206513730503194565161998),(2337,38394411542),(2338,4602202692574348450),(2339,65376951),(2342,2356453376959765034009),(2343,15692245060237),(2344,38401752590),(2346,4602343361617167522),(2347,5848679856665),(2348,1749511779584326164),(2349,9575653082669576),(2350,19735533097489),(2351,47270111824),(2352,6020684891277254161),(2354,4476100042206569620),(2355,8811378325157022),(2357,159513),(2358,31452124813),(2359,5174431337616544794),(2360,4403127721062910612),(2361,1016014860523017090070),(2364,3417011429583892),(2366,11841933744778),(2367,30112018996),(2368,14321487269511),(2369,7469548514339352),(2370,1442842864416726028),(2373,8740317004098064),(2374,30254860821),(2377,31856872077),(2380,10105486972067342),(2381,11970669802986004),(2382,8736602387934743),(2383,27418237485),(2384,15489718126728),(2385,2253895688062967504941),(2386,6626779440683053),(2387,32139496142),(2388,8316453904472613),(2390,8989155071185063),(2391,1182753896725525078029450),(2392,8322989976095),(2393,9859949053882897),(2394,6556808354753053),(2395,34129113616),(2396,17484849672720),(2397,11759150178277902),(2398,8424486197076111),(2401,14321487258247),(2402,14175577119366),(2403,15147331820165),(2404,9859946764315668),(2406,15418302214288),(2407,2649236575264828042257),(2408,14042977589812),(2409,15147331832453),(2410,16797136145029),(2412,6836920371447819),(2413,11263473901922864),(2414,14592727389828),(2416,32126884011),(2417,2309849960698873192589),(2419,4060747981552436888),(2420,34290919625),(2421,4902736442195976712),(2422,3418736001052191),(2423,6624298947344396),(2424,30256766665),(2426,1206513730503194569358874),(2427,171805),(2428,28494080647),(2429,28494080651),(2430,11565311006345),(2433,7048439730082438),(2434,6626779440664621),(2436,3419217040522778),(2437,17139786148505),(2438,32140282060),(2440,7507834272310436),(2441,8775843361131652),(2442,11497396838026),(2443,65399961),(2445,32122162831),(2447,4087236379032089),(2449,9997661808900634),(2450,37782065),(2451,24467488279),(2452,4294759100450380854),(2454,7258857692535430),(2455,2236333553466789681826),(2460,31869458595),(2462,14252498297486),(2463,4258025171679781516),(2465,14588969297037),(2466,16317309628629),(2468,3100080156195353),(2470,34290919637),(2471,7261191864614940),(2472,3898442266671648901),(2473,10281059184822788),(2474,19661701529105),(2475,4902736167184380433),(2477,9579849404136977),(2478,10634414063631889),(2481,16383207119502),(2482,2254760801820231104557),(2483,7508379187580952),(2485,3736205401867753608),(2486,3418942022106646),(2487,34156376161),(2488,34131198488),(2489,34138538548),(2491,2291005065728112996873),(2492,8740389080068168),(2493,13218582129177),(2494,34143781448),(2495,4088064381053465),(2496,27699233358),(2497,28504539732),(2498,5444223103877529105),(2499,34290916539),(2500,17549285425206),(2501,33468270233),(2502,1737170469836129591343),(2503,1736665005568474495500),(2504,22279223282185),(2506,34290130107),(2507,17555458446986),(2508,10915477798539807),(2509,12390349482628),(2510,33737496747),(2515,15829953499812),(2516,23666706056),(2517,33330086440),(2518,12803069782666),(2520,17140329846928),(2522,33344815150),(2523,2289802721431404061),(2525,66974433),(2526,30922330279),(2527,16385488820878),(2528,310071218169265385156247110810),(2529,12461893046950),(2530,20080727443981),(2532,1177863036602961411451921),(2533,33476144821),(2534,9856649445257748),(2535,17075375810732),(2536,1626381703966952278029),(2537,16174089332370),(2539,25786606097),(2540,14039614823044),(2541,33336377920),(2542,10631115528489998),(2543,3392699689557063727),(2544,34154062479),(2545,2033040290787992373393),(2546,9998206727893516),(2547,14038137638532),(2548,17139791915668),(2549,4259152724754768524),(2550,11759150042456590),(2551,2995146320525849),(2552,62232621),(2553,27418188301),(2555,11839114382980),(2556,3608941878620525188),(2558,14388858017933),(2559,4758338403678032390),(2561,3100077202878996),(2562,17549286004895),(2563,1580334225256277456753676),(2565,1587346799245663240),(2566,57594899999),(2567,24202299088919),(2569,54075535),(2570,65400021),(2571,3176378529460014105),(2572,4439367833563511960),(2575,5849887816217),(2576,10033394724647446),(2577,1533514919471495705),(2578,2995146326817305),(2579,3418942158421533),(2580,30253357721),(2581,9998210889430041),(2582,6556683961446549),(2584,34291178713),(2586,1533938094002944537)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31095,get4 s31095 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31095 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b832a0ec83228aa838d0ecd052648903a8da808e63e438f059807208381be05b832a65b8cfe113952632f905264888ee0f1904a40e8d1635c99760c89b760ec98fa401882e61ca6aa45a91526d8995685d9b1a286432364888ee0c8432b414903a25184526a1838d05bd72a1149745059c1be05b90720e2909a059416f06f9076083832a4129052347903a33f89461059a8605b446f2e0a84d05bc16e23b830905bc3c62f6a3060be816e66d99326dd9909105c3c634e914e454824a4bc9a6e921a15e07e8c226178d7e0848b46994432b0f18d3a35681be41d820e01c904a4148d1e40e8cfe64888ee02398fa8da9976324a2b6659816e0be8bda5f4a4f24538b4630a824a4a39a6e2c081fa2cf995d06fc20e01c9052105846e06f8d3a0ca99225ca835b23ba41d0cac1be11b84160838c9634e830e41489460caa8064d7883a95a432b5c681c7862971506fc46e08384160c3905211e81be0ca993506fc46e08384160c39052251845606f88ee5c698e6545883a0d7835906fd07611b820e105830e071899626481be7c98f4a7be41c7251830e4148496328886641390522658992a01a0ee81e81c65c044970c3993a5d281aa644447b11b820e105807265b9052648972a0d788ee33f845a11d997632ea29a362995290798722ec8ba6351938e66344770c38ca2219a80511bc4160838072414894a249992223b895a4149922412875a63ea6f6003442f252842b25698f9105c20e01c95f6105894a563441741495e640e894602395dd0fbe71650643e726a9aca0ec99e10f6d09a644438f64d974666f838e64343bb42699b50e5d09a5d2438f23b9b750c8c16e659831e0c8435b81fa80664a8c9e85d99250c8cfce0c8432b5d181aa251990d0c9c86696443232499bde7ca430b42699390bfcb8e92f420f5a1807208398b90b8c36a3238b8204442df42698dd083c94a5c39856251907641498b20f2820e540a6aa35b824a63292ee0b798c2048a17693f98dd0b7d84a57284520a698d90b6ce7203f84150a6cd3a4bf420f61598b211298aa0da95ca11598da34e8c964cea6da2e08b7a63398c22e498c901cc072083828f42998d9083c0720a3950211080720a3950241498b25a1903a33f970e35983ca2399412502844e8a695ca63097ee05898d645a91728dd91528a992964ab8b462ec8ba622b98ca6338d46298a44e27e8ef289683fe4488b0a26f8e860bf830a05a8bd608392d50a3c07225d878201c968641498b2239985642998da1b782520f289760a3845a8da895d0a3c95a10e98aa57288420d8898a4949256454a2766d898a2088d8ca85d98c1087e1e6449421732e903106fcfeea0a834d019c0667ff419f32991b505bccb246d40a38a68459023e23e85840730238072028970241483c625d9072257909e624a36a56e9032216830e31ea39d028d07602841675d2a62e56340a34148976249805601c808e059898621780a2412904e41c816e5f6827e826a01a1aa9fda1d5a0721de87761dca09e7be9f6a6b89c2212c93c505bd0522578926412904e05ba09a7a586ae1aca01a7f684869cb85ca2078502011a07237b877212c9f6905bd05225789260679ebe05ba04e0478576207979d067d0522578926412904e06782167a086aa7a3a72e172862e22581bd085c57620781bf79f87727a9419f414895e1ab86b205b9fce15d881e7d3877280c416f414895e41385ca1c2845a8da974a0809555059d04e4148166071907683b41674148d1e81e816e0f1a47a06f816505bd05240e971a0f2816d028c08e01c90520158976249903a028971a5c096e20f288561b4816f41da0ee81e898a09f924e0679ea9028c976414903a3458d720f1816e028976a21590722578216262924e494824a488915205892be85aa30656e835a1ca988a20b8cb2879a77a67442170f180a21bd9769028c6e202841c71a586a280d97da7aa40a305b917606f885621680a25e1a36a56741bf40ea47a2629076493a0ee067d2221ab88ad05bd05234798665e286d2215a47a81e816707e8212080907664ba46a545411f1a986ae80141077f686b2826408f256808d030c676952906902ece2638787b5028c85621b97d5023c072414805625d8926412903a1d6907602890a60239866623a29210e922a56ea27648180af6d78c1e5be408f20c808e64d843a11095e654583620c386de96d9252495915289d83f262881b2649a17664a408f1cb808e83540a361780ae02895dd02bd05263983ca216830e429990e110950e1b7898a4949256454a2768c19b620e6990a6409c622eaa375028c43a024d0a664340771ac86aa7a997da80c4073414805625d8926412969201c875a5a3872e41da0d601d962a59c808f1cb84267a986a21aba5b62289222493407741496921cb805640e83ce22aa81a48c4073414805625d892633f967242796ca256807632e8d8a8da9582116885a0a98ba601c96b901dd0a65b14073256962a0849ea901add36151a091) (ReplayFast.packedGroup 6 0x32089fa9679eca2018ce622a4dcb10e8cf136acda23644da73648bce6448cf22558cbe2f38da2555974a0f1a16245a917245492ae6d8999a8678d9e6244da31138cf1367cb962ea99aa27a9985366c8e664e4d973b3a65d364cbce363d0a666f4d7f1b886fe53b4d5b08489fa2d6a48133ccbce33c961d346d802894a30533ccbce3568d1a2548cf1356c95a33ccbce33c961d27acb5a27a4d173e596dd33cccf22f38d1533ccbce2558cf1355cd4e34fcb968d64d1b5d2a7de64e4d175d2a24a6444cf3644884233c4d13210991133cd912a119939324cd428a5a21a2fe4c67173801e1344c5b7a5a26a80641070419e951f8c67a1f84c532d18b6a867998d30ecd6e6419902295a17663f4c2b89ba43d0fac2fa0fa8c6675e4c237ff8f528004bcf6a18bcd2fcc6e26234beb23999352f3e7762f34be356395ba5258d6e5824bdb0f2a4992f3cbce4298bdaa0f97452f6d0a6256895664da84a643423308ca6792f5d0a65d14bcf42996192f0cbb28674b9323e970d2dbc8fa6364b5323e95c92ccc0fa2dda5d52cac20a9f64b0b239993123fc8fe41a46f31b986f12c0c6c62c04b072d4a5752c0d96642799b52bcdbf68f893d925fcca203ea2c5226c89a040914a4a246c725f96c1102dc460808409124c8361b18491261cec241a497f261843625f8af25528b2a6644af3112898726196c12bbc01a9f34adb2df88e308088e283749872618446261974225f9992115954a35b9889286cfee266e3b25b64987261899a66c49f37058bc1261d6c264c961666c89f2252898527cd9b227c897e6648a1a09292ee293cb7a893497f25f8a4e11499b12aae17665f4aa34098fea3f54a5708189fa2d7a481293ca4e115954a111a1765b096165d0997e2419889293c97e66c4a3b2e289fa9f692aa4ad92824468a3a3db828528cc30e766484f213a301289e73a90f497f0ee96c113cc14a13c43bb25f83ba6a18985286d90a906974127cc946261497f25fa7060ee89865858d3a27c894a5d049f34ce8b82048997d27bc94a11749eb0848fd9161e4ba6fe413712d813616149e723e98d5278cb6294c49c72d0804d266c93e261d08e66e41cf073a325260caca1a2497f9c1908e66e893e64c497b2d795b5247d6ee433491363da4d60c9490f0f1885a0c38c9e8e749072e282029ab88e3850a3a51b4c6d25f5462723886267ea862a7764627188862679248e37989fc2187a11522dc52e74346771a286769a29f9d22bc19a23548a724799f520ac89e3f089ea1664827209882a286489f4cc899d226cc9e040983d225c89666b8efe62548973be8ec521ec19a34a487303e885a8bb828900dc02600d8cca330815121bd402217caca8dd48570c898b9211e54a19d97590c8d68623998b105bc32205b95791fdd3ae21185ee1fd48472119fa51a8e04e1a89e8d211d3ae1789f6d1fde042177a08d1f9c9ae26c8b3601347e341a87d76cb87d61f885e21859f591f8df7617f9f451f5db2e95486226f847971e590691f2c2ca16547c70f1835ea10a7c91f0d6de885a1c91e9cb6e04447a395187a279585e681447a318485e2784479f1e79bda69485fa6e5479f1e79ba61849a491e7c5e61789a5d1e5dd4a1e5879e1799d511e7c79681286127824797185861a17a9df91a6c69a7f341ab0c381a91e4c03200683511e3cb7226e8aa9135dcf6135478b17285c636d9811135c4d61e286269e8478b77285f677c478705285991decf968a147731de87727bd878681b47731e787727bc477b7d99f0e7b4477700f8022078476f007a5b91d8c9ba2db9af11d7c6c209e8262768475736ca3c51d2e3763528ca62f78d6a74581522eaa5e229094021d1c3169cda55d1d0cb8e1c04727a18a1cd1c0c35e32581111bdcf1e7169be91bccefe2c346d339a97a51a7cdca59f45bb16e977919acb8ea1346679d597cd191cd1e41d8b4118ecd5232ba25d174d44285845bb591978a5b897ce5e1a18a023959e4119a865f7413f04f871216545b31d68f8a3e3a31116acd46881454b0c4913e8a544fb1c484b616644f7051a1ed13cdd7a0dc8465102d10a445824a4bea81e10244ef32e9b19135dcf67dda02a17c9e21131c1b2457929e8f69b610bcc34e0bc87ed130c6264ea44b3380855e85344a7354a2b9128ccae31d449b624909e61c44973308a4d11ed88e105d0a661c43b391b801a962438f45982990cac3ca880a6a9019c06674443230c7830e57a4317007a3cd087e7b665a420f32b8fb640841bf20e800d05bc3165a7416742696c501dc8660c58f9a7c6407301d903a08390525a48166560907641280725a989461d6968e59c894a58a83ce1cb883a8c7916a45ba2a648188b220286aa832416701d90525a480725a9820e252962a251968e9589a865b24077059894a0838072414992223b892606f81660dc9076412904e40e8d1635c895a1d698fa1cba0d641ca16a61c807648a9fe6481821e2028cca20f9975059c1be0838072412905233f8166)) (q (ReplayFast.packedGroup 6 0x5c59b0a3eb8fee3528c0e01c907e3ba8b92113820e0f993d652f970e92286fe5c0973a96d8b0e082924e5cc92a285da7da5cb433303683fe02b84221048d4a0cc8d9225da16245ba27642480a263896220c385010cccd4a2f78cba35a89763fb820e8dd80a21168ba60af8bc20b496da25788ae0cc98aa577890e63f433325d833216a82fa500933219f893203045ab858916e89da79a2d485aa58243330f198c261d88fa0cc4503588a79a662442310483fe03680ae25d90925d3895e8dd89761168ba632e8bc235280a23fba72a3ba97162e497021b897325cb973a5c3a44e435a5b5104c4f20ffc0da0ff82173fd82150ffc18e0ff9a8614043ff0368cba02b818e25d841214083fe1b789e610896160c398d50ffc3c632e8d6a3fba8320ff8b0a5199616414a72a6229b0a3ec8fba92299a23568af220c43ff0ff887325d895d0ffc97632e86de3fb9b0a6428fba0ff46df34b8d46362a33666443ff0f1a16245a824a454924e0ff81a2585884226286c21bf954a2f099925b6a64641a891a1a2a3966b04423881935e575441302b818e5d040db429841203680ae2db8bd60f198da2fc91768da8091104c0ae25d84610ccc6e245d40db346a1fa31740af036843a063833203684121b7842202ba64a368909225d842223996229e58926638830e216898a4949256109915289d9eaa0fc82560e640af02b8da1202cbde60840af42488e664f962264583ca1bf88420d8898a493925249591fe454a27602b9b6262898e2667936a66244233528bde35d8fee87e807241f841e1088ea62c98d291b7c18e0cc80da104954a585988a1b7880a64c83ca2c288420d8898a4949256454a2766d898a220ccaaa664480b642895a140d09266e4413424843a2559622140880a900a3762d189561bf88326678d4606c84f263888fa0c384120fc887207e914e455915a662894e85f92a289d929a64599ae8df8a62a03483325594863528bde0f58cba35d945e85d8dca66280fa87d98e20c3885a0e691364a88c51202c956556450325599b913ccfbe40940db36a8d1a31790a6036895a64340db2fa8fee32b8bde0cc8d7625d8e1a0dc8c7687d8926140993662398da1cb883296d924e49491fe4889152202a29222884e28ba86aa1a997ce0be84f283b80da7aa4e1b3868bea0cc9a2264d961a0f288420d8898a493925249591fe454a2766d880ae6289996636936a6604e1b0cc954d346c18e3464dfb2f7945e35490569e04dcb3fca272415a3ad36ac95631743331108331297cbde9a28a5d0cccc5e0cc818e255947e346a1fa25690a6024993636a84325864dab210988e63686e20c38805369d0a66654d1b25da70666c4d172ce804d0ccc18e1108c5e110833287e9a864298976255895a0248926345961a64d8d1a8998f8a369830e6364da750898d9346c2fa9a68f96636930647c91fa47f914602b4d174298be90ccc4420cc4cf33b29a69282cbae28243bb2488ed50ccc3ba66c418f424818e0cc99c52ddcb768d94abb34587ed239c8e664f4963389a74d23fcb7603fa5d5201c8e649898791decaba07b46b716f8681140c432688437b138828b6f3a1ce7f541d300b8519063c18e20188fe0cc81d225da36a25841d30cc81d242488e60f28cba588955a33c935a1de9915074c332424993d063c28a20188fe0cc909206340133538011063cda206398e223e843a5d383c68c1914e0929bfa625418f522948636886fe35082f610e974e0f18da63fd837a1d3882e13798960808d6e6fe999e45a917235391528b393c29c286b641a8eea225859e9df8d1a2e58a6a09f818e03585020749055369d74e32e991685891724ab989635b8c526674da34249559346cb9629aa5021448a12396a38d345e2f61fa4bcf2e5a38d21ae1e69de428b0cc886a20188fe0cc90920a248ab0bc87f90a2ccba58899165568bce0d888421bf91364508c924a8911626d9896314999e22a81b22dfa1660a2820a03aa54266b4c536258a826c6a17666b8896314a4c26624cf32f3913a45483620c48cba0fc81b26679b1a85d99ae9e4998923fc8fe113880523fd09220188fe0cc993e588a7de110974d23fc806113833233c886b2539092588974e34698e21d397ee92ba1ca23f886a45a97de8658d1629e4d1b0f18c8a23e8d1933cc8060cc8d921138cf1309cfe63588c25364d0926454cf31108cf122ad99e58888aa6624cf34249622892974d2f3cc8a50b48ab0d8884288448070cc8c5d104c1b28bca1650ccccf20cc8d9225689520de8bce350844e2018d7e64e974a22a83ca32fa19e6c68b4661f841245a9172454911689699da0a1480733c8d921138bce555433333c8d9232f8bce2018d9a64490522558da25d295560f1a1620da916e0cc88ab6a499990cccd662f4a1766c6998666a8c8227e833229548072f399123698cf23648cbe2f38daa372955664e974a1bf83ca858836a45a917209291528a992ae4939b62262999a85da19e6c699862d199aa) (ReplayFast.packedGroup 6 0x7504d9b846a0461ab9eb514bc54214b9f912a5de5277a86aa77e45473e385463a2a0012a3c27e04745bf2a3a10a2a59e4d151cf8e36685468458a9a792450b3b6850a14385be9ca8db240040673e780651ace11a1ac9eb53f6d07e9caa739289e70e2894fd37ea85f68114f9f3e7852e1519d053f0d8825c04fab909851a3478e5e41f4fa77489d661ab9ced3e8c6aa7444f9f7ea9d5e14a9ffd128cbde1284f8f83f9d561519ff52d3dffe7cf855a7fa4a972a4a1011a1c6862d34a8f83e8a962a39e41047c11e8019fce1ab9e81047cf8e04786aa7af4f8f81386b27a34ec781085f67e94e4b3928ec68254f835b28f7f42096cd3cdd09257d4f035918f0259c4f275b18f0742996a53c0c4e25a34ef33c29795369cda66554afb2bea48e38e4ec73d4a091228c8a27854ec381e9fda200a0713aec2667a54e8f24e845d0edc3be0ed8c75056c02e00781593a2ca9a77a4bf33eba1f122bc19a22b8bf125bc6e659c4553427896d14ec552148853a7ea45537cf85527ff4e873949031132c4ca1348e833ee902539ec9525334e6717685c9393d0a69ed4e4b3d88f6e8454e475079025382c63e8744afb2c1a36a38e456b15a95251a6ce0a2be468f1a69e8e1a39e811a6c6921a64e3f73b86927484d1b3469d5a09a9ced38ec58a396a74d2c1cb061664e2b02296e52f3cbce3119b192bdc0960298af50cee7d60ce4e1b36386dd36ad0865d3410b0168109367cc463128e6692a4193064a629053c0ca0ed814d002c00a696480f5b2880e5b14d9b7359d622a69d55098c262735825a73b47971a08795364e5725554263098826e7674d8f409a43e3fb904a4f1453314c9d41158c5627fa4d7f03e97a51a8c0fa661456b55590a255345671599d5e158a0e5159c56a1599d411a5c6a21a586927af4d77824855a81e4d3f183a115153c54e741856a7ea454f154854e7574d2f28b849d346c27a0989eb1344c502255a7c1317ceaa18cc6329364c534c88d2a1918f1530ece261959a3d30cc2ce2f2407b01ea385306e69e5aa46e31b896661bf949d1b8c6e61b894a9303cc8a94d4bfb3a798262fce1561754beb52a82065a6499b3fba7622664bd70f3a4dd2eed8264c9498726199951f7c1ae06e953d1f6c7de1f6a2612e4ceae4174b6f0038d4665548fb64680fa2e28e6a23e4b533b09e4d2caca6e1734b277e485f280d4b0b020a7f12c1c0827134aab06e9e212a9c5da24b498b1768989279e50658749d300381ae06e951d271dfb279485f2813498b68ba54a9a2932d25ae19297b83f9063cbde06348ff1be88fd197cef62c1465b353865e1968d3d243c2fa0c4a2661b148fb30c9d99239cc1a89d9b5d073ca6a2e6a58607348a374d82567a548739779e49216e19626d867920ccaa650041df88881dd20bc0fa03f95a120acca6352a58e079831651143372d583350c8cd7e61b40570158321201c8de6a344c305a84c11e0c2aa95e46df3178bb9050cb5605044b301884b119fc7d272c467b3508bf9140c2aa8ac44ff064984d075cc8a07544c72e2a6ad126cd728ee44232e8a7c50f9cd4a329868a19e8186275418f85689d5003d09e00340af8d89395028cca62f0400f003818e0288b01003c4fe10880ae003843a21c400f02b800e02884fe366a3762d18d4a32984220f9849a66686fe131449b329a1766c6825235f8976262925a445849a58799aa5bd9985003c0a213f8d9a02ba3763528ca62f7842235a897664e991255584422ec8bb60b4a53a5d292be45a9152003889e6668d4689682fa5009d3e0cb882a00680220e1a4124e297d5003c92685495da0038781131c1b235184c626244ff13f850202880ae108a3762d1991262489565d283c685889d245c81b24ab8d9e66645ab61f96fe0829735140c50202b844e0289555140c0a202ba37625d85aa255845a5d28ba6140a16245c92ae12699aa6fd999916ae37625d8bb22558459140c42202899110d0c34227741cf07382d513fc0a225b44c7494925e45484c68fd83f1108c0a20638b02028989210880a213f442310880ae3528ca6028974a0f18d8a2f08d9e55592b645e9bf9108c0a262480a210884ff256896d108c0ae3528ca6028974a6668d6e5558d8a1138ba65878af266a44133c18b290ffd2fe9bc43ef963a5a619f43e7344961d0ccc70a41a420f26b89b227140db83ba0361ab9ea902bcd8e028c20e8da80ae03683fe08383e6424833225da3761168bb22e980a262596226678af266b40a33efa4023528d6a01c83ee8dd80a2254941e25a845a2eca5ce861a85a4db43ef00880260078fbe3528d6a01c8952507896a0f8936d0f9c0da901820d0e0c38213f882d0cce36a25da796563970e5c0885a0c386e2424974e254a3765c6845a2ec88063519731083c0da0ff80ae0cc84121088d920f18d4a3038fee01c83e66c2907e083844e0fb8fae922950e30e985d108da860f18d4a303844e10888fa45d90921bf9559108d092638441310490925d34413))) (q (q (ReplayFast.packedGroup 6 0x1c2870611c83b27eba11675884667939eba12c80b2101816a095917e440821911cce7a10043b30aa806e01890c2396a1de1a687061c2a1ae2bf8c5e15f851e3d49e4a7579eb602c90e10e4ca2640842c32c68f9d0aac06e01890c2090ce5a437a1dd038e36a43c40df3cb9d65018c06e018868615d82424308e7e0e482c201b90c26909d620189e4e1a1857698d9eba0958e5a14480de03880320068e7e71c903a8da8ff6128834a52582aa83a42c301b80621a185764308e7e09082c20e4c70e40886de8da895a11842c3018868601b85764308e5a98d8e7e14480e203782c262180320068f527929eb6095903a3fda36a128834a525a0e60e49f1d0b0c06e4309a4244e424301b80621a185764308e5a144801a13487164289c59043e62640c40630ae82c201b847217686527eb83b2147857e1c1a11675884b2018918e43a90c240082427ae810e2878a2e2f28aca840410f02c810e0e284690ecc2c211c86527eb85da01b90c23969a421449d621c88aee2a083b28458aca1578d2e84044730b0806e430849e11c9eb9127c2c201b90c21c7a1161c6857641a8306396851a422901e14789761ff9a4275881ee2a0877602c90029fea1029c88a2e49c927a48690ee21f88829ff876a0e29a0e17d42c326582c10ecce5a14490a23e88f1d0b0c06e43082c20ec847309090010b0c2c240043b301b90c26908e5a1c8871e147857617690023d49c667ea9d5e7ad806238380b246390ea2b443538da942a1464307006a7ed098c26222842ab0e49f21089c18618fa4f9065cc8e1e9417f34a88d60658f2105dc68e11e406f01b8e4902fceba823406f01b8c2101fdd7a31ca62d01bc06e0b4900101bc99601f82aa40090c201b8d12533406f430871e18b85da3179002147847a05fa1167939eba7eb8e4237d80be01b9f9645f918e4648e062a790ea492a3720899d6283a901e2008e768348a1e7c4802e0078176054417f430871e18b85da31790021478f527ad9e4a7ea816a9e2806e4638a9e43a8226757830605f81c10c1ca822a68c32290a0fd089c16a0959dd20708a1e2a08bc905dd02298b8ff205d417f1479c6671a9eb679286b21308256841846a1199d5e05283720ef8bc62c78c76394817741ea1dd01fc07e40090c21408b222f18f1e048894a408407f0aa807e1a1858205d870641a8e0242f8f527939eba758825653c41770aa807e1a1858242f817e7939eba05d9d6105fc6861608f5244e9eb67928177095912901fc2aa01f81761c183b24008b22430417701f817e08982aa14781767eb900243098162c887821c7a1022f18a82176849d05dc2aa01f8f5205f8176089c65293e41771478f8e7ea900243098161e08b2244ba0fd01fc2aa1479132845a04a7ae8e42851919a49a82261c181ee2a0807e1609096758407f07b8a821dd906a812a1163909eba851919a49a91821a980be05d84727eb90029fea102268800601f89ca758a6a642c8bee020876a0c1835217d4227147a04a8458e42851919a49a8226160865275881ee2a090979c8a1029fe9001089c51e812a116390a14646a924a46991061a980be37d90020898a1e4258e75089e04a05d8bc62bf8226101846544cc99644c513b3d49d5d44ccf529ef8479438c25605a846a119838a101932a0869102438512f2a08bc6127ca1e127512b539800e5274c5304784792c6cb1a79182567ac4b1b09c82667674ad3621846a119838a107810e2878bc62f28b1a2c78ad2314509740390211a3c68e9c645636f69bd60ed42ab0aa8e49042c10a7da453717681e114cdfda1589d11148d746643873e586406b01a853614c410b149852281e40b702d810940bce2e4094df314b96d52d0cb422f142ab26582a90b1ceb23c7a1de4ff902d0aac2c61b790223fb82aa40c85bf32b8cc23de42cf33f91e90aac7220b382c644a8a8a0aa871618b90be11e454733fa3f10b3c6de4088fee43e82c644a85be1c882ce37c85463694df38e5933232a903116fd02243e82c644a8da616f8df28e5a79611e8092138a2d67fe416f05b95bd0b1c72243e82d242540670b1806544ac2ba442c9961c850ff0478739024c09263e50fb5e690a65f341d339781d217150df3968e7e437851143cd032330815d439c94607250df00b89523c850bf42f8c21435e6e258650cb431a6de66f50c7420909a67050c342ba1163cba11942fe7be3d4a04a1a99eb942bcf3a3d4a1211c9c9461c950a32518e7d425d0963d79fae800852683a50977b5a0e117ddeee7b685f67c8508b80da0ea17d9f9140ed556426954d40dd892426988d40bce562ce502339399be427996d406d43a4299471400d0028428f5284150033d78f6a8454fa329aa5012d3dd223e89d6514bcb4e14ba0e61499fa93f4dfb217da04d3e7dd5a735825e73b4e03845a0461809e49130e1167ea84c27924df737d8e027eb4f8f3f4a11514bc52e2d34ec73b1a1093a2ce8a7ea9d0615b9f913a2ce8a155855a7574e8b839855e) (ReplayFast.packedGroup 6 0x43e80da1568d99142c64e35c870e25187261438cfe3498db20ee449f12786dd141c5067ec449f12790c9141de7e1ab9f4d127c15a1c3817e01a8036018858207d873a5b58ed60368dc687685123e9801a155856e1349fa907dce9e1aa415b05f806a056847a11c849e408803607d8062096820e1208a26160810e048850a43e8e1a8da85063a2a6061fa449f05686dd096ce9e1908e26319415b05f806a00d815a251849e07284720aa9769056c44a05f820e01a80361208062432873a5b5858211c82aa3a781ca89c903224d8cc205685d505fc036018806a05f824201880361c586566908e8a43e42433968e924288f1505fc03601a80623a4817e3968f1a07fa6d505fc2421a580c1057c53a3cea10d01ac06a0ae806a1c2906a1c4803615d8062057817e3a786aa408417f2718f3a15341777a385f279f415f01a870a41a803615d80623a48e5a3c68f161a6854e0578b9a3da9a35057c06a1c28ede01841477ad8692811406b01a820e01980361208062051902211e8fee90f858204384729ca8e9650a8e1607d85d64098d8e1fa801e00f8fbe0d241470188036019806a00b8db23718e5e7e2907e33f8d1e01c8ed607684aa5ef80c205181320b29d1a07da622912402f251893e08380361208062043851a40d802e8e08471043c58230a406b01980360188e5a3a4806a40885829868f1a2e68a6a042e2422ce406b3968e9212089463c6a38600c803a03381ce2588ed1019c036018946a13084823a48e5a716869e37b40370578036019872201a406701a803605790fa0188716195806501ac56605790223fb803643e8062042806a38581760434037159815e4088fee05f80360a8858900dc17e159815e4088fee0188036096858a3a4870a3b78ed636ca3b216b8c4688c425b00d8566057902205f80620968fee162e62e11a426f54990a6553425b3a4870a096417f1c7817e057902201880363a48b223c68db23b5a786391417f1c7815e408806200d8e921aa87ca018856605790222668ab62b380363a48ece11e868e05f826e2f18f1a3308e8509bd01a3c38ef105fcbe605f415f265815d096cede3b58b9a953415f1c78566018803605785ca162825a2ad8ace2b5894a8ac826e04288465da817e40e86e66f5425b00d85ca159a57a1628062057893e2518782042976a1a397623c8803e72a903a9d5876609697811e0c03601886973a48e263b4417f35c907605f458b172806200d8566057858a252a2b209bce1609b45cb1f2815e0b2806a199415f159806200d9a8617286961e0815e0488bc5057cad62c8a182057806a09894d51e0c99a0184697172856601880361a58ace6a1893e3fb8b4635c806240c894a41d82a60b28c3e01a8bfa1a3976656496d21c0962d1a5c06200d85f73a48781172c5666a1859625282ca1174567159869617285960b2871d159c69643285ca01880363a48f163948566165858a40ca62e0228cc28fa4567018869617285f6162425b1598ec20968f6e7ad47831608ed11a5c5ca01880363a49c5a1b787063b545cb01880363a490ca1a58df217280c60438ff23c545cb172806a5b5471f1c78f763daa0911c7e08e3dba1051a5c06237c85ca17dce161a545cb26586dd0e4c5ca17d83911acc9ae26c8d15172c71e767403700d84c10e4de96097a08d00dc6b201880363a786360e4893e172439301880361ac86360e446b3018803638586b216286b204296d51c7de1609a9e451acc03601886363a790ca1aac5823b546a700b95ad182e6e663645f709d825a7ac456777a9e322009e2d047db2a6f5860a696403700d80620478c3a13041ef5ee8151047c11e018803615981ee130c4c217d4567159806a16596d51a5c68e1ce4653556863f423954d043c08a043450312a807107bc6563898d72193a43e33f8d260ee411f04781ee14090360a7868d140c11e40d903a1b9850117de09a3cea091130cf4a3dba11907bc11e07b85f640d868e0a984c109bc68e40d41ef07b85f640d8a962d3826e40e45f7047850240d41ef00d811e018866e07b90361b9903907bc5f607b8ad6823453376d9e422fd9e5501ac06a14c411f09f811d14bcb366cc8a1292a411f0479035130c5f6130403700d858a14b45f73d18f7682644c33d2a10d00dc52e00d8712130403709f852e1598062083811e00d9035159c27e43f453b3da8f4684640373fb8592160903200d8d9d14bc5f615980c214b853a5da45f7159852e5da85f6140462f2b5899917dd76a1b994d5160ce1e409456714b8a8e5da454f7ea9e4a17ca04505dc0c605d453b0a4868d140dfda80686aa826410b14e810a7f644c309f8c5112cc00e3c944a32ad8b410ecc2920ec41d30748fd9127c93e2518ed911cc69631640630188e490ecc0d6109a2f90aac566824a07a15b9d35086c1ca05a419335d9f6905ac54e7da9d36157a09102fc42606440b338f9d3501bcd1a02f9d35018c06e0188b2e0aa857e4308c5e86b8e5a2bfa1de1a685da)) (q (ReplayFast.packedGroup 6 0x383b665743bf038800e01a843a11497290edc2060f181ae3338b490e4c0e201a8452003908265e438727e8c9a359836a3f88ce24d940e3427806a11496a501ac0e201a8456560835300395f5038c06a2f08cba11580e20c8d6ca0b0c00e65d40e301a84561108bc232e88de2eca3762c08276038a63e0acd09e5a940e32c0909e40580e25a942ab5ae800e65742775ca800e58a4263630897a63341f707d961d073c9ea8f8a4a101ac99201a415720ea80501ac156116806a07395f625588de249a1fa098954a52a8bda0534263255892687e8cba6c6a176237826209d995e03e82720aa83ca0ac836205698690acc95a61642ab255986109cc6e609c42775a686e259982733bfa315098c92632e88de5a5991a0f2a30e87e8f964d69949073c00e56081ce096c00e52c41cf01a845a256a17623786fe09081ce003968d090c00e5ab423749f96dd01ac23601a8926353815632e845a3628b466c6a176083894e003995e65e995263e98ba3578ef627e8c9e0d88fe66d791364a88cda4b4406b01a8237560800e086cf3657e406b055845a083800e32ea17601a816b13c996501ac00e549995203e88de086816a63e981e0d8891a01a8159086c00e3fd894e40a99223e599ed083d6a607fd0925b341f74209621055c99205541d3420974d073c8420d8a2e5055cd4e85d88de07281ce0748b9629a9b1a8dd8c461168b0286d895608d892a196815626da3ee5a981f654895f265383222e280fa74e41f757d831219e92c64b392864369162a1583ca23e9511074c45a07395f6073997607281ce85d952665799522e2897e4a290da9598429073c00e42796c9072c55265e8552420997505ad5f6549995263e80fa05a41938fba3c9034c0d286d40cb3299d1605480ca034a1b905ac36206b816905fc1b2647416b32283128f983f1057cc8a0c4839d056cc8aa1583128f941572b986722ba414f544800e529412f8ce812d051d8ba9bd95f504bd5ca20f95dd043d89e57640ff2ec9525038d5f65ca835e0f18d420c4a2568a540db3f8a34d035c26a09d9cc902cc272765406b0f29921019c06603d80fe57f406754b810252440639bb959900dc82e5ea402f31b8869002c00a09f802d002c03600b806201980b242d8d0e035829e6d0806a3978e6236c8a7e022919638aa08a70d814e0ef856204b800a40240b301980b20aa90f902cc03600b806634389460aa96d5019c03600b80b20198599033c93e432406700d8062389806600b80d640890ca25180ce1468dc63978ed6140907d033ce923968f16251840102cc57a01ac4fe0ec80c1019c03600b806603584260d4845d019c02e0a9871d00bc036019806a00b857e1c8806a00d802e15f8066439807a432402f01a806600d802e07f81ca3968e6202c80ce9da858e11c864e9cba5fa3318155033c03601a802e07f8e5e072806603840b300d806a00b81fe39681ca0198062251807a36b97ca36484721b5825a064407b07f8e5e033835243c402f01a80360338066018807a02c9036432903a408847235c864e00b894624f8e9e5d885d63988e5e3ea894a0e4803e41f83b62f183862918d0902cc06200d806601a807a033835202c86de11e8fee90f812211ca72a3a586a617540b300d806a033835201989ee00d806a8908062160806601e820e120873a19484723a7976289c8ed20e497ba128407b15e8e923968e3a3c5895201e8946408407b38ea36a9238afa1a985d6030406b01a807a019910901ac4c201e8066018806a02c903a1c6866205f40b340e80da199406b01e80363968e7e0188e92019806a5d4872101ec10e02c803601e8576018903643290221c1894624f906a3b781d2051410f00d807a890806216080b20838066120815a043812290f8dc61918ed62f1870619882c209b415b02c803601e8576018873a1b7870641a8ede07d8147366816a2b5815d02cc07a02c899640840b30188e9200d8e5a01e8f1601985823fb8ed698b870611a407b130806201e80663a4806a40e806e2b5815a166406b00d806201980b201a8fee3968e92120893e160894a251a38600e8dee2f99126332845d02cc03639680623a48f1501ec06600d8062098807a02c856a36494f2251893e11c814607440b301e8262019806202c94f211c8a26051c64216640b30988066194407b098806609b8262019903a018858200d8e5a3a4826214780661948ed63c6a61a24f8fee2518a8229aa18201e90328e18e3a40997be32b85be9408f9653c954a6028b4605180b228b979254aa6fe53f417f098871a05f8665051c146824417f1958e8905acf3a271415b389866e3b840db0988a7e05a406b01980621b7826e01b862e0984067018803601a80da01982b21988a7e1c582421428e8a5b54067018806a0368a7e00d9762019815a11c847a5da8946086415b018806a0368a7e00d84823a48e5a3c681fe144803200e81ce05a85f619940db05f806a00d8062056849e142871611e86361958506) (ReplayFast.packedGroup 6 0x645a18a64f40170b28d7a40882ca11c85f2255895a3fb8d7a0038d3a57d9922190826e32583ca0d894362e3a24e4bc92f687d9152865a2769c1867a0c48bfe9f28236766839e38480ee005447311c82ca39344f7003995111cc63618b82ca3fb847287da70511cc00e25698fa0d8831219199562de87626bc9b3a89e995226d8f9613d8471191c00e1918b822d899528a2a701191c3128d09b39190c00e63e46370b285f118bc2ca0d445f7056a67d08dc30208d45f300392e9174d91621297dd172c72a15842cb2528d7a0b245bf29c8b29132c09613245af320a309163cbee279449f315849d162c15a8c843d30569bb508dc3d208d40db21480d915fc15a2a9456b3308a09159cfea2fc456305687f1154c15a1fe453b05687ed143c15a1fa450b056892d141c15a24c4503056892513ec15a19244c33158dc9128c15a2ae449f30f903111bc15a932446b056a4710fcc15a6b5419f352819d0fbc15a0be83121fe8fbe1b142cb34e843e43590ca1948b8e8db92f286582ca409414787d8f9605143b723c80090e8d08e64541cf08481cd0e4d97a00396cd0dfd62a0c4958d0b2cf963ef814504cc13213e42b387d86c508dc7360b9415b056806a26486dd056c15a003897601a8f2505fdf028288bf682f415b0569a8605f421f9c19961056c15a251815a08782b208d806a5c995ee9e5996223782c90acc15a087a79608da706254a48e0ac992108dc95a056421f08d806a08742b357d806a2378f260ac914e454824a4bc81628938b825c7432f2e09339056c99205642cb5fb96a1056c15a01a996d056c992056806a118415b056895664842332e08355056e7b608c95f687e806a237815a3e5a70667b8f25056e1fa01a88de97498fa9c18f260d882b20f2815a4539156454824a4b092f2906867a92f8a2a5c742339ed95f687e806a08c8f963c988de0f2935a9c1423387e806a237a30e974a7063c98c460ac91524bca4be546994608c99410b0d576578958611b95cd0acc3ca4e941ff07f996d08dd00e05f41ff00396c505fc99201a9021051d6de1b1410f4079e6101ac99207f814605f806a23789322498236255810e22f88ba113807290f8cba28682b209d800e62e95f660d9965043c44e2558952003810e09d83222db800e62e95f6328839108dc1fe05f8926051806a127837e08d417f05f83b6051417f07f900e0cb8b028dd8b46352806a1f682c2003817e113a29a2e982d20b2859a57d99520aa979a328835e21d88990dfc00e05a95250cbc32e113817f05f82c207f88de0f1800e54981b26d88b7e456911683798710cbc1fe0b088de00397ee57d42c340381fe00382c22c0972a051895a255844210e81fe237817e352800e64895f654998fa0f29b62455915a89d929a95983a265482fa97894025fe82a90b0c1fe00382c211097290b0c1fe003972a10e81fe003832e607891a05f814625681fe00382c257d432f05185daa02417f05f81fd082c20a61c42c307f800e64883ca63e82c254940770e28bee01d42c30d8885215242b335a8bde8dd8d4a2ed8ba60b48ea60fb87460cb41ff26481469dd81fd08dc95609d41ff0ac832105bcb468dd86c5051c992051414f5ad9902632920264a4147083800e65e806a0838b6e00388de053814665598ba05b844e0038f360c384a2659a3762ed8ba60038276654995e0f1896905bc00e6558412003827605acd6e61c4147110820e05382c2104843a01a800e65581b224988de3cd816a253800e65480fa051416b3cd806a003995606c88de05a816e659a3762d18b9e06c800e63e995e62e81fe3bd830e4a883f289f88e6455416f05b90260fc8f9645592c25b7416b3cd806a00399562378ff60df816a659a24286e416b06c8cba05b83f245592c208d414700398ba051a331053c14e113820e11a814e10e806a237849e0ef83c6003952617498f9053cf360b0820e003816a083814e23784a35fb8275053c442053449f0039955053cf3601a82c2083849e0038f963ef814e659449f40982c111cd79a21298f905fc00e01a9955053d6de4b391620c4800e237935a0fc83ca274981e246817e053446b08582c1104cda254943930c3a3fd05bcbee003831205b40770d38fce01d42c326481c907fc1b245392920fca51a4ac40e3003992101ac3929dd806a11480e20b081fd0e4c1fe003806a114844e549806a32f9b1a11482aa07f83920f1800e0388d4e01a8cbe3628b46114a1760819976104995227e997a69f98f9104e36a01a4403104a3e247443bf003972907fc06a07f845203883b79dd832107fc392353806a32f8d8a2d19b1a114844e85d81fe5a5969a2fa96aa30689fa2c492b645e93790e4c06a10e845209d40e303883be0e4800e353806a32f8d8a2d19b1a114844e85d83b62499526003995e254800e08199520e198f90edc0e2003806a114844e54983be038800e353806a32f8d8a2d19b1a114a17623783b6607891a657800e081995264881ce61c43b7)))) (q (q (q (ReplayFast.packedGroup 6 0x3d83624cfa4d60e943ff645873e5d343eb328a1710f6cac6260438708183850e5cd7e535438f8c098550dfc3da643416705996c9074c1d25d2436758895ba5259602100960d0cac9d619d431b48e94690b7e7b229742a75dc977639c98bd04cc33e32c8fbe19081328668c727494133154813215841c751a82a60fa41331f3a4e103bc0e20058396426813203880ee666844a6a4955504cc1c604c80e203b83da906824a4bb909a6668a4e58741c742680e2423894667141330c280e30448016023a1fa25180e25c69a8607140e30239a860388112023a1fa25180ee34ea64e921916a454831a0658b7a02389469938fee03b87025ee8131065d8ca06a9609038c08e2518fee03b992a639836a06597ba649408f341811203b82de038832a13c83ca9b983a223ba41a023844a45a904655691526d8999d0cac0e20b7832a9b983a206aa6e10cac0e20b7811235e8fbe87d84a61598fde41a858a12aa64e35e83a29b896d6906884a45ba23648182fa17288110b7c0e28da81129e58645055cb7a66740ef03b82de0c240ef0b7836605580ee0448d52005945e0ca8d7201ca43e9338eea2d9942664b8b8e92287023eb97b6579432b0b78d050c0c35e28c42df0c0836605580ee0448d3a0ca82de25188ee0f6a562906836a092a4f24bb82fa0ff43030c09a860cac1569b988ee044836603b8d3a35e832a0d980ee35ea6fa0e387390c0c1560d980ee0448d3a1918946993a48609292ee4bf837e23b830290782fa9b3437f1d095c90cae1ea0be832a1ce4367005971a05580165c388ee35e835b2648009055c0ee0448d7a0df85f213c84320cfa1ea40d838e426998503bc0ee0558112354801635e903a194945e35c80722518566933a43e3ba94be4e6950e0f1a48a857954662089e103bc44a03b415704480ee35e965e112903903bc3661088d3a03b9516525835a54040ef03b95e662c8c960c3908e64f894605598e503bc11235480161918d7201ca4ce25184161918072251a64e0f1811234e945e3fba43e921916a45480ee8b0987a4ee95ba0bea1ea15996029228d5a58340ef572940e6158c961c0a6da2e098ce63080aa03b464734ea6e60d6a6e10d9c4220448d7a0d9903a87e865117cc30a87e8d050d9c11213c909a354961e1c08b622e099aa0d99985174c9464324423005971a0df81c625182c10dfc112005837e87e82c10d9ccaa273842108dc36608d430361e88ee453832a092a41a61742ff0c08a65044c2fe24f81121b18c7e174857f005857e0b045d324d82fd15fc66a0e842ff174857e04486c631f82fe19a98e50bfc5d215f83c604486c60bf985e2e38eed174c94615f81121b18d7a1ce8d060bfe6aa09292ee0bf457f15f80160b09a860e5437b1b5837915fc11210ccd7a0058252117411310c811224f857d10cc11224f8d7a194844a10c45bb66b822a662443304486c610c893642385ba24f89360da908e31fa6e2625a84e92ba6da2e085d266ba3a266245bb24f991510cc11224f80e10b0d08e5d3429b36a974904cd6020659609044c1120c281120a681321b184323fb894631f82c25ed8f9662c97e60da98e50b0cc7e00585ba60d97ba0b045bb31f989aa138b825ee98ad10cc1120059719044c29a04c89461b181120df82de0f6831e23ba4b1044c1126a18299044c29a04c8112251841742684160b783da06a961d105c0165c2958a8629711044c1320a686c62518c7e0058d3a35e81c6993a486044916a2d88b82454a2a60c6966257298ce630873e16ea3a2540431b577a2c262a41c7005970e071958d04cc29a1b18c7e04c830a005971a25198e6a138b82048992504ccd7a0a686c631f8132112903a005894652f950ea138b82105413335e84a641a829a1b18132251837e35e903a0f6870e906916e89d8c7e99383da426961e0c4873e0e7831a9d5437f005839504ccd7a129906a0a686c631f801634e894604ca64e0448b820df841704895310dfc70e31fa64e0448b82048a64e921916e89d98fe580873e0c4839e5e9831b03a831904ccfee1b1958e5c5837e52f81325ee972d04cc15a1b18b8275a9b3a5b88f9612a813222a40e342380e10a6cd7a42380e24328d7a0a6844a194429b1b18c7e35e829a33090d60c4a1ca1c0835e1f0916a45b8b463e5a19689d902a19e839e31a89b603a84950a6d08e9b887022e09989038d74e005c0162558299005c01618d80e10facdce3768f161f943738838885005cd7a18d888a11c801635e863613c90210a6c63617c401735e86362228472005900e18d8e4d005c43218d800e0c8801604892e9005c00e18d996613d829a4c0911a2e180163328d7a056800a18d837200392ea8c38f961059b3a1b983e910cc636005800e10c9525190c33e3ef8c125979332154463710d801518bcf2a82b457f35e90c9129c57e0ed40ef2f784a5005c0ee255801625280ed005c01635e8473003850200288560b2c8ee64840ef00392ea24e89429b880169b9908e) (ReplayFast.packedGroup 6 0x1989619069d4b25a396c65a19692560967258a96ae325883a0809aa5052c35a05281a603b98da6439936670a32a4899232882a1625d18efa60e41a70d686d9052c35a01e888a245893a0fa8e461b68422636990e55399c25d1988e858917a4e091728b3911645a915245b82020f18fe60da947651b947a51c870617686e63be8d6e9ae86be41b999616784ea334904206986c6159814a36599821e58b8a9ad41a70c780f20fd81a616d91ba42e87320b944231b6807a044814a194857e323a6f9052e62e05298b64098c723009d790fad0ca0d6c07a1c1807224f8356252a43e16c83ea03b85ca0d643eb52c968e5b196865a4962a59c8b8e1cb82021b99e928aca0750d5c93e0d5894a0fa43f303b85c90fac3ea19b97450fac0ee0fa43575a1835663643eb5a396ca5a1962a95896910f6d6c660d96190e0c1121aa43675a18112636434312a834205ba176713432b3298d4a8dd8bde01a8d6a0d984ae06783169cd842235aa1766c683f1067c4ae8dd8ca62f7819e74f8dd63ff8f8619f83821d2832a35aa1766c683e90d9c06a05b83660f69401108e14a29786822ee85d50fce2220fa432b0ca8b9e86143eb20985950d9c16e0d9a22216643e701e870611484aa78088a611a9c9e97ca1768f485990bcc55214e82f2207808616543ab1c18fee16697ba8f441ef111845212a83d225c803300880321c18fee07b85990e9cd662f581610e3c75a3e29d750decf56824432b3528ca62f7806a35a819e74f8dd63e19caa22b818e1a0416f3528ca601a816e00783290d9cbde01a8d6a87a8c060c59f167aba75a175a1a267d42df32e9e9a9d3428b159870624f8d6a13b945e9d38f1e11f8dfa365905637b8d222348eb504ecaa240c412b01e870604e812a0d0945104ac07a12a87065ef812a2c1a3d211aa2bd04ec07a12a870632d813a0d0a17605bcd4a01a8d6a0f982de19d413b01e84aa01a87065efa74e04e8db21d582f20fc415f00883d101ec07a59194d60578452111959e5b8976a2418d6e5e9a1765ec415f5f383565b5407b01e806a05784461148d6a0a289460ac816e07494be5c0974e32ea4063fd80f63be8f9624d971a41182da1b1a17a9e5880a5c3886223b9d410b6cd420c496de8de8c2e4ae416f0a2807a114844605789460ac82161b8816e03d90820fa42b307d949656395ba32e83c635b960a85d9b1a0d9415f0ac807a0a282da0e3844605783790e3c44611481f652595e6577958e588a41a0dd90464df91725838eea44584ee919960a23f96010b6c2b201e84460a282da9dd837b0de80f60e397165c0974a1be8e6e0d8884a1389b5219385710e3c37a03d83c619a83e90ded5561c7951652f950e53c8fe20f2a3010b6c07a11184520a2958e52595ba2f8a1760b696010acc07a11184520a282b224f8422057c15e11484461088cba35a884a0e986c613c84320e3970226583790e3c0f621283c6872916e89d83aa0e68c1e0c3838d10cd4be556a76e53c4423577958e525962210895b90acc93e07d81d21b8816e0ac908264442b303d891e8b49891057d716543985e03d815d01ec2b211789420a282b2117843218d961a643954e03d884a1be899660e9d32138807a7f544330ac837f1a6845d0acc2b20a2837e24d80ee432865210d873a10c899200285f298586c62f48d4264d99c25d1946e51d83ca4118efa33b8d6e3589bfa0dd820290b9152448917245e85a6168888e03ca2ce4e089a61af906e1398c360bf90b90dfc2b219484360a2837e0b097450dfc73a432837e670990e108cefa1ab437f04483a215f84f2307a6e620d9f8d0acda8610d828a251837e40d82b2858916e481a73266f835724f80ed0acc93e03b97450a2c28a0d58cba8cb835611184520ac958252c96ce1c2968d0d5c6da0acc9460a282b2114899632ea55a10895825a38f02a0b42b325189ee0a28cca95684363fb893e10894b2265969258a96c65a38f020f3836a7f58b8e20d83560ac96850a2cf822518166111845224f8d72265869219980f65a48422192968a59b962621284e2080828a31ea815199d57655f957255a866655743eb057989105bc0f6625974e0fa99c5057c35e080a3a645b917289d9116057816e92d471f21d884a54247173fc97b91c2d62a8b496711a4d4a652694a252794ae0f386911bfc35e45ba27605746e395b95550fac3c608088760fa46db1aa96c51b5c9461aa46af472a1611aad08e5b346a72518f811a6c94a43246975f380ee59146933f8884d1a3d9026178d6e54346735d1811258a466f66f9936958990d19ac35e6d4a16e10346679cc820248243ff34d83fd198c1aa5d1465b630998a48098fd12fe2a244d43ff2de93390e9cc8a0c483fe92b83a50d0c4be007806a3298d4a0d08329193d1ae450464b52c95825a3962a0da9c95191d936670990e636920258645f300285cb64d88ee636458b2ce8b3e284a1dd10cc6da1be94e9108c6da1be949d105e2fe85ba3a50e9d4be5c59702)) (q (ReplayFast.packedGroup 6 0x2385f104ac6fe872407b00c812a1128456432816624f894603b990e40d99be64d97465868fe20da885290683ca328a8068c0916e0be807a1a5412b00c845600290ca059893e0fc412733aa18d03cd4b60449551036ce72661407b12a819500cc0da04b812a00c807a114894290189369e5a48e3e589461b182b21f094be5c6974e5c0972e4118efa03e82d901ec03204a812e01e80da12a870624d80ee64d954e05283ca056a61625089461e1867267099822e2988e08086e63bea50a90b81a216780c100cc12604d807a04a844603680f225c84aa87e80320f4a5f20ea413704b812603b80f204a807a03684aa1c19936643954e58683620fb89ee67090463f9845e60e8efa41b937689d9d9a66087169d3412704a807a03684aa1c182de3a380f304a900e04b807a03684aa1da870614789760e2878633286421b181122f48d42114990e660954e51b94760498c8264d83ca3a09e9a10d8672359836a857916a45b91528a9a196481823603c84a21ca813667090463f98c2644888b22048a0205e837104dd47a51c8fee5eda26e2958c2a8918f0a669412704a893e01e80da0bd893a04b84aa1c1878619086c63508bd2044838a403876a1478976643998219c9472553947a51b94766708c820f1836a8588fe6309916a45b8a02454a19648180f2128872a204881a0bf8886137920e04d9bca42a812696c412b01e812a036815a067816e05384aa1c183420f982f1067c93604ac16e04a814d05bc452053c5d20df812e01e80da12a870610d80ce03b993666f990e5d18fe20daa41a45a916e865920605b833e053850d05bcfe212a87061b18d4232184a2053c72a20684de9e1412f036807a52c812e5a4814e0678452111958258a816245c911605b82fa07ba48e5ab84c659c416f01e8706053819e1149582111962a04b9692036816245ba27645aa1960d794b212a9d9a5aba1765ad816e40986c63e58c0d067c19e25186d9067d6c6053812e52c80da01e968e067845e25286a9067d69212a87061e186425ab86c62e184369769629053c6a605996ca04b969201e80da12a968e3f8814e5608ca22148362111962a0f381628e7916e0be8197481a29e143414f1148165052c942117412f01e80da12a87060b9812e24d82dd04bd6c60b9893e03684f20e0412b04a80db052812e06780da114844605395ca54098b25c383ca069819692398c26129855065d8b263890465c395ca872917a4e08cba62a8fe641b8eea62a98e245c911657283763d298ce6c6a4660658b3219641a7052a776036414f05280da085814a03684461148cba067812e01a838e053958e5c5971a23b81bd053c14a0368452067812e0f1a64e075840e45a916e89d81a60c3830281fa7760fa814e85d865a64941a78a9814a0368452067812e57795e68caa77658840db067812e052807a1c181a6036894208895ca63798b25c389463f28289088c07a1c1814a0368942069819e04b82865d2971a0f282210a1c07a1c1814a0368942069819e04b828625198360a2c32a1b1428706783c601e870605280da25081a604b961e579822323ba4461b189460ca40db069819e04b814a01e870608895ca62a98de62c80da111970d036e41a45ba27648190ce10580d9088c222111958e5c5974a5c6830e0d88911088e64e075a48645ba276088830e0c0a07e0c98359088d5de587a56257941d7525950e06a9515067c12e05294b25a196921149582067844658a83ce0d7816245ba27648181d65a3a48e5ab984a59c41d720e96fa6288fde5ee96ad067c12e5a4807a1c1814a52c8452088894258a83ce5a195825b28866328806a59c86e6075a39e81e86c60be87aa0679f65088d68656096ca21996925a380761cb86c6854896e81b412f052893a0a1845204b95ca540970e6158d6e241822104bc14a04b807a1c18936114828624e893e0a2958e5c5830e20e97025d394be3918cba01a82de12b8efa1b9a0867bd8f1e8778f163a483166c681e61a0428b04b814a01e8706114828624f893a24da64e0ac98361b1a4020c3a48645b920689d8e460a2868e6d7883a8b8839a105c4de03a85950fae48645ba27655696220c3830281f998a85d999d04bc93604b43570c38ca2219841504bc28624e893e069835604b9082637412f052893e24e8286069835604b9082644974a587836a20e830e9a4a07e327835b666a176661435764599c663896225d3883e0d5412f555949652f950204b8357328a6910a1c07a1c1814a24e893e52c96ce5a1962a1148936560a64e5a3967220e8fe60809b2645b917289d920644598a220596ae137a17616596b603a86e62df82850b9d6ca24f8f7d069c452052c14a069835a0d596c6636954e64d961a0b9a48e66083ea25097450fac16285b83010b9c2e643243570b981a60d5435b05282e68da90c90d5c0ee1aa42e72518149069c936052c14a0698e8e0b980ee1b642e719196c5069c14a24f83563fb894a5ee81a603b98da6439936) (ReplayFast.packedGroup 6 0x121c5da1de448317684c910fc5da8f540af17680ad0eec5da0ee43af17683ad10dc5da97144331769395109c5da93e44231768789105c5da1dd440f176a3610ffc5da9e743fb176a49d0fcc5da9ce43ef176a0d90fac5da3ac43e7176a1a90f7c5da4b943db176a5c10f4c5da3a643b7176a46d0eac5da6c443a7176a5a10e6c5da6b841f317681f10e3c5da5bc4383176a1e10dfc5da224437719590690dcc5da136436f17684cd0d9c5da134435b17687190d0c5da171432f17685cd0cacece41a432717685050c6e1760c5c6f6919430b262867641a41db07690690c0c5c201442ff1f487ce04541d725586dd05fc00205f85e21779b2905fdbd617b9b15019c1d679c40630198061001ddba76a9cce0019dbd04ac12a0c0a0b104ac5e2185a05d048c2fe04a86121859e5a79c8bf677041171e8812204585321799eee2fda03d04ac17e18a836d048c12204a836d0c0c5fe80942ff04585321869f228408bf684942f38429fa6183a08d053c14e11599c1053c2f20bf845605399be3be8302334937e24d990d0c0c44a115961a87291728b3803241a86ce0c288de24098da0c0812e06885fa1ae81fa08499a62e68a6a9b1858a716934626587950c0c2fa0c483010c2e1ca45a91520f197ee0fea41e1b1890e3ef98d90c0e7d21b142f311582f205342ff11586da1159746115893a0bcc03241a850a0ed993500ac02a14b42e700a84c10b7c02a37e42db00aa27102ac02a02a42b700a83dd0acc02a92242a300aa2450a2c02a89b428700a905508dc02a416405300a805108bd00e11590c9088cf3a75740db1b48e6e03641ef370a671059c6220599d4e1499d1d059c55614a9ff1013c166129804d07ac1ea7f085ee81741eb18885fe7d541e70799faa34fa091079c1e6181862282c41e77f086167dc41e300ca4d9071dfb67f286167de407b00c807a41a41c323d96a506ac9865b18032003996d069cc563189a1904fcc421eb40e700aa13e3b58dde3a48c29021df5e1879e0d013c30a64d404b00c8edd010c0869a84027009943a00393c9009d40e01380e600c847e01280260108482122a75206981e204f82b60d19ede3dd8771069c47e00c906a37784863708ed6135404f01380e600c906a3798dde11f8dd237093ea1248c4d013c04e00c941a24d8509039c98e013d40e013803241a800a24093c9013c99600c906a121847e0098042070a549011ca1608b80e500ec61e7d5402b06a948206981aa01389aa00a8dda0118dbe00ea23a329a3766c68ba62e79a763b4945a4e7944e07981524dc8e6a73741a7069943e00c81ea88e8dda36f81c507ac2224e781ee50f803241a8de206a8dbe3f18dda3b8945a07a81b64fd9e71088d43e115a23907bd43e88e84564e7943e00c906a06a948288e8dda36f8ed651593f651681ea06d81d74059e39071ced651541c311581e106ac1aa4f9a23a06a804e3768dbe01a8ba632e94621ac87e63b48fee113849a0a482a2533879506ac1aa0c6842651a41ab3fb903232ea239069c00e4f3419f2b5a19d065ca6e2488ae5055c6c2055816d05ecb62335417305ca0a682c8f3282d417305c8f563cfa0b905cc62e82a416f6988f4e3d9a139055cf423dca13104dcf4a3d8a13904ac5e276b8bf677f412318485fa7ba8bf6807408f1b5893603b407b68b93ee1f5405b68ba1d61f5403700d94d900cc99200c843e01e80321128456016808e51f812a0029746665961a35983c6872916a04d85ca64d8122670904605186c69e58971051e196454a7ca2a1867904dc032872916e481a27645a92960d783c651d946e00285da25d888a24f8936670990e6238efa4cfa4324df96d66698cde339904240fa3a26608c9e26f9b5e309890a27fa47504bc3c6903a1c9048c162251916a643a19606a98da87e81221b194e2660412b023805a00c844a03b893e0b0a6e2038c7024238155023c03211596c605e805a00c844a5a4962a56083fe5ad405b00c8456112807a403825217689762a0808e1da80e204d814604b974664d99c258683c6058904645a915286584f21b18bd23508c8a92b812a9f296de19e83a6016817238481c243d921649b89c20408a22309887d04bc032076870e87e86c6251812e12a85225f3412f04b803e97d83d1051c136038808e00c870e0768ab2115844a01e893e0719746670961a623a1ca45a916e865920624d990e4cf96d612aa2be3a080c23b288c689c814629e4137038808e00c81da112807a1c380ee0448fbe505a1f23fc8195038c03211596c600c84561b6808e00c8456112807a24fa1fa1b18d325a4958219c933a2e081225ab408f00c845601e80e202380e200c81da115844a01e870e05b8e4607181960448135065cab2517856636586b637b413704d86c505bc16e038c032115844a01e893e3fb97baa0a80e21b196c634c969256086720cb96ad05ec93e05bc032053c4561b6414b2738569023c08e1b640e303885f104dc3660f6867104bccf21a2408f))) (q (q (ReplayFast.packedGroup 6 0x2f78d6a116819a0ce80ca3a4a61a3c48e5639484de106a1b9032c1ca08695263ef80263ed806a0d082da3b4a17665480ca03e82210d0cd4a2f78d6a10789210cece96417419b00381ca3ef98ba23b888a3eb806a066905e3a890c1037c0de758419b00381ca0868fbe62e88ee22282f254980263eda37601a833a06699522ef80fa29b82da032913a758419b0c388ee3e58d4a32e806a35aa1762db818e066a2c21a18796455848e1b091f61efa48e20e84110cec1ca22282f21168d4a2f78d6a90e4337683886d0bccfae3efa3763528bde32e806a35a844e8a68bc22e982d20af830a4cca5a6678a73629787962e488790a9e1768cf8b968dda45509ecad69f8415331c8c4a128843e0f041430bc815218586067ee410335181b20cd81420be929220c40f73478cfe0ce854500dc036040953603d960509ac52209a85fe1889f5d040c03620b8102525426b3f4852106dc54215b9cfd02dca2e4c5931e49a90ea9c881b602d417794f803101ec94a00ca77601a827a3128ffa401845601e804a067a19e6c68ac624f83de09a81763878d4e0df839a10c846e230426b01e803209e8c4a0129b1a24f83de353a19e2b1a776114819e1158c56252806a35c9a9e1b1826a38983ba265811697da75909ac17600c407b24f826a01a899601e426b09e82a63538456315803201a8d7224f83f226590721e5a15a09a42a724f827a00c845694f8ffa9dd806a11489961e583ee0e083421088506208852509ec45609e40db036854d09ec9960a9806a0f68db613c8dba24f80329dd8d721f8879609e89461148e2e1098e32105876694f9a9e1498d4e01ca15913cc93e39980310a9c93e00c83de0f68e1e01289da85d84523898e2200ca77601a8996030a60a0c184162b58b060a9449b7659d9e1789d910f6c93e00c806a35c84f22658456251845201e849a0f690761e5827a09aa53e353a159126e77601a907e1268cfe41280721e5826a94f84161d98502149e5f611b4503329a3762b2899d13ce1be130904e41f44db3eb82b1104c00e54195d263c985a09c8efe63a8b0e85d98ed101c00e09d98726558d6e549413765c8f6e04d42230889d65047c57204786121879b1504bc12e418841104bd062101812e1b844070bf949504bc63e111863e101950252f84f252c8cba5528bd2322812e6c6a176551953227e8c26601950d04bd4b2552831235080329f9812d101c40618f844652f440710182fe00c845e01a8cba13694b26c689021f7804a94f8501136c4060bf845e01a803252c954624084da54ca176012a53e9f985032d4953d136cef652c83c60d78b5a93994f10bfc45218f4297992a7ae549424763e885257d405f0179a5a6998616693405f091805e6f54247184862a6fb4003000824669685e2693424717e85e66f5417700e82460bf81760a588724078b250bfc246136901e0a5850217e82fd136c4da17e852515cc57204742ff1879e79056c15a0bf80c115cda4e1819a39021c08627140a7030803296a80a602781161b1408702185fa17b9de1159c7f63daa6090a9c5669a1a3561548a520a9456b23388ca68645671da86ea68587b5136c4da78c4193064988252f454f7619d5e17f9d2913bc4ee84545333b1853217f86227d4453381685ee7ee417705d850114bce26027836513bc4ee781862a81744ef17f85fa798403b153803a17e84ed149df4a77d861e80d4523819a12217b9fc5142de6e848861e7f1450735a8bde35283f1140dd9276285ee76744ef17b9dd913ad00e42081f607486e23e0989666781ae2b644e70fa88d60fc41eb07a8f8d135c4d679a901678d44d74049cf9043c4d6043862a17e9bc1043c10e77d85fe78e410f13985fe04344e74079e05136ddf617b9dcd135df7e839901283c43f30fa83f2855834100ec03a781448b3a782dd098d5ca540970e09898dd120db7e8e6878d032cd4a032446319c82750e1cb5e0e141c324081c10b9c48a00c411b1208031011c11a01142df0cb80310adcc620b9429716a954252e821253b427b000827a17885fe6fb427b6f585ea71b426b1e584261f840c729a8d4e031425f13d96ad064c2523f098825db40d70359b166d186166ca40d703586061889bed035dc6e1839bd502cc0b20a580d606442573028d89064c25e73a4153054a0a902cc25602c41531889f6d052c2b623640d7035875e0a540d71d780d5034c9920c940ab05284d602a82dd031c0c60648151031c0c6034426700c806a1188cca8d184d9097c26a0979cd1095c26609540b3768827a02c44e33e88519137cace86944db01a80321b744d73eb8c05134c4e29ee42571d79da20959e1d133ce2686f44cb075850105cce26130416f2a28aea3898a6e86f415705c81563d6816d131c8f264d44c31769345039c5da03941ef17681ed016c5da0164133176813100cc03241a44af17d906912ac5da2c244a7176a13d128c5da4fc42c717682c50c1c5da0c1449b1768fd9124c5da465448b17685bd) (ReplayFast.packedGroup 6 0x114834e111845600c806a05a805a4ef80b60068082026a53e353a33e85da65a008a3aa9458262201806d008c032115806a4efa53e353805a008801e1f880d61118d6a12181a23ab8d2a23483e1068c06a4ef81e21f8416b02e803201a804a05a8ad6066c0de030416b00c806a1598032037ce9e86f40bb00c80ba02b80de114834d019c03294f86c60198f9a063406700ca53e0e998de9f98065037c07a05a806a02e8e2e389803210380ae36d8db2115844611486c6066a53e8cfa1763c484aa037419b00c80ba02b86c6114844601e816a01a8e2e389840e36d8db211581220ea819a8cfa1763c480df75ba51603782621638f9a1a8419b06698de9f984d5066c18e3e6810e8779d6d063d53a9c796c905ad02e02ec16a160816a387804a2768db2114834e01a80ba111a17601e8db61158f162f3826105acdb601e8032115818e94f8db205a82a63c4806a06681ea18c81e5066c0323db8f3a65c863209a418f36c818d05acdb200c806a38d816a115803201a809a94f805a86c8aca14c8f6a07a418f00c806a05ac62601a868601e80328778f3a3d48509037d3863e09016037890263740433d48f2e010414f053873903cc2fe03c415b29b8af5051c06a05183261328265051c0d200c412b0ae82be04a815a3da9ab9041c146305810618a8a49051cdea14541270518125056c15a04a861617f8f56808415b0568f660de415b8418f5a82341279b2812682f41479b28616178a069049c5fe80b410b1269e8a17e9e95040d43218e8fbe68340ff00c80fe05686c503fcd521ec40b787081c6188860e827405374b9e0a817a0567f48dfe02d4047742855a06d40437998602818402708a8a062e8802601083460118051032d96e09496a6005846501dc0161c0827501cd8ba5a9a7760c880728dd99663f39bde0c781020aa807623b992203295262da9f321db8792255827608f9aad032d6a662e807623b99229dd832201ca376659844e25595f6887827501de7760c880728dd996604082aa5a998ba0c79bde3f3806a8449f2a0d38b6a113952501ce7760c880725a9806a35a80760408ba62e58b9e659952665599523528ca604281b239a818e792407762e82aa01d99669dd83225a9a2de4ae831e2d180ca09d80fe8e2952503fcbb22ed995628d9951032c95664887ba10a40779dd832203f843a9dd832201d992262e8276958812663e407703f807603282a9049c0fe09d844e549814604982a9051cbde32980fe67489f6401827611395265a983c62d1807270f41275a98b9605a40ff042900e62e96a657d830e3288866049895a09da3fe03f8b6e2e582a903fc866328830e8ff83562db820603f412762e96a657d830e01a98fa85481be648895609da3fe8cd8b6d042e37662e96a623b992201d82aa03295f6255847609d40cb5a9895609d844e54980ca6558baa65483869c44103040900e072410332198ba3e696a601d9362648407762e96a69dd8322040996601d95f632f89566c6844e101410362e96a69dd8322255827611d95f6113a3762e58405032cb5604040b728b8e4202d8e75021c6de00bc0ca003808654981ca32e8bc20428316113821a11083be0d799660c4a29a33d8bb66558d6a3c78ee6049819a03a81de06881ba0b5833200b89b68e5867a32492ba092a3a640990d25e385567b8402f125802e05141df0f18c8a0c4a7ca4d5915626d92c212596de31a927d066c35e0f18c8a0c4800e0e791360aa987209291d1051c35e00381465e381de0668c92802853e75c41df1f19dee14f9ce5066ca9a2a4a1328039d7e0dd852a7ef41477b19ec22a49da5049c35e0f18d663228a1e2f481fa0a7a3a6296916a45b917227d8a0e051911e4ab824e33990662c585b9042c00e0728cba02195262f09956032996665489ba049844e2e984420868d8a0ef867a33e92ba092a3a607e8109049c00e03299660728cba02195262f09956350839226e8b720aaa19227e8ef64aa981a4a08f5216b408700380ca65981ca32e819a0868312049995202199566c682aa09c9871049c39200380ca659819a0868312072a1766558b7e0c682aa4098f960498f623af9871066c39210e800e066412706c8c8a049408706c8b763d8848100ec0863ce8039032c1ca409800e032843a11395260e4819b09d819a05ac16a655419b0f181ca32e800e85d9b1a65482aa1009871032c39200381ca3ef98ba086830e03299228dd8d4a32e8d6a06682aa9788ba66c69952549845a655882a07780fa0f581b22979cce7388c023d49cdd066c1ca003821a32e8ef606699520828bc2110995609d8af261c420b003821a327952603e820a28e419b003a3762d18d4a85da29a2db995654981b2298820a19792a64ad92964468aae3d88281032c00e0728fbe62e8d4a32e806a22282f254988ee032a5e26c69952066821a20a81de03e9cd606c9955066c88a06640cb22280ca066c43a072a36a25940cb00381ca3ef98ba23b888a0bc8fae3eda376)) (q (ReplayFast.packedGroup 6 0x1288599006c00a0068e8d00dc58286f401b00c835a002893a004801a00d812e00c85820374037002893a0068cca004803294f8186054843e14d89de23181e240a850e4b2401b002893e004803202380c201285822b08ad60c1813a8be84c21948b8e2cf80a5004c9960068036004804238580324098e2e0d9801e0138eaa04d4043004811a00d401b00480320108e260d9801e006803603984921298172133852e046806211f80860028176043893a265a59a08e80f290d8a7604240870108036004803238980e60d9801e0068172012811a1118bce08f899604c404300d80120468996051403700c80120e3806e114804229f8226109a53e021818a3538ae62ea8036036404301b8032004838e10c86c601089960e3814614b83fe045404300480320e3806e10c845238589961b180320e3804200c8e2e7808366007804d01bc0ce00240630018129015c062203404f0b78145010c122051809e97d836636d82dd004c05600c80120608425004c0560898042004800a24e8936265805602580be00c804e017837e409809a3648dae01b86ca08083b603b404f00c80422658012026804e002893a02f847e02c8286432942a11740b302684ba38b860a1e68125010c0560128ae25d88e269498012002893a02f847e00c845e109818243282b650a8cca40a87d20434013015803235a800612e842694f8182353801205e819d004c0be00c8056265a53e00184ba025816e85d83b611180123c7804222581921bb9ea1015c99602f803202c8106001805685d84b603f8446a0981333858042042c6ee0648109041c0be02c8032002812a24e810605f814a063846204c806d063c12a00c818e1b683c60448d3a04c833e624a1ea1619985063d00e203812a00c81ae0f1811234e833e87a900e36b90861028b86662414b04a817e041800a24e893600080be5d190c612d84ba002847e00c988e64399be5b19b2604c814a06b83c645a86c60be915235083f5052c5620bd942a91782860a88302052417f3a38009041c12a002893a02f845e03cc032364813203c40bf01e893e00240b3012805600c81461ce90ca19480b215e84fe04182c6877a7623a140b305183ea02c80be16540b302c89f22f28716877405700c81460158d6a1398d820b1813505ecc3e0ee416f217843103fcd4e6c68b9629a8ca691240a75538b6a6694003002812a1d4874e000899600c80a6051400304a800a265804a1d3875200c80a623288ce000816e2af80fd05dc12a1f4902504ac032026800a24f86da240860901ac06a04a410701a810500ec06a00e410b01a8109049c06a049400301a8001047c06a04740d701a80d5036c06a036416f01a879d052c06a052416b01a817d045c06a045414301a8141048c06a048415b01a8309051c06a1e5413b01a87f504bc06a4ef40c301a80c1043c06a08d408f01a87e1017c06a236405701a805d013c10e17f85e2820400b01a800a01380565a4404f01a800a00c88f223a96c6023968e5a1804e1b6894a87e8fee58a96c25ee83ce0da82325ab410f805861680e40ef7a785fe7a2405b143899601640eb03a9f2e3dd9f0503acf4a3d19efd02fc06a0ec80be1e5408b0af8d89018c11266f405b01a839a0168022030405b01a839a008a7e20f9827a3e4817e2b78ae23a5819610d805a0189022432893e013406301a839a0088e1e09e83e63a58f9205fa7e22b884362b781960bb805a03986de11281029a1405b0bb844e8dda685015c03203b84c5011c856015805900dc45200d817685d808900dc03294f807a85d80360118cba018404700c830601ea17600d80ea01180634208061011cd6a0469032085804631c8c56904406305d845285d8061034e61297a40bb1b7901a40881fe3fba43e3c180ae11c80b63ef8fb23eea7060ac8c7e0aa817a11e40b707f8f0602b86de4088fee02d87028c4835102dc1fe40886de2e0a5d209740af3c180160ef40a7231a7a6399409b01a8009022c396567408797e84a1020cf763d79f7501ac0d200c806a0519021011c046742808222d9d01020c55e4e4406f0a69745019c086083405b0b296a5014c28e62e404304b9559008ce1e037400700c800602b80ba01a804200880de26580c1008c006352803202b8ca6115806a2658021010c006114845600c84160cda53d008c05a96393bd001c4520d38022001804202e80320dc801e4b282dd010c0ba00c8372007845601a83d20eb832e75b80424098065010cd4e056400702e8032008836e0dc808a0fe840e114834e1b1844601e845601a806e0108d4e05b8d8600180a61e592ca13340070fe840e05b8b462a08372022836e0d3857604e81f61b88f82074831206b88e200140431478032103804a1e5857601084ea13b805242b8f3a17e9e6d01bc07a02e80320fe86c6115806a130869e3c78fd63559026043818e637402326580ba00c806a008819a008804a00c806a2b597621594023008845600c806a01687e200792ca0cb4023) (ReplayFast.packedGroup 5 0x2d18b9a2eb803e02e801e151a36a9148f7a057403f00090fa00f86dd010c00200681da3e5802200e84ae43e80363ef821e1b7901a0b3802a02e803f075847a25480920008036002803e5d1995a858821245ca2ce134403f00080ae31f836a9b682a900ec00200d800a1b7801a026800601181d6254996e09d80920b8a162097916a87aa196340821d008c00200681da00d800a3e586de35c901a0be80f602e81d6254809265b82760b8a162097916a02aa19684b821d006c002369801a00d8b7a65b401b00d801a008403700084b100acfba3ec82b290f8d1e00a4033000877d008c00a007c0020d4807607f401b00086de6a19021004c2aa136a705002c0025a940070148003000801a002893a02f800611280321ce86da43586ce265801203882c1004c002012801a007803206a8aaa66540030068012007800200280223478d220b9805d008c0be006801e001822e002893624e80221b682c242383a20b881125129989007c012001801e5328e0a5d887120af8155008c01a0538005007c01e006800600c806a026401f02f801200180320128a7e9498ad61c4801e00880360e68fbe1b1801a001844a4358012006803205c86da0c480e900dc012949804a2b880062b78e26025844a00c863a158813e0d29dde0bb83b9008c01a01b401f00180120128ade9498ac22b8801a00287d21ec88ca233822e72f81a640a8055004c01a2658011006c456001401300c800a04a84fa004801e2f780220068049008c00a04a801e2f7801200c84fa02388c606184e635481f2143401f004801e02381e2371800a231803202680be04a8006112850e0ab82be97c814216685125b58166020401f0048032002812a13e804a5d8816a006c56a0168539004c00a04a84fa001844a00c80c2047812e231848a139804a007803e354834a143400700680060048022265808d008c006008801200ca53e265812d008cd6a0018012353899600c80d61394007004803201280360068006114803a3a78022037832e15489da97d403b00c807a00480423a48039010c4a63c5803900dc036006c01a01b403701280122b58ae200c8006114a3aa8dd846a105a685006c0420128012002801a00c858213080de12981ee0a180622b78ae2409849e0138036105830604092ca13e8936856851a1288591018c03a00c404f010800a00c84a607b85820a180de130804a004849e98b8c6200e8ae210da15a128807d010c012265808e04b818600c801a))))) (q (q (q (ReplayFast.packedGroup 4 0x9d405700098f9014c00265b404f0009965012c00265540470009871010c002095403b00ea17d00fcba63538a6a8678c462ce81fa0a4a3a62ba885a45a403b0a7a35d00dc0020c8402700080265a98002009801e00184425498b8a9dd99763268e6a00d83ca0a5987210e95f609c80fa0aa803a6c68b9631180c674e827e86d403b00080fa2db995606c8b769759966443911245492820fda51a28f4027427802500dc95600d800e5a44037255802900bc00257d402b0009921009c00e00896ca003a7765b1402335e8005007c2420009951004c0023298d4a11680a22278011006c0020914017000802d004cca6352a37602282d20564007000902200190263ee8011001c002005809a0708005005c00202d801a008832a004c00200d996e00086de3fb801e005a72a414847a0248036002901a02b8d3a0f1a16209292ee009a4be0348011009c0020078092005803600280ae0b8825e33086de3fba72a3e5901a0068b462e38b6209ba7023c3802a5fa84e200e82ea0094017000803600281fe005895d007c00200d800a1b7901a25480ba07f828a8da87160078b8213d4023008800209b8036032402300080360028f9600681da008803a3ef84ae0878042) (ReplayFast.packedGroup 3 0x28062110800a018844e000800e012805a00b803a0178af2011403b002803a018400b000800e01c8056002805a094a77600d8066007838601a805e3538b96010407301c8067002805a000800e0118d6e0194073002805a000800e011801e241802e254802a35b81ce012a852017406785d8049002c002003842e10e8956000800e00b83621ffa77600d801a009802a0f2a176012854a2c08d4a978805e1bc8045000c006002909e000803500eccb600e40039dd8001018c25a0184013352a29a0044003000806501bc00201c406b0008405018c002549405f00082a9016c002)) (q (ReplayFast.packedGroup 2 0x13838aa1a867a00692ba254824a058802900fc03a0098002003800a018801e9dd803601b80420158fe20168002003844e00b835e32680120138bd200fa40a12f805d010c03a009805a000800e0028062113802e0d7801e01b8012254804e00a803e017938e011403b002806232d8bc2) (ReplayFast.packedGroup 1 0x148016001803a009800a0188002003806e006844e004401b000800e00e801e00f804a009805a9dd8036002806200c801a113802d006c00e))) (ReplayFast.packedGroup 0 0x20038022)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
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
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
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
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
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
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  intro h16 h56 h62 h64 h78 h80 h87 h92 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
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
  have good : Claims4 f s31095 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk107.2.2.2.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z697 u16 16),(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1362,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨Z2201,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2201,Z2201⟩⟩,⟨⟨Z161,(zb 6 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z161⟩,⟨Z971,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1536,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z308,(zb 26 1 (by decide)),Z308,Z308⟩,⟨Z1105,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z466,(zb 47 5 (by decide)),Z466,Z466⟩,⟨Z1222,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1222,Z1222⟩,⟨Z2000,(zp false [9,57] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨Z2802,(zp false [9,23,53] [] 0 0 (by decide)),Z2802,Z2802⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,bk45.2.2.2.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u80 Z812 80),(zp true [31,62] [32] 0 1 (by decide)),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1419,(zp true [21,41,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 11 3 (by decide)),(R (zp false [51,54,57] [] 0 0 (by decide)) u116 116),Z185⟩,⟨Z998,(zp true [7,38,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u95 Z1604 95),(zp true [31,35,37] [] 0 0 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R Z349 u87 87),(zb 29 3 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1128,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1876,(zp false [5,18] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z505,(zb 57 0 (by decide)),Z505,Z505⟩,⟨Z1276,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨Z2048,(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),Z2048,Z2048⟩,⟨(R u56 Z2847 56),(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1438,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1438,Z1438⟩,⟨bk43.2.1.2.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 17 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1027,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1027,Z1027⟩,⟨(R u64 Z1640 64),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u80 Z2476 80),(zp false [3,39,57] [] 0 0 (by decide)),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z377 u16 16),(zb 35 2 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1145,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1943,(zp false [6,18] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 5 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1314,(zp true [19,26,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u56 Z2066 56),(zp false [18,53] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk49.2.2.2.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 0 3 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.2.1⟩,⟨Z927,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z927,Z927⟩,⟨Z1497,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk107.2.1.1.2.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z270,(zb 20 4 (by decide)),Z270,Z270⟩,⟨Z1088,(zp true [11,25,35] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1754,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z395,(zb 41 2 (by decide)),Z395,Z395⟩,⟨Z1201,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z1979,(zp false [6,57] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨(R u56 Z2750 56),(zp false [6,33,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [11,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1338,(zp true [19,41,59] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R Z2099 u120 120),(zp false [20,54] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2992,(R (zp false [17,51,53] [] 0 0 (by decide)) u116 116),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(zp false [18,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R (R Z748 u16 16) u31 31),(R (R (zp true [25,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1383 u31 31),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2205,(R (zp false [24,51] [40] 1 0 (by decide)) u116 116),Z2205,Z2205⟩⟩,⟨⟨Z166,(zb 7 2 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z166⟩,⟨(R Z985 u87 87),(zp true [7,28,31] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1545 u62 62),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z320,(zb 27 1 (by decide)),Z320,Z320⟩,⟨Z1109,(zp true [11,41,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z472,(zb 51 0 (by decide)),Z472,Z472⟩,⟨Z1244,(zp true [14,26,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2021,(zp false [17,20] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),bk109.2.2.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u80 Z822 80),(zp true [35,62] [32] 0 1 (by decide)),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1423,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 13 1 (by decide)),Z189,Z189⟩,⟨Z1002,(zp true [7,47,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R u95 Z1611 95),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z353,(zb 31 1 (by decide)),Z353,Z353⟩,⟨Z1133,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1133,Z1133⟩,⟨(R Z1886 u116 116),(zp false [5,23] [46] 0 1 (by decide)),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 57 5 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1286,(zp true [19,21,31] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u56 Z2052 56),(zp false [17,54] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [17,20,39] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u116 116),bk65.1.2.2.1.2.1⟩,⟨Z894,(zp true [7,11,59] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1474,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1474,Z1474⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [39,51] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 17 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1039 u92 92) u116 116),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u95 (R u80 Z1654 80) 95),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u80 Z1654 80) 95),(R u95 (R u80 Z1654 80) 95)⟩,⟨bk49.1.1.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u80 Z381 80),(zb 37 0 (by decide)),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1151,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1151,Z1151⟩,⟨Z1956,(zp false [6,23] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z579,(zp true [7,35] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1318,(zp true [19,31,47] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2076,(zp false [20,23] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2942,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 5 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z932,(zp true [7,19,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u95 Z1506 95),(zp true [25,41,59] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk45.2.1.1.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z283,(zb 23 1 (by decide)),Z283,Z283⟩,⟨Z1093,(zp true [11,26,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1770,(zp false [29] [40,46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u80 Z399 80),(zb 42 0 (by decide)),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1206,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1206,Z1206⟩,⟨Z1984,(zp false [9,20] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [9,17,23] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [14,38] [32] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1342,(zp true [19,47,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2996,(zp false [18,20,53] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) u128 128),(zp false [20,23,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u95 (R u80 Z756 80) 95),(zp true [26,62] [32] 0 1 (by decide)),(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨(R u95 Z1399 95),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z174,(zb 8 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z174⟩,⟨Z990,(zp true [7,31,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R Z1567 u126 126),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨bk109.1.2.1.1.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z324,(zb 28 0 (by decide)),Z324,Z324⟩,⟨Z1113,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1841,(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),Z1841,Z1841⟩,⟨bk113.1.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z483,(zb 51 5 (by decide)),Z483,Z483⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2032,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2032,Z2032⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [9,29,53] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.sepC 62 (by decide)),(R (zp false [20,51,54] [] 0 0 (by decide)) u116 116),bk1.1.2.1.1.2.2⟩,⟨(R u80 (R Z826 u78 78) 80),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1427,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1427,Z1427⟩,⟨bk107.2.1.1.2.1.1,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z193,(zb 13 5 (by decide)),Z193,Z193⟩,⟨Z1006,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨(R u95 (R Z1620 u87 87) 95),(zp true [31,41,47] [] 0 0 (by decide)),(R u95 (R Z1620 u87 87) 95),(R u95 (R Z1620 u87 87) 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z359,(m.conC 11 (by decide)),Z359,Z359⟩,⟨Z1137,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1137,Z1137⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,51] [46] 0 1 (by decide)) u116 116),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u116 116),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1305,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1305,Z1305⟩,⟨(R u56 Z2057 56),(zp false [18,23] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [17,23,24] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [23,33,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z907,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R Z1487 u31 31),(zp true [25,26,37] [] 0 0 (by decide)),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨bk43.2.2.1.1.1,(zp false [39,57] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z247,(zb 18 3 (by decide)),Z247,Z247⟩,⟨Z1056,(zp true [11,19,62] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u80 Z387 80),(zb 38 0 (by decide)),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1158,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1964,(zp false [6,29] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.2.1.1,(zp false [6,23,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,19] [32] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1322,(zp true [19,35,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2082,(zp false [20,29] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2970,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 3 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z941,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨Z1520,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1520,Z1520⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 24 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1097,(zp true [11,28,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1778,(zp false [3,6] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 44 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u56 Z1210 56),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1989,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1989,Z1989⟩,⟨(R Z2785 u126 126),(zp false [9,17,54] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [19,26] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1352,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u116 116) u128 128),(zp false [20,24,29] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u80 Z808 80),(zp true [31,37] [32] 0 1 (by decide)),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1414,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z179,(zb 9 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z179⟩,⟨Z994,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z335,(zb 28 4 (by decide)),Z335,Z335⟩,⟨Z1124,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z1856,(zp false [3,57] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z489,(zb 53 4 (by decide)),Z489,Z489⟩,⟨Z1257,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1257,Z1257⟩,⟨Z2041,(zp false [17,33] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2843 56),(zp false [9,39,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u95 (zu 62 1 [60,58,30] (by decide)) 95),(zp false [23,24,29] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1432,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1432,Z1432⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 14 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1014,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1014,Z1014⟩,⟨(R u95 (R Z1624 u87 87) 95),(zp true [31,47,62] [] 0 0 (by decide)),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,33,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z366,(zb 33 3 (by decide)),Z366,Z366⟩,⟨Z1141,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1141,Z1141⟩,⟨bk109.1.1.2.1.2,(zp false [6,9] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2647 56),(zp false [5,53,57] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1309,(zp true [19,25,35] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u56 Z2061 56),(zp false [18,33] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 0 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),bk1.2.1.2.1.2.2⟩,⟨Z922,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z922,Z922⟩,⟨(R Z1492 u31 31),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk107.2.1.2.1.1,(R (zp false [51,54] [46] 0 1 (by decide)) u116 116),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z262,(zb 20 0 (by decide)),Z262,Z262⟩,⟨Z1065,(zp true [11,21,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z391,(zb 38 4 (by decide)),Z391,Z391⟩,⟨Z1167,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1969,(zp false [6,53] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u80 Z592 80),(zp true [11,35] [32] 0 1 (by decide)),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1326,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1326,Z1326⟩,⟨Z2090,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),Z2090,Z2090⟩,⟨Z2976,(zp false [17,29,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩⟩,⟨⟨⟨Z148,(zb 5 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z148⟩,⟨Z958,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z958,Z958⟩,⟨Z1527,(zp true [26,31,38] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u45 Z2312 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z298 u78 78),(zb 25 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1101,(zp true [11,31,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1782,(zp false [3,20] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2522,(zp false [5,20,23] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 47 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1218,(zp true [14,21,37] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1993,(zp false [9,39] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R u56 Z2793 56),(zp false [9,23,24] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [21,37] [16] 1 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1356 u92 92),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2174,(zp false [23,53] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk107.2.2.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z724,(zp true [25,26] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1364,(zp true [21,26,28] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2202,(zp false [24,29] [40] 1 0 (by decide)),Z2202,Z2202⟩⟩,⟨⟨Z162,(zb 6 4 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),Z162⟩,⟨Z982,(zp true [7,26,31] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1540,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1540,Z1540⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z309,(zb 26 2 (by decide)),Z309,Z309⟩,⟨Z1106,(zp true [11,35,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u116 116),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z469,(zb 48 0 (by decide)),Z469,Z469⟩,⟨Z1238,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1238,Z1238⟩,⟨Z2017,(zp false [17,18] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2807,(zp false [9,23,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,bk45.2.2.2.2.1.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),bk65.1.1.2.2.1.2⟩,⟨(R u80 Z813 80),(zp true [35,37] [32] 0 1 (by decide)),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1420,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z186,(zb 11 4 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z186⟩,⟨Z999,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z999,Z999⟩,⟨(R u95 Z1605 95),(zp true [31,35,38] [] 0 0 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R Z350 u87 87),(zb 29 4 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1130,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1130,Z1130⟩,⟨Z1881,(zp false [5,20] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zb 57 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1278,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨Z2049,(zp false [17,53] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [17,20,23] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1439,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1439,Z1439⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [33,51] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 17 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1036 u92 92),(zp true [11,14,28] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u64 Z1643 64),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u80 Z2479 80),(R (zp false [3,51,53] [] 0 0 (by decide)) u116 116),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z378 u16 16),(zb 35 3 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1146,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1146,Z1146⟩,⟨Z1950,(zp false [6,18] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z559,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1315,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2067,(zp false [18,54] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 3 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z929,(zp true [7,19,35] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u95 Z1503 95),(zp true [25,37,59] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨bk107.2.1.1.2.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z272,(zb 20 5 (by decide)),Z272,Z272⟩,⟨(R Z1089 u87 87),(zp true [11,25,59] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u80 Z396 80),(zb 41 3 (by decide)),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1202,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1202,Z1202⟩,⟨Z1981,(zp false [9,17] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2759 u62 62),(zp false [6,39,54] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1339,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1339,Z1339⟩,⟨(R Z2100 u120 120),(zp false [20,57] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2993 u126 126),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 59 0 [57,63,27] (by decide)) 64),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1385 u31 31),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2206,(R (zp false [24,51] [46] 0 1 (by decide)) u116 116),Z2206,Z2206⟩⟩,⟨⟨Z167,(zb 7 3 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),Z167⟩,⟨Z986,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z986,Z986⟩,⟨Z1547,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1547,Z1547⟩,⟨bk109.1.2.2.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z321,(zb 27 2 (by decide)),Z321,Z321⟩,⟨Z1110,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z475,(zb 51 1 (by decide)),Z475,Z475⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2022,(zp false [17,23] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z35,bk109.2.2.1.2.2.1,(zp false [20,33,53] [] 0 0 (by decide)),Z35⟩,⟨(R u80 Z823 80),(zp true [37,41] [32] 0 1 (by decide)),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1424,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1424,Z1424⟩,⟨bk107.1.2.2.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z190,(zb 13 2 (by decide)),Z190,Z190⟩,⟨Z1003,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1003,Z1003⟩,⟨(R u95 Z1614 95),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2382,(zp false [3,29,33] [] 0 0 (by decide)),Z2382,Z2382⟩⟩,⟨⟨Z354,(zb 31 2 (by decide)),Z354,Z354⟩,⟨Z1134,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨(R Z1887 u116 116),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨bk113.2.1.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z511 u78 78),(m.conC 2 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1301,(zp true [19,21,37] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2053,(zp false [17,57] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R u56 Z2852 56),(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [23,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z904,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z904,Z904⟩,⟨Z1475,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1475,Z1475⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [39,51] [46] 0 1 (by decide)) u116 116),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 18 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1040 u92 92) u116 116),(zp true [11,19,41] [] 0 0 (by decide)),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨(R u95 (R u80 Z1659 80) 95),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u80 Z1659 80) 95),(R u95 (R u80 Z1659 80) 95)⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z382,(zb 37 1 (by decide)),Z382,Z382⟩,⟨Z1152,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1959,(zp false [6,24] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z581,(zp true [7,37] [32] 0 1 (by decide)),Z581,Z581⟩,⟨Z1319,(zp true [19,31,59] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2077,(zp false [20,23] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2946,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 10 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z933,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z933,Z933⟩,⟨(R u95 Z1507 95),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z286,(zb 23 2 (by decide)),Z286,Z286⟩,⟨(R Z1094 u87 87),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,(zp false [54] [40,46] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z402,(zb 42 2 (by decide)),Z402,Z402⟩,⟨Z1207,(zp true [14,19,31] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1985,(zp false [9,23] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1343,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1343,Z1343⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [23,29] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2997 u126 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u116 116) u128 128),(R (zp false [20,23,51] [] 0 0 (by decide)) u116 116),bk65.1.1.1.1.1⟩,⟨(R u95 (R u80 Z758 80) 95),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨(R u95 Z1403 95),(zp true [21,37,38] [] 0 0 (by decide)),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk43.1.2.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z175,(zb 9 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z175⟩,⟨Z991,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk109.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z326,(zb 28 1 (by decide)),Z326,Z326⟩,⟨Z1114,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1849,(zp false [3,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z484,(zb 53 0 (by decide)),Z484,Z484⟩,⟨(R Z1253 u120 120),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2034,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2034,Z2034⟩,⟨(R Z2839 u87 87),(zp false [9,29,54] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u64 (zu 62 0 [63,60,58] (by decide)) 64),(zp false [20,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u80 (R Z827 u78 78) 80),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1429,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1429,Z1429⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z194,(zb 14 0 (by decide)),Z194,Z194⟩,⟨Z1007,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨(R u95 Z1621 95),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z360,(zb 33 0 (by decide)),Z360,Z360⟩,⟨Z1138,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1138,Z1138⟩,⟨Z1913,(zp false [5,53] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨(R Z2626 u116 116),(R (zp false [5,51,54] [] 0 0 (by decide)) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(m.conC 7 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1306,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨Z2058,(zp false [18,24] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R u56 Z2856 56),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(R (zp false [23,39,51] [] 0 0 (by decide)) u116 116),bk65.1.2.1.1.2.1⟩,⟨Z908,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R Z1488 u31 31),(zp true [25,26,59] [] 0 0 (by decide)),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [51,53] [40] 1 0 (by decide)) u116 116),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z249,(zb 18 4 (by decide)),Z249,Z249⟩,⟨Z1057,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R u80 Z388 80),(zb 38 1 (by decide)),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1160,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1160,Z1160⟩,⟨Z1965,(zp false [6,29] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z589,(zp true [11,19] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1323,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨Z2084,(zp false [20,29] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨(R Z2971 u62 62),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z139,(zb 3 2 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u116 116),Z139⟩,⟨Z942,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z942,Z942⟩,⟨Z1522,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1522,Z1522⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 24 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1098,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1098,Z1098⟩,⟨Z1779,(zp false [3,9] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z429,(zb 44 4 (by decide)),Z429,Z429⟩,⟨(R u56 Z1211 56),(zp true [14,19,62] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1990,(zp false [9,29] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z676,(zp true [19,35] [32] 0 1 (by decide)),Z676,Z676⟩,⟨Z1353,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [23,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u116 116) u128 128),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R u80 Z809 80),(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1415,(zp true [21,37,62] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z181,(zb 11 0 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),Z181⟩,⟨Z995,(zp true [7,35,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u95 Z1599 95),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk45.2.2.1.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z344,(zb 29 0 (by decide)),Z344,Z344⟩,⟨Z1125,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1858,(zp false [5,6] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R Z2574 u116 116),(R (R (zp false [5,27,51] [] 0 0 (by decide)) u92 92) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z495,(zb 53 5 (by decide)),Z495,Z495⟩,⟨Z1266,(zp true [14,38,59] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2043,(zp false [17,39] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2844 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u95 (zu 62 1 [60,54,30] (by decide)) 95),(zp false [23,24,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1433,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2241 107),(zp false [29,54] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 14 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1016,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1625,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z369,(zb 33 4 (by decide)),Z369,Z369⟩,⟨Z1142,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,9] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2652,(zp false [6,9,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 2 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1310,(zp true [19,25,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2062,(zp false [18,39] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [17,23,53] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 1 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u116 116),bk1.2.1.2.1.1⟩,⟨Z923,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨(R u95 Z1493 95),(zp true [25,31,59] [] 0 0 (by decide)),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [51,57] [40] 1 0 (by decide)) u116 116),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z263,(zb 20 1 (by decide)),Z263,Z263⟩,⟨Z1067,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1731,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z392,(zb 38 5 (by decide)),Z392,Z392⟩,⟨(R Z1169 u31 31),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1972,(zp false [6,54] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2731,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z596 80),(zp true [11,41] [32] 0 1 (by decide)),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1327,(zp true [19,38,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2093,(R (zp false [20,51] [46] 0 1 (by decide)) u116 116),Z2093,Z2093⟩,⟨Z2986,(zp false [17,29,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z158,(zb 5 2 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z158⟩,⟨Z959,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨Z1530,(zp true [26,31,59] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 25 2 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1102,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1784,(zp false [3,23] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z455,(zb 47 2 (by decide)),Z455,Z455⟩,⟨(R u56 Z1219 56),(zp true [14,21,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1994,(R (zp false [9,51] [40] 1 0 (by decide)) u116 116),Z1994,Z1994⟩,⟨(R u56 Z2795 56),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1357 u92 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,(zp false [23,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk107.2.2.1.2.2.1,(zp false [18,33,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z746 u16 16),(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1381 u31 31),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2203,(zp false [24,29] [46] 0 1 (by decide)),Z2203,Z2203⟩⟩,⟨⟨Z164,(zb 7 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z164⟩,⟨(R Z983 u87 87),(zp true [7,26,59] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1541 u62 62),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z310,(zb 26 4 (by decide)),Z310,Z310⟩,⟨Z1107,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,33] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z470,(zb 48 2 (by decide)),Z470,Z470⟩,⟨Z1239,(zp true [14,25,59] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2018,(zp false [17,18] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2827,(zp false [9,24,29] [] 0 0 (by decide)),Z2827,Z2827⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,bk109.2.2.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u80 Z820 80),(zp true [35,41] [32] 0 1 (by decide)),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1421,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1421,Z1421⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z187,(zb 11 5 (by decide)),Z187,Z187⟩,⟨Z1000,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1000,Z1000⟩,⟨(R u95 Z1608 95),(zp true [31,35,41] [] 0 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u92 92) u116 116),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R Z351 u87 87),(m.conC 5 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1131,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1131,Z1131⟩,⟨(R Z1884 u116 116),(zp false [5,20] [46] 0 1 (by decide)),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u116 116),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zb 57 2 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1279,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2050,(zp false [17,53] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),(zp false [23,29,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1466,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 17 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R (R Z1037 u92 92) u116 116),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R Z2482 u128 128),(zp false [5,6,17] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(zb 35 5 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1147,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1953,(zp false [6,20] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨bk49.2.1.2.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z565,(zp true [7,19] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1316,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨(R u56 Z2068 56),(zp false [18,54] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 0 4 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z930,(zp true [7,19,38] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u95 Z1504 95),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨bk107.2.2.1.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z276,(zb 22 3 (by decide)),Z276,Z276⟩,⟨(R Z1090 u87 87),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,(zp false [18] [40,46] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u80 Z397 80),(zb 41 4 (by decide)),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1204,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1204,Z1204⟩,⟨Z1982,(zp false [9,17] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2770,(zp false [6,39,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1340,(zp true [19,47,59] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨(R Z2101 u120 120),(zp false [23,24] [46] 0 1 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2994 u126 126),(zp false [17,53,57] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 59 0 [57,51,27] (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u80 Z751 80),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1386 u31 31),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨bk43.1.2.2.2.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z172,(zb 7 5 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),Z172⟩,⟨(R Z988 u87 87),(zp true [7,31,35] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1550,(zp true [28,31,35] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z322,(zb 27 3 (by decide)),Z322,Z322⟩,⟨Z1111,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z1833,(zp false [3,39] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z477,(zb 51 3 (by decide)),Z477,Z477⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2025,(zp false [17,23] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,bk109.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1425,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1425,Z1425⟩,⟨bk107.1.2.2.1.1,(zp false [29,33] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z191,(zb 13 3 (by decide)),Z191,Z191⟩,⟨Z1004,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨(R u95 Z1617 95),(zp true [31,38,47] [] 0 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z356,(zb 31 3 (by decide)),Z356,Z356⟩,⟨Z1135,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1135,Z1135⟩,⟨(R Z1888 u116 116),(zp false [5,29] [40] 1 0 (by decide)),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z512,(m.conC 8 (by decide)),Z512,Z512⟩,⟨Z1302,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨(R u56 Z2055 56),(zp false [18,20] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2853 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),(zp false [23,29,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z905,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1483,(zp true [25,26,28] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk43.2.1.1.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 18 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1041 u92 92) u116 116),(zp true [11,19,59] [] 0 0 (by decide)),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R u80 Z1665 80),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z383,(zb 37 3 (by decide)),Z383,Z383⟩,⟨Z1154,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1962,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1320,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1320,Z1320⟩,⟨Z2079,(zp false [20,24] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2962,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 11 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z934,(zp true [7,19,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1517,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨bk45.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z289,(zb 23 4 (by decide)),Z289,Z289⟩,⟨Z1095,(zp true [11,26,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1774,(zp false [3,5] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u116 116),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z406,(zb 42 3 (by decide)),Z406,Z406⟩,⟨(R u56 Z1208 56),(zp true [14,19,38] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1986,(zp false [9,24] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2783 u120 120),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1350,(zp true [19,59,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [23,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z2998 u126 126),(zp false [18,23,29] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128),(zp false [20,23,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u95 Z764 95),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1404 95),(zp true [21,37,41] [] 0 0 (by decide)),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk43.1.2.2.1.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨Z177,(zb 9 2 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u116 116),Z177⟩,⟨Z992,(zp true [7,35,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2328 109),(R (zp false [3,20,51] [] 0 0 (by decide)) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z330,(zb 28 2 (by decide)),Z330,Z330⟩,⟨Z1115,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1850,(zp false [3,54] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z485,(zb 53 1 (by decide)),Z485,Z485⟩,⟨Z1254,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2035,(zp false [17,29] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R u56 Z2841 56),(zp false [9,29,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u64 (zu 62 0 [63,60,54] (by decide)) 64),(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1430,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 14 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1008,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z1008,Z1008⟩,⟨(R u95 (R Z1622 u87 87) 95),(zp true [31,47,59] [] 0 0 (by decide)),(R u95 (R Z1622 u87 87) 95),(R u95 (R Z1622 u87 87) 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z363,(zb 33 1 (by decide)),Z363,Z363⟩,⟨Z1139,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1139,Z1139⟩,⟨bk109.1.1.2.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2645 56),(R (zp false [5,51,57] [] 0 0 (by decide)) u116 116),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1307,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [17,23,29] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨Z87,(zb 0 0 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z87⟩,⟨Z920,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z920,Z920⟩,⟨(R Z1489 u31 31),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z258,(zb 18 5 (by decide)),Z258,Z258⟩,⟨Z1063,(zp true [11,21,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z389,(zb 38 2 (by decide)),Z389,Z389⟩,⟨Z1161,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1966,(R (zp false [6,51] [40] 1 0 (by decide)) u116 116),Z1966,Z1966⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,26] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1324,(zp true [19,35,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2086,(zp false [20,33] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨(R Z2972 u62 62),(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z141,(zb 3 4 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z141⟩,⟨Z953,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z953,Z953⟩,⟨Z1524,(zp true [26,31,35] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk45.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z296,(zb 24 3 (by decide)),Z296,Z296⟩,⟨Z1099,(zp true [11,31,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1780,(zp false [3,17] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1215,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1215,Z1215⟩,⟨Z1991,(zp false [9,33] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2787,(zp false [9,20,23] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z688,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨(R Z1354 u92 92),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,51] [46] 0 1 (by decide)) u116 116),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.sepC 60 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨(R u80 Z810 80),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1416,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2225 43),(R (R (zp false [27,51] [40] 1 0 (by decide)) u92 92) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z183,(zb 11 1 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u116 116),Z183⟩,⟨Z996,(zp true [7,37,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u95 Z1601 95),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z347 u87 87),(zb 29 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1126,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z1862,(zp false [5,17] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2575,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z500,(m.conC 3 (by decide)),Z500,Z500⟩,⟨Z1273,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1273,Z1273⟩,⟨Z2044,(zp false [17,39] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u95 (zu 62 1 [58,54,30] (by decide)) 95),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1434,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1434,Z1434⟩,⟨Z2242,(zp false [29,54] [46] 0 1 (by decide)),Z2242,Z2242⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 14 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1018,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1636,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1636,Z1636⟩,⟨Z2435,(zp false [3,39,53] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z372,(zb 33 5 (by decide)),Z372,Z372⟩,⟨Z1143,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2681,(zp false [6,17,20] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 3 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1311,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨(R u56 Z2063 56),(R (zp false [18,51] [40] 1 0 (by decide)) u116 116),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2893,(zp false [17,23,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 0 2 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z924,(zp true [7,14,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u95 Z1494 95),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk107.2.1.2.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z267,(zb 20 2 (by decide)),Z267,Z267⟩,⟨Z1076,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1076,Z1076⟩,⟨Z1742,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,9,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u80 Z393 80),(zb 41 0 (by decide)),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1172 u31 31),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1973,(zp false [6,54] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨Z2734,(zp false [6,29,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z602 80),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1330,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2096 u120 120),(zp false [20,53] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2987,(zp false [17,39,53] [] 0 0 (by decide)),Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z159,(zb 5 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z159⟩,⟨Z960,(zp true [7,25,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1531,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨bk109.1.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 25 4 (by decide)),Z300,Z300⟩,⟨Z1103,(zp true [11,31,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,24] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z459,(zb 47 3 (by decide)),Z459,Z459⟩,⟨(R u56 Z1220 56),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1995,(zp false [9,53] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 Z2796 56),(zp false [9,23,29] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(zp false [23,57] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.1,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.sepC 59 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1382 u31 31),(zp true [21,26,59] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2204,(zp false [24,33] [40] 1 0 (by decide)),Z2204,Z2204⟩⟩,⟨⟨Z165,(zb 7 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z165⟩,⟨(R Z984 u87 87),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1542 u62 62),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z318,(zb 27 0 (by decide)),Z318,Z318⟩,⟨Z1108,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z471,(zb 48 4 (by decide)),Z471,Z471⟩,⟨Z1241,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1241,Z1241⟩,⟨Z2020,(zp false [17,20] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2830,(zp false [9,24,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,bk109.2.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u80 Z821 80),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1422,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z188,(zb 13 0 (by decide)),Z188,Z188⟩,⟨Z1001,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨(R u95 Z1610 95),(zp true [31,35,59] [] 0 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zb 31 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1132,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1885,(zp false [5,23] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.1.1.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z508 u78 78),(zb 57 3 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1281,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨Z2051,(zp false [17,54] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2850 56),(zp false [17,20,29] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(zp false [23,29,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z883,(zp true [7,11,19] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1471,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1471,Z1471⟩,⟨bk43.2.1.2.2.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 17 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1038 u116 116),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u95 Z1653 95),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,6,18] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z380,(zb 36 2 (by decide)),Z380,Z380⟩,⟨Z1149,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1149,Z1149⟩,⟨Z1955,(zp false [6,20] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨bk49.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z568,(zp true [7,31] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1317,(zp true [19,31,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u56 Z2069 56),(zp false [18,57] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 0 5 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z931,(zp true [7,19,47] [] 0 0 (by decide)),Z931,Z931⟩,⟨(R u95 Z1505 95),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨bk45.1.2.2.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z277,(zb 23 0 (by decide)),Z277,Z277⟩,⟨(R Z1091 u87 87),(zp true [11,26,28] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,(zp false [20] [40,46] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z398,(zb 41 5 (by decide)),Z398,Z398⟩,⟨(R u56 Z1205 56),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1983,(zp false [9,18] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2779,(zp false [6,53,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1341,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨Z2102,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2102,Z2102⟩,⟨(R Z2995 u126 126),(zp false [18,20,29] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 59 0 [63,51,27] (by decide)) 64),(zp false [20,23,33] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,⟨(R u95 Z1397 95),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk43.2.1.1.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z173,(zb 8 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),Z173⟩,⟨Z989,(zp true [7,31,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1556,(zp true [28,31,37] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z323,(zb 27 5 (by decide)),Z323,Z323⟩,⟨Z1112,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1837,(R (zp false [3,51] [40] 1 0 (by decide)) u116 116),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z478,(zb 51 4 (by decide)),Z478,Z478⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [14,31,35] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2028,(zp false [17,24] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),bk1.1.2.1.2.2.1⟩,⟨(R u80 (R Z825 u78 78) 80),(zp true [37,62] [32] 0 1 (by decide)),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1426,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1426,Z1426⟩,⟨bk107.2.1.1.1.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 13 4 (by decide)),Z192,Z192⟩,⟨Z1005,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u95 (R Z1619 u87 87) 95),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z357,(zb 31 4 (by decide)),Z357,Z357⟩,⟨Z1136,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1136,Z1136⟩,⟨(R Z1889 u116 116),(zp false [5,29] [46] 0 1 (by decide)),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,39,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1304,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1304,Z1304⟩,⟨Z2056,(zp false [18,20] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [17,20,54] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),(zp false [23,29,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z906,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z906,Z906⟩,⟨Z1484,(zp true [25,26,31] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk43.2.1.1.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z244,(zb 18 2 (by decide)),Z244,Z244⟩,⟨Z1042,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1678,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1678,Z1678⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u80 Z384 80),(zb 37 4 (by decide)),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1155,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1963,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1963,Z1963⟩,⟨bk113.2.2.1.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1321,(zp true [19,31,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2080,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2080,Z2080⟩,⟨(R Z2968 u62 62),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 6 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z936,(zp true [7,21,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1519,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u116 116),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z292,(zb 24 0 (by decide)),Z292,Z292⟩,⟨Z1096,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1775,(zp false [3,6] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1209,(zp true [14,19,47] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1988,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1988,Z1988⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [9,17,39] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1351,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [23,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (zp false [18,23,51] [] 0 0 (by decide)) u116 116),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) u116 116),(zp false [20,23,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u95 Z767 95),(zp true [31,35] [32] 0 1 (by decide)),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1410 u92 92),(zp true [21,37,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z178,(zb 9 3 (by decide)),(R (zp false [39,51,54] [] 0 0 (by decide)) u116 116),Z178⟩,⟨Z993,(zp true [7,35,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨Z2329,(zp false [3,20,53] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z333,(zb 28 3 (by decide)),Z333,Z333⟩,⟨Z1122,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1122,Z1122⟩,⟨Z1853,(zp false [3,54] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,24,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z488,(zb 53 2 (by decide)),Z488,Z488⟩,⟨Z1255,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨Z2038,(zp false [17,29] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [9,39,54] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1431,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1431,Z1431⟩,⟨bk107.1.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 14 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1009,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,33,51] [] 0 0 (by decide)) u116 116),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z365,(zb 33 2 (by decide)),Z365,Z365⟩,⟨Z1140,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1140,Z1140⟩,⟨bk109.1.1.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2646 56),(zp false [5,53,54] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 6 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1308,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1308,Z1308⟩,⟨Z2060,(zp false [18,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [17,23,39] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨Z88,(m.conC 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z88⟩,⟨Z921,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨(R Z1490 u31 31),(zp true [25,28,35] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [51,54] [40] 1 0 (by decide)) u116 116),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z261,(zb 19 3 (by decide)),Z261,Z261⟩,⟨Z1064,(zp true [11,21,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u49 Z2505 49),(zp false [5,9,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u80 Z390 80),(zb 38 3 (by decide)),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1164,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1967,(R (zp false [6,51] [46] 0 1 (by decide)) u116 116),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,31] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1325,(zp true [19,37,59] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2088,(zp false [20,39] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2975,(zp false [17,29,53] [] 0 0 (by decide)),Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z146,(zb 3 5 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z146⟩,⟨Z957,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z957,Z957⟩,⟨Z1525,(zp true [26,31,37] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 24 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1100,(zp true [11,31,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1781,(zp false [3,17] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(zp false [5,18,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 47 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1217 56),(zp true [14,21,28] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1992,(zp false [9,39] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2790 56),(zp false [9,20,29] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z689,(zp true [19,62] [32] 0 1 (by decide)),Z689,Z689⟩,⟨(R Z1355 u92 92),(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,(zp false [23,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u92 92) u116 116),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,bk45.2.2.2.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u80 Z811 80),(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1417,(zp true [21,41,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [27,51] [46] 0 1 (by decide)) u92 92) u116 116),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z184,(zb 11 2 (by decide)),(R (zp false [51,53,57] [] 0 0 (by decide)) u116 116),Z184⟩,⟨Z997,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨(R u95 Z1602 95),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk45.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z348,(zb 29 2 (by decide)),Z348,Z348⟩,⟨Z1127,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1863,(zp false [5,17] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z501,(m.conC 9 (by decide)),Z501,Z501⟩,⟨Z1275,(zp true [14,38,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2046,(R (zp false [17,51] [40] 1 0 (by decide)) u116 116),Z2046,Z2046⟩,⟨(R u56 Z2846 56),(zp false [17,18,29] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u92 92) u116 116),bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1435,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1435,Z1435⟩,⟨bk43.2.1.2.1.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 17 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1021,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R u64 Z1638 64),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2457 u16 16),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z374 u16 16),(zb 35 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1144,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1939,(zp false [6,17] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 4 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1312,(zp true [19,26,31] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u56 Z2065 56),(R (zp false [18,51] [46] 0 1 (by decide)) u116 116),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z926,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨(R u95 Z1495 95),(zp true [25,35,59] [] 0 0 (by decide)),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk107.2.1.2.2.1.2,(zp false [53,54] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z268,(zb 20 3 (by decide)),Z268,Z268⟩,⟨Z1077,(zp true [11,25,31] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1743,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1743,Z1743⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u116 116),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u80 Z394 80),(zb 41 1 (by decide)),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1173 u31 31),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1975,(zp false [6,57] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 Z2746 56),(zp false [6,29,54] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u80 Z609 80),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1333,(zp true [19,38,62] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨(R Z2098 u120 120),(zp false [20,54] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2988,(zp false [17,39,54] [] 0 0 (by decide)),Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z160,(zb 5 5 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z160⟩,⟨Z970,(zp true [7,25,35] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1533,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1533,Z1533⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z306,(zb 26 0 (by decide)),Z306,Z306⟩,⟨Z1104,(zp true [11,35,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z460,(m.conC 10 (by decide)),Z460,Z460⟩,⟨(R u56 Z1221 56),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1996,(zp false [9,54] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2797 56),(zp false [9,23,39] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1360,(zp true [21,25,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2178,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
