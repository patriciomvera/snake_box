import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s13751 : Store4 := (N (N (N (N (L 5637 63796915 17074703681704 23123220496) (L 18422728758276 50690737 32407659185 34140126266) (L 41760403 59089615 17418838718652 16795511613520) (L 31317117577 24202299619408 219457 31317117577)) (N (L 18098693 10915272581735446 12814822679300140 25807585296) (L 14177456430730 27560457 65399509 34154282096) (L 7824008685366414 8600133718083732 222127 49374258) (L 6051088909 124645 214359 6051088909)) (N (L 37556871 25684698795 32409243343 32256352296) (L 23794622093 62241489 50497645684 28369829950) (L 20217226874374 63069 220441 20217226874374) (L 31859237549 61196965 207213 31859237549)) (N (L 71179 17062723127 15195230801 129148) (L 18977855382532 6020685853485730830 66975467 13078212148236) (L 14103628297 32815701 197931 14103628297) (L 15179469329 64872167 221561 15179469329))) (N (N (L 71301 49637013 29152811 25807585296) (L 73231 22278554290692 16593130201264 33873262656) (L 49100427 63292113 13449173378055230 8174203796737060) (L 61166217 47270116432 202053 61166217)) (N (L 43324037 8668436843023510 32408717997 8742236311314448) (L 6581132813 22553968020488 126583 23129511976) (L 30249665169 12041176790633494 206093 60913768) (L 14642600485 32542149860 211297 14642600485)) (N (L 52240007 50690747 17487022118118 24472742956) (L 23798817423 62229133 65399529 96351) (L 30914203270 63003 218399 30914203270) (L 31859235469 64342693 211313 31859235469)) (N (L 11279883 34276212383 12955629021863984 27696602166) (L 41758355 8389164252632262 8954181570909370 13078214245396) (L 22726658697 113365 208171 22726658697) (L 10703752284622864 60657319 212349 10703752284622864))) (N (N (L 3412485 125629 62248619 32250060816) (L 21378702987 60661447 16808995413 33876932686) (L 10069198377858070 43603 17557083503806 23665860646) (L 31455795371 15491736383648 216393 31455795371)) (N (L 43330181 127681 8882986311862444 25811255326) (L 6581131785 120523 33353271 25817546806) (L 30115185296 111255 208143 31193092176) (L 23801976461 30726757 218465 23801976461)) (N (L 8713 66421437 17486886587598 93238) (L 28089588361 16245766850700 32831035 8174062599686152) (L 6587436581 113307 202021 6587436581) (L 8316454742345868 27577895 218023 8316454742345868)) (N (L 40705675 34275683999 32409246417 33870641206) (L 48049799 107089 26130210416732 44646442) (L 31319216807 48719 208177 31319216807) (L 13217941246096 31773225 210303 13217941246096))) (N (N (L 5511685 93751 65918635 22586347536) (L 27824823947 18647561 34022484709 34146942036) (L 25677872783 15725791765 201987 23936918576) (L 88621 54887 216399 88621)) (N (L 10228231 25685227179 12885191691914318 33864349726) (L 9575653213215752 62232261 66973415 32262643776) (L 20079520532996 59093717 206101 20079520532996) (L 31855040141 26511909 202089 31855040141)) (N (L 11564235426948 8740697655 15195757105 108628) (L 7330463521249416 14919441935 66451187 23657996296) (L 14105727527 128667 200999 14105727527) (L 15183667757 62771943 214393 15183667757)) (N (L 72205 83919422 32409232049 28502960186) (L 79387 15187877393 17419646130396 31187877992) (L 23800924809 114383 214327 23800924809) (L 8457467242565776 8742248285587624 219519 8457467242565776)))) (N (N (N (L 5639 96947 29153899 73744) (L 18422729546244 50690721 16593399697616 27699223616) (L 41760395 63283919 13449173917031518 16798732839016) (L 46486153 24202299619408 220481 46486153)) (N (L 18106885 10915272581729302 12815647313020972 28491950096) (L 14177456430726 27566601 66448101 33887942776) (L 25946308241 60999 198925 49903678) (L 14641550885 120551 218455 14641550885)) (N (L 39654023 33737762475 34288819919 33330098216) (L 21647138441 62235277 50497645672 114336) (L 10351222039006726 42571 210207 10351222039006726) (L 31856089741 62245573 209261 31856089741)) (N (L 3938827 17062723103 15195230769 130174) (L 55913093 6020685853350202382 66975419 23659044876) (L 14105727497 59095765 199979 14105727497) (L 15183667729 62770887 199555 15183667729))) (N (N (L 75397 64322227 62773995 27686640656) (L 10611335695 55937669 30729779 34141699136) (L 12803069781130 59089553 6885977045520137278 8174890991509540) (L 8174891678910600 30255981217 206149 8174891678910600)) (N (L 51712645 98999 66446061 23126890526) (L 10876100109 22553968019464 33354359 25813876776) (L 25812090000 111315 208141 61962348) (L 14642600461 117349 213345 14642600461)) (N (L 43855495 49641133 16524813913294 32257400876) (L 28093784719 62241421 65393369 114364) (L 15829951401606 6237280849675981850 220447 15829951401606) (L 8316454742348964 60132005 213361 8316454742348964)) (N (L 19668491 25684700831 12955629020815408 28501911606) (L 48049811 7825252091006094 129661 49358868) (L 31317118629 66435797 198961 31317118629) (L 32392960681 119401 213919 32392960681))) (N (N (L 5509637 84629 65920747 33323806736) (L 27821153931 54365831 34022484723 34145369166) (L 10069198377858062 109267 17556546632894 49368102) (L 31452124810 15491736379552 221513 31452124810)) (N (L 51726981 127657 122479 27690310686) (L 10876099081 104075 66974455 32260022326) (L 20072003291652 126663 211217 32803711056) (L 31856089771 28625477 220075 31856089771)) (N (L 21001 66419373 123505 95290) (L 23798817417 16247379039372 33355379 6203875186985992) (L 5513169417 128735 207141 5513169417) (L 90673 29150759 203659 90673)) (N (L 44899979 98881 32409246385 34139077686) (L 73411604 25469519 26130210412636 46219312) (L 44387977 65119 199987 44387977) (L 16516476129424 6489413298765219880 211867 16516476129424))) (N (N (L 9705989 8470160935 61707947 8455813530144784) (L 27824823943 21270025 34022484693 33344778336) (L 7824008820896918 11970670339859524 203659 49373232) (L 6588487205 24342023425124 212309 6588487205)) (N (L 10231303 25416263339 34288819947 34132786206) (L 9575653213214728 53316237 66973367 33336389696) (L 15691170269828 65385173 214297 15691170269828) (L 23801973389 62247653 199021 23801973389)) (N (L 22584560772 8740697631 15195755089 114784) (L 7330465535302792 6020685853485732934 66451179 49352712) (L 14103629321 8811378329097370 202023 14103629321) (L 15179471377 64869095 215971 15179471377)) (N (L 9432437527680004 42966744112 32408720081 30113579066) (L 8140307 29672017 17419646130364 96416) (L 31319216805 130783 209815 31319216805) (L 21035958691346 16524007557288 221567 21035958691346)))) (N (N (N (L 17732043541508 91813 32299627 24465402896) (L 45425293 50684577 16593399685296 32262643776) (L 49102491 54894225 13449173917023294 60899432) (L 61170345 47270116444 222127 61170345)) (N (L 37032581 48064167 63298283 32250060816) (L 74257 22553968020548 66448085 34156379256) (L 30241275537 36375 199949 51476548) (L 14641550861 124647 210267 14641550861)) (N (L 43848327 8809175004832922 34288293583 34135407656) (L 23794622089 62241477 50497644648 96339) (L 24471752326 63051 215327 24471752326) (L 31859235493 62245541 197999 31859235493)) (N (L 11278859 17062196791 15195218481 25012237366) (L 15895 32132931215 65922747 49354764) (L 23800925861 115421 203051 23800925861) (L 10700453749739536 62770855 201607 10700453749739536))) (N (N (L 71303 96933 65919723 28491950096) (L 9501844199707654 30657317508 8813030826419378 32266313806) (L 81439 63283857 17557085609182 49367076) (L 20486200251914 15491736383696 211273 20486200251914)) (N (L 43326085 93865 63298221 80926) (L 6581132809 104011 31780407 24472742956) (L 30115185310 111303 197903 62486638) (L 14641547789 28627557 215393 14641547789)) (N (L 52252295 66419387 17487022118094 33331146796) (L 28097979023 16247379039428 128635 5851894024521736) (L 30917873286 113355 198949 30917873286) (L 8315629705185420 118375 215409 8315629705185420)) (N (L 37558923 34275686071 12955628752379952 32260022326) (L 41758343 8389164252632206 16809519725 13078754262052) (L 46486183 129757 201009 46486183) (L 32392960657 31777385 215421 32392960657))) (N (N (L 9703941 125605 62772939 33860679696) (L 21378702983 30924181126 65399539 32267886676) (L 10069198377856014 124627 8989227831901374 23666909226) (L 16105367230090 52837 210255 16105367230090)) (N (L 69127 95803 17075330639 32253730846) (L 10884489741 61710027 66973427 33333768246) (L 10280714513697284 126615 215313 10280714513697284) (L 23264578189 28625445 221537 23264578189)) (N (L 11564235426948 17343127581868 15195757161 98368) (L 28097979017 16247379036300 33355323 8174200038640648) (L 14103629349 128723 208165 14103629349) (L 8737020457 31247911 211321 8737020457)) (N (L 44906123 42966744112 32409244369 25818595386) (L 73411592 29663823 34023004861 13080633310258) (L 31317118601 48671 202035 31317118601) (L 16518490708112 32407669417 215423 16518490708112))) (N (N (L 18094597 7395364375 121453 8737288508952592) (L 10877042234502 27566661 66450165 33348972656) (L 7824008820896910 8600134121530564 207763 25547537456) (L 6588487181 118501 218453 6588487181)) (N (L 10235399 33738290867 32409245391 86056) (L 19499129481 62235333 127609 34141699136) (L 20210784423430 65389273 217369 20210784423430) (L 31856089765 64344805 200045 31856089765)) (N (L 22586397318 17062723131 15195755057 122992) (L 13380115 6020121941324106766 66451131 27952979976) (L 6587435529 25475669 207143 6587435529) (L 8737018385 61198023 217465 8737018385)) (N (L 18418970661892 42966744112 32408720049 32261070906) (L 8140299 25469457 17419646122172 13494560786494) (L 44386953 114335 211265 44386953) (L 21043475932690 17073763371176 21244165136 21043475932690)))) (N (N (N (L 69253 125619 28628523 25002275856) (L 11839114384516 100933 16593398636720 33336389696) (L 49100435 32405562063 13449173914926142 6203878945082404) (L 31319216777 24202299619408 198981 31319216777)) (N (L 39129733 50163367 63298277 8459661820870672) (L 2285640201 22550744172552 8883537143515348 34157427836) (L 30249665183 60951 203021 54622288) (L 6588484109 124651 207763 6588484109)) (N (L 43851399 8809174868251802 34288291535 88108) (L 28089589385 58034829 33484559065 108220) (L 30917873831 38427 217375 30917873831) (L 31855037069 64342725 209263 31855037069)) (N (L 7085579 25954186911 15194169905 25817546806) (L 28183 32132402831 65918651 49355790) (L 44388005 66437853 207147 44388005) (L 10703754299201576 64868007 211325 10703754299201576))) (N (N (L 19632032900 96917 62248651 30102568976) (L 9505142734590982 40519 125557 33340059726) (L 10069194215795726 16522794081424 17557085600958 8174891259944998) (L 20492642702858 7931769028452512 214345 20492642702858)) (N (L 51714693 127671 66443949 25005945886) (L 10884489743 106187 31254071 34136456236) (L 15418974878864 126681 206095 64059508) (L 23801976485 27576869 217441 23801976485)) (N (L 70153 50690733 17487022116046 34136456236) (L 23794621065 15146255222924 33356411 6203737748031496) (L 86569 128733 199973 86569) (L 8316454338906252 29151847 216433 8316454338906252)) (N (L 44898955 34275686047 32409246441 33333768246) (L 48053911 8389164117101710 13378667733375068 43073572) (L 23800925833 49759 207153 23800925833) (L 32397157009 29676073 219517 32397157009))) (N (N (L 18092549 49629845 62772907 34129116176) (L 27824824975 27561541 66448115 33341632596) (L 21650814607 109141 197891 49370154) (L 31455794826 54885 215375 31455794826)) (N (L 3936775 8471209515 12886153900119142 33327476766) (L 10884489737 54367883 64874167 32261070906) (L 20079519484420 8670640303869078 198933 20079519484420) (L 31855040165 30722629 197987 31855040165)) (N (L 19363335300 97855 15195757137 105550) (L 28097987217 106063 66976507 8174887233413128) (L 6587436553 128715 197927 6587436553) (L 8737020433 27037223 213369 8737020433)) (N (L 53302923 42966744112 32409244337 27697650746) (L 73410568 21274129 34019326653 46743602) (L 46486181 115423 207155 46486181) (L 16518490706064 17074703682788 217471 16518490706064))) (N (N (L 9710085 8470154775 16806894125 7259819748120592) (L 14175577117830 21269001 65399525 33885845616) (L 7824008820894862 8600134121530516 209815 31184703536) (L 14642600491 120549 210263 14642600491)) (N (L 18632199 33738290859 34288819943 24471694376) (L 21647138445 54889101 25854794590312 34154282096) (L 20217230544935 47691 218393 20217230544935) (L 25413638797 61196997 203117 25413638797)) (N (L 22586397316 8740695583 15195742769 127096) (L 76309 6020685853485732878 66975475 32784836616) (L 14105727525 32817757 208167 14105727525) (L 15183667753 61197991 219513 15183667753)) (N (L 18422729546250 83919408 32408707761 33334816826) (L 15482395 29663761 17419644025020 15970877886544) (L 61166245 115297 215361 61166245) (L 49114803 17074703682728 22586347536 49114803)))))
set_option maxRecDepth 524288 in
private def p13751 : Prog := (q (q (q (packedGroup 6 0x3df4b4f1dc8f152d2c2ae3684b470ad8e9d089c6ea08947131b7871118dc62218d4a0b1b98a09087c6ea087422b1ba8229283c6e62834a071b98a05285c6e628545c71b885c5170c6e217045b71b885b516fc6e216f4a332d98a31002cba60024a9f2f28a9d194cbb61944b432ed8bb11a5cbe61a54af72bd8b8d297cb4e29747372f1873528bcbc628b4a832f18b89296cbc629647372db87351a5cb4a1a546532d0865128ccb46194400b28c80091c0c6de1c047071b78705284c6e628446f71bd8f35246c6f63cb40430108a811c9c6f639e462b18a89191c8c6ee1c9471b1bb8721190c6ee1c646271898641175c6f217545db1bc85d9174c6f217445df1bc85dd28ac6f628a4a1b1bd8a19288c6f6288423f1be823d08dc6fa08d423b1be8239287c6f62874a271bd8a253ecc4d63ec45ab0d785a9090c6fa09045bb087868e16e4ff715785a53fcc04a02a4f3725c8f352e8c9ae3c246d71bb86d5251c7821fd470b1b789461c24b232e886462c8855104ac12204a801d3fbc6de1c24feb25689812f4cbd22784fe707a8efe261497f2eb897d088c6ea0884fe306f81ed26dc1be3ce49b326d89b21d44b1f2ed8b1d3f3c4ea2d8cfb607a4a7707381e9251cb622d68b662ed80a61f88bbe29d8fce07a492f24b894621d4fab1b989aa3ea4be32f986e62f88a093f7c6ee3cb40bb1b784ba02e4aeb2e98ae93f6c9aa1b984ca2588a093f5c95a2614f0b1be84e23c24fd31b38fbd2a4c6ea2a44fcf19389853f2c51e154463f19d863d3dec6ea3de4fc707281e5088c1ca08844db1bd84d93f0c80229e4b3b2d98b392cacbe62ca4fbf26e849a24e89f93eec04a0434fb73dc8afd18fc62618f4f3f2c184fd3c9c4c213c4b9f2e88b9d24dc6da21589f118fc93618f4bd71ba8f252f4cbd62f44f2312d81ca13c8f223cf4f4b1b98f493ecc6fa077820a0904faf1f685513e7c55e1ad4bd72f58bad3e0cf8225f4f4f1bd8f9d3c3c6fa3d344db1368f0d3eac95612e8f492a4ca920884fa717281413c7cf1e13d4f332cd8bad2cfc6de1af8f312c2cbe62cf865125ac96a25c87512c1cb0a2c14fa32fb8b332e88b313e7c9ae2874f9b02881e93e5c6de25689aa1328a0a3d787093e4c4b213c4e6f1be84de39b4f8f1f689851c0c5f61c04f8b18a86b53e1c7be1fd4f8319185511b5c6ca1848719133c6fa1338e6d18fc6d618f4f7f2c08b662d887093b7c6263b74f7b1c281ca2da82222a5cb0a2a54af32ed8af13ddcb5a3dccbb629d4f273c982213d1c4c23d18f513c7cf1e2f84f6f1bd84d208d86b22874f6327089be1d44a932a48f6213d4f6b18986d218f4f3b189863d1c3c6be1b78afa2d48bce13d870e23289e52dec776218463b189863902fcb662d840bb3d98709003c0ba00380bd24fc7b21dd8b7924ac92a24f875121fc9a2278487721d887e1d44a871b9870a2d48be62a18be23ce4f6713c8b623d8cb662c04f5f2d48f5b2f98be13d5c9ba1b6885627f4f531b989621308a093d3c4d60778e6d3d2ca0a3d1cbe22f98f1b2be84f139fc6ea1af8e7e3c64f432f58bd13cfc6ea12d81fe0884f3b088864e2824f371ec8a193ccc9e239fc70a24cce7e2f4492724989321d44f2f1b387213cacb622d98bbd3c9c4f23c8ca863c7cbe62be4f1b26789e11c7c6ee1c74f1701182691f4c0de3aa47cf1f487ce19b4f1320b88913c3c9c63c2c9762874f071d18f0302282913bfcbbe29fcb6629f47f31dd87f11fec77e1fe4efb060810d3bdc82203783720ca4d57354849e3554ef31f288913bbc8220c84eeb20480d13b9c7be0b88a3d3a4c65a1978e913b8c7b222440d3034831d3b7c6c618f4edb03983252c5cb4e2c54ed71738a99163c58e1ad4ed31ed87513b3c0ca0404b87031815203d4b7b23787f52dccba62dc420f084820e0074a4b2f28a492adcaca14a8ea51d3c74e2244a2f28b80092abc78a2184a831db8632144457316285721ad4a4307a8a032908a8127dc9f61a78a01207c81e2de4a3f023829128dca4a207cbca2b647c728f8b85173cbc62ab452b28d8ab5024c09217387c614a481b206881e1ad4ad72ab8bc62b54ecb032833a0c64ac72ac8bca2b145ab0b28eca09d873a1cf85a93b2c00e00482921d183253b1c8220c943f706e83f53b0cac22914a7301987961464a3b28e8a712b0cbc62b04ae72ac8bca2b945ab0a4801a0c945a316a869a1684ebf0408ebb2e08a532d38a512c4cba62c44eb7019879609d4eb32df8aa32e98aa13abc0e63aac82e0c9471f1b186721c74ea701d82813a8cbe62a141471df87ed050c14200681453a7c0723a6c7a20a04e972ec8bb62bf4e931bb871628686ae17448032e88b211ffc8021ce87fd368c2b20a88da13a3c6ee180855e1754e8b03783620434e8720b889520ac9ce2728751081c206007482720a88261ad4e832d58b372f58b3539fcbd62d54e7b2718a2139dc55e166489f20b832d226c89e1d1889939cc77a1fb4e6f082823539ac6de1ae8709) (q (packedGroup 6 0x24881ca1ba84462c88c09111c1ca11143a7306883633541b719981ca185869a06d86c2248897a1f68b8e2628bbe29f81ea14f863906dc1ca33587da12f8e923a08baa2f0809e3a88b0608a84fa04483a606d469b25e845a1f887fe32c8922381842237c466707286ea34a8922199845a2c88cd9199c7e2320898a029902d18ece021de8dfd155c71e1858a7a07285e2155460f3c88ca5155c55630145d318e8886183869a1a785d21998a1918dcb3a1568635403c7da14786222874feb1af8fed3cfcf3e2f04a7b07285e230886020288a7a3464fe73f98af30f18af13f9c7da2d0854a1918f8d381c97a1ff87e23814eff14a8a4d3b7c3c613f4e931f68fd52c8c53240c4af32bf84fd299c6723b741732998171152cb422c7898a40385492b9cafe13e4a7b045851e16e81e91fbcfe62c88a7918ec88618390563a48641155c556111850e2478639111c0a21f681ea3bf89890cdc33638644431dd87ed079cb423dc8af23f58fea07981ea110844624581ba0fe8ae62d150bf0ea84fd409c922278405b0bc80591d0c73e1d089d10cac8220ca4f1b02080a9016c7920dd8059289c97628949df26889de177c6ea409452714985dd367c3363774c370288c352f8c4c6088cf1a3a88f5a0884a9325584c613e8a922be86922f842231318a0a1a482211f8c7e23674ff30208ff12e3cb8e262502707f902541cc4ba12c8ce53acc35a3ac50130ac9071402c1aa42f4f6f0ce8881387c99e3d44e171b29011384c1de4024daf0d98eed36ac24e3db4be71b38be52e7c9aa12e8a092d7c86a1a28a0d2a1c99e1318a8527dc70217d8b5e2e788d924ec51e16d46c724e89f518ec6721b18639366c6ca1c64b4b0bc8275175cd9a1758b4a38482ba36a45d73668dae38582a6387456f0bd8d85049c12615b85d5234c3b620f88d10dcc0de0dc4ad701d8ad5361c782016c05a09d428f1ef828d1becd8613986f9432c7820c0805209d50c7296811d430c42a27e50bf0c389020fc42971f28295429d0a609c440710184513f9c1ca3f950bb1f2828d122c40a12250b720188410a2c08a0a250b302290af1ef8291099caa209950ab3b5908d1bec6ee1be8259429c7ba03d50a301c9089427c2de426c08a1f282910a1c0720a15097204831d424c16e0f4508f01d908b1e982813a6c0763a65087039889d420c7ca28f426700d826541fc02a09a507b20883663b64eb31da90763ac884141dc03609a507301d87a22b5c3d22b5828141bc72a1cc8841220c0ca0c7408702180b5148c88214885d126cc6da26c506b1df8056146506702382991c1c5f61c14da71808895367c7da3204d9b36782be0ac82c63664d9f36782c20aa8da5383d06638d4d9f3838d9d419ce1a0d38dc902dc04e02d41af06b8df5103c40e39040e308b80e204e446f11b8e2d404c6021904fc320b8321383c2b63834f771f2901104ac4d204a4a6f17e80a21c48f7629d429b0a689721f28a2907ec026088822a07e81f601b8a6e070423b2d08f7208e49b71a185b5155c7da02881ea3f0855525ac6721b1871908ec23a3fa468b1a285b508fcb423e3423b26d81e5081c5061c641d30c9882e208890904ac1d204a81d208f823a076820508dc96a2894203036813d074c2020748235418c6da21789fd400c6ca4184f6f1a8871a28cc65e1988f6d287ca3226146a31a8869e13490021348a1d414c6ca414506318587211eecaa229347b71ee87b619b50470cd8b4d1c1d0461c1505f2d08f72261864e079505b0048325415c60e1c843730dc8ec5414c6121c8504f1f18841412c85639d50472f88b51410c922260503f00480ad40ecf422784b0f1cd8b0d2abc8222ab4f2b03783252e9cba63ca8e6918dc636143859d40dc6ba1c150332488e7920dc0a21f68e8103bc83603b832540bcbbe40aca7e07a421f045821e16f49df2f389dd409c9a21a54a3328c8bbd408c6522fa501f036810d406c78e146501714687861695013023829939dc60639d41e32c78b42078421f1a3821d403c50e2478639402c4e208d4bf31b981ce2588a322fc8a05401c5b63e88a0516ecf7216e500319a82353ffc51e04585ba3fecb1e1544da32478626143854f368854d3ebc05602b4f8302080ad3dfc4de3d7c9c628749b326c86b53cdc64e2604f33015804a1684f2f166805e146487b1a28a05075c672075456b15a887a1744f172678e9f2558a053a0ca763bf8fd52a2c20a090494f012859d1dec77a39c874a25345bb2a28b2e16e4e7b29d8efe3fa4da319281e9282c95628249b724789b5078c9221f68f81007c1e20074be719e86412f2c6ba2488e6a3a0863527ac9ea1ad4bc73d78fed2edc51e3eb4bb3255899e2824b8f3cc86352cdc55e1744533256862224886c23fa8baa2eb8b0a2cd853218d4b8b2d08b8a2e3850e247862529bca2e29b4ba72488fe92e3c7da2624b8b2c78b421f6854a19189852dbc9ae2864b672a98a5204141d71b18641007c1d600745bb1b885b91b7c6de) (packedGroup 6 0x15888a12c8c61a21689e241a891108dc4e208d8f090e6cb220e645bf38383720cd448b0ff89c616f43170c5841a12246df13084f23d186821b74da33688e6d2fccf663fa468740186862fc47df02987dd3c7c6ca17d42c336d8e1a0b08e513c6ce360cec33a38b433738b833638d4f030bf8d853b8d05a09d4ddf24287b22444b2306c9086242433b0ce8dc9217c8162378ee11d3c05e2c8474b3778fdd04fc08202a813d18ac74a1d345031408df5100c40218a45c721785c52f4c95608a423f255823e2cb484f1b0899e25589222f490411adc4f60c8c84e2c042130c980ee0c882121ad454f2c78f721534efb02085ca0638ed13b5c8aa42d4ed3039813d3a8c75e0b082690c7c0ca0a983420c749c31b685a5080c18208049bf1b48ff521dc7820bd87f511bc46e391423726f89c221d82353a7c4b20e9446f11b8e413a6c6021578f2e3fd4e83058810528dca360f44a2f0ac8e990b3c07628b421f0b3821d1f2c2b23bf8e9909fc7a609f469b1f2869a28f4e771dd88f61fd4abb0b790b122bc15622b471f1e9908e1c78871297caba297811d2b1c73a1cf889125bc53a393425f1b3825d0c7c8124288ac60c748af01d80c622b47b725b8ed10fac3820fa46c72c18edd192c0361ed412b0918129069c1a6192434f0d386c5144c772144433f0cf8ad12abc36e2ab4a632058a61275c3120034027275802515bc37615b4e1f28f87463b645130118511381c2ea3c04e03012901d37fc04a03781a20434df31da8269366cd9a1874def21f8d01378c76a41f472b09a872a3a946cf1b382561c8429b2ca8f5a0a64ddf1978b6d368c66a3df4b2f2cb8bea0a64baf2568bad1f7c7de3f24baf0738b091c0c0be1c0497f248897d06fc6d206f455b07385592afce2e38d833e39549e3186810a2af497f2788f4225f49ef1388f0a07789ed22cc67a1b546ab22c892d183d042248860e2eb46a71aa86a619b4af70728af522bc80622b4bbf2068b792eec35e2a34a7f2038f6d246cfda35741e70798afd200cfb63e6468b1268f55110c9ae110429b14785ea21a868a3a7422b02887da17f8f8e2ee8bbe2008a7e0a6411717c8115089cf5a2ca886a17c8919045c4c621a822a0458225367cf1e2834d733b5907d289c4e228945bb04585ee14781ca16e8f992bdc0a23ff4ae70ba90b127fc6da412444f07382432b98f99024c092090421f11390b905cc116087817127cc9fe10889f124ec5ea24e4a631dd88de21848af22b87a616c811e21c8af62984a9737d841a2a58ddd2d2c2e23e140db0368ef92a5c3463784a8f0148b491fbc1ca1f685fe02887ee3e641e725681e513ec0a217f87da13e8afe2c78f720a6c29a3e6423b073823908aca962fd8a8e2cc811621a8229170c51e17b85c1259c9663d7484b2508849336c9663df4c833f88da12a4c1ca2a44ae73dc8ae5226c5ca2264a1b1e988122864c4b1738ac23a987320344c430c287f5306c80e03281022f2cec20c747b70d6876a42946771b286410c1c7b614686761ff404f01383062f1c18a3c64bc31da835a41d4ba72138bdd2e7c6de13d45bf11685bd026c09a0a44b8f1af86de3e44b8b2f18b9d2d7c9563d245bf16f897642084512adcab60344b3b1ef8a3d2c8c77e1464ad320380d12afc85a168426f42a826d2a1c7a60a88ad529ec36e43240ab006801202a4a3b22c90b528ac8ae42d499726587fd287cabe2b48a1b0a080060c749ef1ac824127acdb60f0c54239243bb27a83ba0f08d7127acc4a0ef8c41050cf761f2814222688963c2873e3d8431b0c68ac609f487b27b89e9192c30602a429b1928551076c29a41981da090483300682911b1c2be41d469320c8321171c4a61b145bf25d8a2908ac5c216f864621e422708a8226192864e1a386921718fa22854483120889d284c4c23c78e1d27dc8223b649e73e58d59087cb2a3a8821d1bcc6be1bc498b05e8ff114cc1ce14c49331af8a85177c5de167492f26789e5246ca121918b5d213c0be3fa45271578525212c6763da45db15785d920acfea24c89e51bcc9a220f89e5181c55e18185a517dc6f23e745231bc855e181852239d884e212882906fc7da1c485f62d681be2e2421f045821e19285c1236c83e0ed88d9221c6f2148882b1d4882a3e246f71f689f519fc86a341462726b863a24b8a19145c51618944431bd844239c89f116dc67e16d48372568ca11c4c5f61c4471f2bd8abd12dc4b61318d011bacd9e378469f246865e3d3469b1168f75199c2ae428463b26b8935183c9a21b09039182c41e1088f39177c786218455b2568a1d07ec6be3de41eb177855a16941c3405859d009c02633041b71b0892221f402706d8cb60098fea2d68b523a88ca20728f7207a8fc612f8ba607e40271838f2207284320ff860a3fa8b5a2d08f723f181ea0098dee06e83f62bb8a3a07089222f28542262460b06d8cb5155c55e18285a5111c75e09c41bf06f905d0e9c3c613d41b7414855619981b61a683a6))) (q (packedGroup 6 0xb8e4e3af8db638d80ce00780660cc802e393811a37280220ce816e3628d921f5806e38980720ab80d639688de2988eae37381b203180fa2938a4614a8a5a01f827a047855a17a85e63148be631340d70468dca008816e1998ab229280fa0308ec501bc8221e282d63b8402f0cc857a1618e4a372833a00b816220880d639688e23ab8dce01b80c603e8a46296854239487b204785ae22540d72088586372816215e8e4a00b85821508e5223d8b7a0358e261998ab229280fa030832a26e89fa0bf89921ff40d72088b7a1ef82d61fc88323ef8329019c01e0338db638d80663938ebe033801e38d8db601980d63728022393816e0418a4e14a8a462b0815a0998e2e22087320a18e2601c82ae0a042870b5893d099c01e033836e323415b3728e5a3e88e5a38d8db6393816e0db89f637381b217685b230f40d736d8066035411b1648f8d019c57a1618e4a372802e05881062938a46294852a2b08ade1508e520198e2601c82ae1998e5a0468e2e22087320a040671ef82d639d401f0338db638d8e560568dca008835605881062938a462958a5214a8ac21f18ade29f8e2e0998e4e16882ba3af8dca0d58022058810629587c62918a4e14a8a522b78ac229f8e2e0998e4e232906e3638d8a3648d961f5801e38982ae0a1853629c855a0bf84262128c85007c79620b87b21d480660b5828e20c801e1ed832e02687fa26384010aece4e3958e5a28a876210a8e5d099c3560998e5a058811a39488c60b183d1046ca5a058802223a87b23da8dce01b80c60ae8e260ab827a0b383ca04681ce07d84be2f542bb1ec87820b587f5099ca3a1998e021d987623898e523928e5e1ef82d601987fa2509019056c0ce056833236d82663938f023af426715f8265056cc8e38d8db60568e4e05b810a301415b0568e55099cf023c9415b15f8e4a36d8fde0338e3636d815a39680ce1ec88ea1e082fe1fd415b15f8e4a1d98a3a2dd85ce2b086661508e2639487be0b58d860da8e2e0cf8fc5033cdb638d8e1a00a82ba033815a3728e0e05881060998a4d056c586035c5921eb40cf36d8e3638682ba00a8e560d48df22a98a520338e8237240cf38d8e56386835236d802a0ae8df22a78ada0338e4e2329091033ce5636d80ce3868e360d48c8d033ce363958e1a1da835200a82ba37c8aaa1f18a3a3968aa62c5857e392854239487b23ff85120e5810a20b8f6a373815a01b80ce3698c1d033caaa1f18a3a39687b23ff862e1788d8a36486fe1ae90361878b5216b900603580ce1a5899a202906221189da397892a1de50074318a993ffc8a623a88422018e590bec2fa09d4ffb2938aa23e74ff714e8e49251c54639348b727d83391c7c8ea25140ab3938dce39688b616c88121c7829e02a471f1c78e260b780a93fcd0462a685ce2b08a1a3ba8e2637382ea2624fe301281a202c4fdf1508e513afc5463944033032880e375884200c8ebd3f3c78a0de8a8d3f2c35e3ab4fc728f8dcd297c0c628b80762974fb706380b13e9c53a3944fa338b80ca4254f9f386877200e82713e5c2d242649471ec83022514ebb0418eba28a4f7703280c63dd8e2d3e4c5b23464f8f14f8e493e2caa21114f8736d8e1a0b082a61dd8b4a3894f7b0288bfd30dce5a3be8dcd1ebce4a14f8e4d12dc0a230840f7031814e03d43bb0ee800e36d8c360f184b50eec4e60ee407f1eb807e0a04f7741e8dcd3dac5ca3a14f574048e2519fc67e34544cb132907234084c233244cb33a8d161328ccd12cccaa32984b23284f4b32a8f3f32984ba33142430908ca130cccaa0f18c0512dc0a630c422312d8f22340822233f4f2727a8e513b5cc6a1f68c6d3a8cd3a21a8d1d399d09e38944b712d8ca9368cd0e2488cb125fc2e238946873b09095138c956267897d0e0c6ca0e0837e3684407258886a1478685077c1de13889761014b232b187cd0a6c7da0a6439b2168b220428399260ce621de8e65235cf3e260429b21a88d60a68b91079c4c23c981ce0794e9713c8e962604e9b1e98871380c75a3b548532718851272c02a3a84403272840135bc17a380434f1d7834d35ac19a3e943071ce830513ec3c613e4af717b8af5299c5b21c7441735b8faa35f423b08e8afe3e4441310484162994803073880213f44231078422299424307384b2090481b20688612cdcf4635a42270898af91f3c6ca3a6466f1808b35026c66e1f380993cec77e1fd4f0b02885ee36e448b1388489368c6023fd47eb0f587e9122c1de1228fb12edcda2098819219a4a8b137872519acf7e137866a2a24853137820a123467718586751fac8521fa89112cbc1ce1308fcd290c4c2113495b3b78afe3dc822a1938f991d2c8661d247171b8895a1f685ea3e3851e2ea855a2ca89b51acc5fe2cb8b1e1a9421b086825600946a70288bb5024ce1213881de25d87163c28a261ac80921a947df1f780a62908b253cbc6463fe4ddf37788a11d3c912166874e1694e1338486b23c24e6f2428dde) (q (packedGroup 6 0x3280fe2918a522b08ade3b283d20a782b2389808a0a5821e112846d01ac78a014836e3ab827637382d23d5405700b803a000801e0c0893d00bc00216f8e1a38d802e3948006393806a000402f386800200e88161ec88de00b8332383833629885963bd89ba27e892639c402f38d801e000803a0158e260a88006393802e38b806e372803605a81062938a462a88ac209a872e3db406f38d805638982a2164804a3928b4e2a68c4a373817a3e0402f00e800639380020078e360dc8dca00d816a0418a4e2a8852a00b8dce0158e260a88729015c7b2381402f3638d96020908600b885e38989c60a88b4e3928056083857100ec00639380020078e3639688be00e833216f80521e282760a782d2389806e38b8f1a204807d01bc78a01482760b48e264328e520dc8dca05a89f637385b2297403b0018e4e38d8e5a000803a01e8e520218e2e019806d021c006396803a01e890e0008e4e38d88be0db8c9501ec00639380020078e3629e90ca38b838e01bc812372888205a80ca01e8acd00ec006393800238d8e1a00e8e5201ac0ae37280671648ff500ece1a0018e4e38d8e5a22f803a373815e01b8a86389403b0018e4e38d8e5a22f8002007803a38982a20198dca16483723928ff238b406700d816a28d810500ec02e0074007000801e38d857a1618e4a372803a00180521e280660cc833a432827639482d2389806a3968eae37380c6054808628b406b0078006000878a01480660cc82760b48e260a78586372857a392803a38d806a37380c6054908e021cefe03e406b00080660cc858622d8e35019c002001801e0148586372857a392803a38d8066396871e394806a38b80ca0408a4e14a8f963898a2e373818e3e0406b00780060198e5a1c78e52000878a0148586372857a392803a38d836e3be827637382d22e187ca389406700080061e2801e0148586372857a392803a0198e2e0db82f9019c0ca1a18101001c0021618dca15e8e4a3838ffa0018e5a00085863838dca15e8e4a00e801e38d8b860408dce0328efa38b400700085863838e1a372857a392803a0078e360198e520af88ba0d3879e2a68aa62a785ce2948ada2e181060408dce05280060328e2e20882820f38e263b682e621683b9019c0021618e0e3868dca15e8e4a00e801e38d8f9e2a68aa61738a522e18102373800600b8e260a8908900bc2ea2ce40030078e36395802e0218e52231806a39389120198dca0d5816a0008e5a3e58e264048dce308818637d40031d68e023ae8b82000807b29480fd019c06a3938e560218e521d68e36231802e00780663e58e260ac87a206880ce0358dce38b836a3ab4067021806a2448e4e38d8e5639488c600b801e396880601e83322af806638982b201fca6635b8dcd019ce5a39382d2387806501ece56396880601a80862448e4e38d8e52231801e00b807e380817a2dd87c62a08ae201e8e260ac8e9a17b83d101ec082014816d01ace560218e521d68e36231802e007807a372835601a8e5a3e58e260ac87a20358e2e3be8dce054901101ace56007802e021807a3728e360d58e5223188061e78e022dd8b821f185ce2b08a822948ae202c8e260ac8a2e2868e9a0f482823738e2e16b814a01a8ed102cc05202282d205880b2373814a03180fd01ece56394857e01e815a068c3321f48abd056c75a38d88c63e58e260ac87a20358e2e0da87d101ece4a3958e5238d8d8a3648e5a0688e2605682b21e788061d688c6380852e2dd8b7e1f185ce2a087362dc8ae209f828221b895e26987e60f384c201e902228241a30688052022816f0b480b1056c33237f8abd021c02e007830205680861ec871e168906a1fe84262124087056802e00783021e080523638d96396816e24285a241a87f61ff8306021884905bce5638d815a372801e00b90ca0cc8302014816237380c605480fe29587c610a8a3a1d88e5d058c0823ed415b007802e432810a27540af05a80362d9834d00bce3602b802e2448e5639388ca32e40d7203904e28740af3958e3600b8e4e2328e1a0d4876a00780ae37283a2168816a00d906a0418eba1b48a5639685a61f18566210880e3aa8e2d02bce5638d802e3938e1a0d4806e38982a203380ae37340cf232815e2b583d2207906d02bc01e0c4898901fce5a393806737385da3e4402f3958e36386835200b8dca0e880360198e2601b8e5223182be0d38eb22a988062038a523968e2e04080c23aa406700d8e360d4876a00782a237c8a9a2a98aaa2b08a521f18a7e019406f2b9801d019cb8628e8c3638b402f3958e3638683521da801e012857e0688e4a011802e39488c60af8df22a68aaa17387c63808842396880e38b8efa3738a2e389808a02b402f38680463958e360d4876a1f5802e38982a237c8a9a2aa85ce1f18a3a39680660e583123544067178809e3628d920378efa37380763a9807e09e87aa1548b1a2c2843e10e8e461208e4100bc08a0ba8fe1007ce3636d80ce0078066) (packedGroup 6 0x28e260118e1a0a98db6000800600e8dca00d8e560d6829e1ec88ee0168dce03187f6040877e293802a392405b3a1855e3c4818a0208f6a03983ee04e85a614286a1011c00200187b223b804621d8e19015c0ca0d28101011c002001800a389803a37287b223b8e560d680362f08aa6294807e041810238b80c63a18dce17289be39385a2059906a36d403b1ec88ee395856e386801238b880e0d1803a0a782a636d898a37380d22b2802a3ce8e4900ac04600a403b15b8e1a0048e2e0d187b223b803a3738c4a2a68de22d38db6392830e3ce403b23b81820c283ee1428501004c82e00e400b00187b200088ee3638d960b890ba0a480961fd8ac625d899602640070008e5a00280063f38db60048e520158e260ad805a3728f7600885424288e4a2ac857a2928e4e05980f9016c59227a40570048e52000800a0018fce0de801f0b28eb627a4013000800a001878a0de8e5a0bd82763ad80623928dd60048e2e204806e38987a610a840a3978e421db8055004c00600280020de878a0bd827600488fa2ab832a1b689ba4304007002800238680060078e520168dce41e8071016ce1a0078e520168e260aa875e0028e5a0128dca00d826d016c01e3948e1a001800a016807338b83420128dc9016c01e3948e1a016800a0008d8e365907a36b8dce11a83723b18dca00680c203a803601a82de0a2843201c8e4e055853a03e8e4a29385722ba848639083f602d8dd501cc8fe06a83e501ace5200bcdb615189ea15e8e4d007c006386805a002800223e801e38b834237285861648e4e392853e36d830e01c401f000800a386805a0078e2623e8e5a41e8dce01d802e3728f7600d806a03e8a4e291852a296908e047829e0a985ae16c8db639381aa40289961428d9901ac14e0558db63938df6142900900bc372002401f1dd8069001ce1a0028006394875e00b8e2e0078e260aa804a372807e1ee9075012c5861648ff6393401f002808636d8e5a204805a000801e161807a012819e02a810d021c9ca2a98a5201f8542021402f3868006016802e00240873928592372402f3868e520dc8ec637280c200d81023e28a4d001ce1a016800a396800223e800638b881200b829e01b8e260a98db601c801f3728f76007407306783e501bc00a1dd800201ac8fa2d2402f38b8e5a354830e0b88db6389831e4288dca2ac85922a78b4e3924007000800a3868e5a41e8dce0018aba389807600b8dca3dd80360408a4e2918a5a00a8e4a15e8e4e16c8156047402b2a8877209c40070028e1a016800223e907a3738e5a36d802a0018dca03d8a4e14a8f86354908e25f405b0028e5a00083320e183663728e2e3dd8812007cbca01f400b396800239588060078332002806e38b834a0d18dca386856e01682f22a38e523978eb61d5879e01a8e4901bc332395880601b82f24328a8e3ad8e521d58792392879e397806b109840a01a8dd501bce56386835a00b8dc9002c01e0cc8e560008db601b800a38b834a372856e39489ea15b8e5215f8945002cdb60028e5227a8eb60bb8001002c00216a8e2601c856e1e082f637282763ad80220188e4a1688dd62408086373814e03180fa2938b12002804206e840e397408706683e501bcdb600783323968e562018002386835a372806e38982a60228e5222a89ea15f80863938a66373408b0a980020c28c79021c05e036406f395801e386834638b835a3728332396800201b8e5222a808637389ea15f8e4e17689063e4408737280de0c987460b68a3d01bc01e0cc8e560d18e2e0d68dca03780020c987461cf8e5a3b982e2373829214987f62408e4e16c8cad007ce5a3958806000801e394879e22a8e022dd8b7e2b08a822c4806e0218db60228e2e3ba909621c8dce03285ae0208202372408b2ee87921e58e5e39280421098dd5021c06e3968e022e08a522dd85ce1508e4a0218b46389408700082ca16a8eb638b837637280ca008810101bce5a3808b822948b7e2a88b762b085ce0008e1a2728db601b8e2e3ba8dce01f8dca01e8e260aa8a1901fc0363b3407b0b7898901bce022df8aa238689ca36d8b76173800201b8e260aa8bc24238dca373836235b406f38689ca36d80020b78f0600e8dca00d844500ec3623ca401f3958e5a000801e15b87820bd8dca00e8db62ee8e2e03290962b38a5203f814a003403b000856e3728e5a008803a0bd878220185aa0d78e2609d8eb61e980623928dd61d9842a1028e5e01ace42015c0422458b0d00ecc1a38b401f0008e5a395801e36d803a372830e2ae8e260158dce22b8e4e019c1aa00340570c3818a003403b0c3819e003402f067804a3a2401f386876a396801e372802e3898e1a0008ee637380c60538649007c76a39680020018e2e0078e2600bc0720a987a635c8281007c02a1da8ee63738eea2b28aa209c400700083623234003007800200b80521e280060cc82f9001ce360018e4e0158e52233802e00e80020078066372816a01a8e2e)))) (q (q (packedGroup 6 0x3308c0632c80a20309032332823628989ee07787ea420400f1b286ee00380061808e161c881d6195865a0958e8e04d80e23c788260048ac618a87ce2748496206400f0038d16004800e3438c1234186b23424013004800e1848d1207580b634340130038612075905209586d63448c123438da20288e7a0208ccd003c6ca1bb80120038006180855e3858722075865619682563a3813603882320078ac618a8f1e20987ce2748892206802e0fa885e11a847e11e879a0cc809a0e2839238e8e3238a8dc63888fae17580ca10d8319003c01200385e200c8045015cd3a33f8c263a884ba03140473528c2e3498d421a986c62c940331088012006803232f400f004801a075800e0158046033405702780463528d320308d01003c00e32e80ce015806212583f236c80a63de400f006809e00380563528c2e34c8d2635080ae2bc4057015801900cc95600c884e023c22a34a405726784961168f460158d65006cd3e3518d4e30a86b2348401318490521b581d60958656196801a3a381360388f1e00484aa1d0885a1f3401341486d6196801a0958e8e04d80e2330861215a855e00481d61b2808e3528c2e34c85222218922028878e36f408f0238cc1006c01218480ce00680470118cbd033cc2e3c28d25006c612004801a023c99e11a9052095861207586d602080d62138b35020c496198865e3ec84d60ff845a114869a02383e242b890d006cc2a3c28d21004c6d6196861207586ca004855e3a380823e08fae2534013003801212a885a0f58e6e1d3401311a801a003809e1258fba033845a004883a0348d4a34c903233940d303480d5004c5a63cc85a2158906a146801224140d734b81e633540d326786c224b8bce3d68f522138cdd033cd4635381e61168ce1031c3c636740c306d860e2f7864e40a40b7345899e32c80362f38f5a3d28bb102ccc2a33880b23b74073337807202cc1ce2d8405b229805902bc5ea07840ab31d829a319409b1668392167409726886221b08036025883a07a8bcd025c9a218886c2248803627786362f7408b1f684e1021c7da2bd407f1b8900d01ec3b23234077139821a2568bf901ccc263a78cdd01bc01e13f406b3d18ca1019c3b20f18c01018c3be0f18bfd015c99e3028c9220f8056334405b139801e2848ca1015c86a17c88d22e48b962ca8f5a3d08a0624b864616d405330b8faa303404f3508be231a404b31c87ee30a40473ea8ca500fcc0a0eb8c9100ec99e2d784c631640371b0902500ccc2e30a884e311402f2058ef1006c01a40f402b15d858d008c7261a48a21007cc3232e40131ce88a1002c5ba31a400719b865a3854003000800600288e6004801e3948fce00b401f1ec8875004c006000800a38680120a7801e36d909e38982aa24f8e51007c8e60278f85004ce1a0028006000801236d8022393801e38b802a37280360d0807e2938aa209a875e394830e24f402b0e1819e00a804a394402b239830e0f9401f00280060008d8e365836600786da1628a623e98e49008c00a00180023638d9615e85861608e4a372801e38b834201f87ba2d3401f20588e60d98eee08489ba2718ac621840133868006000800a239809e0048e4e0078e2e0468dca0d0808639487761ec8c41007c00a00180023638d960d98ec603b80ea01a87761ec89b229840130278e1a002857a1618e4a37287720048e2e0d0807e1ee907d004c00a160800620580022398d8e36583663b18eee08480ea26e8bbe01a400b0018002395800a394875a0048dca00a801e0a7802236d803a39385a223087963ad8bba109833200c8e2d00ec0020088db6007829e0194023007829e00a80020018e560028e520048dca00882b6389908216a8dce38b834a0158ec22b4401f00a80020018e560028e520048dca0078db642782f20148e261e8803a16887963ad8bba0cc8e2e2038ab62f18dcd00ed09e38982f206a88f200e8dce00f8e2e203834a2ad403f0d783e500ec1aa172813d007c00a394801e38980020018e560048dca008803e37380c6053803a03e403f0008006395800a3948012372802200a8fca38b805600eca4e14a8b45007c0020018e560028e520048dca008802a1d682ca007908242e85aa0cc8dce38b814e03d880e29585461f18e4e210845e1f681ae30e402b0028e520018002386802a0b082aa399402b0008006395800a394801237280360d68bc22a98a5201f81020418e2e03080c62278dce00a8e4e0598db637d80823cc81a500ac8f235a8f6a22687c23df40130048e1a0dd802a36d819e0bc8eb639283e623c896d00ac94615f83c1007c09e00740130048e2e203834600a8db64278e260aa909e38987a20048e2e0d1880e1d68ab6373808208085ca39388c22108b7e2a88df200f804e375402b1d689ca2aa87c6150884239288c215f8e4d002c00600088ee1ec8876011829e00080060028e2600e8dca23b8e56386835a0a98db600a8e2e0e7880e01f8a462b080d2373818a0f9402b) (q (packedGroup 6 0x6846a00c845a1af870a31e403312c84f1006c97a00680273238496329401725e8015006ccc20068cbd008c32213f401b0058332002800612a89c600684de082848a076802e1af8bb63fb8b5a2da8b423dc8b0632884fe29d8fd60ea809e1f5831631e401b0028016001825a0098c59005ccaa002c00a1278c8d002ccc232f8022002802e00c84920058c5e134824600640173fa8b563d089a200d8cb2316824600540331248ca63fa8b5a3dc8b1e2d58f421af89a221f80363018cb21b480a200c402300284920088c5e1248cfa20f8cfe0018cf61af8fea2d68b4200e8c0e3a482463848cc900ec4920018cf60ed86f5008c0060088d3a34d86f21af87022f74023268800a00b86be3fa8b3e20a8b5a247892220f8b1e3dc8cb231a86d200e802204a403b30884b600cc5fa320400b3308492329849e124802e14186be26881fe20a81fa2a584ae002402f0018cb5008c1c6145401f20f8829006c3de379849e124800a10686e9005c6a228c8609004c92206f8cb1003c3b232e400b3f08021001c00a003800a001849a40082521298c8e32a867619e865e195900209486ca00482222db8f4e21984ae26b81ca13c8bd63c88afa07c868e2ca85f61898cee24e8cf9004c67619e865e196900209286161b28c5e3ea8c761898c6a3b584420ec8e6238f85ea0648e8e31940070028006003c67619e8cbd001c00a19d865a1959002092861607586ca004800600286160758cb233089220029002094801612a810a18581d6003867619e86ca006809632e8cee17a87da260401b00290020928c59005c012330800a19d865e400825218581d61368f5e12b8cb224880163418cce1b8853240c401720d8e95004ccc20029002092825232a803a3314007001855e04985d2222888e3a3817e155859e07085de1e180161258f620858f1d003c4aa0f689e229c8399002c6ca002867a0818caa1b2800a19e86421c68256003809238585e222c80123058c2230281ce1f784662ff4013002800e1b2867a190871a095809233688b20078242329400f003800a1718c8e1178fd21b2867a19085e238588b2132801a00c806600b8c2e3038c0a26a801100cc4ca345867e3418cea33386e614789aa07389622858bea2fb86522cc89b500bc02e1138ce500bca420e98226334401b3088d0a35084b635983ae2cb400f301800a19e8e161b28cc219085e2003845e0068d1601d8ce5006c99e004805a33340133d18406341400f00288b232e400b002800e1b286021418721002ccbe00384a2004800e0028c0632b8daa17b85ba31c8c6a3b586a62c78b9a236849e315400b00380121b2801a0028c220158c15002c02e00c800a1f686b22bd8c7500bc24e1c8896a1c685e232c86621b084ce00b8d1a0228d2500bc9221b080a200b81e21ac8bda37b402f2138d41004c00e1419051003c6ca1bb800e00b801200186021578e161c881d60978656196865e3a3823208b8f4e21e8b21004c02e00380463418c123438d0a00485ee1a980a21ac8b263458a022e88a763334047012825625a802e00386ca0118c222fe8c263058c4607287da01f8e0a255844230b40471b385e2095804634e8d1e31b80a20f1811605c874a3524047011869e12b84fa0028d19011c04e0f180462a480a9012c04a07585e219c802e1b280523088c2630587da147854a2bf806d014c04a00b8cbe07585e219c86ca3f98cb9012c05200b804a3088c263058c461f686e214786221568c0a024805708f8c2d012c02e003804a01540531b2802e003804a0158c223098c161f685ea39884420144057028805e34e8cfe0158d4a2e88071015c9aa015405f0178ba212c801e13e84ea3468d2a3598afa1b8851e1888bad017c41600c85fe1ac8045012c49a00340333468bd2349402f00386ca1b5885618490521968672097802e15789fe1818e8e1d3805e04c837e043402f32a8cbe003868a1b5865e00b8626014402f00386d619786261a286d619c80323ea802e33c403334985ee12980a218488561b28c8e0eb8032270859a03c850e05d854e29a40331ab89f100bc61200b8f3e13c402f02888562be8afe3d68b423dc8f9a07b864e3cd898624786321f58936153890626685ee2198a0634940133048d0e3418d0a0218c61003ccaa00386ca00485d200186021578e162238722196865e0958e8e3df813608c84aa0e0809a0518fae00b8d3a30980a217f8db900bc01e38e8e3e12c845a1f8401332f8032004800e00b821a301802e01880a201285fe3b7822a1f68f2e2bf404b1b28cfa0308d2a0758672024823a359402f34f802e0128a2627b81420774033004800e136803234e8c2633780770f1880100cc00e136801200b821a00c8c222fe8c163028a8a219871500cc4da00b8032018c07631a40331b2866a2a28f7e0448866197895225c86423da885200c8412023403324890422358baa0f18b2a1708d1900bcc2a34f80a202c4013003905218486d609581d61978f7e32f84aa) (packedGroup 4 0x1f5861a24140373c38fb20658192242401b00784920068d75007c016329401b006801e00d801e0058cb22678b3e2488cfd00dc4922678da22cf401f1188ca9005c03a01186be00d801e3fa8b523d68fda358801e011801611686be35d870a35540471af80ba0078fea2d48f5a3f6845e333401f005801e127800a357401f005846212786be11589e6326401700e833211a84aa1158fea2d48f5a3f68ca1004c02e3308cba005845e00e801e0048cbe26786be255882a3fb8b5a2d080222318985004c99e32a849233f80122cf401f00e86be00780372e28cbd007ccaa1158017005803600e801e359899e3d48bf62c184c233e8496325800e13b401f26786be007899e1af89621308705007ccca125801e324403b0028cc500dc01600e80160028cc626884ba1af8fea2e7870e2d58f5a3d086aa28340170058caa1248ca5005c00a0058ca23fa8b522d58f5a3d08fda1bc8d7d005c016358849e356401700280163fa8b523d68919005c49e3fa8b523d68fda35e400b00b801600284e600d84aa25984ae2fc8cc100ecb8e35940371258ca63308016117800a2e38ca1005c01632f400b32a8462002401b1078849005c00632d8cc23fa8b6a2c1801625e800a))) (q (q (packedGroup 3 0x1c48cb9003c00e01e8c95004c00a1288ca9002ccc200b803a0028016004801e0098006139825a1be86be31684c624c8e7e1ad8ba607c81f624b83520d58a9611c847e11d8d823708dda37a842e24583fa3748aee2c5802a0108df9004c01e1248ca9002c00a3318012007849600684e626780060988f0e3d1803e008401300784960068012002899e1af8fea2d58f4224b883a01a820a3c38fb213583fe04b81220658192074848e2738dde00d401b001801e124801a0988f0e3048a6e333401b26786be3fa882a2d48b5a20e8b423d6801e12480120068f1621980363588fd6) (packedGroup 2 0x6ccbe004800a126845e0068d021b78cc9006c00a004845e11984a6006801e0ea8c9e1b78c91007cc8a1b78c7d006c01e0068021009c00a004849a3cf40232be8b023d680be39a8d323f68cd5007c4f612e8c9e42f8c89006c41e18f401739a8cb1003c00a129801200384fe2c080be)) (q (packedGroup 1 0x1268ca600284a21268012003801a00780322c080be005894a18e401f002801a0048ba23c88c59006c012009801a3d980123fb86822d78cc5) (packedGroup 0 0x800632d800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13751 : (runProg 6 (evenMask 217) (s13751,get4 s13751 0) p13751).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s34885 : Store4 := (N (N (N (N (N (L 5637 217409 5637 5637) (L 8104935117636742 7470651104317456 8104935117636742 8104935117636742) (L 27561481 8457467897872438 27561481 27561481) (L 16806894125 12942121653284 16806894125 16806894125)) (N (L 22586397318 214393 22586397318 22586397318) (L 31856089765 7892865451577374 31856089765 31856089765) (L 32401366673 8740320487450702 32401366673 32401366673) (L 32408720049 64059508 32408720049 32408720049)) (N (L 9575653213215752 15419379335208 9575653213215752 9575653213215752) (L 96917 25008567336 96917 96917) (L 128715 8174062599686152 128715 128715) (lf 65400553)) (N (L 41760395 14593536337978 41760395 41760395) (L 8740697655 8740315924047916 8740697655 8740697655) (L 64344805 31981100046 64344805 64344805) (lf 208143))) (N (N (L 99987 216399 99987 99987) (L 31317118629 28491950096 31317118629 31317118629) (L 54367883 8953347645694006 54367883 54367883) (L 66444005 8174891259944998 66444005 66444005)) (N (L 7118946179815563 213375 7118946179815563 7118946179815563) (L 15179471377 25005945886 15179471377 15179471377) (L 32940337861 8742247048732768 32940337861 32940337861) (lf 16807945813)) (N (L 28093784717 17065558470700 28093784717 28093784717) (L 48064167 6768203829113896 48064167 48064167) (L 129757 25537051656 129757 129757) (lf 66975467)) (N (L 21650814615 14594341644352 21650814615 21650814615) (L 34276212407 32260022326 34276212407 34276212407) (L 64869095 25540197396 64869095 64869095) (lf 217373))) (N (N (L 51714693 211297 51714693 51714693) (L 61166217 7471888054907920 61166217 61166217) (L 106063 8740317803096122 106063 106063) (L 34288819919 32793749546 34288819919 34288819919)) (N (L 10611335695 13426105548816 10611335695 10611335695) (L 32392960657 8949358694788126 32392960657 32392960657) (L 111303 29985161296 111303 111303) (lf 33484557013)) (N (L 76309 55674452 76309 76309) (L 33336421544 8741140020903976 33336421544 33336421544) (L 15491736383696 6204150601765900 15491736383696 15491736383696) (lf 17419646130364)) (N (L 30115185310 17483252431956 30115185310 30115185310) (L 42966744112 33336389696 42966744112 42966744112) (L 29676073 43597862 29676073 29676073) (lf 202023))) (N (N (L 52252295 199021 52252295 52252295) (L 14641550885 8951418400057360 14641550885 14641550885) (L 107089 8880643780942912 107089 107089) (L 15195230801 49903678 15195230801 15195230801)) (N (L 14177456430726 14594742986782 14177456430726 14177456430726) (L 10774259677545490 7895889108576286 10774259677545490 10774259677545490) (L 47643 54568528 47643 47643) (lf 65400563)) (N (L 41758343 66649155 41758343 41758343) (L 8809175004832922 34136456236 8809175004832922 8809175004832922) (L 118435 19901458446 118435 118435) (lf 17556546632894)) (N (L 10280714512909316 5921851526102032 10280714512909316 10280714512909316) (L 101059 34150087776 101059 101059) (L 28628523 96416 28628523 28628523) (lf 205107)))) (N (N (N (L 71301 198981 71301 71301) (L 5513169417 8948394743058448 5513169417 5513169417) (L 27566601 7473267544726582 27566601 27566601) (L 12815647716460588 8174890991509540 12815647716460588 12815647716460588)) (N (L 19667467 221561 19667467 19667467) (L 31855037069 8948396622106654 31855037069 31855037069) (L 32405562001 8953350866919502 32405562001 32405562001) (L 16593399697584 31729965136 16593399697584 16593399697584)) (N (L 23794622093 17068646789160 23794622093 23794622093) (L 125589 30108860456 125589 125589) (L 113245 12942919622664 113245 113245) (lf 128635)) (N (L 12803069781130 16517668303907 12803069781130 12803069781130) (L 17062723127 8881878047178796 17062723127 17062723127) (L 62245573 25274951700 62245573 62245573) (lf 216337))) (N (N (L 18092549 217429 18092549 18092549) (L 44387977 33860679696 44387977 44387977) (L 54889101 7261199774810170 54889101 54889101) (L 122479 12942928535594 122479 122479)) (N (L 4463109 221567 4463109 4463109) (L 15183667729 30106239006 15183667729 15183667729) (L 8600134121530516 8954177916565600 8600134121530516 8600134121530516) (lf 16807938645)) (N (L 28097979017 47737891 28097979017 28097979017) (L 64843431 8738528680768552 64843431 64843431) (L 48671 12938357251084 48671 48671) (lf 8954181570909370)) (N (L 25677872783 15419385626688 25677872783 25677872783) (L 34275686047 25818595386 34275686047 34275686047) (L 62770887 31177363476 62770887 62770887) (lf 213279))) (N (N (L 3936775 218465 3936775 3936775) (L 25144153739 8879262948946960 25144153739 25144153739) (L 6020685853485732934 8881879926227002 6020685853485732934 6020685853485732934) (L 17487022118118 15968197726256 17487022118118 17487022118118)) (N (L 9505142734590982 17339223439376 9505142734590982 9505142734590982) (L 32397157009 8738527338591262 32397157009 32397157009) (L 126675 114336 126675 126675) (lf 66448101)) (N (L 43541 58820192 43541 43541) (L 11056284949042202 8883526777761832 11056284949042202 11056284949042202) (L 52837 8315625259687948 52837 52837) (lf 17418838718652)) (N (L 18979 17347405463619 18979 18979) (L 25954187937 30118821966 25954187937 25954187937) (L 32407670441 44646442 32407670441 32407670441) (lf 199979))) (N (N (L 4615 209261 4615 4615) (L 14642600461 8952243033784336 14642600461 14642600461) (L 15192072783 8740318608402496 15192072783 15192072783) (L 12955629021876272 51476548 12955629021876272 12955629021876272)) (N (L 6581132813 17068644167710 6581132813 6581132813) (L 63794867 8951420279105566 63794867 63794867) (L 63051 19094576136 63051 63051) (lf 66973427)) (N (L 37586741256 13218609922102 37586741256 37586741256) (L 50690747 8738254339730476 50690747 50690747) (L 124611 42015758 124611 124611) (lf 203659)) (N (L 45435525 6555170228419600 45435525 45435525) (L 11406619796866052 33887942776 11406619796866052 11406619796866052) (L 65919723 15970877886544 65919723 65919723) (lf 214327)))) (N (N (N (L 71303 214345 71303 71303) (L 14103629321 7893138450438160 14103629321 14103629321) (L 22553968020488 7895892329801782 22553968020488 22553968020488) (L 66444011 14318927126564 66444011 66444011)) (N (L 40704651 212349 40704651 40704651) (L 8315629705185420 7259821627168798 8315629705185420 8315629705185420) (L 109267 8881883415887956 109267 109267) (L 16593130201264 32811575406 16593130201264 16593130201264)) (N (L 28089589385 12530044393507 28089589385 28089589385) (L 93751 34135407656 93751 93751) (L 32815701 23657996296 32815701 32815701) (lf 33355379)) (N (L 38141965324 17067437518906 38141965324 38141965324) (L 17062196767 8953346303516716 17062196767 17062196767) (L 60132005 42018836 60132005 60132005) (lf 213273))) (N (N (L 9710085 214359 9710085 9710085) (L 23800924809 7260506942893072 23800924809 23800924809) (L 62229133 8738943413551162 62229133 62229133) (L 17075330639 14318928699434 17075330639 17075330639)) (N (L 38083211 37783056 38083211 38083211) (L 10703754299201552 34132786206 10703754299201552 10703754299201552) (L 61011 8954181137791096 61011 61011) (lf 34022484723)) (N (L 7330463521249416 48793146 7330463521249416 7330463521249416) (L 127671 8457466018824232 127671 127671) (L 114335 11703822603276 114335 114335) (lf 26130210416748)) (N (L 7824008820894862 17343530989632 7824008820894862 7824008820894862) (L 8950050334534814 32261070906 8950050334534814 8950050334534814) (L 8671741968485542 12116681580580 8671741968485542 8671741968485542) (lf 220447))) (N (N (L 18632199 200035 18632199 18632199) (L 16103487915146 8457462797598736 16103487915146 16103487915146) (L 6020685853350202382 8953348182564922 6020685853350202382 6020685853350202382) (L 17486886587598 49373232 17486886587598 17486886587598)) (N (L 27821153927 42810398 27821153927 27821153927) (L 16518490708112 7472302250819614 16518490708112 16518490708112) (L 126615 58545194 126615 126615) (lf 126583)) (N (L 77335 65073187 77335 77335) (L 25416263339 25009615916 25416263339 25416263339) (L 118501 15968188289036 118501 118501) (lf 13449173914926142)) (N (L 84643 17484863044704 84643 84643) (L 50690721 30120394836 50690721 50690721) (L 17074703682788 46219312 17074703682788 17074703682788) (lf 198961))) (N (N (L 10756617 215409 10756617 10756617) (L 23801976461 8883523556536336 23801976461 23801976461) (L 25469457 8952249476235328 25469457 25469457) (L 12955628752379952 54622288 12955628752379952 12955628752379952)) (N (L 10884489743 51204136 10884489743 10884489743) (L 96947 8742238190362654 96947 96947) (L 113363 12116138418184 113363 113363) (lf 64868023)) (N (L 73410568 15419383005238 73410568 73410568) (L 66419387 7894104281216044 66419387 66419387) (L 27576869 13494287632398 27576869 27576869) (lf 208131)) (N (L 10347921624810502 8455126335372304 10347921624810502 10347921624810502) (L 15696546595972 7471893155181622 15696546595972 15696546595972) (L 62772939 16386415975528 62772939 62772939) (lf 219451)))) (N (N (N (L 75403 209227 75403 75403) (L 14105727497 8948669620967440 14105727497 14105727497) (L 11618137542525962 8951423500331062 11618137542525962 11618137542525962) (L 32408717997 27960320036 32408717997 32408717997)) (N (L 44899979 219517 44899979 44899979) (L 90673 8737565265909790 90673 90673) (L 109141 8953351672225876 109141 109141) (lf 8813030826419378)) (N (L 21647137417 14594746656812 21647137417 21647137417) (L 10915272581735446 7893828866436136 10915272581735446 10915272581735446) (L 115421 15968187240456 115421 115421) (lf 66451187)) (N (L 10069194215795726 17479744652858 10069194215795726 10069194215795726) (L 25954186935 25817546806 25954186935 25954186935) (L 29150759 23661142036 29150759 29150759) (lf 220441))) (N (N (L 43324037 212315 43324037 43324037) (L 31317117577 8878988071037968 31317117577 31317117577) (L 16245766850700 8458430507424826 16245766850700 16245766850700) (L 12885191691914318 49370154 12885191691914318 12885191691914318)) (N (L 45423237 13425300239376 45423237 45423237) (L 23801975441 7471615056047134 23801975441 23801975441) (L 60951 58529804 60951 60951) (lf 64349909)) (N (L 13380115 51216448 13380115 13380115) (L 98985 8458840408369192 98985 98985) (L 47270116444 5992632050796556 47270116444 47270116444) (lf 26130208839772)) (N (L 30249665183 17070935568468 30249665183 30249665183) (L 42966744112 27699223616 42966744112 42966744112) (L 16270021221 16789606033444 16270021221 16270021221) (lf 207141))) (N (N (L 52236935 209251 52236935 52236935) (L 6588487205 8458424870280208 6588487205 6588487205) (L 8389164252632262 7473268886903872 8389164252632262 8389164252632262) (L 15195757105 31721576496 15195757105 15195757105)) (N (L 10877042234502 12528168758302 10877042234502 10877042234502) (L 7933290003 8950045889560606 7933290003 7933290003) (L 65389273 96339 65389273 65389273) (lf 33353331)) (N (L 28183 66143868 28183 28183) (L 25684694683 30109909036 25684694683 25684694683) (L 117411 26343409676 117411 117411) (lf 34291441343)) (N (L 10276865685341188 17486992433219 10276865685341188 10276865685341188) (L 99907 34146942036 99907 99907) (L 17074703682728 26356039748 17074703682728 17074703682728) (lf 208177))) (N (N (L 11564235426948 202101 11564235426948 11564235426948) (L 31859235499 6415121812836382 31859235499 31859235499) (L 63283919 8883529998987328 63283919 63283919) (L 32409244369 16386960186476 32409244369 32409244369)) (N (L 10884489737 14594745608232 10884489737 10884489737) (L 49637029 8953894180286494 49637029 49637029) (L 128735 42012680 128735 128735) (lf 50497645684)) (N (L 13835 17480967322678 13835 13835) (L 34007775917 8739903607184428 34007775917 34007775917) (L 30722629 49355790 30722629 30722629) (lf 199949)) (N (L 24606232199 22586347536 24606232199 24606232199) (L 54365831 8879268049220662 54365831 54365831) (L 121453 64045172 121453 121453) (lf 209815))))) (N (N (N (N (L 5639 219457 5639 5639) (L 15829951136902 7892863572529168 15829951136902 15829951136902) (L 27566661 8738942876680246 27566661 27566661) (L 12815647716463716 8315216164049956 12815647716463716 12815647716463716)) (N (L 22586397316 215971 22586397316 22586397316) (L 25413638797 8455815409192990 25413638797 25413638797) (L 63292113 8881057976854606 63292113 63292113) (L 32408707761 31189946436 32408707761 32408707761)) (N (L 9575653213214728 16515265781800 9575653213214728 9575653213214728) (L 125629 25813876776 125629 125629) (L 104091 6203875186985992 104091 104091) (lf 65399529)) (N (L 49102491 14594750326842 49102491 49102491) (L 8740697631 8951422158153772 8740697631 8740697631) (L 61196997 11291507836948 61196997 61196997) (lf 211217))) (N (N (L 6836920372497540 211285 6836920372497540 6836920372497540) (L 46486183 30102568976 46486183 46486183) (L 62232261 8883528656810038 62232261 62232261) (L 62245549 13081977060390 62245549 62245549)) (N (L 72205 215423 72205 72205) (L 8737018385 25811255326 8737018385 8737018385) (L 32939281045 8953353282838624 32939281045 32939281045) (lf 16808995429)) (N (L 28097979021 17065547171372 28097979021 28097979021) (L 50163367 7471891276133416 50163367 50163367) (L 49759 27952979976 49759 49759) (lf 66975419)) (N (L 21650814607 14594320926272 21650814607 21650814607) (L 34276212383 33333768246 34276212383 34276212383) (L 61198023 8598475701782548 61198023 61198023) (lf 218397))) (N (N (L 43330181 213345 43330181 43330181) (L 8174891678910600 7894100523119632 8174891678910600 8174891678910600) (L 14919441935 8951424037201978 14919441935 14919441935) (L 34288293583 13081979681840 34288293583 34288293583)) (N (L 10611334667 15415078076432 10611334667 10611334667) (L 25950507665 6768202486936606 25950507665 25950507665) (L 126681 82003 126681 126681) (lf 65399525)) (N (L 10771 58769443 10771 10771) (L 95803 8881877510307880 95803 95803) (L 7931769028452512 12942115361804 7931769028452512 7931769028452512) (lf 17419646122172)) (N (L 15418974878864 16522790363232 15418974878864 15418974878864) (L 83919408 33873262656 83919408 83919408) (L 31773225 12117486886954 31773225 31773225) (lf 207143))) (N (N (L 6977933276680327 200045 6977933276680327 6977933276680327) (L 14641550861 8459661820870672 14641550861 14641550861) (L 25469519 8951012525644864 25469519 25469519) (L 15195230769 14320007159876 15195230769 15195230769)) (N (L 14177456166022 15415081746462 14177456166022 14177456166022) (L 5516420955310408722 8458839066191902 5516420955310408722 5516420955310408722) (L 42571 62446675 42571 42571) (lf 66974455)) (N (L 48053911 66684542 48053911 48053911) (L 8809175004828826 6556823253969964 8809175004828826 8809175004828826) (L 124651 25274948622 124651 124651) (lf 8989227831901374)) (N (L 45437605 6062589015505936 45437605 45437605) (L 102083 33348972656 102083 102083) (L 29152843 49889342 29152843 29152843) (lf 207155)))) (N (N (N (L 75397 206149 75397 75397) (L 14103629349 23123220496 14103629349 14103629349) (L 22553968020548 7895480012938294 22553968020548 22553968020548) (L 34020383467 8315628480913444 34020383467 34020383467)) (N (L 11279883 199555 11279883 11279883) (L 31859235469 23126890526 31859235469 31859235469) (L 16522794081424 8883531878035534 16522794081424 16522794081424) (L 8495820645179568 31998401616 8495820645179568 8495820645179568)) (N (L 28089589389 17343524698152 28089589389 28089589389) (L 64322197 32256352296 64322197 64322197) (L 25475669 6697143594672136 25475669 25475669) (lf 33356411)) (N (L 38124660748 16517681700922 38124660748 38124660748) (L 17062723103 8952246791880748 17062723103 17062723103) (L 62245541 14315164835860 62245541 62245541) (lf 218385))) (N (N (L 5511685 218453 5511685 5511685) (L 61166247 34129116176 61166247 61166247) (L 62235277 7472306008916026 62235277 62235277) (L 17075330667 8315629286219818 17075330667 17075330667)) (N (L 11805197 33337176099 11805197 11805197) (L 10700453749739536 32253730846 10700453749739536 10700453749739536) (L 8599858840176788 8883536441438320 8599858840176788 8599858840176788) (lf 13097123769017444)) (N (L 28097987217 47793718 28097987217 28097987217) (L 8668436843023510 8879266170172456 8668436843023510 8668436843023510) (L 115423 12939162560524 115423 115423) (lf 129661)) (N (L 7821947101064334 16518473614912 7821947101064334 7821947101064334) (L 34275683999 27697650746 34275683999 34275683999) (L 62770855 31982672916 62770855 62770855) (lf 215327))) (N (N (L 10228231 220075 10228231 10228231) (L 31590275755 8949631693648912 31590275755 31590275755) (L 6020121941324106766 8952248670928954 6020121941324106766 6020121941324106766) (L 16524813913294 16243075635248 16524813913294 16524813913294)) (N (L 21378702987 17343518406672 21378702987 21378702987) (L 13217941246096 8879264827995166 13217941246096 13217941246096) (L 108183 28369307684 108183 108183) (lf 66448085)) (N (L 55913107 62971939 55913107 55913107) (L 11056284544029722 8953895522463784 11056284544029722 11056284544029722) (L 54885 23659044876 54885 54885) (lf 130687)) (N (L 20003 17347424090208 20003 20003) (L 50691761 32266313806 50691761 50691761) (L 33483510501 25279152176 33483510501 33483510501) (lf 203051))) (N (N (L 4461061 197999 4461061 4461061) (L 14641547789 8742236311314448 14641547789 14641547789) (L 13040393745 8881056097806400 13040393745 13040393745) (L 6633282059200667696 15970885226576 6633282059200667696 6633282059200667696)) (N (L 10876100109 17339227109406 10876100109 10876100109) (L 49112723 8459663699918878 49112723 49112723) (L 38427 11015016163336 38427 38427) (lf 64874167)) (N (L 73411604 13426115510326 73411604 73411604) (L 25953662637 8878991829134380 25953662637 25953662637) (L 8530729332999330 12941310576654 8530729332999330 8530729332999330) (lf 204035)) (N (L 60119717 6766276462525456 60119717 60119717) (L 60140229 34156379256 60140229 60140229) (L 62248651 16245755795536 62248651 62248651) (lf 219447)))) (N (N (N (L 75399 216393 75399 75399) (L 6587435529 8456088408053776 6587435529 6587435529) (L 22553968019464 8458842287417398 22553968019464 22553968019464) (L 62248621 15968194580516 62248621 62248621)) (N (L 44898955 213919 44898955 44898955) (L 8316454742348940 7470927861274654 8316454742348940 8316454742348940) (L 108227 8952252160589908 108227 108227) (lf 30729779)) (N (L 23798817423 12804950881324 23798817423 23798817423) (L 8470160935 6556822717099048 8470160935 8470160935) (L 47701 13081969196040 47701 47701) (lf 33355371)) (N (L 19528686249996 17068651507770 19528686249996 19528686249996) (L 17062194719 8883527314632748 17062194719 17062194719) (L 8601235784829092 12942117458964 8601235784829092 8601235784829092) (lf 214297))) (N (N (L 18106885 217431 18106885 18106885) (L 31319216805 7893825645210640 31319216805 31319216805) (L 62241421 8879680902955066 62241421 62241421) (L 17074804303 15968196153386 17074804303 17074804303)) (N (L 23257750149 51191824 23257750149 23257750149) (L 10703754299199504 6556821374921758 10703754299199504 10703754299199504) (L 42519 13074975980552 42519 42519) (lf 65399539)) (N (L 7330465535302796 51213370 7330465535302796 7330465535302796) (L 50687657 8738940997632040 50687657 50687657) (L 115297 12116139466764 115297 115297) (lf 26130210416732)) (N (L 7824008685366414 17480969944128 7824008685366414 7824008685366414) (L 17480567059614 33334816826 17480567059614 17480567059614) (L 119401 25276006436 119401 119401) (lf 198949))) (N (N (L 37556871 202083 37556871 37556871) (L 8245948021818506 8738937776406544 8245948021818506 8245948021818506) (L 32132931215 8883529193680954 32132931215 32132931215) (L 123505 26352846896 123505 123505)) (N (L 27824824975 51199006 27824824975 27824824975) (L 16518490706064 8457464676646942 16518490706064 16518490706064) (L 8670640303869078 28369844286 8670640303869078 8670640303869078) (lf 33354359)) (N (L 11795 65095288 11795 11795) (L 25416259227 25814925356 25416259227 25416259227) (L 120549 16243066198028 120549 120549) (lf 13449173378055230)) (N (L 85667 17074693664880 85667 85667) (L 25953657505 32267886676 25953657505 25953657505) (L 8742248285587624 25279676466 8742248285587624 8742248285587624) (lf 201009))) (N (N (L 21001 216433 21001 21001) (L 31856089771 8953892301238288 31856089771 31856089771) (L 29663761 8742242753765440 29663761 29663761) (L 32409246441 16248984361064 32409246441 32409246441)) (N (L 6581131785 13424769657896 6581131785 6581131785) (L 91813 8882975679766558 91813 91813) (L 113355 25274945544 113355 113355) (lf 8953906156129462)) (N (L 79387 16518894641206 79387 79387) (L 34006726317 8457054238831660 34006726317 34006726317) (L 30726757 14318921359374 30726757 30726757) (lf 209815)) (N (L 10351222039006754 8736601314180112 10351222039006754 10351222039006754) (L 40519 7894105623393334 40519 40519) (L 62772907 60899432 62772907 62772907) (lf 197951)))) (N (N (N (L 83595 210255 83595 83595) (L 23800925861 24465402896 23800925861 23800925861) (L 106187 8741141899952182 106187 106187) (L 66446061 31181557796 66446061 66446061)) (N (L 53288587 221565 53288587 53288587) (L 8737020457 8878302755313694 8737020457 8737020457) (L 15725791765 8883532683341908 15725791765 15725791765) (lf 125557)) (N (L 23794621065 15416291016748 23794621065 23794621065) (L 10915271640894486 8738253802859560 10915271640894486 10915271640894486) (L 66437853 16380504103944 66437853 66437853) (lf 66451179)) (N (L 10069198377858070 17480968371258 10069198377858070 10069198377858070) (L 25954186911 27696602166 25954186911 25954186911) (L 31247911 15968190386196 31247911 31247911) (lf 211229))) (N (N (L 51712645 215387 51712645 51712645) (L 46486153 8949356815739920 46486153 46486153) (L 16247379039372 8880642975636538 16247379039372 16247379039372) (L 34288819947 26351274026 34288819947 34288819947)) (N (L 11839114384516 13213483681296 11839114384516 11839114384516) (L 32392960681 7893827524258846 32392960681 32392960681) (L 12041176790633494 25543353918 12041176790633494 12041176790633494) (lf 34022484709)) (N (L 13383187 54101582 13383187 13383187) (L 127681 8740315387177000 127681 127681) (L 47270116432 6203738284902412 47270116432 47270116432) (lf 34023004861)) (N (L 30249665169 17345813477460 30249665169 30249665169) (L 42966744112 28504533056 42966744112 42966744112) (L 29676133 43073572 29676133 29676133) (lf 208165))) (N (N (L 43851399 199017 43851399 43851399) (L 6588487181 8739899849088016 6588487181 6588487181) (L 7825252091006094 7895481355115584 7825252091006094 7825252091006094) (L 15195755089 31990012976 15195755089 15195755089)) (N (L 7258857692533894 13424767036446 7258857692533894 7258857692533894) (L 15450533427 7473264323501086 15450533427 15450533427) (L 33344828116 108220 33344828116 33344828116) (lf 31254071)) (N (L 14433815 66160252 14433815 14433815) (L 33738815147 32257400876 33738815147 33738815147) (L 120551 27954028556 120551 120551) (lf 17557085609182)) (N (L 10280714513697314 17487010528368 10280714513697314 10280714513697314) (L 35395 32271032416 35395 35395) (L 17074703681704 31187877992 17074703681704 17074703681704) (lf 197939))) (N (N (L 19363335300 203659 19363335300 19363335300) (L 31855040141 6555859302240286 31855040141 31855040141) (L 54894225 8953898743689280 54894225 54894225) (L 32409244337 16799277049964 32409244337 32409244337)) (N (L 9573450028423176 15415736553507 9573450028423176 9573450028423176) (L 49637013 8954169058195486 49637013 49637013) (L 114331 5851894024521736 114331 114331) (lf 25854794590312)) (N (L 30235 13219120837667 30235 30235) (L 66419373 8951009841290284 66419373 66419373) (L 30722597 27954552846 30722597 30722597) (lf 206093)) (N (L 12529537205382 6415119933788176 12529537205382 12529537205382) (L 60657287 8949636793922614 60657287 60657287) (L 16806894187 6203878945082404 16806894187 16806894187) (lf 211265))))) (N (N (N (N (L 4650039322884967428 220481 4650039322884967428 4650039322884967428) (L 86569 8455813530144784 86569 86569) (L 21269001 8879680366084150 21269001 21269001) (L 12814822679300140 22860026916 12814822679300140 12814822679300140)) (N (L 3938827 217465 3938827 3938827) (L 31859237549 8737290388000798 31859237549 31859237549) (L 59089553 8742244632813646 59089553 59089553) (L 32407659185 31995255876 32407659185 32407659185)) (N (L 19499129481 16515252389416 19499129481 19499129481) (L 84629 27692932136 84629 84629) (L 128667 8174200038640648 128667 128667) (lf 65393369)) (N (L 49100435 15418170064954 49100435 49100435) (L 17062723131 8459665578967084 17062723131 17062723131) (L 61196965 11703824700436 61196965 61196965) (lf 213265))) (N (N (L 3412485 212309 3412485 3412485) (L 23800925833 32250060816 23800925833 23800925833) (L 53316237 8953897401511990 53316237 53316237) (L 66443949 49368102 66443949 66443949)) (N (L 4463115 217471 4463115 4463115) (L 15183667753 27690310686 15183667753 15183667753) (L 8600134121530564 8883534293954656 8600134121530564 8600134121530564) (lf 16808995413)) (N (L 23798817417 17068647837740 23798817417 23798817417) (L 50163351 7894103744345128 50163351 50163351) (L 48719 31174217736 48719 48719) (lf 65922747)) (N (L 21650812559 14594751899712 21650812559 21650812559) (L 25684700831 33870641206 25684700831 25684700831) (L 61197991 8177087867297812 61197991 61197991) (lf 220445))) (N (N (L 51726981 215393 51726981 51726981) (L 87595 8457050480735248 87595 87595) (L 10622897679 8459667458015290 10622897679 10622897679) (L 34288291535 13494296545328 34288291535 34288291535)) (N (L 10611334663 16518884679696 10611334663 10611334663) (L 32397157033 7894102402167838 32397157033 32397157033) (L 111255 108192 111255 111255) (lf 65399509)) (N (L 22293011 58803808 22293011 22293011) (L 8471209515 8952246255009832 8471209515 8471209515) (L 15491736383648 8315212942824460 15491736383648 15491736383648) (lf 17419644025020)) (N (L 15418974878864 17072546181216 15418974878864 15418974878864) (L 50691773 34141699136 50691773 50691773) (L 6489413298765219880 25277579306 6489413298765219880 6489413298765219880) (lf 208167))) (N (N (L 70153 203117 70153 70153) (L 6588484109 8741136799678480 6588484109 6588484109) (L 29663823 7895893671979072 29663823 29663823) (L 15195218481 15969274613828 15195218481 15195218481)) (N (L 74257 15419376713758 74257 74257) (L 49114803 8740314044999710 49114803 49114803) (L 63059 12938087766024 63059 63059) (lf 65400551)) (N (L 48049799 12806293058614 48049799 48049799) (L 8809037429298330 7260510700989484 8809037429298330 8809037429298330) (L 120515 15964430716942 120515 120515) (lf 197891)) (N (L 44386949 21244165136 44386949 44386949) (L 104131 33885845616 104131 104131) (L 29152811 16244145182788 29152811 29152811) (lf 210231)))) (N (N (N (L 83589 211273 83589 83589) (L 6587436553 6415394811697168 6587436553 6587436553) (L 22550744172552 8458429970553910 22550744172552 22550744172552) (L 63298283 23665336356 63298283 63298283)) (N (L 19682827 201607 19682827 19682827) (L 6626779844921484 6415396690745374 6626779844921484 6626779844921484) (L 43603 8953900622737486 43603 43603) (L 16593399685296 32004693096 16593399685296 16593399685296)) (N (L 21647138441 45172268 21647138441 21647138441) (L 64309909 33330098216 64309909 64309909) (L 32817757 7330462296989704 32817757 32817757) (lf 32831083)) (N (L 19528686249996 16517668308538 19528686249996 19528686249996) (L 8471211551 8742240069410860 8471211551 8471211551) (L 64342725 15964432289812 64342725 64342725) (lf 220433))) (N (N (L 9705989 221525 9705989 9705989) (L 31317118601 6556819495873552 31317118601 31317118601) (L 62241477 7894518477127738 62241477 62241477) (L 17075330663 23666909226 17075330663 17075330663)) (N (L 9432437527680004 37766672 9432437527680004 9432437527680004) (L 10703754299201576 33327476766 10703754299201576 10703754299201576) (L 8600133718083732 8953905186140272 8600133718083732 8600133718083732) (lf 13096848487663700)) (N (L 6203464102779016 47744566 6203464102779016 6203464102779016) (L 98999 8949634914874408 98999 98999) (L 114383 19900934156 114383 114383) (lf 16809519725)) (N (L 7824008820896918 16518897262656 7824008820896918 7824008820896918) (L 13219823971486 28502960186 13219823971486 13219823971486) (L 64868007 32787982356 64868007 64868007) (lf 217375))) (N (N (L 10231303 221537 10231303 10231303) (L 12804953031818 7261194137665552 12804953031818 12804953031818) (L 6020685853485732878 8742241948459066 6020685853485732878 6020685853485732878) (L 17487022118094 16380514589744 17487022118094 17487022118094)) (N (L 27821153931 17480957361168 27821153931 27821153931) (L 16518490708136 8949633572697118 16518490708136 16518490708136) (L 126663 29979920420 126663 126663) (lf 64342741)) (N (L 55913093 62971971 55913093 55913093) (L 5660817893911712794 8954170400372776 5660817893911712794 5660817893911712794) (L 54887 13494287108108 54887 54887) (lf 13449173917031518)) (N (L 22051 17484844941347 22051 22051) (L 50691745 33340059726 50691745 50691745) (L 32407669417 15966582919216 32407669417 32407669417) (lf 207147))) (N (N (L 10756617 209263 10756617 10756617) (L 23801976485 8882973800718352 23801976485 23801976485) (L 15187877393 8951424842508352 15187877393 15187877393) (L 12955629021863984 16245763135568 12955629021863984 12955629021863984)) (N (L 6581132809 17343522076702 6581132809 6581132809) (L 63796915 8881876168130590 63796915 63796915) (L 63003 8384069322156040 63003 63003) (lf 66973415)) (N (L 37586741256 14594749278262 37586741256 37586741256) (L 34007775931 8949360573836332 34007775931 34007775931) (L 28627557 12942115886094 28627557 28627557) (lf 205711)) (N (L 8033879178167428 7258857675439120 8033879178167428 8033879178167428) (L 55937669 34157427836 55937669 55937669) (L 62248619 54607952 62248619 62248619) (lf 210235)))) (N (N (N (L 83591 221513 83591 83591) (L 14105727525 8737563386861584 14105727525 14105727525) (L 104011 8740317266225206 104011 104011) (L 34020383461 16243072489508 34020383461 34020383461)) (N (L 53287563 215421 53287563 53287563) (L 8316454338906252 7893140329486366 8316454338906252 8316454338906252) (L 124627 8742245438120020 124627 124627) (lf 65923827)) (N (L 28093784719 13425307579436 28093784719 28093784719) (L 7395364375 6767928951204904 7395364375 7395364375) (L 64093 13494286059528 64093 64093) (lf 33355323)) (N (L 38141962252 17343529416762 38141962252 38141962252) (L 11193036841708574 8953896059334700 11193036841708574 11193036841708574) (L 29151847 22855832596 29151847 29151847) (lf 217369))) (N (N (L 37032581 218455 37032581 37032581) (L 44386953 8456775602826256 44386953 44386953) (L 16247379039428 8950049647657018 16247379039428 16247379039428) (L 17074802255 16243074062378 17074802255 17074802255)) (N (L 38083205 13424763366416 38083205 38083205) (L 5480322201191206928 6767927609027614 5480322201191206928 5480322201191206928) (L 60999 15961199519240 60999 60999) (lf 34021435093)) (N (L 7330465535302792 50364451 7330465535302792 7330465535302792) (L 65372855 8950047231737896 65372855 65372855) (L 24202299619408 25274947596 24202299619408 24202299619408) (lf 26130210412636)) (N (L 25946308241 15421668114516 25946308241 25946308241) (L 17480567057566 33871689786 17480567057566 17480567057566) (L 16270021223 13491071125540 16270021223 16270021223) (lf 199973))) (N (N (L 39654023 204131 39654023 39654023) (L 16105366963338 8879675265810448 16105366963338 16105366963338) (L 27836386959 8953897938382906 27836386959 27836386959) (L 15195757161 27963465776 15195757161 15195757161)) (N (L 27824823947 12528165340702 27824823947 27824823947) (L 8457467242565776 8738939655454750 8457467242565776 8457467242565776) (L 59093717 27966613072 59093717 59093717) (lf 31780455)) (N (L 15895 65073219 15895 15895) (L 33738290859 27693980716 33738290859 33738290859) (L 124645 16792822016012 124645 124645) (lf 6885977045520137278)) (N (L 87715 17349571573872 87715 87715) (L 50684577 33341632596 50684577 50684577) (L 16524007557288 46743602 16524007557288 16524007557288) (lf 203057))) (N (N (L 22720877191 218023 22720877191 22720877191) (L 23264578189 8954167179147280 23264578189 23264578189) (L 15192072721 8882980243169344 15192072721 15192072721) (L 32409246417 16386423315560 32409246417 32409246417)) (N (L 10876099081 12804414010408 10876099081 10876099081) (L 91797 8953344424468510 91797 91797) (L 128733 13078211099656 128733 128733) (lf 127609)) (N (L 15899 17068650459190 15899 15899) (L 50690733 8738529217639468 50690733 50690733) (L 28625477 15968188813326 28625477 28625477) (lf 222127)) (N (L 10351220159693830 8877338803584016 10351220159693830 10351220159693830) (L 36359 8457055581008950 36359 36359) (L 65918635 61948012 65918635 65918635) (lf 201023)))) (N (N (N (L 99979 213327 99979 99979) (L 44388005 25002275856 44388005 44388005) (L 120523 8881879389356086 120523 120523) (L 34020383405 31986867236 34020383405 34020383405)) (N (L 44906123 210303 44906123 44906123) (L 8737020433 8948671500015646 8737020433 8737020433) (L 11969020132100116 8953901428043860 11969020132100116 11969020132100116) (lf 16808995443)) (N (L 28089588361 15419380383788 28089588361 28089588361) (L 10915272581729302 8878991292263464 10915272581729302 10915272581729302) (L 113365 49352712 113365 113365) (lf 66451131)) (N (L 10069198377858062 14182024780864 10069198377858062 10069198377858062) (L 34276212411 28501911606 34276212411 34276212411) (L 27037223 16243068295188 27037223 27037223) (lf 212253))) (N (N (L 39131781 221531 39131781 39131781) (L 61170345 6768200607888400 61170345 61170345) (L 16247377463436 8951011720338490 16247377463436 16247377463436) (L 34288819943 31183130666 34288819943 34288819943)) (N (L 73231 13216054804496 73231 73231) (L 25950509713 8738252460682270 25950509713 25950509713) (L 111315 27959273040 111315 111315) (lf 34022484693)) (N (L 40708755 55617571 40708755 40708755) (L 127657 8881052876580904 127657 127657) (L 30257029793 12941310052364 30257029793 30257029793) (lf 34019326653)) (N (L 25812090000 17483234322467 25812090000 25812090000) (L 83919422 30115151936 83919422 83919422) (L 31777385 12116950016038 31777385 31777385) (lf 197927))) (N (N (L 52240007 202089 52240007 52240007) (L 14642600491 8880637338491920 14642600491 14642600491) (L 8389164252632206 8458431312731200 8389164252632206 8389164252632206) (L 15195755057 32795322416 15195755057 15195755057)) (N (L 14175577117830 12803741611038 14175577117830 14175577117830) (L 10770410849977362 8739901728136222 10770410849977362 10770410849977362) (L 47691 96351 47691 47691) (lf 33353319)) (N (L 41758355 66649123 41758355 41758355) (L 6697975103968410 33331146796 6697975103968410 6697975103968410) (L 124647 31175266316 124647 124647) (lf 17557085600958)) (N (L 5263725831013024772 17350645315704 5263725831013024772 5263725831013024772) (L 36419 33344778336 36419 36419) (L 29153899 31724748908 29153899 29153899) (lf 199987))) (N (N (L 11564235426948 211321 11564235426948 11564235426948) (L 25413638821 6766965536346142 25413638821 25413638821) (L 32405562063 8954173621598272 32405562063 32405562063) (L 32409232049 61962348 32409232049 32409232049)) (N (L 9575649051678728 15415754145832 9575649051678728 9575649051678728) (L 64322227 23129511976 64322227 64322227) (L 128723 6203737748031496 128723 128723) (lf 50497645672)) (N (L 15482395 13219121627194 15482395 15482395) (L 17343127581868 7895890987624492 17343127581868 17343127581868) (L 26511909 8600948797657102 26511909 26511909) (lf 197903)) (N (L 15829951401634 6555857423192080 15829951401634 15829951401634) (L 15833180767366 7472305472045110 15833180767366 15833180767366) (L 16805844525 8174203796737060 16805844525 16805844525) (lf 213313))))) (N (N (N (N (L 69253 222127 69253 69253) (L 6587436581 8737288508952592 6587436581 6587436581) (L 27560457 8950049110786102 27560457 27560457) (L 12815647313020972 12942926962724 12815647313020972 12815647313020972)) (N (L 11278859 219513 11278859 11278859) (L 31856089741 8878027877404702 31856089741 31856089741) (L 63283857 8882982122217550 63283857 63283857) (L 16593399697616 31193092176 16593399697616 16593399697616)) (N (L 21647138445 16518890971176 21647138445 21647138445) (L 125605 28498241576 125605 125605) (L 8811378329097370 12942114313224 8811378329097370 8811378329097370) (lf 17144231350488)) (N (L 49100427 15419384053818 49100427 49100427) (L 8740695583 8741140557774892 8740695583 8740695583) (L 64346853 12116141563924 64346853 64346853) (lf 215313))) (N (N (L 9703941 214357 9703941 9703941) (L 31319216807 33323806736 31319216807 31319216807) (L 62235333 8954172279420982 62235333 62235333) (L 8882986311862444 31182082086 8882986311862444 8882986311862444)) (N (L 11803147 219519 11803147 11803147) (L 15179469329 28495620126 15179469329 15179469329) (L 7755433910044820 8953903038656608 7755433910044820 7755433910044820) (lf 16271067733)) (N (L 28093784713 17480964701228 28093784713 28093784713) (L 48058007 8457053701960744 48058007 48058007) (L 65119 31979527176 65119 65119) (lf 65918651)) (N (L 25677872791 15418975371328 25677872791 25677872791) (L 34275686071 34139077686 34275686071 34275686071) (L 64872167 8600949602963476 64872167 64872167) (lf 210207))) (N (N (L 6907426824589445 217441 6907426824589445 6907426824589445) (L 10492233063875594 8738525459543056 10492233063875594 10492233063875594) (L 14918915599 8741142436823098 14918915599 14918915599) (L 8953355324476622 14318930272304 8953355324476622 8953355324476622)) (N (L 9501844199707654 17336668014096 9501844199707654 9501844199707654) (L 32392958609 8457052359783454 32392958609 32392958609) (L 108231 82015 108231 108231) (lf 34021427925)) (N (L 10757 58769475 10757 10757) (L 11056284949046298 8882977021943848 11056284949046298 11056284949046298) (L 15491736379552 12942920671244 15491736379552 15491736379552) (lf 8918858818762940)) (N (L 30115185296 17347405463587 30115185296 30115185296) (L 25954187953 28508203086 25954187953 25954187953) (L 33483510503 16240655521834 33483510503 33483510503) (lf 197931))) (N (N (L 4461063 207213 4461063 4461063) (L 14642600485 8881874289082384 14642600485 14642600485) (L 21274129 8458843629594688 21274129 21274129) (L 12955629021876304 16244152522820 12955629021876304 12955629021876304)) (N (L 2285640201 16518888349726 2285640201 2285640201) (L 48064147 8881051534403614 48064147 48064147) (L 42523 12938356202504 42523 42523) (lf 65400503)) (N (L 12528190825606 13425310200886 12528190825606 12528190825606) (L 8809174868251802 7893829403307052 8809174868251802 8809174868251802) (L 120483 16376747580430 120483 120483) (lf 199555)) (N (L 60117669 6414432739015696 60117669 60117669) (L 100933 34154282096 100933 100933) (L 62773995 51462212 62773995 62773995) (lf 213303)))) (N (N (N (L 99973 213321 99973 99973) (L 14105727527 6556132301101072 14105727527 14105727527) (L 22553965398024 8951011183467574 22553965398024 22553965398024) (L 32408721069 13494293399588 32408721069 32408721069)) (N (L 37558923 211325 37558923 37558923) (L 8316454742348964 6556134180149278 8316454742348964 8316454742348964) (L 42563 8741145926484052 42563 42563) (L 16593398636720 32810002536 16593398636720 16593398636720)) (N (L 23794622089 51206188 23794622089 23794622089) (L 16792832002196 33866971176 16792832002196 16792832002196) (L 49757 8174887233413128 49757 49757) (lf 32831035)) (N (L 38141965332 16518895689786 38141965332 38141965332) (L 17062196791 8882977558814764 17062196791 17062196791) (L 64342693 16376749153300 64342693 64342693) (lf 211225))) (N (N (L 18094597 210263 18094597 18094597) (L 46486181 6767925729979408 46486181 46486181) (L 58034829 8457468434743354 58034829 58034829) (L 15195754063 13494294972458 15195754063 15195754063)) (N (L 23257750155 42803216 23257750155 23257750155) (L 10703752284622864 33864349726 10703752284622864 10703752284622864) (L 42567 8954180064049264 42567 42567) (lf 13097123365570644)) (N (L 7329364009621640 51211318 7329364009621640 7329364009621640) (L 93865 7894516061208616 93865 93865) (L 130783 11291505739788 130783 130783) (lf 13378667733375068)) (N (L 7824008820896910 17068653080640 7824008820896910 7824008820896910) (L 17480567059638 30113579066 17480567059638 17480567059638) (L 60657319 11704364717092 60657319 60657319) (lf 218399))) (N (N (L 10235399 197987 10235399 10235399) (L 16105367230114 7894512839983120 16105367230114 16105367230114) (L 6020685853485730830 8882979437862970 6020685853485730830 6020685853485730830) (L 17487022116046 16792831453232 17487022116046 17487022116046)) (N (L 21378702983 11566791020574 21378702983 21378702983) (L 16516476129424 7261196016713758 16516476129424 16516476129424) (L 102039 58542116 102039 102039) (lf 8883537143515348)) (N (L 28493292676 63014512 28493292676 28493292676) (L 25685227179 24472742956 25685227179 25685227179) (L 6381115388755739682 14318920835084 6381115388755739682 6381115388755739682) (lf 13449173917023294)) (N (L 26147 17484844941379 26147 26147) (L 50690737 33876932686 50690737 50690737) (L 33483510441 16241460828208 33483510441 33483510441) (lf 208171))) (N (N (L 8713 213361 8713 8713) (L 25413638827 8953342545420304 25413638827 25413638827) (L 29672017 8459668263321664 29672017 29672017) (L 12955629020815408 16383202090064 12955629020815408 12955629020815408)) (N (L 10876100105 17480961031198 10876100105 10876100105) (L 8527424342803602 8952244912832542 8527424342803602 8527424342803602) (L 6237280849675981850 19899885576 6237280849675981850 6237280849675981850) (lf 66973367)) (N (L 73411592 15417633194038 73411592 73411592) (L 49641133 7471891813004332 49641133 49641133) (L 30724709 12942921195534 30724709 30724709) (lf 206083)) (N (L 85543 7892176377756688 85543 85543) (L 60131973 6768205708162102 60131973 60131973) (L 65920747 16248977021032 65920747 65920747) (lf 212283)))) (N (N (N (L 99975 206155 99975 99975) (L 14103628297 8878300876265488 14103628297 14103628297) (L 28089931 8881054755629110 28089931 28089931) (L 63298277 49367076 63298277 63298277)) (N (L 40705675 217469 40705675 40705675) (L 8316454742345868 8456090287101982 8316454742345868 8316454742345868) (L 108179 8882982927523924 108179 108179) (lf 65922739)) (N (L 28097979023 14591657289772 28097979023 28097979023) (L 8470154775 7471616398224424 8470154775 8470154775) (L 59095765 14318919786504 59095765 59095765) (lf 66976507)) (N (L 81439 17479744648227 81439 81439) (L 11197297449266206 25012237366 11197297449266206 11197297449266206) (L 27577895 12942922768404 27577895 27577895) (lf 218393))) (N (N (L 39129733 210267 39129733 39129733) (L 61166245 8738250581634064 61166245 61166245) (L 15146255222924 7473268081597498 15146255222924 15146255222924) (L 12886153900119142 16792829880362 12886153900119142 12886153900119142)) (N (L 45425293 12803737941008 45425293 45425293) (L 25950509737 7260508821941278 25950509737 25950509737) (L 36375 35694088 36375 36375) (lf 66448115)) (N (L 7330465535301768 50415168 7330465535301768 7330465535301768) (L 65367721 7895890450753576 65367721 65367721) (L 24202299619408 42014732 24202299619408 24202299619408) (lf 13378667733375068)) (N (L 30241275537 16521179750484 30241275537 30241275537) (L 98881 34140126266 98881 98881) (L 29676135 16239850215460 29676135 29676135) (lf 202021))) (N (N (L 43848327 207203 43848327 43848327) (L 88621 8950044010512400 88621 88621) (L 32132402831 8954172816291898 32132402831 32132402831) (L 15195757137 31184703536 15195757137 15195757137)) (N (L 27824823943 12528863702046 27824823943 27824823943) (L 91699 8879677144858654 91699 91699) (L 65385173 29985175632 65385173 65385173) (lf 31780407)) (N (L 11783 65111672 11783 11783) (L 25684698795 28499290156 25684698795 25684698795) (L 117443 49354764 117443 117443) (lf 34291445487)) (N (L 91811 17486992433187 91811 91811) (L 13288409751712 33878505556 13288409751712 13288409751712) (L 17073763371176 25550733374 17073763371176 17073763371176) (lf 207153))) (N (N (L 22720877189 199029 22720877189 22720877189) (L 31855040165 22590017566 31855040165 31855040165) (L 59089615 8953348987871296 59089615 59089615) (L 32409246385 60913768 32409246385 32409246385)) (N (L 10884489741 13425306530856 10884489741 10884489741) (L 125619 8883525435584542 125619 125619) (L 113307 15964429144072 113307 113307) (lf 25854794590312)) (N (L 13843 17343528368182 13843 13843) (L 66421437 8949635451745324 66421437 66421437) (L 28625445 16243066722318 28625445 28625445) (lf 198925)) (N (L 5299825683971458054 8947707548285968 5299825683971458054 5299825683971458054) (L 60661447 8738530559816758 60661447 60661447) (L 61707947 62472302 61707947 61707947) (lf 203071)))) (N (N (N (L 83603 215375 83603 83603) (L 22726658697 25807585296 22726658697 22726658697) (L 104075 8952248134058038 104075 104075) (L 63298221 12942122177574 63298221 63298221)) (N (L 53302923 211867 53302923 53302923) (L 15183667757 24469072926 15183667757 15183667757) (L 11970670339859476 8954176305952852 11970670339859476 11970670339859476) (lf 16271074901)) (N (L 23798817421 17065547159587 23798817421 23798817421) (L 50163379 8949360036965416 50163379 50163379) (L 66435797 8175849306094600 66435797 66435797) (lf 66975475)) (N (L 10069198377856014 14594320924707 10069198377856014 10069198377856014) (L 25954184863 30112530486 25954184863 25954184863) (L 62771943 49358868 62771943 62771943) (lf 215325))) (N (N (L 43326085 207763 43326085 43326085) (L 31319216777 7260781820802064 31319216777 31319216777) (L 16247379036300 8458842824288314 16247379036300 16247379036300) (L 32409243343 31720003626 32409243343 32409243343)) (N (L 4165213707 13213484482576 4165213707 4165213707) (L 32397157037 8878989950086174 32397157037 32397157037) (L 114393 28374548560 114393 114393) (lf 66450165)) (N (L 7400970914441363 55617603 7400970914441363 7400970914441363) (L 65372841 8459665042096168 65372841 65372841) (L 30255981217 8314800625960972 30255981217 30255981217) (lf 17419646130396)) (N (L 30107057296 17483234322499 30107057296 30107057296) (L 42966744112 32262643776 42966744112 42966744112) (L 16270021161 25276530726 16270021161 16270021161) (lf 200999))) (N (N (L 43855495 209257 43855495 43855495) (L 6051088909 8951006083193872 6051088909 6051088909) (L 8389164117101710 8739906291539008 8389164117101710 8389164117101710) (L 15195742769 49374258 15195742769 15195742769)) (N (L 14177456430730 13216058474526 14177456430730 14177456430730) (L 10774259140674578 8880639217540126 10774259140674578 10774259140674578) (L 63069 114364 63069 63069) (lf 33353271)) (N (L 48049811 66668158 48049811 48049811) (L 8809175004832938 33868019756 8809175004832938 8809175004832938) (L 118467 32785885196 118467 118467) (lf 17557083503806)) (N (L 10280713976038404 17488621141116 10280713976038404 10280713976038404) (L 38467 33881651296 38467 38467) (L 28628555 32798490740 28628555 28628555) (lf 202035))) (N (N (L 22584560772 213369 22584560772 22584560772) (L 23801973389 7470652983365662 23801973389 23801973389) (L 30253883025 8458845508642894 30253883025 30253883025) (L 32408720081 62486638 32408720081 32408720081)) (N (L 9575653213215756 15415736567336 9575653213215756 9575653213215756) (L 96933 24471694376 96933 96933) (L 108187 12941309003784 108187 108187) (lf 50497644648)) (N (L 41760403 13426116558906 41760403 41760403) (L 97855 8458840945240108 97855 97855) (L 62247653 31175790606 62247653 62247653) (lf 206095)) (N (L 15828072088710 6766963657297936 15828072088710 15828072088710) (L 27561541 7894517940256822 27561541 27561541) (L 16806894181 6204153822991396 16806894181 16806894181) (lf 215361))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (packedGroup 6 0x815cb7a37e60532378a69813c92a283604b2d28ba9811c96a208604328ca03f2418a817fdc6da7fd5f2b03782d17b2c2ea38587220c79eca7ca603b0c7a0377b2913980bca6280b6003385a00274b60332388a6d80bc73674f602b28f8951809d13e44e9f61808ca1e29c601f40190964248a7179bc92279b601b29c82aa42683363d8d00e3d8601728c890a2a160132828e853f4d1063f4600f2878a720b5a00b422a0074418f25370cdca3708ad5800dd527d75ee77b983357ffce167fb5ffb38a9fed7fdce3a3a15ff325d8f1e44f905d7fbc7127d4df527d85edf7b791397facff61dd50f343d90f17f9ca4e7f8ca1e7ec5fdf29787460d68a0a3ae5f8f7e38f4d7f6ce4238f8ad57dec92a38f8d3177dc92277d4f5f3d79f7a1df5fd72978e461d48ec57f4c92228e89517f3c9222545fcb23d883621b5fc72bf8c4d7f0c1460c85fbf0c881460965fbb24889497edd0964245fb37e08a717ebc2f60c75fab0c79fa77bd8f217e5c2ea0aa9ed20cd5f0b75682d5041c2aa7d14103040800e0415e5728d8e85361cb967c24d772cf8afe7954d673598d862b54d633718a5e3588d7638b9f957c6c2922469f197e8c5ca1ae5f9f3878e657e6c5ca1b05f973ad9f9331d8c7a2b55f8b2939f897e3d13e4205f2b2939f297e2ca72420913e7cacf4e44e9f297c3ca4e7c35f2f28a9f2d7cdc91a7cd5f8774c9f831de9f7f4249f7b42590057ddd0827dcd13e44e5f6f07383197dace3a7d9ca4230d8e897d8ca4e36f87123a75f5f2938dbe1c98e9d7d6c74a0b19d3d7cbc7167cb5f573a79f5344e913e7d3cff61de5f0f2869f0e7b65f1f2959f1d7d2d1264485f4729487060be83357d0d04a449901d413d1064135f3f289891a24f9d8274c5f3b2938e167b68e9e44891264505f3724f82d67ccd04a4498f217cbca4e3859eda44891263d491427cac33625c8e9d7c9ce463719f23297873a3ae5f1f26c9ef17c6c93e41391063cf831d7c5cb3e3ad5f133999f0f29c9d6f75b91217c2cdc62978b8e2b58e4231d8eb57c1cd363995f033588d762b55eff4258f5d7bedd720c75ef74498f397bcca362a25eef42490964435eeb1c39d427b9c77a7b8cf4e7b7d13e3fd5edb3858e657b5c2ea7509ed30c79ecf3d39ecb44f8f35772ca567725ec70c083590eec0660ee5ec30499dd12d7cb5e2d689a57afcbe63245ebb3919eb73778eb9794c3a62d79e517accace2ad80ae0ff5eaf4439eab4258f2d7a9c12605d5ea33ed8f657a7cafe2e95e9b2c18bad7a5c21205d5e932f6812613d84a57a3d5fa1ba96057a2c556779dde63da5e8704e8a0d21fcb562f9887e1015e832f6849d79fcbca79c5e7b2d2844e7835e770cb875976bc9822619dad79cc1161235e6f28b895179ac1321285e6728f8e851f4c7b61f4501741f9015798c4e20498499303cbc23035e5f1e585a5796cf6a7798559795cce62ea5e53030840142ed0f642e5e4f2f38c4d792c30e0c280453bcd11a3bc5e472908e85790cf963b49dc578fcac63244ecb3b2800978ec1d21555e370c286c13decf7a4459e333e8855578bcb163135e2b7818565789c85a2118a0d3edd1163ed4f330b78eeb3ba8f31788ca0221d4e933ef90f63e54e833a089ea3a45e1f03089a5786cb3e2ea5e172cf8ba5784dde64314ecf2f0839a3b35e0f02d83fd779d11a3e950d30fd83fa0088ab612a4ecf0438c0a4308ece7794ee73b990d142cd1163de4f834308c093b4ced23e04b532a78ee642c48af1f180ba22b8b521fe4bd72f48bd62835e0b1569e073de91163e85e033df8f934468f9177bc4360e89e020f68aa22a99ded780c00e00483fe2ad84a13f0cbda12845bb09c85b93b6ceda3f05dff3e38eed77ec7c20228b221f85df726b89553e3d1163e35df33df8fbb4468fb977bc3fe21fc022128487321f89e621c5deb20f88753bdd07e3bd5de73e3848d778c3a20228b220f65ddf4328f6f43d8f6d776cbee04f84a5429ced24298a9d775c132774cbe61285dcf3e391164305dcb28b89aa2a15dc70e6809a0fa5dc344f8f4d070cb062e841bf06f80220705dbf0258b2e0fa5dbb04f8a0d76dc1322f684a976cd1024418ffd76bca5629f8eb628088b10b6c96e0b65dab4429da743a90252edcbb65428b7a5414bb72e08b865784bb32ed8aa22ec5da3295892226a89a5680c41e1039a01767ca5626c8a89766ca5623b883622d5d9704984e205d5d932f98c95763cbea1285d8b3938e4a2b55d8775283662f8c3020114bdf2f88bde2835d834219d7f4499049050c3020505d7b0c69d7741391063cf5d733ce9d6f449908575ace463af5d6728b8a365735d6320d8869327cbe612a4c9b3278ab63265d5f0b79d5b3d3913e3c75d573a79d533d790964535d4f0bd868d1afcbee28346bb1af8a0a1ae5d4b0ae82fe0d95d472c08ba1750ca520ba9d3974fc3060d65d3b1c39d2d74dccb632b9ce574cca462858a7174bc2b60cd5d2b29188ea29d412b048812a2835d270e483b9) (packedGroup 6 0x87ea24288489aa896a0a2897e2565c0625b5c1a257039a2532898292893c2e27e99fad890e1fa5ba96ee5b88da60398b8626a8dfa5b7910e0a490963cb82e188ae0a25c3606f88a8a1e291a02282890864498f3a7eb82820a4a06e5c1623357e96a63f2a232890a11287696e254aa24b039a2470aa82de7569f45890e1fa890a212876ca3687662435ba96ee833951d88ce23288fce2e88edeb61a0623728da06188cd5fa3f296a687e8a6288ca22e884623357ea1fa29896e288bca3680f61fb87ea22688adfb25ca6227291a022888d092422909644180e62e1910e3c9a21f87182dd886cc522d98d1d885cc3639f8d6e3649f91828ca4e38aa0a1884d70e5c58b863698e2a1c2a20f37e90fa44ed13e293913a3a761ff2959ef1844ce2e291a206368a11287fa20637796d2882c7027f862072978eba1bf9fe1880ca4680861ff2978a465baa0222e19082424913e4258f4e4438dfa8788da225c96c63ae9eb61bf951e0ba83357ecca1e43dca461c29fb13efd0f63ef61fb29196ea5bba0222e18da687ddeee37e61f380182e187bcf1e44f913a87ace2a293871e36f8e9d879ca1e38a82f68796063295836e81861e71c89f89878cdae37e5eb729887567ad61df05a8045845c91a24e4fcb8458a3685c8fc9875c2ea3d760ab85687853f2e1d65a98fca8458a560baa1de878a0aa5ca61e3875a1163f296a60baa1de8788a561668bb257ea1ba82a9721878e13257e61df57e8716877854a0aa8f5d877e0ce5c661d73f2a11628d8a560cb8e3a87689aa87586e23a18d36877a0ab82a8681877e0be5c161d78458fca0cb8a36875a1db2958a8a2a089120de61d784589aa28d8fca5a98e3a57e86e23a18d36833a0be5c061d30a49f35873ca3685c4f5f2948f5d872ca521e08ff63ff913e4418f4e4408336871c97237e61c37bd8ff986fc59a6e661bb2df9cad86ac7e620861173f2a1165a9a1aa0aaa1ba3d3913e3c7a1b586ec2ea2949d420cd96ce1c5a1765c561b781c82d65bea1b30a0a1af26ba02986ae1161988fca84596a638ea1a286aa18284b61ab5b6a1a71c3a199868c716866618b85d969d845e18a5ac60cf1c58da629482aa845a0cd867cfc63b7c00a41f8edd866ca1e0baa01b294a019865c6ba0c39dd30ea9dd1864c2aa0b5618f20f8a0d862cfca5a9832e0e08fca664868282aa1826f187165b0618703682dd860ca52808908244f8f4e0ba86fe85fc2aa0cd617b0a0831d74bca521c99d2d85dca5e82a4f0b7bd8f0985adda63ca4fcb3f2a16a545505742590553c6d00e3c6616b28da17285a503744f903585cce3a1b88d7e3a1616b0c1a16a1a09f9b38e86e27e6616f1528546509616b1d28681859c06a05d4fc30ea8fc1858cdc63588d873839f7a3614fcb1b88fc9857c9da26f831d856c2d6855e0063ff602b248a029854c7e62338821853d00a1e1614b1c487797f8ca467f8614743a90e5850ca4230d8e7d84fcdca2e38e0d84ec7fa26961370aca00d849ca4239f4fcb8498fca5455f7f2df8df9775ca467df4fcb5ac8e3a1d483061b083ae7758fca38ea12e5ae47df1f7808d3f2c5ae291a02242291063c99092425910e420913e3f295fa5a78dae8438df984bca5e3718eb9775cdde7759fd5849d6c25a9a126545602b35ea029849e12684b8e3a0c186c61b083ae83881327d695fa0e381a6089822a1288be62f68d1a84c96aa5ad8c62726613315296b584bd6b25a7a12b1c49fe5849d6b21bf9fe5848ca423a2611f808a11b42490964018785845d13e3fd90fa3c7878237e84320b75f7f7dfa021844e02242490964438b8637e610f0ac863610882dd842ce1e369a0f5841c2920c75ee72949ee5831cdf2448e0c644861031c182aa1de9ee27d160ff7d28ff9775ce461d38306775a0e183ece2a83dc722755ca4e75560f328a891a0a48d4a24fa0ef8258df17d5ca4e7d560eb34d8e8582bc91a0a4a0ad839c29a0a58045838ca620b183060d960df2de8821836ca3e3a360d720d8a0d834c14607e60672918a1a385a065833cf4e44e83362768e9d412ca2241260cb0b59eae37c5ebb1cc8a567ae60c744990fd830cf464259131412ce16369891a352904982fca260a482aa7cd60478118ded755dd560cd60bb377a07b297a07982dc9ea27b86c182cc91a82bcd4a24f49532488d962545f5b2989f5982ac74e7ae60a728a8d4a7c660a3369870a7d54f5f3d78335827c8a606f5edf7b7877d826ca56818504b24f904a415912642590fe450913237b8e9a32a8e5d825dd7e43f5f3b3699f397c4ca462869f113f3c6321a38fce3f7d1263f7609344f8fc9823d0fe37c608b7dc90f9417d13e4178975821cdd23768ad57dfdf7e1e05f5f2769f5d402d00e4026083452904343a904181fc2923529f3581ece2e3ae607703782dd799cd9679960730a482d5800ca521c9a00181bc922365a02981aca4636b8e2a1c7a0673a79f7629c60632448a8d775ddd61b1605f1c08779816ca621d49d3d)) (q (packedGroup 6 0x291a05188ec2b60cdca520cd4a6f2918a6d3a9ca4e3a95d3b2949d397c5ca5e7c56017295a0157b1ca627b162330dda0997bcca5e7bc5e7f0e69e7d79ac3aa79a5e0f0e99e0d7b0c3aa7b05db70ea9db588bcb567645d8f0ea9d8d75aca5e75a4c9f0ea8c9d1f8c7c21f84d3324a8d3109fc92e09f43db0e883d9100c3a610044070e98405126c3aa1264a8f2958a8d2a2ca562a24a872958a852a0ca562a043ff0e983fd0fec3a60fe43f70e983f5256c922256494f248894d255c92225548b729688b51fec7c61fe44ab0ea84a9127c3aa12744a70ea84a5128c3aa12848bb29688b922cca5a22c48bf29688bd3b1ca5e3b14eb72978eb53afca5e3af45df0eb85dd0d8ca620d84357298835574fca6274f435b29883590d7ca620d74ebb2978eb93b0ca5e3b060e31d2a0e188ace2e84b62231d0a0b97decdd27de5e930ea9e9179ec3a679e5ddb0ea9dd977bc4da77b5d4b2989d490d9ca620d9621f0cc89d62254a6b0ac8a460b7a00a29a621320d88753cccf3242661fb01a80f185fc24e04049e32868e1636989e185bc2b218e5f173769f1535acd8e35a9f9184dce2e7ad481f2e1881d84ccc168216113291a135810ca2a7eb50270baa0013f2d05644c4f2f295a04129ccb0a2ea494b291a22229c481f24880e63f2897225a82de3ca8f2e43a9096409910e2078dfe1f38d36252610b43a896a409882182bcd4a80aa0978258df581bc196067804580aca2a82b5f470398b868875d672918a715bfcdae37c56fb3879f1148adfaa0b850e70aaa1093f2c9222e18f4e37e896e442910e43a90964098f2e20782e21f382822534f4f0398b863cec2de3c9deae37e4cd328c88ee21a49e38318e65254d5fa3f2922a334895226b89b288c4953278895238b8cd284b8dc62978eb631486fe48a96a63f295fa3d3854a1dc900243a90e63c98a362a088c235f8cd73838e7e2d98bf23354f2757e96a6334895238ba12e1bf8fca278922a3d3854a3c987723fe91263cea11e5be8d7a28fa02a424c6023a14f2788a87723ff91063c990913d3d70a85b96e5334d22a25489e25a98fca57ea06e75996fe1529f461e18ff63fe8ffe400913e449910643a8f4e3ce9102439a11e3345f475c389aa89756ff5c289aa5bf5d675a995fa3f289e2254922a81b82f6844854a1e19d663fe91263cea11e40090ea4398ffe44191023fd913e3d38cd284c9531759c2aa1c19ee5334d5fa1528e2e2978e562df8dfa37f8da225c8d363ad9f463148cd22fc868239f9eb67599529858ca5285f613388f8951847ca260a49fad844d5fa3f296a6278895248aa06e38b8a5e5c29ef2858a23a0de606f38b8a5e5ba96e65b88b7e1528a361e18ffe6cd910623091023c98a8237e89aa25ca0725b75b372978ffe400910643a91024398dfa3378da23148eb548ac9e25a9922a57e56ff89596fd48ae132403ca46847495327896a63f295fa254900e26b89b248aa231403d6a657e8fca278895281b900e84497225c5854a6cd87721c086625b65b3787f8ff63ff913e4418f4e3c986625b69d4254e836e50c80da8949b360b8611338a870a844a16e15287727d58ffe25c91063c9a1db03982dd85be1fe858a16e50987720368ffe89491065bf8f2680aa1b70a082e1858c36e892952d844d70a15287727d58ffe25c91063c9a1b581bc9525b9854a1e18ffe4418f2688a909303982e1403d6a22919fb25c8854a847495387e90925a8900e28d89525ca97221528b7e1e18ffe44191023c98dfa37f897234da0720b597065c0c2827f3495328d8e2a1c2a0a25c6854a1dc9f563ff89724418f2681c82d65c082822545093424a06e5ba602338d8e322b55b370a0a1d9424ca46808909242590064439b367ec878615297216cdd6e65bb8b7e3698df948bc9ee2828e8d278e11227889ae5a989b257e8fca88c922a38b898625f8eb6884a22e57e89ae38b898625f8eb6287a2421f38c7631e82f6858922e25e9b3638285e217f8d327e48c2a2c96243287893a5ab5023441902124ec91a0a49fae75d89396cde16238b8e8230a8ce633b9f9234c85ea5ab82928949b3610c9b2d48bcd367c09f1a48b62335b8a2565be522b291922a5b780e60a4a02280fe00a0b8522b7eca259278e11280f8dc62788d7e38349e33f2a11280f95fa48a8e2e3718a5e3ad8b963398d7e3a08e7e17889e228f8d328589f9288be25648b6163895923148ace2e3718a5e3ad8c7a31d922648a9f028588e0e33985e23a061db80a970580fe1125a98fca57ea232890a03e88b971580fd6a684495fa899a1da28d8a6280f626b0ac82dd899c70a039a2525bea02a0a082e2898cf264418ffe1de62435a9a11257e8fca88c96e288bca5688b623388c8a1e7eca25a039a02a0a0a24d88cca46039a02242291063c982e288ac2820a4a02a5b762178708771844d5fa3f296a688ca1fa38b898625f8eb684496b226aa212039a2525ab6213489922a38b8a42885500f88a97153d2d00e3d261fb) (packedGroup 6 0x7bd829280aa04254c96ea1cf86d28bc649392497125c3a4a30a4a279924dd32422a0069249d32422a0064219d7e0a4a02a54c96d20da82b27ca94293fac6765a9472b41b8fea1ca649f0a4a111926e40a44564975aba48e5ac5e2f2f69e2d924e37e5b5648f0a48a26922c2ea7bedefa88064877bd831d920e04291fdd72880647b1c691058cbe32e227647741996fd91cc126128646f8bf908191ac8f222e646702ba1f9918c7ca283645f1f3886d916ca1629b645732088b1914cd367fd644f1e6a229912cb3e7f662830378b7a8b85f5f7dc9dc27d796ee0bea281911dfda3ad64437df95f990fcbee04f84a13f5cfd63f49efe90ed1467d764370c19f9990ccda637c642f2a984a190ae3725b1642703695f9908c5ca907ce461b0641b3858da63978dee32a8e998e4c1828e488998b5e2d60b764170608331904c5ae0f786358dcc2fa8dc640f0f6800e0ff640b0ac82aa506836a5466407196867257e8b7e37fa1e235296d5900c67257e5ca70368a696ccdca624d9b318ffcdae37d63fb0ba9d2d8fdcc623859f728e28ea205e86fe0d863f30ba83351fec7fa26962770ada2758fbd06637e63eb40c91458f9cf6244463e304781758f7ce463b163db0ba831d84ccc2a84c63d730da3d32438d218f3ceca43063cb28188758f1cb1a1f863c306880458efc7e22c488758eec0b610163b78d48e8d8ecce3a1b88e8d758c8f27584f8341d8f818ebcbbe3fc63ab7e38a6d8e9ce2e8e8cdc63ad4ee33b880098abd022419a2ad8e7d042423639b1c682fa88e6397318889e226896e8e4c9d60cc638f1bf8eb98e2df7240d8e163188e9a25a889d8e1c7ce34d9fb98e0def60c6637f0aca0718dec7560d663772808e8d83be0ee24f6033037a0318dcc722858636f34d893d40bca4e0ac8dbe40b914e3a6636b224a0823a663670aa81820b4a2cf801a2cd8d8c9a20d6635f1f981828d7a2cd86ee1ba24f635f40888218d6d02220642db209882224d82d98d5cd3625687ce8b0e2c2206635328088798d3c07603d634b05188798d1cdde1d58ec58d0e2d681c62770bea2758cfce168c7cda68c7633b0aa818244963371d4a3333918eb98cbd0423d6632b3858e998c9c2d68c8c97237c631f3188e998c6c07601a88718c5c7ce21a631328088768c3c86a02087e18c2c07a05d4dd77cc82e1174cdd61748d318c1c9d23a663032768e9d8bfddc27dc9f5f7d79d2d8bec9767698821680c9aa68062f77fc82d18bcc3068bbc5ca83886c21ae8e4e79a62eb385a2e73698e998b8e26a7aba1e18b7c3060d962db01b80f58b5ceea45442bf011827f0af827d8b4c13277462cf3d5903e44962cb89a9eae5bf62c73b28f658b0c96e0b760332dea0318afc96e206603320988221f3896e25a82d237b828280c62bb3698e9d5c0cd365c062b78088e85819cda681962b31f988958abcd4a811cb7a81162ab2c38c4d8a9c83a283513f0b2913d8a5e29641162a326c8a8175eca2a0a49d7a80a629f0aa82ea0cc4e7739d8a0d8a6ca1e75982ea420a29777083318a4df7675960df1f9a0dd8a3c2ba011628b369a2873858e9d8a0c71a0cd45cf365895909fc5ce09f627f20d88b189ecd4a288a08f24f9f3675f8972823627738a871a7555de77499de615a6273275889589bc2ba09f5f437d08819899cbde325625f38b8ebd41ccede41c625b3778eb9892c80241761c78019066871a071890ca2a7e7621f0a4a02a86edf320b4600f08680ee439488f2238ff17e5d0667e5a00e1f3a03334d8959807deee29d600f2de8dfd7e5d0224198b7a205896a37e5f1b38b8eb57b2cd6a3ad5e8340d889179cc83622d40b302c89a576fc7d67ee5d8734d82822555a0328b8a8144fc2be0115127292a21d446ca2a7b25117291a00d441ca527e551032899f1943aca4680750e72989d85436c2fa43950d7152a1b93b3c4c63b34afb291a0310eecafa0ee50d328a9ed9431c3aa43450bf0ea9e8142bc39679c487f0ea887d42ac41a68045bb0e785b9425c42276f433b29483390f8c3960f84a772918a75171c39e17145bf0e785bd170c39e17043eb0e583e90f9c3960f9448f0e6848d0edc3920ed43c30e483c1225ca4a225493f246893d3a7ca4e3a7433329483310cfca520cf4ea32938ea13a6ca4e3a64eab2938ea9228ca4a228489f292889d224ca4a224489b29288990efc3920ef43b30e483b140bd09640b4f174258f153d1d0963d1506f446906d3dad11a3da50a344690c53c4d0ea3c450334419031419d106440506344990613fcd13e4194fdb44f8fd93b8cff23b8509f3fc90d941fcff242f483341f88313bfd07e3bf507744590753b2d1163b2507b44590d53f9d1163f94efb4458ef92a7d0aa2a750774278a9d41cd0ae2a7506f4288a9d277d07a277506b41d89dd419d06e277506341c89dd25dd06625d5033418897540bd06a25d483340b88313b8d03220c400b3b880093b5ced6002623f369a0f738a82fa83d43ef2cb83960fb6053))) (q (q (packedGroup 6 0x7dc8e9995ec7a22a2657727a89ee1b1608b37ca08a3a6596729282b236b87e6037a4fe6599ff195ccc3e14947f3752a5720d990e628187f222d657326782c222d8842011656f1e69ba195ac4a22f98bda346656701e808225365632de9d1981be53e81b5ecb38ba1327b24977410897581be06e2f8e53e0d8835e0b08be1957e0863b0655b03b80ea011655704781b9911cc8220d8d1e22c8b922e6899a9115f233919f21954c36a1cd87ad953ca0221a654b1cd83061b065470c1835d950c86a280a1417bbd6fe7bba201068c7f206888b594fc2fe0ae835989bc2fe89b653b1cd835d94dca423128e8994cd086880652f34da0c994acc3a3a264b30aca4b18a3c2c28a3652703782e1941ca329415f0b0a482ea7c265238d88a8a7f7c9862629fdd8d8c9ee27a87468d8a51f1d18eb9946ca4e29294bd7d7cbf27d765172618eb990aca3290a651336ba0ad8beca4a1f9a2f9825e09624f650f2de9be5874ca260aca1d1942c2ea85865072428a8d940ce1e39a64ff037a26988ecda683c5f0b0ad9f0a88e63671f9a36593ecc8206e64f736b8da661364f32628a8993bcc3a14b64e3938a4f293b9c5193cc4b21329a8593bc4be6a364e3703a4e270064eb12c84ce71a64e71309c95938c4b669e64df30e851d936c2aa7c2a1618d9c0de8d964d7451a1e92d1df7629b4b432d18b42269649b2c0a499934cda636b9475933c2b20b564cb60b95ce1c9993d921cda69215edb3f29ed9931cda636b9831930cda636b983d92fd0668018dfa25c82d592ec6c276386b992dc01212864b30aa957992bc8fa2a364a713d8fc190bc12690b649727089be75564930609af1922c56e14b64873528a2283b642b2418a8d909d6fe902e08a87a4f933e48fa5901cdae83c63db0bd8a2a0c8631323a8a6d8bcca1e8f66297287a489315cc565ab5f6f3ae8ebe374a1327e49f373648e81773cee630256db2f08ae63029dce12356d73e3848d50bc72686653c728d890630da3127d9522330d9d61375c7321b485ca82d4c575a996d60dc83762898c560a4922250b96da4f180de30d9f36375893d7d7cc523445f3734d971f1bb8e815b6e0be34d86ee7d75523801a07150bd6a650b86765ae542f0a4942d488c2920dc8376509952e0aa96f634d95225c78a367fd96e64888376509837254b95225c7972288896d9548d52219d97193f8cf463f856d75b596a67db865a7cd627b03682e183eca4230d886980ec2f69215f375a9a03a5b382b20a48a261e89f3580ed6a60a4a4aa9029d32422a00619ca4260b85f6f31596b57cddf3634d9f5f30d8e815b5d6d65a95d833528df15b5d6be0a486765b59d8289e970d760dd32923a2f2421571324382615b5d6ba5c496ce5c996d55c4c2b25c45d2f0bc8edd5c9dd32760a0295c4c29289e91165c44c5731596ad5b2e2427d28f51488d6ca8dc4c575a98c5654692215bdc2aa0ba8292289a1ba24f90464169dc23d29f6e0cc551b19696a5506cff23cd522348883720dd96da506951a0a48a3628996f680e951d5bdc2b29259ff5506c29228d8a260ba82aa506a296037a1ba0b48d368019ff63d5a429506d41a36f9d2e83e8f525079d7e8db9ff55b6c29228d8a260dc96da546953a913953236ba47a83b82f634d9ff654756db0a48a3628983760aa96f6901972638e8e2e5b6a4a67d78f1d5c9c2aa0a48a3628980de5c9a1b991ec292289a4437eaa37d901d41a50c8dae83b8e2e5c9cd361bb8e855bdc2aa0a48a3628997265bd96d2037a1ba0b48d363c79ff6770a39a5ba56f70a489b291396f55c9c37650aa44e50c55377d28e65488c2920dc8376488942f50b972654d62978df9d7b756a3f954de27a54d57275af95230aa82ea75ea02a88781ce8a5542f89e942d488c3720dda406488972654c90265b4522324689b248895365468e1628c8a8223b952231887e640b522326c82920baa4420aa92228fe96cb3d5a0067ca522328c8a8223088ee03792225b2644350ba00250664070a48a260dc8376901867654c96d291e96e9901e40650a95325ca8e461ce8eba2618a322a088c223b80de48896f1901c9b27c9943254e96f728c8a8223088ee03796f6488c7e68d94c5731596ad3fac07e05d4c575a9865a3faa40691096a65ac836a74c908a801a4b20a4a492929a4ae289908675fa1161ed893e34d9ef64208a460b582e20a889720ac82a60ab80d64888c565b18e3a0c187361b1836679a8bda3a04c577dc8a2624682f638a831a3fc8e9a0528c623158ee192ce37e506649374c8a260a4908675f893e34da49192bd08a80190867bd829228986da92b649338b87a279164435a9837e92496ce5c3a37e7aa910e36b86729106493072a4925a964af7eba37e5b164ab0a49115929e37e5b6649b2bf8e81925cd367cd603b0bda03a87a64930a4a499901e4963faa4065ab400b2d480ce00264075a9a49290197125c382928bc8d4a43f8f228c964075a99d32421908a419a2f290197258bcdd7e) (packedGroup 6 0x90d43930e483b9798c3aa798504b293904939cc9aa39c65230dca5219e6ca368a8679738a870a8ae679338e86e2799678f1769f799e2c8ae768678716b8696122852617c852181fca2a81f644f9139f1d9e0cc629628ea17e2ce161c59f899dfe052237908e8518ce19decdda3749fda7e48ebd9ddc8c61f988919dcc3062988e3a2908a0d9dbcd7e3a0676b243886d334c7c21f28cd19d9c9aa28b9fb99d8c7c21f28a3224288699d7cd4a747675b26c8a322a266133948a0d704cc9222f5bfb11883d9682d29e31892c567de6124e150ab67d9c1242a9bfa1099a09967e59e71867571c88e9e9d4c9720cd674f007803a05da74b243a0f91acc6b22836747822851d9d0ce3a283673f23ca0fb1f087ca83e673b240a7319cdc7c21f28a4230d88799ccc7ca1f1a455710cc3a1bd8e81704d9f66879c121049c419cbca1675ca4599cac4669ba67270bd91019c8c9ae253671f885a11d210c19a21088b59c6cb663444e7328b894d336c5423364e6339889be39c4cdb3008cd99c3e70e5aa67171c6a1999c4e2027dda1e99c3c182505601b26f89da806640b902a1e19c2c7e221a670717a86c19c0d4961c694754acd2b24ad8ad5903cb4a10d8b0a90366f3126849e004a6f19bfc3ae0ea86c9929c12692966fb34c8ad5781c09a78150970e590959bdc0ae03c660b01fa6099bccaa60f666ef04984999bacb0a668c07e0f6597366884be65c66e72d283f99b8cd26170668b664876e9a266df0bea1619b6cb0a11ca6d701c83d99b2c45a9b266d31c897dd9b3c5e21954ecf2ba8ecd3a4ce9216f66cb2d2a6c702b84019b0cbc21234f3b0aa8f397a8dea20f066bf5f697ca9aecc625e766b72d583f99acc7265d266af17986c19aac0b60fd66a75519772060943d9a8cbba302669f1c587265cc669b02b83fd9a5cf92158669302ba68f2d283fd016cfaa3db805989dcdbe89d668b2958a620e066871c587121c295659a0c096997667f1c6986999ec44a99dc0ae2d583fd99cc116123666f35f8e8d99acbca1236667026a65d998c09a0fa665f2cc83e9309cc262b5665b0268b2e0fa66532f9a651995c13232766532d58ca141fd07e3e26633045a63215543b32d59e0d016c05a0ec664f12ca64b0139d25991c0c202d88b5990cbda1399e6998fcaee98da63b7778c0998dc05a74966333e4848d98bc09a2cb9e071579e060fa662b2a48a9a3026627043848d988c7e62318895987c9ae28f8d7a7ee4c7f31f87ee22c660728e883623c8c2e980c7d621a40772c180761f865fb2bf8b0e38365f72318a6d8e7c0b6969473f0b1873e0da83612d1c8d23188b463a6896a29ba39e22465e36a39c0e1359c95822c49e12a812614b5a07369a0894c5ca424c559fb4dba1d24b9531738b86ee3a185ee4c586ee72f59f767e842a107843267d59fb67e842e1059a056fde5e272859fb6fd99f9978dc2e1329aad974e5e270b659f70884be6a761330959bc1848e12284c9a861309a7984cc4c697461236a99c2a12f9c697a7c4160ed5c3f2c58e814c5e07a888867297d93161bb8e2e3af85ae981a1222f3a59d4c5c5ae1bb86ba70f92661bb8e2e79185ae1bb86ba88a8e2e3afa07a376a12219c9e9e2f39c3e84c8d9282191ea4c89f66980931570fce2e3afa1222f3a13298186ee81ea2221a1a61e983a5fa9699c3d987c68638b8ebe8488bce84c86ee799a60616ba07a376a2223648b161878672985840270f84a6986c01200c829d985c00e009829d848ce2e1bba121980cb7e7135c3f9809c3d97dcdda0fe613338b86ee98185ae81e8ebe888a5f684c8e8a3a0a0b6364a5fa189a5f25cb613381e8dda38b8ebe88aa13219c9e9d84cc67281ea60638b8ebe2f3a5f616b86ee88aa22296786ba73b862697c96264b292ce5fba1322df97e97a7cce67a7412f0d1812e06c65fb0ea8be697e84a5984cb7a4e2659f967a565983c02a00ba085982cb160f666071bba53738ba535980c68a71152eb1838e81479d1e64b9a3ba4ba65ff4b693068e691c197ec03a82165f71bb9cc197cc68a71c65ef3c6909997aca1e8ee65e723b8a81978daae12f9c71977cb7a73b65db9268ba5975dc226a784ca72365d31359c01973c15652365cb07481ee8eae3aa0cc65c729b9d7375c8321702c3a20ea9c09970c68a6e465672f9849d6fdc4226fd63bb2dfa1f6759412b04aa56605d432b2d5a3b90c5c3162708329363ca3e30a8d8e39f49bb26e8a6d96fcebe3b08dda7f665bb1d1a06d96dc17a0a88355802c8e20378a76802a26996cc78a6f065af2af8aca32565ab34d9eed969c4063768b563b1644723ca445925c2b636b8726925a46f91b9d657b2cd6a7b28d19960d066801a581807c8de807a055968c3960e78635967c6ba1b0830e128659b2718891965ca1a29b616b3d690423d58a5296548272de80de0b7a16a209659706087e640ca59327188958e0e3823d4658f26a8a2e2a2658396096fd962c9d22246587419a055960d7020b5657f)) (q (packedGroup 6 0x53082ea97282aaa209ee5972d4c228a82eaa4f90867bd8322426900a422a0064209dc27ba82aa1e182de97280caa3694358c0e1a65cb61bf0aaa909530e1020aa82ea28a94c286fa93e4209086422909a7709ef6801900a0cc83220b7878607480caa36943986fc8161db82aa0baa86a7b954c320585ca840862285d94c26ea5eaf36687d62565ea335c8d3179bc7067f85bf320d88f621d586f2379f95610c28292f54c36f08a2a0ba839e0aaa94218194c217f828e0a185ba6fc9b763f18fb63518f660ef85361e18ff63fe8ffe4019dc27bda0067ed83320c882dea4f8092042939e3b754c318185e217f9bf26ea9b7635185ba0189ea1520c6026f0546b154877d504c6de6f04817a1fa42a205a58e94182aa504865e51aa07e60ca282530546b64c94de9f59841504cdea0408bb250448172058dea0ba9eea51aa102829987e5f88b7a9419482239a302a2f88ee61b546b205946961ce1561e1546b0baa0a67ba973a37a865e2ec946a1b7a90e6ed546b37a8bb21db946a5e9581b055832151acb7a9f7a1bd205e1020aa9dca23b890a23089aa0ba8a2aa509ee60a086fe79b8e7234d87c21f68816a53946a61ca30252248177ba82ea0aa88167aba302606694f37785ca8f786061aea94e88b82ca195695714f8785a54cdea1a05daf76b8c8223e89e627a88b22668eb5a53c5ca90886ba0ea9e49a50e1927e9a941a52c71636982aa9f4a01a270d0822709d55a50c2eaa5060b3288a0b1a36c2ea0c883321e18146a3667bb05b8871863ca3223ba7ba89f513f44f9e4a86369471f5a7658d6e35a42249c32709d65a50ca2a0c7693f2869d65a34c70e5d263030aaa3019ede14e444546b28ca8d277289aa230890a23b946a9ed693b1e1a937a468ffd9edc9aa51fa1922de87e60a0a7b5a34cf228018eea7d28ffe4448e621e18cc637f546ba469463154a8d1205d46a2059461a4cc9728fb692f1c19769a4ae0c20c86927851912d205c7e62de8815a48dba267c84266dd481728b89aa205a7b63cfa179a47e1c21e1691b2de9066205896a815691714c8d11a44c54a1e1690f2de8b8659c690b36b870e77c69071c18779a40cda68ee68ff320a8e99b4c7269b468fb0f1852da3dd7b63209791a3cc5525ed68ef1519611a3acdde1d3a3dda36c17aa36477714d8775a39ce2e364c75a3ae4d6f3648d6e2b568e31548785a37dd8a28368db14c8259a35cb7a87868d33ff8785a33c9aa79b68cb14e96c1a31c80240c638743ea055205d0664088dfe8e18815a30c5525f268bf6f4865e2ec68bb77ca4af3ff87818c0c0de06087e68b382dd842cda61c5a3013cecf3a8428f2976bcc8223ea4ae76b8a81a2dcdde3ad68b323f81a17abc8267ab87cea2bcd369d95eaf0378b7a0b79eae37f68ab12c9c2da29ce163879869a28cafe2e85df3419a0063f4a1e25bf82d60b7863218e8d2609c9df1a27c7161c3983da26d7b614f96b1a25d7b61529611a24c3c693b5df31709df242567d7352a7d5a23cd4a399688b1c597c13eecf7e3ee85c1a21cdda3b168831c3973da1fcda61c58e16a1ece9e4539efe94267cf7709f729f3687738ba529a1cc48a14658e388f98e1a1be86e6168716625686f1c18722638686b5de87065d768672a98c3212a8521a18c2aa876685f2ab8abe2e94de72af8ad2379a7c1984cad22b287ca984684f2ab8abe2e85c132af87c62b287ca7045413a139411a16cb7e6f968577dc8ea5504d412a14c0de67c684f2e180e6692684b04099f1976df169766847a0c97e58c0cdf243e9dc27dca302858469b0368f390e6c39a0e78699a10c3f60fe80be2d7413f04f84a9a0fcbda129683b0e883aa14668371cea7ea2a26833036a82f2dfa2e1922c3c6922682b2f684a99c0e7021c88726516682702980f1a08caa62b18d9da07c2aa905681b3778ec1776ca5e77681262838e4212963c32618ec5066c19a8f0681712486c5a04cbf2149680f5f087225d7680b91d9129a01c63218e85c22ce8a9d90ecf5690e6803801a1859ffc79a6f067fb38b8e899fdcda683d67f31ce9d699fbc4b26dd4c1f3078ad59fac9868cc5dbb2978e4676e86c59f9c0de8d551234488dfd83dc2aa83d67ab1c387065fd66879a1a7aa56667e3003801206c67df152853e57e5f4f1c59f4e9f4ddc27dca7d19f6c53a1e167d71c382aa8b296fe43e9112770900a0cf81da1e067d31c5a7cf8ae89da85867cb1c29ede9e567c72e48b9a7f667c31f18926269415f05781660115b2f7229c9e24d9b2d9eac7069ea61fb029a1f92a7ceda2a767bf46b91b601151d747591da01164f30d7836227ba4f19eec9822a167b77f38e7234d87ce76acdfe76a88159ecca4e7dc905e272a2b99ebc8fe2a1898226288b628183559eac7021c2958198fc4d698f662f107a62d9e9cdae8ee67a312da625993c4269935e9f2b89e9d939c4b293964231d3a42120cc7be20c5f2f0ba9f2d9e7ce167d865e728ca5e590dc132126637b0b1a3790eec74a) (packedGroup 6 0x1f6894d865c8e29f99f11858e80242260eb060a395826c1022ec90a97e5c28294b58432dea9ce237908a6109f957b2deca235a391813c1828136047037a045813e3927b2c96e2274ce330085423384b5334e8b51638c83632298e1080c0de08049bb3d69dc2410908226e88956f4e606a3758e32b59d8a81358cb37787423b0585b20d88f29155803231a35a97d57ff6f488762cfa8a159ac8de8814ccf2dea77d174cb7e878425f94183325de85d20978a420cc8cce38e86e259aa0ea880908675f8a1e7bb934e5fe566b09786e238ea19a1bf8a421729f9a1ae830e3a28c4a30884a14d3c29224f4d6b0518315174c5d20aa8332097a7926388ccf1748332866a09a0cc85d2287865e59a45d30cc977a0cc85d2333a202421908a7bd90668018d6a4d38b7a87897fa0a4a2f14d3d8028df98cd35ae2024219d7e287825e1748e2ea43a1420a4a36d333c5d209783323778d6a333a96a4d398ca289a67d4d3ce2e8e3a19935ace2e35a45d3097a792097833285885d286593524d3985a5ff9eca36ba39a89198dd865e8c609745d30cc825e1749779333cc4a05b86f679c45d33778d9638b8a420ba8a1e880a19a421908e1bf9ef68518ec631485d22de88de3378cce2fc8e8e1bd832213496a5174c5d25df61632908d96a548dde85886e28ec8c4a86561630aa82ea896965e03982de3c79dc2a1aa161a5ac6e2a74690f0cc97753c9cb7e3c9a071a31cd9686686fe28f8e2e0aa91160a0a77b9459fcd99fc29299f66d30a4977599fe86a44158e3638985959ae96a252a1e659a647734da431896ca1ea434d8f0a0911535acd6a1bfa25aa544d6b0aa82ea858a19a3d5952263245d338b8d8e3778eba3ad86fe86693524d38d6a1749f918c0e77a3ae620f1f689597b2ce2e1639ec9881c8c662e609b9b4a67e6035fbf1309b896e0db761039b815fadf560cde9be1de433309783325fa82ea0cd9fbe8268b7a883609b7efa09a0ba9f4e93682820a4a9b264c5fbf1c5870e197974d79dd0b20fa43335fa8332a229d470ba82aa7b94333880909a402908a80190867bd90827708a1e0ba82aa0b79fbe0cc57eb0978dea38b97ea3298b7a79d8a366f998277c5a8a27518e7d5fac25e79da20628da9ae1bfa58e8268e2e0baa1025fa86e23a1a162936829234d8f5691d98255fad7ea7c2987d881e9ae1bfa58e82682ea85da102936829261f5e77881a8c6097a8826f1a9b679d6207881825e79ba9b68c06207377825e38ba2059f4cda69f4a385a74cdde86569cf2378a757b2c90e7b2a141a66d08229d69334278f897d9ce2e7d968c719783358f9cdae750a2478f9a055889c2827eb5fbf05e80ca7ef620f1de9ee6a4c8ffd833cda688356473688ec50cdd6460cd82ea29496210cdcdea09783368268bb25918b8683380e6891976e1b89bb50cdc2ea294964688983365a24a530aa8a52369a7d21c59d5643e8f1e85889ca37e82dea318f550cdd64688982aa0ba80e60b78f1e770a88a0cd6227287a94a2529621872cc368ec56470978dea591a09aa6b8bb296386fe0ba9be62de8b8659c986f0a4a4d9591cdea591a1761a05647097a1ca59182aaa66a86a875564779ba202422a2265938b7a0aaa1c644596460a08a3e61b61cb0ba8e2e37a86823778eba3ad86fe1918c7a6e0a19a872a10259261cb37a8b866f9a1ca2eb840e2c29b75a72d9f26dd84126e05fbf7ef878585ee17a7f369c70eb83a619569c31de8da67d5a9bf3fe9ef6857690743aa905a6ec70e5cb67ab1c5a7a99fbe7ee6e4609b28da099a6dc6e26f069b3365a8cda6bdef2261a079a6acd36a3369a71978329a68c65ea25699f106a681a66e102622854a59269970eb83aa1ae61bf74ea1be3d560db365a0d97efc5327ef5f6785086067d9699338ba141a63c9ea3ae698b3878a2254d698730f858214b69830689e49a5fceb69e39f91a5cc07a0a7425f59e97860baa0a659e9776963825d908c6021819fcd865c74e90885ca865a3dd7f0cb123135e730f1857214b444720a8ff1097d67a5de82ea0aaa2024209dc20cc90867bda19a287967a37a9fc20978445189c8f679c444705ea202422a0060b780ca1a09bc209685e21119baa6e086265cc425f59e825e197a971097c2ea287a2024219ef67f082aa4209dc20cc817a422a006243825ea5ec0ca0b7696f377874ea5b697736ba01da5ccdea2ec9be62de8b86598696f7e4a3dda5ac94a590696791fa3d9a58cab6313695f23788c663f4def4198deda56cace313694f1f6886d757c2aa7578331a50cd4a5be4d7335c85d1a43c94a58167d7243826d2a7ca9e16f618f314a18d842c77e870832159ee90e197a9429f588160aaa10a833a7d234d8f1e864828281ca8ce59e69439f58816833a94a5a163bf8ef886da30e8c251467d7840a7d6a43c8167ba97499f5e7d6205a90b85d97d9a36c90a77268bf41d90eda1fc8165ef67df5e7818251467d75da8817a1f8815972c90e21c54c37ba973d205c816)))) (q (q (q (packedGroup 6 0x5a9941616888e61549ca98ceca3290a96b69418a8a2a3941626c88c223b80de5ae96aa2de87e686a901a77090368ce9516a8a96a616885526e85d3785daa0a9598eb570adc2a74d9cd632a9cd970adcde73a8cc273c5c0f08f82120d55c03700a4ea9399c51700dc0e70a84ba700473f069873d3f2cd4a8908fca82c6aab80097bd976ce2e9766aa79908e81a05c73a4c55f370119e4aa054c2b30a9f3501bc06e11d821ea096aa32bb84d698d653b0dca5398d6ca2a8d669bba6e9131a1cc2f68f68692051a871aa7defe9b75d4f3879d4daa6cc3a9db6a9743a877daa4c70a1de68771bda875aa3e2a62b5652f23ba52d8c1c65e8c16a8b36f87125fa40c303083fdaa1ca1a43aa05daa0cda67d56a7f73e9c2e1309c714f1ca769d590812c6c90630d8a363a28e824f18a022c66a7b38e86e63a26a7730b8ad5600c7e660063078c18dde0ec8655a9cc55a3ea8ed29995e4379090ada9bcdc63b06a6b2188959a99cb4a78354030399401a98cb061f866732f0a671193c98a19384011a2dbae1a29b89777cc3e21c4403794840202f89a50f0ddde0f06a5f6d99b961039b7da96dba26b481d269b40f3008801203c4f8b32ca6a12bdce0a2ec45bf34985bd0efcaf601883bd001cf8a3e783ea001848da95ca0a0d96a531c59105a93c1caa12c0dea126a4b1d193150bfc2fe0d5679723fa795970dbc69709ba9303c4c23036a4768eaa432039cd1009c02600c81b9a0ac32a2d581be96b8c9a3259eb62a99fd997be82a14b63ab0baa3a907fe5ee07f5f077c1a8cda8fd61214d96b139ec7520c1a33275a89a28b4836539dce7a39d6a3b04c84a9a8dc0a603d9b6b00481b969edb6a69e6a3325b8821a8bc3063919fd68b486c5832d69e0ac96a67ba9516832906680196fe0b5a37e34d82825abaa2ea3396b1832d69e5a99eea54583063ff8f3e422912a1de8786852a2021bf96c25aca0ca0a082925ab89aaa33a9b234d96be8b28a2a39989da0c881e6505a7070dba015832d69e36b82b20b5a0ca3c88d3675f8e469c1a8ce5aba02a5af86e27956707180a705a8bd6a6880908a80190661a18306a8caa2e197969e0ac8dae806a1e289a9df25b08b6603286fe39186c296980de80794165ad858e1798485a8cca1e25295f9a8bd6a6880909a402878614c877a1bf8306422a006419865e5a78712878a26a5b08b660328e4696985fe12165a7969a39e0b08365a8ae5220dc96c2a8aa42a5ad6a2b96396aea8b904a5afa1fe262a02e2de96a238a865aa8a6a2f0a496ada8ad69e1c7a0cd9fad6b25a796ba9fa9515660cbea129597f65f9982283513b38587160ba8f5e1df897244e6a2740d9f722266a23288a04da87ca2a7bd9f4a810a9aa7e76a1b3cd911ea85e042890a9ab0a0a9a9a84ddd200883fd978c10a0565b7302b843e03f5b6b6daa5e21329aa56dac4d61339a8d69edc2a69ea5e16c1db726c189366da47fb2d787f9795ce2e7956a0f36f8639a82cbea127676f1bda76da81ca3e38b8e7da66c8e208067af1db825d8c1cdde3b1489b227889a25aa3059e5c1a69eb836e27989ee22d899e0d5601b4209f729e5908a36982b21c49df1228c8d6806a9990cfc33e0ce896e25c89d627688a28208ea9a80ce463ad46af1ab8c9d8c4c7127b7a79d875c70e0ada1d5846c552846a311a7fcbda79a67eb92596c20baa7ea5af86ee4c58e2e1bf9e6661b96ad9fae4965b09f8e5a8873a9faa93e4219d7e80a96ae422a0060ad90668789f8e5a886d292596c21ce90828248dae960a0b616ba10e9005f8f8e69f8ea4f606b287a069a7ee06a5a7604f0a49105358cd62a64601b40d9dc28135ecb80690827b269f74219f4a9eaca1a8db5dbf36089ae76f66879eaa6859ebc36e9eb61fb1b69f692fbc20a87e413f2fb813d84ee13e84e412b2488129209c8e62095f8b2869f8985ac8ce85a5fc37f0886da7ccd1e2138d119d5c2fa7dc9dc238aa755a7bc716318a9dd638ca5e63869eb0609799a54c2b6a545ecb2358a75449c182235912629b86fe4208ec677090363149ec9a79c70e5d169db8bfa9d9a78cc3e21e51272358a6e806908126ec8d60608afa1f9908226e9036449553754d8ff944ed13a3fd69df7709f723a88ea6276a75169ec4d269e69db4208a6d500c0de50069d71f287c221e69d33858e69224cc5222469bf037940da2fe8be35567833a9896a9e069bb7eda93da6bc7ee22d4a172868a1664d696b23a9ca5a54cdbe75567cf26b9fd129ac0e629a4b1b2c6886989cc02e00e87c606c88b5806d03677081820cf833a25ba271270e01a0aa8da69f389c1a43c18631a9071988c17a98868df1549761918c9269186247320a245a31cc3e21d6857a159081a1acf6e98d667f21e887220d8915981c8e223794a194bc83622e63773128e8d251c87221d89468dd646b286a457a4fa39775b8e698e4c706a6e636f387a35b3008e69896c83623c8875891c83691a5bd32488a5a20d88f231f9bd1835ca5a8356207) (packedGroup 6 0x8cdab55afbc90683e6beb29883069186be7948abe338bab31af7c6ea9226bdb29589b29f05fbf7ef9b65aa9c36aaa96bd7373abd329882c69f06bcf27e89f22696bcb352a0bdaf1c2aa8d74c1f30c8c1daf0ca362a04f032ee8f01aefc9b23836bbb2f0a7a1aedc6ea6f06bb319d97a9aebc8ea3d65b6b0039b6996cc79a96c6bab87a96c1ae9cc626fb6ba30da9bc170fc60e70f83d9ae7cfd2a836b9b290a0d5aa9c30638e87361b6835e1b086c6aa9a551ae5df727bda15e7d86b93ab0898a80b6b8f1c482b281da7b23c76b0bac28ffd9e0e15681d5feb15487129e09fe9a2ec5a26a567cb0ac8dae1c4a7caa2e6b031b89f691d8c7629a19bc5609ce2e609658b1f988ca318a58a8b9510b0378b7a239a056442910e7699eaaac068bf4d3a1162bca8bdae2cd364d36b7f38aab7dae1ca0621a624b0ac8dae878a24a89a6b832fca3496e5c5966e567837dc903631888da9e0433f318889a060833dadfdede3a86b7b1c5a04d7d0ca267d0a115adddf723aa632f1f98c62060a32e905681b1d5a8198b3c18223387e60aaa2ce81d5d5b756a0758d7c0de8d75e83289a105787c9d67a047fb78787f9adcda029d98b062418ba91afc6be1b36b6f116a691488ca424886b6b7e982d1ad9c71e5a85e4738c9e45ad8c2b2ad7e11ead6dfa681c6a07365aa05ad5c02e01082ce9f06b530acab4f401a075912cdc6a9ba44a3ae6b4b22b8365ad1ca5e9ada84227ea3a1ad0c6469ad6b3f0aca1856f4ca3a6f46aa717baaa5acec3fa9ad8b5a3b0651f0fea6b63769f190d8c3620d789a2282a51dacdc3fa9aa83f62af800e2f86b3300e80420c4a461acbc79a4c56b2b0dc9f59813ca2681361bb037a1b9ac9dfa69336b233a2860639f6b1f3db8391936c2ea9366b1b34da1d1ac5cafe3398c4d427d0b24254f0332b8b32221819231c909e3c06b0f6f085feac369eba7a9559ac3eb0e6dd6b1303da6e3008817541fcb2e026907d09cc2729b85e970479e95ac3c4c26e45fbf7ef9bb96fecb2e41f5bcf01c9bf96e9db9212f9b756e2db8a12f9b651a2c68a6e95b5f6f39a632039be5697db5e69884b26975b5f13284b66d74f3b0aa8b7a23980de3cea075ac2cdae77c691fa478315ac1cffe408a006ac0ea3281d6aff3bd8159abec9ae7f369df0db9f59960c2b296065c71c5a9dd3d6ca1e0bd8156971489b3d891523d690420608c6222640d702d81b9002c0d60026af71bca5298d1e37a282a345abcc70e7c2470728982921c19105abbe28e269489f1f988ce2274d873718d85a9eca42a9e61170a4a115abaca3e2488d7a9879e2639f6ae70e0825dab8e47e7eb6857a15a201ab7cd4a7cf6adb371a331ab5c3767676ad30aa82ea1c59d55ab3c282ab1534f289934dab2c786404e1560b847d30528eca40487d1ab1cd8a9f3431b28982920c66ac30dca1fdaafcdc68cd541b2938a2624682f68478e2a5066abb037a2518d5e1b68d56ab78399fcdaacca3e2835f8b0ba9f89a9ecc4aa9e6aaf0ba87160c88f367709f728fc89728a164af2d08ba907fc1fe29b5007801a4ad3c5cf1640163b72908c4a8ed6a2b2298c99771c30639187521b150af42c8f8e7718a9a42b696311e8ba941fc3ea41f8b89757c2ea0609d5da21cda63a967d30fea6b6a21672330eaa799c3c75288a5f3b2888d4a7ce63e7938851a5a9603f80f9d658e4c282a33633b00a803606e62ab0eb83aa1b3618b154944d74ec536585413704d81b96d8e39254f87025505a676999b616ffc4c66ff5b872a8a961699db8612f9a65688e8228aa56b35d495461c697315aac7160ba8e167d589727b9551b29e96b11a6cb7e1a64a7b54696ba5aa9a225a9a33a29e836e545951a5ae89b20ba870e74e9f0a3d596ae8018a2e3629fce0a0a4cd29ed51a5ae8a7a0ac96ab198969d29ed51a5ae89b229e901728c8a8129ec90629e4f0f0a0831529ed41654696ba688a33a0378a7a23096a626c96b6168855223b96aa1f9a18a3c38206054a1ba405902a3baa075405d6ae1f9a1aa2068b762e087ce1f4a76639c90161868f720e49c1986ec7e6292891a0a48a2686e82d234d8f1e3ca905e7698da286a8b66383618b408a00620682d21f382820a4a7225ab5a238ce876e3159a020dc95160ba837623b9a21832cd8aa335a2350580de9c39d5d546e33a688876e3159a02832951a5a760cb8ce837650580de0dc95160ba9d5e9c388fa8a096b5688d6a68629a225b0a0ca5a882f68f9969e0b18dde7ad875684d8a0aa0696be0d9a78a82996ad8f9c2b28178ffa3ff9ef684796ae28b89aa96060cb68896c285da0c9688da225a98da682896a28f996ae93ac90668064e7184a7658f9c292289a0f283b96be34da1bf28d8e3a1b88e85862da225a9a33a545837a84082ea24496a286f9a025a796ae85d82925b087169365a235a996b637a8a322dea18a2a0890a50585a2037855272b9a221208bb1862d6a65ada33a29fa4e60db95169f4a1028f996c286296a1939d6b6)) (q (packedGroup 6 0x1f08f5aafd87b26b3897d1ecca3e1ec497f19c865a4859ca64bb47b31ec897e67daa4a4938d9671059f7af891dd223d27628788d629b908675f888e4ada02a67d8a1e29b90867bd87c26b3d6fa8108d360a08a3a25659f7b009375223ca1e49d88d63698a6e4209f7238a8e9a314909a3c682f6007802e03d80de49d888e05ea0d29cd53c70dda5054eec3b64e9e42a0ddac194e2d38235293bd4dcd36e35293a9484da0a6b351d323588d24625157847a1c2a3847b31f087b1285e47e847491728aa0423d291367e747b328f8d967ee43b70d092761f091d26cd83b61ec8a3e28591564e28916a7351574749b360ed87b24a492762858b6f28f9841285ca3e1f093862318a76245d0867bd8a1e7eb828217347b347487b20d0a84e49d8aca2af8a164db8b7a2458c8e2db9381245d2726cd83b647487b22908a164daa95e4db91562988b7a1f087ca38ba4620b9a20228790867bd8322245a349455d36a1a191c24f19382297abe1245cbf231289169df4a170ed92724749b362854b6f3189d19285d29228982f629087b249d88c69cb8146a758bf2312929e333891714f921d1ecc3424ab43b76cd8342474a84e49d87b224593a667d938a4558a164ee9372234a59638790867bd9f4a7e78e6a8db8d523508bf64929d062e08b6e32a921241d83c63d983b696b9c39741c7c2741893681059f72b48aae6cd83424748916367a84e91699f64e5a75e4da645b2b48aae6cd92760d091d224593a6367a84e1f0a45a4dd8b7a7419d1e24d9b521809ced916d2760d091d26cd89164e988d22868a6e4219f4a7e7a22735292814e9d3a64e193aa4db88c69168d4aa629085245d29e0d092761f087ca889938a4ee88d29658e1e28690867d28e6a8db8bf24928a3aa75886a05b8915889c342a1387c228eac3688999f673b8606b12c602256622728aa2025be908634d9ef68898959b0dd8424e55be328e98416cdc342474927249d87c26f8a4e66cdac364ab8b7ab129376847a1c63cf6c4b92892816cdec364aba84e38bac4a79588ca2de9b36b13c6f629e5b3714f9b36a556c4b2de860673b6c37a1382f60078042b0b936e0a78a260a4893a894ac36202880e462890a6d26c2f1f0a4e79398e716f8d1d24a783424ab92726f8a0a284091dd6f8d1d22b28abe3238342a1392766f88342a13801e00b8b7a6f9836e46680f60379a4987fc2926d45be3318a5616b2dbe26b28c6206091997c6df1a87f51d349c8342474ac2db11c0de68e51d3b06abee2449a024748a32818a10247051d30bd8706b11a0a6b1091d1b11d1dab10c36e9416c3f0bdac35b0ec7c2365a765b0dc0de48a6c2f49d83424a4ac2e231ac358f3e3ce3026c370bd8a1e29d90867bd832245981469cd81564ab921e4ad8c3ea50a9d628e9281b0cdc7272884ba73e6c2f231ac2e2b28ad22af8aae9d292b1b0bce1e286a5964219ef67d28e6a2fc87c28f6ac2b051a5c9777c90e05b9ddd7c6c98696b9f19b09c2923f26c230dba8d9b07ce72186a7658beca660e0596b65aa2f9b06c7c200787ca00e8a323cb890626aa3be21a8c3e05d6a571d59eb60b1aa5575cc15675c6c130a499ddb00ca1a29b90867bda0420a492810d0c342afec67649c6bf70bea81daa4c7c20a08292afd9381674ca1e28a8a26aa4488f292996e674888e6936bd3ad6a041accce1e28aa3da8108e6a015810eab8c15a77fa6c19d3e74e9cd67c338a8e1e4ef56d728c88790d0d6d60d09275475c9b23cb4dcf38a8c623a8434384091d60d0a7c2ab88e2a3739fb2aa46ae31f0938298793bdaa4c7c2b0467c384782923cf9ef68019086933a2027c3a6134e892f20b1ac017c3e11e7bd8ffaaa451d70d087c2007804200e802e47791d61c2a61e470a11e7bd9df73fe87790d0c34277da7c24709086b03a2024725df73878a623739df60b1abfa4a05df71f08a2a984aae24b692e24bc828277d9f0d984dffeaa193a1373c9b2b03abd64e09fee4b64343007804224c829e3878a222b486862b28e56394a11e0a48f363cf9ef63d29f728018ffa4219136933a20239a8bf2acc8342aa493a10d0ce1e3738a6239586861f087ca24989b2af492f228c886a1c28ea298489063148341373cda237392f21c28e9d0d0c9b2af6abd20d097424bcac173189b1daccd1ca9a28a32acc56d71db868637196d6840ac16476a7c2421a202472abdab0382a2ad791c19f0c7c27bd9f4a847a042890a7c24706c1729787c2007804238ba61eacc91c20a78a360a483826c86c134e5a61e4da67c30a09df734d9df55b5e7c25b5ac12b05a11e0a48a267bdaae2421875674ca22a4e56c175b5a7c28479ef6421a93e4a46c13ad8a7c15b5cdc6af682a2ad7a7c1356cd5a5b590ed9f0e7c24a06ae3ab892e19f0cdc626b8a5e9f087c226b8dc63629fba255860227a9bc20d38eb9b03c7c2362a765b02e05e855a4cdb01dfaa8646c03373abd9affce3aafa6bfb26b8dce9f0567b0e09679afdc9ae3628955afce176) (packedGroup 6 0x9d893ba1854ea74ab91ce26c8a563d891de54896d63a993655b5d1de4ab9f2654891ce0ed9276007804200e802e28caad606d919ab038182aa4829e6b055234738a324ab91ce26c8a8224292fe49d8f62460818200b83b600e81b647392ae4758e9649d8aca2af935a3238c626c052ff19d92ad477cf624ab834219d92fd45cd5223d54f634ab86623d8516b29587ca2498a369d04f633d8925d0cec2ea0ce4f6347392ae0d0926645a92c62b28ad22af8aae7508f62454a79e87392b145ac34249992ae47389b22958ea7371abf1226c8da22643b70ed92925b592ae0d08ea645a91d64c7aabe4ed516b26cabd645a91d65d0516bb0382b2475931e4dba0723c79f729e7996e4ea4ea74abac0e26cabd65b591de0ed834249d8aca2af8ca645c8c8e65f8c62670916a510871236f82b28d08ea5670cc6200780420a79b567fa82924b65173b038dc6aafabda45c93060a88552470878565fd19a9848552aa4987361ca4cd65bca36aff56d747792ae5b5996e0dca75965bd18249d91d64d688da26cabd64b5ac0e0ac934a46089b286e56d70ed92ae19d9351477c3b64ab89d24a451cf0ed9291470d5223ff49d328c836e76749bb371aa01235c2920c5488b0e39f590edd2ae22291664ab888a00b888e26e803a0ed9276245888a22389ba00780420a7802e03d88d64b680deb0448d72358a666748a6e422a00642082b2292a4ce1f980deaafaa9236f996e41749bb2228a6649d99d2245801e010829e299837e00b80f627482aa26e49d347080de0a499d5222c88a223c342499488b49d8a66674888a97d90867bd89160ba92164a0488b222888e49d801e01089d224591c20a78292473890e2319b15473d1de49d8aca2af8c8eb0591cd47ccb8286a51db231997d274c88a8be866a476888e47c96d627493bd5b5d42e27492ed47cd1da0ba888e4b1a00249751db29999d2223888a49d8a4a007804200e802e477a7be36f91da47c91ce24387e6231a5f667090824ddc2b241751f3318a32a4539fb681451db47689d3290a171245c7c226b8a3a3629fb9223c88aab686fe86691a5222c88aaafabfa7d6925e1f289269dc9ace7ff92c5222caca2af888e2228dc63259fd5222c88e0da8a6667487ca249a77249d8aca2af8c8e24593624d9935a97d8e162348c624208b4674599c6a89888a08a902e83892d5245c7ca249a77247c89164ea88d2318a202745908208a90367dca0e29dd92ee2749f61245d1f23858a66674a5f642090867dc9f4a9e78e6a2fc91f21f289269dc89161f0801e0108872a75822a28ea0e20a792da5d0829272951f31f289269dc8a6667487c223193beaa48a6e421908a7bd9f4a80183168578e6a93381462fc92f221c822a838488faaf890e1f0836a29999d21f289269dc927622393664d88e1697d90867bd9f4a39a8bf2972886a0518a3a0c582924d2488faaf87c229999d21f289269dc927647ca5ca2238bf297d90864229ef67d2a0064dda9d239aaa9285753774dd829293386624bb5233385a39547ceabe1f289269dc8917051820e838a2024219ef60c582820a4aa92ab193767ff92d9185c7c21f2890a28c886d173c30694e43b706ea0e10d0c3420ed92ad12ac37696343b749d86860ed86160bd8a1e24588d229b90824219dc27dc9ef625f84aa28787c2485831e47c828228f85cd485ca1e84151f34e0aa4a888a5fd12ac61628792760ed84aa24588d229b90867d29ef60d08abe2ab92165b58e1e8dba2423528e6a48c8bf21baa3da051a48a2e991f22df9ced5b5ca1e0bda1064dd52171859be224551f3485a94247c497f38aa31d245c4aa4a747b325f9085185d29212a86160ed868600780421ec93aab0e9b364db829e4ed8292196a5b25d0871e6d047b31f0ac26245936d185d2760ed9c3a12a8aca2af861632387b24e08da6318a0f66fb837247047b318587b249d87c29d9ac3a34d93be9f08c6268146171ec92760ed9c3a1a187c200e802e9489b36476937639ca76696386160dd919606da4911ecd27670e87c21f28e5628a9d062459d1a3d49ef61eca3da2fc81465b55d1b0eda5221a1865a97f5d0738782f61f09d06245ce729d9828234d8915741d3828cf914228c897d729cc626d55c3b0078932010829e12a8342a1382922de9b516cdca36295abe56b3caca2b48abe2ab92b167dcd4a4da53bb05b8c4d25fca2a1f087ca7bd9f4a0c8ab8239a488f1f087ca25f44ab4ee929212aa74a223524f0daa5b21eb488f223a20125fca3a9da488f4218a1e7bd82f61f087ca2438322051a5ca21b8bf228e87b37d29ef60bd831e0a4a5024dd44ab45983b649d888e1ec8a1e2358a6e422a0064219d7e7bd908277087c21f28f5aafd84aa493897e80aa3da48c8146a78524f67d924e4e0ab8a71044ab29084a967dc01e010803a00baa4a88891c28dfa7bd12aca1e3d68a6e4219d7e7bd86862b2803a25fa02a8f6923205184aa15f86ea95c47b328788d629b90867bd90827708686))) (q (packedGroup 6 0x675928137bd9f64e54dd782f99c24da4c8f06d83b637a8ad22ab8c8e36784aa2b481b62ab83b637a8c8e1f08d9e39c82822238d364e98ea60d083b649d8332462919a2de8a123698ded323d2760ed834206d87c29d98c8e4e9801e010829e37a9372a138b7a2328dd60aa86168d79441185caca2ab8615375cd4a0a483326c683764654c8f00787c29d980420a78dea32393a6a138dd64ea82922de9b4d375c01e1f0a766010829e37aa84e0aa82928879b462039b4d323c7c29d98dea4e9936ea138b7a7474333233a36506dcc8e4a4888e0ed834206d83324499272487a81638eaaf63758de5449c1b612ba74d323ebee06d4a7728da721294ca36228c37a2a3433306dabee0cc92920ed8342a5292c50ccc88e85d92924bb834106dc88e38e83420ed927629481b629da81622893864d68332287918a47491267b28dde1c39741228c88e29da81606d8a520d083b649d825e323935246088a2060a29a31482b6a3a92d5323c88e29da81606d834229483b62b2825e49d8abe45988da325a8ea4a49eca1c3925d29dd29e49d83b606d92c64a4a20242090367dca58906dca522238aca2af8a7632381b645a888e0d092760078042b0e829e47993664d28c620a49b1d479ec3a28d9ff634daba682f938145aca364d69ff69638d3619699f906dcaca2af8c8e0d0832e0ed927600e802e45aa7ae06d918a060921145ac3421db8aca2af8c8e0cb83b649d803a00b825e06d876e0978deaa138b7a6b24a777c68a5322383b629d8a5285d929245a92e637a801e010a84eb0e829e2dea1fe4b6516b0d09eea4794a534c7888e29d938645a82e647983b64ed8a520d0531f2b28abe3238a760ed92764ca8c624e8931e0d0832e0ed8dea49d803a00ba84e2de890a06d919a0609afd4c7d2760ed8a762b28abe323932a31893a237a801e010a84e2328b7ab0e829e4e082926d251e729d91e622383420ed92762b28abe4d693524c793663238c624d6932b37aa84e958531f292a1764b58dae0adac3a4d287e62469ff28df530785aa41529dca76479834222392c685d92724bbe1a64974a77479834249d92ee2348a76420a9ee49c52ef3a5935a8809082682a5c5479c3420ed92ee4c18a1e9258da637a867219691e54c1c88ea0592c54bbcaca2af888ea058c8e1b68e3a0d093064bb93a228d83763a1ac3a4668d365bd93814c1d38628d83763a1ac3a4628d365bd936d4bbc3420cb9276007804200e802e31892920ddac3a06d829e6c09b5606082925104de7497a4964b1494f369aad10d0c342379894e4c3932ab0e93060a4801e010829e4699b220dbac1a0ed8de60d09276469894e4c392ee4cd8da64caac3a4c18292289a0ee34d801e010829e1f08aca2af931e3238c62548532b37983420ed8dea0078ad20108aae4ca93624c18d9e0a78d4a0a49b594d8c34237983b6469894e4c392ee4cd87c29d98d363d852ef1f092ee4caa4a293993054bbca621f2892628dac3a38b9eb64c18a0e4b38a260a482e691051cf1b786c1379d1ce469803a00b8de67d693768384de7469830600e802e5b593be4e292760ed91a637992ee0c1916a4d892d636ba0f296393495b5d2760ed91a637992ee262a0154efc1ba94e538b49d83b64698de64bb938a0c1916a963996e4ef92b5548dd225489d094e2d1a637992f3268a3354bbc9a20a8830645a836e0d3938a8cc87c24bb93be65b92f239ca76636b9f954efc7c27ffa4a23d8a8ae4b652ef007802e46592ee4ef871203d99654e2c3720c1916a1f093624b58dae81f934a39c9f969d94de7469803a00b8de61d4a05a8b793770db81b9379d1a60c1916a29883b637a8de626a93764e2a02e74f93624d293661bf9f394e2c36e0dc91824d892d64d280de0aca21d4ddc3b637a91a62988de626a876e469830645a96d60ed51cf2539291284d03e451a589253d1a62848342253926526dcdae4dd494f0ed8a662988dea49d803a00b8736681836a25389b62318a7642081ba838a2de67182a22689a5a47383b6afc9389696c7e62928da6417891a4a059c725383b665f99c1253da060da87361f0803a00b81ba8b7898a671461b7ee861a2535a071cd803a00ba54606e8736951aaa61f087ca2b2803a2ab86d21eb821215e85921288c4e95d8879671c6d267159d7352a37e4bb59d324d9a59671d9c6184894e17ba0b5671c6d21f089572559fba17aa0b5670deee4b6597f0a49f3d284d1a6223927228492c665f99c228fabfd670d2760ed88c629d90827dc9036962909a402908a41990867d28da62848aca2af8ca26b3929e287a9d237e87862fc8b66a45597f28483b6473996e4ad8e168899f115b5d6d665bd38292893bd5b5caca2b48abe2ab92b249c9ffe497552324d9b55477c38e9514a1328491de4a053bb5bf9d8693351df3918a3aafa4a13391abea28483b6759908a801908675f91ce85da37e80a92ed473c7ca249a7713d8cda683190d13a9caca2af8c969fc43b70ed8ea64694617) (packedGroup 3 0x3b7a368a329c2434381689a27f541b72ab8abe2b48aca06d92b20d089560ed888e49c9f8a323a1764b14dd714d900d323d2727ba925d0edc1b62b28ad22af8aae4ac83b625592710edc3b60d081b62239eea3238dd685d96aa65b4dd792892d9323c3b60d08a2a06d895632382ea1f08e729d9828234d831e3cf9066801a325323c32e59e9351255c3b60d081b632382ea255865a37993964b8a0024e84957223a17622383b60d081b6323873a37587c27c889861b4929237b8d362554def7bb925d375cdee1968dd537bcdee196a202422a006))))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(1,7317582353594601511),(2,276136600307031751801443337),(9,27687461007),(22,20965356489229),(27,23795670665),(29,31328406153),(44,4439367835568378503),(48,30922330279),(53,14178664390282),(60,22586398345),(64,44114057),(65,38403339807),(74,2309849961116699009165),(75,11084677324422),(77,14183496228486),(79,53310635),(80,7118946850904203),(87,3500891359399975558),(102,3735817411837107844),(104,14321487258247),(109,105667),(111,27690344591),(112,17074703682757),(127,1750639121656978444),(128,18702447682062),(151,13215652442655),(156,21043878585877),(159,24602290323),(175,1792636520548039986308),(182,5918582389454708744),(191,11016496293518),(197,74459148),(198,38140130316),(202,32125832847),(204,10611337233),(205,16525851668),(206,38402539022),(207,2291809952927858193),(208,17555459489951),(213,11016497343630),(214,13078217176214),(215,13078217176206),(216,8985303285055118),(217,13078081645710),(228,20075359784997),(230,11056284949038618),(236,32122162831),(237,2180831014362414129796),(238,34006199967),(239,20081801185813),(240,25096042334724),(246,15691170269828),(248,20210784423430),(249,20217230544935),(250,20217226874374),(251,10351428197436934),(253,24471752326),(254,30917873831),(255,30914203270),(256,2273100658525699920039),(257,30917873286),(273,7447097408366879770),(291,20492642702858),(294,25009673866),(295,31455795371),(296,31452124810),(297,16105367230090),(298,30254924433),(366,21035958691349),(367,21043877537298),(368,21043475932690),(369,10774259678340626),(371,15487835389582),(372,25854793248297),(375,16655125669522),(389,17349579474577),(390,15147331848357),(393,27835048590),(403,4439649722866683543),(418,6697973893906491),(422,4265433098370577),(427,16449637537418),(428,2309849960702910756523),(430,13081982624938),(431,1182763120097559780877466),(449,11425576479),(458,141381939357201315551392580638),(463,14250883759761),(472,4582425427141803073),(477,21998972983849),(492,12435227837527066),(500,242182480310305237631241220),(503,8068511103520901),(504,30657317508),(508,1922197203003926977668),(510,4439367835583073942),(517,11011925246495),(519,15147331809833),(521,8330241125393),(524,27845635642890),(528,14321486209675),(540,31730010252),(543,16448427742887),(546,7894518634200720),(548,11768014990775366),(549,11757088458443790),(550,10106657350368785),(551,22967089897998),(552,7931629972569232),(555,62754447),(556,16383207118022),(557,14321487285390),(558,16383207117966),(559,16383071587470),(565,74492428),(581,65383107),(590,12370348091),(591,23380215507476),(593,2337772278599570762380),(594,16265820201),(595,8743779861023),(596,17411842592812),(598,16797136160916),(605,11794886186011670),(607,13449173781487163),(621,14539473367370807),(622,34290916539),(624,8743639350303),(628,33479278225),(631,7786519121491432474),(632,8744182540385),(644,28879257657935),(645,25471547),(660,8917135988440208),(666,6678158274089),(667,47270115408),(668,16524007526565),(669,17418433164973),(670,59070508),(672,30256771280),(673,15491466895520),(674,30256771232),(675,30256767136),(679,539329297474674083251218),(701,32273445544),(702,47270115345),(710,17418433177788),(720,8213862748890262),(721,2292128882443198026),(724,1923158263898641611654178),(727,8142874722520726),(731,17414647767649),(748,33349030568),(749,8742239542497822),(757,8354875116201114),(759,8425243860378778),(760,3501489495608204420),(763,22586137225),(771,12815647311418917),(775,4367980190405057186),(777,4367838971611929250),(778,34020379324),(789,14591656755244),(799,16592452820682),(806,34154340046),(807,32126883466),(819,4265088844609584),(820,31734472387),(821,233561514912985825423794929967152),(822,6633704478086289937),(824,6633704477280983569),(844,17212950832818),(854,567765169850526190294538),(856,8989434393756834),(857,8777776389260450),(858,74521108),(859,8918513877615778),(860,33618242231),(861,32140284584),(865,2356454056204054389922),(867,39109142),(868,4602484643750046878),(880,8777913827689634),(883,13449172698823739),(885,13036182057),(920,51035564140),(924,30254925972),(925,4565996803046603418),(926,17548610459295),(928,34021169340),(932,20562438546962),(934,26267917806702),(935,26267917806654),(936,26267917802558),(938,13449173917031486),(941,34291182830),(942,34291182782),(943,34291178686),(944,34290130110),(945,17557085609150),(946,7009925527627107332),(947,7711229236749),(948,203559),(949,7172055114212445188),(950,204595),(951,7298155903778819076),(952,501291623607452714929156),(953,208749),(954,221977),(956,201485),(957,207629),(958,199439),(959,207631),(960,1025760718144763859974),(962,146193),(963,74525196),(964,217873),(965,164625),(966,221969),(969,4265433109910038),(971,63292120),(972,92548104),(974,16269983249),(977,219933),(978,221981),(979,16271299094),(982,6676542151185),(983,2291251243922454),(984,17078481524),(986,201509),(987,203557),(990,10383794400940048),(992,539384764021271089928226),(994,12814753958224428),(995,199467),(996,156459),(1005,199475),(1006,20287561688594),(1007,203571),(1008,31854777994),(1010,8606197249556),(1011,1127379273013315253270),(1012,215863),(1013,41775033887),(1014,211771),(1015,213819),(1016,161565),(1017,199487),(1018,11841933744778),(1020,7444245549811274778),(1025,37732252720),(1026,222017),(1027,25461296),(1028,84158472),(1029,59093200),(1032,215881),(1033,17078447647),(1035,4476813816925239),(1036,14820742185651222),(1037,211791),(1040,217935),(1042,4477021459884564),(1043,215893),(1045,219989),(1047,14539267208940566),(1048,7516303143849202714),(1049,215929),(1050,7570346339377648666),(1051,7083676930625537058),(1052,276136600307031751799606276),(1053,7011619336587609122),(1054,199535),(1055,2165675699789123087),(1060,17419646122133),(1061,39487557129),(1063,52238241289),(1064,201581),(1065,7155734524663464994),(1066,8174891275718697),(1067,13689750181400079),(1068,199463),(1070,203625),(1071,31858448555),(1073,12806295212199),(1076,51036093044),(1077,8174885222515241),(1078,8744182511135),(1081,1792762621681473227908),(1082,84197980),(1084,203637),(1085,8740416815675),(1088,30452250),(1089,12364299796),(1090,16271335953),(1093,25439252),(1094,8744166243860),(1096,51168733288),(1102,8744167825439),(1103,310022813746289708525667814532),(1109,7776726447633),(1116,75278870),(1136,84191766),(1139,8809174868253338),(1141,65397473),(1142,2309813509138024022607),(1143,4041993747406069902),(1148,11548250104156680),(1157,38143306266),(1160,34020368068),(1162,12354856968),(1163,17418838702235),(1164,24275053762652),(1171,13288138161809),(1196,8883123347114108),(1210,34019047589),(1212,34274623127),(1215,51217016),(1217,4157188912720913),(1221,34291942078),(1235,89188437),(1262,6783280335796892215),(1265,59081361),(1280,14591115438089),(1284,49109664),(1286,17067971643),(1291,17071107615),(1304,56401101329),(1306,22005416229905),(1312,82069),(1328,15417615614495),(1350,45137964),(1357,22075761289308),(1425,17557083487351),(1434,8458431308800576),(1438,4547522939115045407),(1450,17078452767),(1452,6768205732806719),(1458,38553315387),(1462,4124282757076490),(1470,16807674427),(1471,50497644599),(1472,15147331807765),(1476,8491547800180872),(1479,34021169345),(1481,16808985173),(1530,8743228308500),(1535,600762782841161518123372624),(1536,6678158018568),(1542,19528691233809),(1545,8989434259296988),(1552,15146905035361),(1558,34288803526),(1563,11424775706),(1564,8738594836),(1586,34288009911),(1592,617682975976961021364225178),(1626,2142276429661087738888),(1628,15347297049125),(1631,30458453),(1632,17273598334602),(1640,15691170269837),(1652,5216923521681932),(1664,59091664),(1672,4548371017213782188),(1687,5992634760847917),(1688,31180491273),(1689,3176526772429676589),(1694,8316454739974189),(1729,4402420664750877220),(1739,4402422316165802544),(1740,6908251452254768),(1751,31189975049),(1752,12806291751487),(1754,27686674053),(1756,22457684612),(1760,11429486813737),(1761,17349582638764),(1762,6626366317419021),(1765,3465391018113835056),(1769,11704364718605),(1779,15691842407049),(1780,4348978563059106970),(1784,28620153441),(1788,16247378748044),(1789,12942927009837),(1790,2165675699789123078),(1791,1626381703966952278029),(1792,8316454741559341),(1794,42751012),(1795,6238580965450381),(1796,17487013709454),(1802,8390129546786929),(1807,8914588529674884),(1808,34021171885),(1865,10280714513697284),(1866,47274312209),(1867,7298155904988875780),(1868,92324437),(1869,17556532189355),(1870,8455809222861357),(1871,13081841319574),(1872,38403337759),(1873,17071135),(1874,25543124622),(1875,21594709194290),(1876,196383),(1877,2292129221326943254),(1878,75246609),(1879,10611335688),(1880,16593127055044),(1881,92324444),(1882,34288008379),(1883,195425),(1884,24270335128593),(1885,174877),(1886,37748502047),(1887,213845),(1888,25855332248661),(1890,8847113526539938),(1891,33733826186),(1892,16524812852395),(1893,12186336434820),(1894,30253354126),(1895,33479309472),(1896,16935246204054),(1897,217929),(1898,4265294461701188),(1899,34288812751),(1900,193345),(1901,31858448015),(1902,2355930438870175134859),(1903,33480358101),(1904,211743),(1905,17548748608671),(1906,30254932128),(1907,14327750679119916),(1908,32123213450),(1909,13036190768),(1910,2355930438593145549965),(1911,32397941393),(1912,26486067365),(1913,529828537933653616107524),(1914,16247379007627),(1915,23801450149),(1916,7588327198749650454),(1917,109085246),(1918,55675557),(1919,153357),(1920,153383),(1921,1034856863838970322959),(1922,10387094950402088),(1923,30914203279),(1924,187185),(1925,8742249091680424),(1926,16524813650088),(1927,14538715573292059),(1928,17280321822860),(1929,8812409389681306),(1930,10387094950400016),(1931,8882986295580325),(1932,13655941005201424),(1933,8809175004832915),(1934,5478632319866641933),(1935,17487425036006),(1936,1913118077396995599),(1937,34021172924),(1938,6838640511356036),(1939,8882986581084332),(1940,26757124263),(1941,17557487731388),(1942,10316726206224424),(1943,16518356488336),(1944,25010984589),(1945,34022730428),(1946,31452124815),(1947,13036189215),(1948,8316454338634380),(1949,26745577164294),(1950,31319215759),(1951,20493313791503),(1952,74492442),(1953,4511425704497862283),(1954,10313425656762384),(1955,13010546481192),(1956,31858448013),(1957,12186470390404),(1958,17073763355304),(1959,20080191622693),(1960,17212950555314),(1961,11842739051140),(1962,219929),(1963,30793640596),(1964,31585291913),(1965,34291150495),(1966,17553716246199),(1967,17487022116011),(1968,32123213453),(1969,13078217174155),(1971,147229),(1972,38544618516),(1973,6330930445844),(1974,23450420045916),(1975,51422460976),(1976,164639),(1977,4475095626774),(1978,17067551),(1979,16270803511),(1980,17557482746016),(1981,213789),(1982,13043250196),(1983,219935),(1984,4566420599288202402),(1985,6853402574468740188),(1986,11424787999),(1987,17067967035),(1988,16809257057),(1989,34291176167),(1991,34022474400),(1992,34290107067),(1993,34290893499),(1994,37586741265),(1995,8744181203487),(1996,174873),(1997,605380804738976608546262148),(1999,15594727956),(2000,5851911325704),(2001,50539328041),(2002,213885),(2003,17077404191),(2004,8743765179447),(2005,8743779074622),(2006,25146769567),(2007,16592578600557),(2008,26267917779511),(2009,66976497),(2010,34020358331),(2011,2356526324901371017378),(2012,211839),(2013,196449),(2014,34289608370),(2015,25854794588713),(2016,92570174),(2017,13041435198),(2018,8744176222751),(2019,8602969206303),(2020,4602202831495201954),(2022,17411578097306),(2023,26130208831547),(2024,13081982627498),(2025,146201),(2026,37739312148),(2027,38141982228),(2028,17071112763),(2030,16797136956100),(2031,8316453934678061),(2032,1192254240632731811272844),(2033,8882986311865004),(2034,15146119406220),(2035,16797136956052),(2036,32805857940),(2037,17556546614943),(2038,8989294401258658),(2039,17552642490527),(2040,25461310),(2041,17071112766),(2043,17077666359),(2045,17418834510523),(2046,17062721079),(2047,17078452791),(2048,8744165195290),(2049,215833),(2050,25456145),(2051,469962029316103769843634822),(2052,17418834507931),(2053,30255693969),(2054,24275052692023),(2055,16271336033),(2056,8918925657080994),(2057,28398221558327),(2058,45666857557),(2059,13287999749782),(2060,1778640115373872999866385),(2061,196381),(2062,55992940052),(2063,13043247112),(2064,38150632980),(2065,6784962644265967633),(2066,16524007002279),(2067,22314015),(2069,50497645681),(2070,17548607307414),(2071,42966742583),(2072,16591650635409),(2073,8744182530622),(2074,8743639348791),(2075,3501489495608205956),(2076,73443862),(2077,73411601),(2078,34291969214),(2079,16808978966),(2080,196431),(2081,8989020060222626),(2082,4259644135578883748),(2083,8330650102292),(2084,211767),(2085,2183901960995908116),(2086,2291725924798943010857),(2087,16452047937679),(2088,17077404219),(2089,16808978970),(2090,8736746516),(2091,8606205923413),(2092,23381431069204),(2093,15212555105970),(2094,34291940535),(2095,30452255),(2096,195357),(2098,33479305876),(2099,8743779881022),(2101,17209452240538),(2102,17419644021436),(2103,11548804289437192),(2104,25146769038),(2105,7507624615810182),(2106,3085762854474521263633),(2107,4265433514420756),(2108,16808995925),(2110,34020368579),(2111,195393),(2112,17069599),(2113,38141995546),(2114,3241437332255756),(2115,5594323285129847849),(2116,25456148),(2117,45658188356),(2118,7778344141329),(2119,74492475),(2120,8316453934667821),(2121,34022746348),(2122,17071112759),(2123,34291184318),(2124,28100878993),(2125,34291936927),(2126,308843015769571377831536569478),(2127,17143962128088),(2128,34022746353),(2129,217969),(2130,42982998583),(2131,113541680),(2132,22553967731208),(2133,164633),(2134,84159508),(2135,74511892),(2136,47389617169),(2137,11839114384521),(2139,21318891761190),(2140,34022471867),(2141,66942647),(2142,5124689310814353434),(2143,28095627913),(2144,50119199),(2145,37591723025),(2146,8735636018463281),(2147,30253334639),(2148,73416212),(2149,1551522721223693600080401),(2150,25459743),(2151,5532744849849584644),(2152,17071112735),(2153,13036187167),(2155,34022468244),(2156,34022468117),(2157,73476616),(2159,34021163707),(2161,56537436245),(2162,17418840029371),(2163,34022474427),(2164,30452279),(2165,8738594847),(2166,73421334),(2167,3500503231660102790),(2168,50497638455),(2169,17071109663),(2170,51304494647),(2171,37748504119),(2172,110372872),(2173,47410637928),(2174,34020360891),(2176,180321),(2177,15147331823749),(2178,13036189239),(2179,16797136136325),(2180,16247379041932),(2181,38269123632),(2182,16589357375081),(2184,34291942071),(2186,34291970750),(2187,16524806543015),(2188,16591650652817),(2189,17418433150609),(2190,17078481493),(2191,8743629372950),(2192,51035564091),(2193,34288803470),(2194,7453195166039974967),(2195,12363507720),(2196,22312456),(2197,22312489),(2198,16593127054988),(2199,34291965118),(2200,73695806),(2201,2217922837779799710874),(2202,73428488),(2203,23932512403),(2204,7332601489341584),(2205,17061146143),(2206,37591722001),(2207,31998451398),(2208,16269995537),(2209,26267918593086),(2210,26267918594622),(2211,6836922120737924),(2212,100450908),(2213,25443860),(2214,13027257358),(2215,74989070),(2216,33479309520),(2217,8812271953355930),(2218,17205419656858),(2219,7588468149248630792),(2220,22963063395342),(2221,2337916746663771863202),(2222,26267917808190),(2223,22550743625224),(2224,22577590339592),(2225,5280543270716836868),(2226,16270781960),(2227,20725265),(2228,32123213455),(2229,100412424),(2230,20036260486),(2231,13081841052814),(2232,16267636232),(2233,26267917808238),(2234,26267918594670),(2235,3429363253903441562),(2236,38143278612),(2237,2129011999493335048),(2239,55465242143),(2240,4602484304986602658),(2241,4602480794249276559),(2242,11839786261130),(2243,4259435231867671693),(2244,8744167829040),(2245,16247379039301),(2246,31729980037),(2248,50497644567),(2250,26267918593134),(2251,1173406695894901337105),(2252,34290105531),(2253,34290103967),(2254,27691655311),(2255,13449174320472655),(2257,17555458441375),(2259,26478711430),(2260,17280321816716),(2261,5918589482198933512),(2262,26130210415149),(2264,17553179361439),(2266,1173570164624520418374),(2267,13378666519098925),(2268,38419592735),(2269,8918858814552237),(2270,17548070436506),(2271,73443895),(2272,19734844680204),(2273,55329483889),(2274,7444423604793548302),(2275,34291182655),(2276,32808217109),(2277,24274784540764),(2278,38401764895),(2279,8989220301000335),(2280,34291184366),(2281,34291970798),(2282,3419217030032398),(2283,3811454250301361529882),(2284,17418838718651),(2285,8918440046844556),(2286,4265433113081897),(2287,7755158358923396),(2288,17557083501246),(2289,32939018884),(2290,16247379015308),(2291,138913331723013468569536564228),(2292,16593130184849),(2293,17418434994321),(2294,38150632972),(2295,17556546616507),(2296,11839114910340),(2297,3465391293261224000),(2298,13483736046275606),(2299,56537443432),(2300,38402539030),(2301,1951815966526823238770767),(2302,38419590687),(2303,25854794059831),(2304,25949132840),(2305,16808978999),(2306,8743641183799),(2307,16035439791781),(2308,10919478579195414),(2309,10068163423644689),(2310,1807455655721070312350300),(2311,8985096865277082),(2312,29584632509),(2313,8743644329527),(2314,63292064),(2315,30781036173),(2316,50499220084),(2317,25009673871),(2318,56404766239),(2319,53303467),(2321,4602165304607462050),(2322,4602448570858699938),(2323,17557489042113),(2324,17415606204021),(2325,8606337516124),(2327,15146255194181),(2329,11567324273289),(2330,16809252961),(2331,8740416810527),(2332,31452124813),(2333,50530156153),(2334,22310426),(2336,16802674196),(2337,8744182524436),(2339,25471519),(2341,8743639346719),(2342,34018282172),(2343,25471543),(2344,32830037),(2345,62215821),(2346,25471510),(2347,2217814681019461750934),(2348,17066899337239),(2349,31452124805),(2350,3429363253232350346),(2351,56537436180),(2352,8952248132759136),(2353,8951423499038292),(2354,2347283597400569063487),(2355,73428500),(2356,8949356814462480),(2357,56404768311),(2358,16268820),(2359,4566135199501735076),(2360,6626779440683053),(2361,59091652),(2362,63292117),(2363,4566135199501731980),(2364,15487425658510),(2365,8954172278895223),(2366,4602167496911164550),(2367,73428497),(2369,59064465),(2370,75004959),(2371,31180518001),(2372,8606202243639),(2373,34291167934),(2374,17482433740304),(2375,17557471449255),(2376,34284602015),(2377,73410577),(2378,8918858411899053),(2379,32002907790),(2380,213089),(2381,34291939501),(2383,25543392915),(2384,4566244402815672516),(2386,8809381163263135),(2387,17280321822916),(2388,6803528219704977),(2389,14175577119366),(2390,3500750621911618697),(2391,4602061611485199522),(2392,16386405753454),(2393,32126884011),(2394,8493750992066186),(2395,25954181168),(2398,15491466887869),(2399,28398221585518),(2400,14827767981208119),(2401,56537443441),(2403,59091616),(2404,11757294752402446),(2405,47277458000),(2406,11759150581194310),(2407,3753621256284446765),(2408,21318889915926),(2409,4602480794112179866),(2410,32915112503),(2412,99007),(2413,11016497278479),(2414,2355461464446692303492),(2415,8988400770710690),(2416,13080635981883),(2418,16593120731788),(2419,4474125035286059533),(2420,12942121703469),(2421,3753621668601307181),(2422,4602590340760041640),(2423,31187858033),(2424,9432437528205828),(2425,59093199),(2426,8330924048937),(2427,1737350825412412905610),(2428,12942095185459),(2430,17144229513944),(2432,8319278156980426),(2433,8457462793675328),(2434,16309645560461),(2435,17556679805063),(2437,55650951),(2438,55650955),(2439,34022468292),(2440,22971523833418),(2441,20492642702861),(2442,25028950543916),(2443,2021310365301481487),(2444,978832084474884268047),(2445,10280714513697293),(2446,10316732260993068),(2447,3948154334497293),(2448,31856088719),(2449,14321487269511),(2450,10280714513697289),(2451,10280715185572361),(2452,17486879217319),(2453,32126883471),(2454,20217629527567),(2455,20218434833926),(2456,20217226874383),(2457,20218434833935),(2458,20493313791498),(2459,8918859489851580),(2460,20493045356047),(2461,32122162825),(2462,32124522121),(2463,4331774576830783628),(2464,20218434833929),(2465,8949636802314815),(2466,114241),(2467,31316856454),(2468,31316856457),(2469,10527832438757392),(2470,30914203273),(2471,13218600484383),(2472,12814822948522028),(2473,7261196034015247),(2474,24471752335),(2475,8809175004826266),(2476,8878985789341215),(2477,32125833383),(2478,8880635056808559),(2479,8954180085020783),(2480,20493045356042),(2481,15829951401609),(2482,31320526473),(2483,8668437649640598),(2484,28504522773),(2485,15691170269833),(2486,31317904009),(2487,38402553375),(2488,11839114382980),(2489,31320527015),(2490,16034767653517),(2491,25009673869),(2492,12804953034917),(2493,11567324271236),(2494,1182864974000693092902050),(2495,17205151221402),(2496,4582214040905596432),(2497,30255693457),(2499,17557489022623),(2500,17071109687),(2501,13034614303),(2502,16593399668841),(2503,5849895958064),(2505,30452283),(2506,16035439790733),(2508,17555867672259),(2510,17555867403921),(2511,34020368067),(2513,4259644135578884772),(2516,19669758524954),(2517,55465244191),(2518,65389216),(2521,32808217284),(2523,34022480045),(2525,22967094648394),(2526,4602484510076271764),(2528,84159505),(2529,1485003022203456301069850),(2530,8671809743694991),(2531,34289608379),(2532,66431675),(2533,30253334161),(2534,34022474448),(2535,26267918565943),(2536,20492644013581),(2537,4265087366884905),(2538,13378666520409645),(2540,7444423330584099862),(2541,98861616),(2542,16245765266065),(2545,4602519490029769378),(2546,8743630958128),(2547,33484286612),(2548,8989220301000871),(2549,8491549814233224),(2550,42966735377),(2551,8880637338467855),(2552,21244223109),(2553,3030317814890024443921),(2554,4475465417031236652),(2555,11704364720685),(2556,34288009915),(2557,17077401119),(2558,17557485631676),(2559,50691772),(2560,56516422673),(2561,100675684401455395827956702431947794),(2562,51168733239),(2563,8952248663047711),(2564,6626779844909165),(2565,34291942075),(2566,34288004767),(2567,19664381686801),(2568,17350658479828),(2569,11564237001348),(2570,4331878885874016399),(2571,8330237727240),(2572,8330237727249),(2573,8987506343507616),(2574,12942929381004),(2575,16311525660298),(2576,7825802244214951),(2577,1059528922247271465636369),(2578,22590595089),(2580,42012689),(2581,8743240122942),(2582,15964425216553),(2583,17074703664808),(2584,73421343),(2585,2226964514551771502730),(2586,13975073583024653),(2587,4583551739885551135),(2588,760548303969697350497631291),(2589,17557486942381),(2590,8743779073055),(2591,4547520735119180319),(2592,7893819194637855),(2593,26267917540414),(2594,8952236575325727),(2595,13378667734677589),(2596,4566135199501734540),(2597,8459665037886001),(2598,8459665574756913),(2599,4583551040603061791),(2600,17074704732902),(2601,8950049647425088),(2602,12941286201899),(2604,15489718362759),(2605,34291178679),(2606,4330222880830808076),(2607,822656239643846092659131426),(2608,8882973800694321),(2609,8494579928619660),(2610,8948667189060113),(2611,32808217236),(2612,8878985371221535),(2613,50497643063),(2614,30254907537),(2615,8457039863374353),(2616,42979328529),(2617,4602590196866313374),(2619,7892857121956369),(2620,8459655366074897),(2621,8988468931772494),(2622,8316454742348428),(2623,17555867399863),(2624,4476745504045097),(2625,6678154343967),(2626,17342454889596),(2627,41286250066942804297684604585511940),(2628,42979328553),(2630,7591817206378586704),(2631,8736745484),(2632,12116681625641),(2633,195441),(2634,51161084940),(2635,8879260249128479),(2636,188199),(2637,5790377355430388304),(2638,2033040460787598000688),(2639,92338785),(2640,8606200408635),(2641,32809272021),(2642,8743639351839),(2643,7755227078400133),(2644,4476807367376410),(2645,42979328557),(2646,8882986310260899),(2648,16524007557297),(2649,16802674188),(2650,3982512197751313),(2651,2356327848965063929506),(2652,28493292685),(2653,16270017079),(2654,73470486),(2655,1206513736284585392174754),(2656,984165112195654569763460),(2657,8492376197767820),(2659,34290121406),(2660,34291968241),(2661,25550747299),(2662,18704729383438),(2663,20218437193225),(2664,8459667051151921),(2665,32122424975),(2666,30254885397),(2667,15902170780814),(2668,34016176788),(2669,66418336),(2670,99940961),(2671,8737288508952585),(2672,8743630961684),(2673,16930540701334),(2674,11429486858281),(2675,92332641),(2676,26130479634524),(2678,4475093413555743),(2679,15487029034641),(2681,8738247345995295),(2682,8739901728104975),(2684,16593398631088),(2685,12428688474011181),(2686,1681756663994555332140),(2687,31854777999),(2689,34291964117),(2690,33737496747),(2691,10915891057019926),(2692,8424893539242151),(2693,13389607980038715),(2694,28342679304763),(2695,28686276688443),(2696,16799530015),(2698,17487022105231),(2699,2356398109406402789007),(2700,22553967996424),(2701,27686674057),(2702,31455794831),(2703,7893141671674417),(2704,26356011529),(2705,26356027497),(2706,34291942047),(2707,44122129),(2708,8739738631700),(2709,34273574542),(2710,12116140038161),(2711,6626778903822377),(2712,31328406148),(2713,31316856463),(2714,8601302889474189),(2715,34290916542),(2716,1035019521535271521807),(2717,4367980190951376034),(2718,66418349),(2719,16243074091053),(2720,8743779861054),(2721,8602970781239),(2722,17062718996),(2723,605607847986846455380395162),(2725,6678154345520),(2726,34022482605),(2727,57595688479),(2728,20080727443981),(2730,4547518464010239514),(2731,4477017554959884),(2732,4566454200288515226),(2733,2254473559152351843462),(2734,22312465),(2735,34290890399),(2736,17416283325087),(2737,65383060),(2738,8736745480),(2739,65382933),(2742,34290891963),(2743,8606200408596),(2744,1965120506993841156),(2745,7894514731905567),(2746,8918859486177946),(2747,595841864647958121852769412),(2748,11425574431),(2750,17143956613780),(2751,14252696503849988),(2752,66446011),(2753,22072931656200),(2754,11302506833931798),(2755,22859012653),(2756,11839114384004),(2757,8882917592388268),(2758,64268855),(2759,27290904842277),(2760,34022742236),(2761,74739220),(2762,15487835401887),(2763,34291942049),(2764,6855472393141376528),(2765,3429150839850746015),(2766,17549015732391),(2767,37595402769),(2768,32128192679),(2769,8989155071185063),(2770,8422765648229526),(2771,4475100081169),(2772,4475101929489),(2773,8670640299928734),(2774,74754582),(2775,22312470),(2776,22312503),(2777,6556130020716076),(2778,38257829896),(2779,61165193),(2780,8601029356923560),(2781,14539889451785278),(2782,17067967007),(2783,4475983138158128),(2785,16247379036315),(2787,2292094038037523985),(2788,8917133973864607),(2789,14700281367653908),(2790,17419637202586),(2791,14821356358880278),(2792,25953386129),(2794,13457907985968684),(2795,7778335480337),(2796,28504813652),(2797,50682528),(2798,20493046666765),(2799,17144231350497),(2800,34016178384),(2801,7157583724049),(2802,16808978975),(2803,17281662946454),(2804,8601358576660),(2806,17144226350742),(2807,16243745968780),(2810,17209448298143),(2813,19664389029393),(2817,12356170772),(2818,8739646996),(2819,33479305923),(2822,32405554832),(2823,30254925989),(2824,30254907025),(2825,16808979003),(2826,16593120731661),(2827,59091651),(2828,16243075666989),(2831,12363507729),(2832,59063953),(2833,49352721),(2834,16797136160957),(2835,34016164396)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s34885,get4 s34885 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s34885 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0x6d5df8e57f564319d964258c962658a8a2aa4156435909eea59756437e3a1a65905b4f391a30104fcc3e777816e24392da1499dfa04f8ad16d2cd1a3488c7a7a65b475d2a22a5d35b438578e696cdc36e7c74e1b386a3ae39a5b33312a76d6c7c36e50e5b1b9618a116c5c9b29795b0328a9faa0b55aff14f9d396a4c1b27059c5612f9a916bed83674c98296b3e7b637e430f128a43e127830e28352e712792e61285acb1e89ba16b0d022801a2c107fc75207f5a8b02988a608881b969fccaa9a841bb04c81b92b8cae210b9d251adc10e10484be1ad5a732908875699c2129555a5f513aaba5d95a5b26b87e1682c3aa1aba6f9681cb0a1198ba967eca4221b4f9312e81da4ef8f9215759f78a09441676ca0227aa601459c8e29f945bf45985bd675c2f628aa92a89059c71ea9bc1670ea3a1a252934a49cc165bce3e3909f9295759670199de55c0cc3e05b8875448d12289056cb9eaab3154dd2b294c4b032d7865522fc9ae2c0402f1f181b64da802e32088bd2c0cb023608e0d429c9ea2a24f9b8e58a6d29ac8de29a4b032c18b027ee4f971c69845317c99a3b04afb2878af9046c39e0bd8a1a2919ef63f79f4a418981a1a48e6639a87be2f1811a1238d262b98f963e68f9e42988323b98c5e30252ff0e09bc14b1c34e1d64fe38108fe275352b754da8e14acca2a38489ea7bd9f4a0c79702399529f151961d4a4e5f272f528323b88368c3a21149dc7169d4a28549cccb254852672bb83c230244f313c90bd497d6221c994ed487c7125f351e30749e05469c41e99651673bd8fc5423c6de5a94d9f3678f65191c6469aa4f0310fa6990f9cb320f94eaf2d5a9a67834d9f3e3a6c1334c21aa094ccf2bf8cfe2ea4c932f38c9531cc44a9a4492707589252b4ca3a21d4acb2cca666a4c8c71132dc966a384c671441b306c84ca13484b670141b306c9a7e12c9a8906cc4ba1339a7100ecaa22a98c9100bc02e00e81b1296c80673848ab296898e22a8a0d2afd0668019f452abca520e146b72f2a682780848d1acc6b61ac4927026810a3c048fba3c94451ecda5e699434b14285a107fc30690740f70df87ad010c04206d88f203d80422b28ad22af8aae07fa0fa4ac41ff06d87ca1f188b606991a6010936e4b188b2314817a07f9292385a2028a6908225ca57d085df768ba40f707f9292459801e00b88e203780f669141ff01091d606d804223ea0fa06d804276b92c64ab87c61f288fa22c8c524ad8e168ba91427d2ac2e4a08d4a2888e5e2fc8cd1010c1b601088ee28c8a8e06d804223b87c21f28a3221b87c622c8cd276681fe296801e249803a2af802e083927604ba5220d28a0e08581763ab8516143abdaa2880f6a919cad07fc1b601087c61f28aca2af8c9222c88ee06d40434a4929e23781fe469804206d87ca1f188f622d817a0aa96c907fc04206d87ca1f181a623d88b5010d2721ec8abe2b2929e4a49166a73908e851908a41988ea367817a07f8c924b180424ab8da681540434a49166a73909a3c6908a80190224219d7e23a801e010802ea6680f624580de4a0829e0a4934e6768cba0b641ff49c92fe1ec92722af8aae4a791664a488eaa73908a423a1463678dea2e89292a9292b6286916607f91e233341ffa9292b605e9292459a9ce4268f1a4219ef606d81fe229a56232ca99907fcbf21f0887207f81468f69265367d386a9286764ab87c606d87ca22f8c5222da00640890664a78abe2ab8dea36747b32af8aae4a792924599272a73908e851908a8019022419908277088ea06d87ca1f1803a00b91a606c927622f938631499661ec92ae367cba22de8cde48792ae2de92b62b48aae4a08d9e352a2ae0769af91ecd9664ad8dc67c992668e68e1e49787b21d0a98d478c54e19c91e1659e816a92a22249991a68e6925d49cd29e4a4916649c98e3287a119487c8c228ea03107fd29228681b61f087ca1f188b64db817a4a78c02487886a21c816e28e8146459928223aa59607f90860859d7e7c9a02a4ab47b31f281b61f188b623b9292a7382f61ec421749c929e1549165035c11e08588a6035464f268864d5acdb625ac56f71d4aa2d5b5c36a96e56cb287a3a90e9c3a6a0a552328aa9d10d8c7460d853673779d35358d3663584c0f2bb8c0d4efc4ba99c53b713b9e2d4eac372ae453a7371abbd4e8cbceac5539712081014e2c0726dc52771f292754e1dc1206d538313fa7294ddc512982537328e9dbd4dbe73206d536b9ce81b5334ccd206d53679cf81b54d8de0e2ad9e6925bc96ea01535b319a90d4d4c1b684e533732198e14cace46a5f494728f89454c7c8da83a52ef369a7b14b9c30e76e52db05ba98549de27206d521328da529479ce9a820889d474d6ca8e6519b0ba9819465c06a8f8518b01a812608e817545ae5b21d751272bb9d253a9ca3a8814def6cc9cb9379ca6228389960d64be30ea801200e81322f8495790d8955323caee99249570d78302126488f6ad9d121359c31) (packedGroup 6 0x618a660e0a9b54d0c66205f42d785d97b1061c65a05fc17e061975a0b597394b9c16287742d75eba202426900a422a00641990827dc82d60c182b24b993425dd82de1e197b2391a5a64d2a1e2aaf97a94d2c5320328b6610c960e4d1c48617fa6ad4d0c6fe1d49fe263652e79e797750b5e2024209dc25539d425dd41875d6973a06192e619c82d543ad81a276a3590b5c2d6880908a8019066420a0921b493425ea8dae878960e174a10e43a99314d0df265ec533f214852d4b9e202422906636f82d65e9a056aec42d71b48736a65a202422a00641986765eaa1e289a8672583ab3e10c8422510836a164ab366de4187880908a4199d3606197a65ec9f26a3597a9061e202422a006419908282482b24b9a29a05e97b249e927e8919f265e397aa06182d60a38ed54b9e00641995d27c986725729f4653f417f74e817d43ac5ae07f4d631c490e905fd73a880909a4028a4205f9856358987ea5596de31286f64b9a7fa62152e74209f728069f626208e1299b4d6384a9886358a99296a988105fe202426900a1b8ab02754817e4b997a6a55933e5ea9eee34d9b5a5ab533f1b8a70e35f9b5a5c152e788090827709d42553417f1b89d5229093424d298da05fa70e1d49dc66349eee34da3b26d68c42308a0865bd92e6265a2dd05fd3464cf82b2880908a8019066420a0922998382568a19a8a686fe88a98d2864825e0a3944205f8ed5754c2b2880909a402908a80190827dca09236f977693387127d8a8560b7aa0e0a186321e08fbb388841a3eea68174ed75a5ce8a4285c97aa9149eed74dd42e5535d0b39e9dc54c0c1560c54d634c08d626215ac385ca81664e52f364aa17261f50eb742878226f90e9002e8e23ffa0064198ffa7d29ef628a8e1e4ad8d3a7eba3da39a828e0a1814a2fd92f23518dfa25c8daa00282dd4bccb722da907341c800a0ab82dd2ddd2f281647d3a3890023c48ffe80185520379d0681d82e20819ac22dd82a60ab828e1f45d23387a871747dd7a89a5d1b2d993a52efdd522ef5d137e0a93d742dede7d851538baa14e4545d07037ab061e15aa328d8a8d40bdce670984d66a849c78da89c640b51f303991f172ee6ba5f6438b0e29ba1263ca3283548ab02e898e28388aa04d403700680361ba8175729ce722149a016c2e4e214695f910bda3a70b842e73b5b076ab9cfa1319c716a1c1c6163a55a09a41a320d81a13ebce3a7fd849f27b86c9007c59200786f2127a4de30e92e9007c6ee00749e719c9375090de2a996401f164801e8f541c71f29b05007c59292682426c283a29b68fae0da9ca611b82620f68676183800e004801e0719a863a189e631f8bad71bdca26a9daa671c4faf9b69ca609b4eff0648efe3eb5b0f71ca8aa7285b0b30d9b0922cc7c61f288b206d5b0b090849e19685923a09c0234686721db95fa3658c569ad9b09090c49e1648cfe71b824208e9ca619c9c026c35ca711ba6e971bccfe3a0849e16484ca729860e3a0a49a19c9c6e57e8b4a6c25ca71648cfe12784ca3a0876e3658c55727c5d678d4c171f187ca06d89023055c5b0499e926608e895c7ce3aa8244a704984a5305c8b28b4a43e22d4ab792d83d9127dc5a1278ab61b690bd2addc5a12790be1278c165c7a792716859219c9c9e1eb82422ad5c9f128a4a61e68022004813203f82595c7e7925c75c972e48ad55c7dc5a1278c16164971e2ad84a204c879a0994ab738e876e2ad571f929849d2adc7ae3159bf618385e682d8e85127d71e164849e2a98ab62f98d1271bc6723818bad127dc5a87e849d71ac60e9d15c5b1bc8c3a3a0860e4b65c5730e8d963a05c5342faa0a3a25c3b3468b3e3485b071f19b0606d5c1769ea6ee7005bff0ba82aaad683196e7e80e5545b8f7279aaa12d9c6d6e0c2629958d196a9c4b66ab5a872808c7e80844cb1329a866e084b66a95b8371a9a8713484ba6a149c3584962258689c253b5b6f248aab16c3e92257e5b0b6e09ba16c1c90222d44b30a49b066c384b26c25a77ac39b6e69d9b9d6dbeb0e6e35a7712c9b6d06cc1b269d413b04e83556f7ca3e2565a931c8a04d6a0dbde7065a776a49a761359bfd69dda761309a81367c10e367aaa100cc03200581756f7dc5a12f9a956f5c082a985bcb6f79bca2019bd5704c73a1eb4ba77c9873a2e99e16376a3dd701d512541950e41294fd2aecaba78f5b5b38e9b57290a375590d1323d1831549dd5fe580871e588525f49795fd47dc79e6f051d319c81013e1c5da34c4f8328e89ae7ee4edb2b98f812efc7168a18db236e89623858a4e28a82ea7cb913a3b6aaae3d49f4a41895222ef8ae61348f813b6c2ea49d42fb53b82fa5804ed736b9eee878828689a80923b58ede3b68f863f4c27242586350bed5fe5909b565a08a2a1c6910647f91f636b8a2a1c682fa38782b64748d3a3519b5a43e8f1e3cd911e39aa39a3d48f563f78fd2753869216c8bc289aa1e20a3a3da18e810e6fbc0966dccb2e41c5b5b770a6dd)) (q (packedGroup 6 0x5f8a0a260c494f253973a7ba954e640c36e2dd494f5ce975a36ba05e9618ffd002c17e5ea97ae00d800a5dd97a659d8e16369894e553982e442944160be9de5e856778289759573c8e628490224de47d323987d10b5c32e0de8815002c2d6002537f0db9d85002d75a00297ad4dec0de837400b5ea95ce00d9676636992664c95d24de937e002ac425105677573967660a982e5e958ff19785a560bd44249e927e00257ff5ff9d8560ac0365dd57ff1d582c63778a7e7ada81a282ab4aaf356775e997a260a86162428a323779676805898a55387568dea346a71a06e281816a2de97fd60ad54e9e588ca5e356770db954d59cca2a8db962f83fa955573c036571e1025dd55b710ca1e1549c5e614753075ec93065e353ab1b59bc14c1cc625e952f3609a50d479c376aed4e8b801ab3d38fca0228186c1308c37e6f04a871ba8c55173e5b293c4037308803678f9dba28c85ce4ea8e3a1b6a5066a88e8aa9e94422158e3e54945cf3089dba00d9e3e4bca42a9d68a32a0d993664a993a5728e167d6a02e173982a262817a36fa0162a1944223b91e664052f33089dba00da42a78f8a32a0d92f24c1a02e173898a0a8817a8058a8651088ee56d9e1664b55b756da4c638595c63d3867259c55c7479a28260455b763f99314c1e4c657195d2573a05643e90667dc8a128baa18e56d52f33089dba78fab2a5534c2376e803678f8a323088e3a1b6a5066a88e8aa9e94422158e3e29e4c2376e80369d697aa1969dba00d9e3e28ca83693182aa3d3a42a5ec8c2264b982e8bfa385308d02619c962d00dde3e76e8a321db8376510803624190162619f223088c5605580de1b49e366ab919668e4c2330f857e0cfdc3a3469bd620d9d3900dddba0dc9e3e28c80360cf96764c18c224bc530785c95c9308cc2259d876e76e833e78faa7a31583765108a32055854285c9ac260a80de239a2fe3c18205308ddba0cf9e3ea9e86da28c8e3a3a28c22295930559dc33e78f9dbaa9e837651086da28c8e3a3a18d363a28c222959676037a2ca4c1974159dea7a1b68a3238e8e8a3088a564c1967563fe28260c56770dd9403510a2825ce53071cc86da38e9f9a7e889fe0c3433f5009dba0dc9e3e0cf95c664b992a7c99932409865a5d0433f76e8372553940276e9e3e0ba967663f8376510837228c99364c19b168a8993e9329906230833d63fc2ea0dd944228c82aa4c198fe6c5a2a223097b2409a32e60458ff64e902660a53070aa83765109f261ce8e463ae8986368a5e64c1990159dd40276e9e3e0ba83765108a320aa98fe5ea9b168a896765e358ff7ae97b1500c65a76e837278f940263f95c664b9932409974163fddba0dc954e76e9e3e196940237a83765109e2e0ba97b28009739500cdea0dd83721ce8e463ae8986405a5e619c940267d95c5500cdea510a17e5008bb26928b7a75798fd78fc0365d65677230a32d00dddba00da42a59d97a538fc15669b403776e96760dc8376510803638f890628c876e1e89e3e3158c3e15f9bd634688363149e6a56d88ce7385e6b38a87223a8914e7bfa37178fc4ae0559e366aba7e28f84e3f57182aa89da23e5d0866a64a403700d97b1255c956ac3403759d9dba9488e3e00da52238f83765e99442948890676b81be78ddce26bc81e20779ca268e858a0404e3f28c8a8e941a42a23b9442571a2ce63f40375e983761e9879228c89063cbac1a2618eba3b08a0238f8c7a6f596f600680368ef5bd7348886a6f5887565bd96e8c05e2f64d9e178a0982d76fe35aa498cd9690c3163c2cf0a08159f755c99f657251e731891e5647ca2a8d6a0c2606567759d865a19d9dba9488672647a506474940267c591f32986722ec83761e691d25009a426928bb62de871a60a56775ec86761968ca605f991e76f86723298bb2943982a59d82b287a80e68b55dbf76f837219c879a47494022ec9a4a69087222ed591f64798229028b7e19c966d783c48aa045e032fcabdd76fc3760da991e649a7f65705dbb05f97a13e6ca1a3878f99761e37a2829eb575ec15614ea109754c9ea280886d74ec83a3285d3723d887101dc90e30f9dde01d8d216e0c0de60058830bd981905fc17e880908a419a00619897aa1979f4658357071c29d1105fc17e5c19b825ce867628797aa5e9a7a6620570705f97066e0d73a88297756dedb821485b4b35fa9915c1c17e5c1973a2879442759908a801ab3e620c672583570719d98825c1973a1648a1e1a19d664209dc26d287460da89561eb9b5b178a5c16d2e39a55358835cea7125ec5707164890e30f9dde05babde6d24c6b31a8ed91cacc6a3198d4634e87295bdcc1aa9d56df846974153fc6e66d6534b5ce9ffe5eb53437ba9739061dbf69299b0d05fd75a061817e29993424d2a20242090867dc9f4a53f82c67d6a0e21d2838e08981a608a95a25eb97aa5ec978e548a2ea8cf8bf23148d1a5e955a31728e468c154ff29983825dd954e5eb88165ea534b05f83ba) (packedGroup 6 0x23ba2115bfc05e5f4805e5d18292874a4ce5838f228018bf23969ef67d28ffe5f183168d6a91205196ba5bf961964dcdde1d582c63ae8a0a8de99360d9582f60b9ac1500ce46500582f0179afa1d4875660b5afb0179afa5688a265ee9d664219ef68479765568c2c6568a0e16bec2920178a265ee9d66422a00693397456b0c05e556a48e5ee593b0e39d8560bd82e24c9939692ca2681c9f3284559f7069993f3769d9164ee11ead79ef60ac90866be5937089838d64bc7025d1592b2dd838e641c22659c582f5fba49e6235173261898a45c57f36c49bb224d9bbd057c38e2dd40c7031815d5e9c6de771578f1d49d6959ce3361d489a28b7413b1d483061b340d3327a65604e405f01791d603486620cb96726d8a04d59ccdc6520d6728cc402f1f2802d034c66203452cf32081b5034c05e6d280d145cceba2828359034c67a4b39482034a93e92a90860ac9171520ccd658ea2565fc52cf371a3368cc86fe4b34c2b26e8c8206d8e4637186e235fa17230a89ee9bf93294b3df865544a7f0a48a7d4b2c54a53b52b77f6a3a1473c7025d84eef1c09439337c4b6acc48fb7c589fa2d0425309488710e2ce1e0bd877e3fd8ffa3f69ef67d286928dbab31017c05e0e2876e0a488fa0de8eed335c2b2ad7976923ec662aaf88fa5d082b2ad7976123ec9b237188fa38ba22a8e9a79a28d86fe31488c2337855251a8ffa4009d7e851934e34d8cd523eeabe0a488fa1bf8a7e337946a3fe91737bda11e5cb4cdf0a48a7e50d48fb0a489b23718a263b08eba31489ea2a088c223e85523b28cde1548dc63ae8e423848ec24b391725fc8b3e4e98d364ad4cdf84782f63d091028518d367468cdd45cc9b23718eba27a8a8223092ca35993a62d99d053b2e4ce855a8e123ec29223ea11e3cf9ef68018ffa933867a1e1854a4fd48fb516a4ce801867a3ffa9124fe438b01786620e28eca0a4a20292391cd0e2c8fa3b2876e0e28fe719e85a53b2c76e0e39d86371a3360a48ec9017d5c60174eef5209b21017d17219882920178ecb034a202421908a7bda00684782db933972d034d73e0acab5e5d7405f0a486623a587525e3a202422a00693397426d1997e289a2024219d7e8458292422a006933909a40290227d29ef61a1832e0728e9685792160c5a35a39a82ee0bc805e0568eee3f988de03482da331872e1df40d31ed80d24948ec95e3d7b69c397be198975a5cf462706986255d6c292933960e3c8a0062fc8c027bd8ffe0c58786051951a14ca8965bfc6dea3e56af0a48a26933960e3c88bf275f88721f3a115583c292289a4ce3c89ef67d29b4147cc8ca47c517345c866288a876e290960d59cc6fe813560f85c8759574d6ca1a4517345c95c726c927f242901545cd1721988292554927b88091cf422a006933953d45ccdc60aaa48e47389b245ca50a1bf8eba27a890a2a051cf198aaf260ea882a88509f28da3a638b8d7e4e98e7e19e8d7529fe26293348af0ba8a260a4ac0507dd7aa60a81f6574803659c909e85d973907dd7aa22b800a60a9dba07d8e461d49dae85d8eba2dd89a20dba2de510817a5e393065ce41f707da2365108a7629e853a1e18ffe419a00686f8d3629f4f6317291cd07dca6649e927e5ec97ae3859ffeaa0973a1bf982e83885ca510817a3d896ae1b7a0b638f81f641cc906a3141f7051865e583854607d48af22b97a929fe32281d48af60a800a571975a76e88ae5eba13688d973a41c944122bddae5e3927e49e894e5ce82c61d58ddea069eb627a8a0a818a37a0d988ae510aa3603788ceaf38a7e69154031b89f6d4c1ca4a93f88ce1f98f1e40da59226d51531bda8913c5c712ad441f703687863c581f541ce4fe855a05d3d8cf623518d3a3698a2a9f6815614e8ffa3ff91527bd9f4a419a0060c88316a748dfa0bb82f20a38bfa2ca9071273ca2a93f87e63c78f2226d9ef62739819477e2ea7d795212dcc2f60c845d31d491dd002c00a5e945b716d8ade2dc400b5ea940260a9dba00285d21a1967259d8dae0ac97b21c4a7ca77c85524519442a21a7964c156770c18a36295875281e9d6a2618992376a5e689956737ba954d174d40260a800a39585d25d654035ea800a50096720ee973959cd4025ce982a85d95d35ec9f4e553540360a9dba00294025749442a388ffe801910a25ca075574ca360db95d24bc9905574e136571d6765ec540300d909f5d695c65534fcf8829759356c61e90484852dccd5e42790ed002c00a5ea4b6b28a82f6387870259ca05e3fd8ffa3f69ef67d29d4e1a4a3da8908e6a16d8bc20438bfe356400b00297a5253cdae0ac8a2a0bd8e1e8178702b028fce3fd8ffa3ff828e0a185b68248fda7bd9f4a419a00618e86928f6a24239aa1e289a80960438d462f09b71002c00a5eb45d336b82b21c0a05e3fd8ffe8249066801863a18c85d25bfa1e289a809616d8b6a2dc8d5e79d90ed002d82a0029dba500894eb10992a7ba9ffe574592b60c96aa55c5907))) (q (q (packedGroup 6 0x7dc9d7ea83a5a209d86310bbc38a01782ee2698a260a4866e7cf9d3234d90867bd9d7e84587ce2908c362eaa1411c1cd36950466f19b86621c14bab2808d6a21e47071dbaa9a19e89521c197e658c870a847853688547078dfab621c4a0061c1964919bd896ad8983e19b962d269c38aac082ed1c1cffe1dd4627abf90cd0bbc38a0178626198974a198974e2698baa354866228982921c1a93e420908642690367bd9d7e7d292160c5a11654889d61ed87ce2fc8146329925250d82ee055887243388f23029736319a775269c6625d282922898706a4f90867bd9d7e7d28316845952205187ce2fca5c91c1c6625cf462701793120ac9ffe92a97bd0e2c38a269862641aa1ce39586621c1974141ac05e0e289a618997ce6cd8a261db8d7e198a1ce5d0875e48790ee4a046270e289a61899f1e1db95c60de4a7f19b9621189c9a60e286626cd8e56017906a1899436456916229f506b6cd906a5154d570a497ea1de897247049a726997b601797ce74c90867bd8a26355955691b86625d04d570e292964a6805e5f38e5629fa11e5d083ba5d849a70e28d56395805e4c69116506a48e269541b0a48a26a9495514c6d7c29239561355c05e506931a5a2962674c90867bda11e5cb9d324219ef6847909a402a91235556277c3975d506c38a0ee931a5cf9d32426900aa4497594c6c38a395805e4c491170a482b2445928e4a18a7d4c4c2920ac91165f047070178706ad8871236f8a4e24693124c6a37e87482b23c78f228019a4a8249f724179d7e2bc8632a8382772ce82754a0eb6252250ef73086f629e853a3b2470757a87066284f0b3c2988141adb32198a79a230855229e815643b829269080da41a50ef0a4a37e7e99d053b2ca3674687121bd877e3a18ff6384a025189c2921988a263b2901243b92827eb870a1895283873866219e962543bd01241ac67a58f50072909fc9355c66e5804bc728c92812d7c8ee89f49a7198953d030c9a62d780c1170cffaa38438b198838a017941a401995e5d087128dfa0063ffa8c21dc42773498a4e289891aa2f8d5638990ee3aa8fb62f185c209d906929fca4e24682b236fa37e3c7905e1c4a092a838b3a87486323498f2275f9f722898a7e7d85d1b1c48a7a1df9d7a3fd89da80950070e2941a01797da74685525d28712401a37d404c0da404a8e1746ce5a51c5d074c08a79506c05e50697427ff97cd506c38a506946a154a3120a48ede5d6c67a57f564305596428d6546b7ff9435506c38a017974e5158ecb0a48ec93b7c0daab242ef3ba8f4a0c783160bc82ee0548ede0ab80ce0b44fe31c2976936ec70a5d74b471c0976d189def63fe94690e2d75a7c382921898b465d6838a26c8a269c1aa52565438b3858a4e0728a26246829224f8d4274182f6847870a506838a3cd9ef63d28fe21ef8fda7dc8ffa44d839e1a4a2861df952238684ba36e8ed9741ca260a4aa5226ca706550575b2d189b2189805e5d698ae1c1a70657d575b2d189b2189805e5d698a21c1a70657a575b1898b4601789b2289976e1c18e1e847893a3d287ce44da36e39a8bf29c1953a5abc90a9ee4b4718996ae2d197be74c90867bda11e5da4b472d197b67ec9761574c7127e1527338582f61c295d12d1ce160728a260a4838a5d79d324219ef675f9f4a4858316845952227581461f38bf22d19d365d5438b3858a26847870a3cd8f4a0e29f7244d92723a856af01786265a2d7c2285976d58bd8968959689189c662189493f7b6893d189c05e18997da399ce5a5d24627189876e399962e9a7a04d58bce1626c9fee9c1953d399c05e3999eea5d34e6726ca706399560f58ba359399d58257a960e300953a242816e5ab4627017862529fce26a2f4627189876e0e09bc21db83820a486026c84627198862629f4bab2899d0644091322768e6529fd7424878a7d189c6262898baa8419ef64219d325cf4bab189975a7468ba95d6d75a746dd324219ef6485575b5d69fee6544bab2ea9952396c71229f4bab5838e5a874462727686265d0921e7e19fee65146272768a262ea9d1a18989da2758a265cf97362d1974d2eaeb1a74e8627069862620d88f6260899a1fb88ba383803a19e8ba974ec76e3269d3a72e9cfe1b796be14f9cb619e859974ec30674e9d5e1bf9f865d65d5f0d9835a08a820e5ab5d3b0a8a4aa5d65d1b34d9d0644c8e67399997e60e5d07415934d152c54a5f15bb35789b46875454b1529619309cc463095b7387595596d2d7467509559500ce1e2dc84d239a52cf50092ce8975b4786297c56d0d92e5d95b1360d87026235a5f5138546586582f513853a5ae56777649dc61788139017d676017a1766c4967660b9d860dba1760179a5d6c5e04e5565b1355687065d956ff0b1875637785ea19555a31d595a159dd6760179746017aaf2556567701796fe59d982e6bee3362618f2d59dc05e59d96ff5d182b2ad7976559dd82e59d96fe14c829201798725d1593f8cd993e5e35ac3) (packedGroup 6 0x4d833601782da510973a01782b2123a782a38448f0ac987e9e0a05d0cdc33612391d6198a8c25148f165d2448f475848d274c026752448f0cd848e362a8ce0a086622749ffe5d090125d649d31989469123cd860cdc9d2372aabe1988d8aa33828219e8c663b7987258f413701781361238baa0cd8bbe19891152efc17e0cdc3365e84bab12381362eaa12a198974a5c1972d2eac05e04d848e2ea47fb26b8d8aaad448f01787fa123488b1c48e921df47fb0fc9db9123c2da1db838e7d687fa5d287fa0b6876e0e39f5a04d848e50d9f5a880908a8019d121bf9d3e0a8867a86190cd1fec2da04da12a123c48e1db838e7d6973d123dffe5ef413701781361fe8136123888a3f386622ef4fcf04d848e5f0888b0b6888a1db838e64e91623f39435458d1621db838e3f351631db838e458aa86514516350e8fcf19ea849222c2da222876e64e973d222c88a5d787025ef89ae362867aa3b87723fe9ef681089170a09fd1222c2da511448f04d805e1238fce198973904dc05e0b689d204d888a287aabe1db838e7d6947624596dd222eabe1db888a60f4a7f762aa8d04dc05e29f8135372eabe5154a7f2748917aaf8a7d0cecdca3709d8a8a9413701782da27481362459162638a1120a08339458d39a4e787d2651491737994d104dc76e174838e1d49d3e0b08306391a2aa3719fd62458135379eace84441374dc8a3a379933604d4fbb05f9821274eabe5ec42db27482d93a7c70aa879df53a4cff6ae58ff90b6c05e0b68e9e3a44d63880908a80190827dca09236f87120ac8d62844aa0e7d8a85618c82de0a18fb9445e2024219ef6287a1ae0a09fae84a972d3a4c6623a490ef84a9fb25cb509327b82e685e4e9376e8baa0cde1ae0a08dba0cd4bab1989dba2ea98927fe98392eacbaa385aace3a44e9f01782da3a7866284a9dba19e9fe6424925601086fe0a8a2de0678196839aac5433e12a57f509384aa202422a0060b780e657f43370cd8e913a7c05e3a782d93a8dfd218292d93a7c6625cf9dba36f87127ff97ea0a0a1ae5ef4e937d5877a25ca159373c7127ff9fe66484d8719893492dac8b606d448f01797a10b6c9d20b643f3298830638eaae90b6c05e0b683f21238a7eab1828219897c2287a202844908680e97f529fc9160c18662ab18d8a0a08f821f397c228792be6f4867a844981e58f80e660043f376e89ae4da8dc6ab18d8a383860a18085ea4b68d8648683aa70b9b0e71c8d021309cf90b6c05e0b683f21feddba86b82821fe97c2287a2024219ef67eb976d1fee1ae35e8a4238b90910fcca42298a70e0c18e3a123892235ea61e789a3b10b6ca7e0b686622da42db36c891626b8922371aac60a082da0b983020fc8dce2879ef90fcc92229882c61d5a9c65bfa0e60fc80c10b6c28237187fa3738a1e88090864229ef68019fae0b64dcf0a0973e61c867aa2547fb29882c61d596fe0d981a61fe4db30179db92dac05e1238b6a2efca1e88090864229ef6801aace7eba4ce5fd4b6b6259952651983e0178b6929fc05eaaf848e2ef97c2880909a40297cea448a7d2efd7c2880908a801974eab3a4cd244cbd6313414305b819620f8492050448f05f99250ceeac664c428b1f382890bbc716aab913a07485522ef833909dc70a5d9405f09d891201781ca0bb848e0a4805e3b782ee337c65e58649130bb974509dc276433405f433ab7a0bb805e513448f1979a5d017ccde0bb8db2556805e24482ee88d97d24338a4e01782ee289891a5d982f6847893a3cd8f4a1f391361234cdf0bb944e36c90ce01782ee337a7964589b15337c2ee5f190ce0bb9766337979936cd0ce01782ee09d9746a77955909ddffe09d448f28c848d337c70a847a036373476723ba315123ce1e39a8ff22fc828b20a8869046c9ee804405f43390ee0bb805e4709f85017d0ce445862243b828a046805d0a2dd324219ef64209f723f68a260bd8e2a1c28b721a4868e7eb8e9e3a8aa960438bca12d848e0a28db23a4411b0ee82ee5d9405f43390ee0bb805e289876e337811a0e19bc2470aa966f1982e1b78765046ccde43b90ce74c90827dc8fda42182ee24692825d9944e04697d14a0d116337876e2224cdf0bb90ee4338cde5569f8a5f451c31c59559458c70a1c59591456c2ea0bd9591337c1ca0bb90ee4339d324219f4a7bd90823f69116289915a5d982f638a870a2dc8692aa58cde5f4515b74c90867bd9f5a838822a083915a2769215456dd324219f4a75f82ee28997d28458e6a1f38bf221c51170bb974643b95d24334277ad8827543bc2ee5ee50cf0bb805e5f55027409973d41ad0827709d425d347777509ee21dd4d6b5769ffe55d4d531c595512d1cb465d34c6b1c4973d319c5465884bab1c4870a5f9411b38582f61c2868e0468ea120bc8ce8ac889e20b8c692bcc93660049a7010804519be8ca515438baa297490bbc38a47582ed09dca4e246a1d20aca37e36f87126928f1e3c8a00641787b62bca092)) (q (packedGroup 6 0xb29765041ea1e3d481050bbc02a5f48a2a4aa92a25f582ee1d34cdf93a838922acdde39188aa768474f0e2802a49f9b4644e94e50b2ce4628b89aa2488a561d382ca93987da44f474f172874e377865e03086550c2c90a28b892220d898ea2c830a4b9a94e7924c2b0b18dde1d59eb6a068a0a9e283652e5c38a00a82da5f48e1677d88d328a9ef67d28f0e7c142db00a805e5ea838a26a802a1db8b9623497d60b69ef12e5c8d200a91c27519559234c02a0e289aa3cb97c61dfac225139012337488b0379a411dfc282a6c47632439de9152c02a01797a90e2c54a00a87620e2a1a255647631df88d1152c02a152877e0e288d27ec9765152c7621db9f5a1d28306838838e069822a089838a0eea2024219f4a1df854a00a85ca1f497d62fc802a54897d11f4dc3a3468ca22f98e4e1b347631df87d2222802a1d8a20a7ec9849222c77e00a994e60d988e6c48e2a7d447d31f4805e00a81f628f854a365a1c91f4c77e2228b961d8802a88287d12e5c6861df888a00a97d63589745222c02a65398367ff99491dfcb960e2877e85d88892e5c88a152838a84d8a1e291802a32997d28809082421908a4269ef67d2a00640295a25d982f67eb8b720a382861e18e1e39a9f9e2b992aa4a884d2197961a03982de25982ae3868ff22b0c1128f349bb1d48e460c1a2aa4da86de5e981fe1248496245c5d6176a55a22f488b222900e0e2488b222838a7f8802a64b488b245802a222a9e6556488b00a92ae2229765254e19a57b49177f88389222ce461bf85320e2802a152876e0c1a5a65d1a2020ac908a80182de032888a5ae97a61b7849607f85da1a088bf8aa93462e69c95222ce460c1a2aa14c802a14d961a4d18b9a6d3470f00a888a5d1454b152870e0e2877f00aa2024209dc21dd81065d9470f152870e0e2802a556a1a25f5477700a95591c3c38a152a1768809082770802a6d2454b00a854a1c39b461dd838a287802aaa582765f547771db854a0e3802a6d19ba250485a11d8c02a1d897ed1c3c38a1db802a152838e2dd9b46880909a402870e76186bd1c3c6226d08781152c38a017802a002854a1dfa7921dd870e1af477f00a854a0e2877e88088be42090863f69ef67d289166569fb2626491700a81ca234976649c97d1234c02a5f548bf00aa2024209746838817a06997c65f597d25e688d28e247d36129706611477f152838a1dd868600a8d625f54777882876300a8d6262a470f00a97c6880909a402802aa448cdd1afc02a5d1454b1af802a5d182c6377a81a1d59eb67618a0a390836606982263258b56195865e178854a72846bf0e286be00a86226d09fe11afce468cd96725e38dda06996750e2c02a5ee43875aa97ad0cdc55251542cf192a4ad04ddd8a1af8ad500ac2ce00a813626c876e96382db49f83790b3c662017934204d805e553402b04d802a0cd82ce198876e0e0876e9e482da1d842cf00a833604d805e198876eaa6867a254817e0b342db3718c2aa3942cf570982259b870e1dd403faa2974100ac66204d89ba01782da00a8e9600f88be3a5838900fc02a3a58baa00f8d8a35e803e26b8e962ea8a1e7ffa20246d91ae4f390867449ef69a190923e09bd21f39b8255b403f373957100ac3861df87d2287802a35f984eab39ed500acd8a26b89229a2876e371ab562e5a13e245802a00f82ce4d48c828e8aa6e27a86fe7f3828244147d31f49952a278a2aab391051f4cd8a26ba68a1db8dc6ad58b9684f891646192de0aa9d5a75043871db838655387d22b08de65604ac336289ae248a68a1db8dc6ad58b9619ea13e04084022b089151f4cd8a26b876e2ea91c64728dc62e5a13e24542db01782da1df87d2530477f7ba8fb90b6c1361df82d92e5c9ae3608b963834bbf243970126ec66236c81360cd89ba2ef8d6a22fc8be35fdf8a41aa20135ee12a55f4d6b7f889ba319d53e1c495612efc13636c833626e838a2eacd6a57749bb1db936a3718a5e26b89223628662383a13e2e5891600a803e0b3935232089ba1d6aa6d2b0c3a2a72919d245dfda4ca8d910e2c38a7ba96aa60f48bf868a19a1c3984d0cdcdb204d83361df87d336289ae88090867bd89168bc477f19ea202426900a1e1870b4b295550cdc3360b6438b7ba98390cdc66253042db554813701782da04d83360e2a79a987a1ae35e884e1808e81123c156690438b19891d6873909e510838a510a79a35f848e5f897421c28552adf8c6223b9811123dffa61f9fee15489be3b2438b64c98321f498850cdc05e0b681360cd848e1df88be19891d65148ac2362a8ce0a083892b0d8ae657984e1f4c5520ac8702ad3477f04d848e01782da47588be0cd8ac219887d21dfa8de8c4972d1f4cbaa1f448bfb0388bd2b0ec0e22f94563a7943922fca2e37188be767892226c8a62362867a4e9ab722b08b420d3a4491dfc70aa878ffa450877e9e785525d04baba878ffa817a8e25d047d34cb98a24cc87d1123c136475866201782da) (packedGroup 6 0xb58e9e0808a7a19b853a14f93ca457944a0e1c7524b342033a7820228982d60178a761b982928238d3679583370cd97cd0b5c2d617d871681380ba0b5838617d45fb352893d17dc5fa02e802a07d805e17d82d6557a7960db8cde5e7976a7d6974a1c4a37e0ac8f1e1f992ed17ec0ba00a81f617d899651485fa197929d265c0ba00a81f617d8e660b545f70b580ba00a899607d42d70808de20b585f6a4ba04d17dc5f63358ea6378937e5574cd70b58de20808cd65d242d70b58de2a4282ea3788202a34986d0b5ceca37882d65148de23a44ecb37882d653aac4257d4ea70b58de25144e93640955d39ccc3e01d816e6de42d73a782d639c832e072876e5f68e92a304e9f17e82013a4ddae06fa7de0de9ad10b5ce72072805e1db82d539cc20217d8de239c85fa4a7976aad8865e5d24e7355781ca6bea8c217e4e4f0a4a08d37fc76e1a04de335a8201373d6f621a494736ba7b637c45fb01782921e18ffa3ff9d7e801a1c62e5880e0b845f70808d6a5f6420302e802a07d40bb02e8cde0808dce5508dce01785f602e8cde369ac22372454b32e8df9151d582197951102ec0ba15285fa373805e17da9b21518ffea558a7a1bd8c4a25194624fba102525454b02e85fab08945615285f5373e79202e45f793a8dce08095563738cde02ea4ea17d9761373c0ba93a85fa5f34947242816e2514dcb442943936ec77a76c8df136cdb465e047630588761367cada69f4d871e79ac9360c4c23674d7f083a3e1265e23a017493b2898939193c996193413b39181392b8c04e2b84d7b3928f8535cc20a4654d6b928805d337e0a20174b97289a11500acdea00a4b0331e8c7632081b62b5496f08ba09d25ac96a25b418b06293592b2c8da8cb49d3239a0450edc90a0ed49cf17f9c3d22acdba5f0489f233abc51ddca2a46640bb02ea58d154c552555412b0c18a2e26a8a5624885ca0b1874a04a81361d3ce4a35c470f3f897d90c2c8862b2413704d8de22c040bb93a80b9080c716017a9c21de82823ffa8ce419a47502ec0ba0c28202017976282897cd080c05e02e830a1db8202072837a28b89aa30a97429608ffe1e1a05ea37430b01782021548309151cb7a15145c319794ed080c202170836e51245c302e97628409555080c2020db945202e82020178b7a1518f3e6c79122a6aa041080c20202e838b5daa102557420302e82020178b7a1518ffe6d88779080c05e28a8b7a08085463ff8f3e44a87863328e6a0e28e61151d06692fa9aa37f42030178a2e26a881ea4682020b2c65e580420344a8f3ea8540bb1db82ca072837a02e82025f2820226a805e97985521db81ca151a4f644245473269cba63f9cb5080c54a01789aa97982025d09ffe6448a4a273a4fe1f997223c789b61b799b1080da02230a0e205e85461e190023c48201151c5461979615152c552017830b26a9a022308a2ea4e42cb02e82da01789aa979830a53694ba0b294e90c2d44a0179a02230854a1e185320c2884e939454b28b89aaa4d430b680854a0c28852939454b1528e165839415152c66e50c8c0272c430b1b7852e182860ea3342cb0b28a110b6c9aa49f40bb1db82da02e83790b6c2da0db86160179eea26a890a36b8e4628b82b29608ffe55591a2a55830a815951655290fa1b78a4a23287e666a905d0b6c36e85d82d90e2cd368e4a15d0b6d74239186165d2805e54f82ea0aa9b0249582820c28e72a3397361f38d362de88ca1f99da90b2ca2e26a88caa46412b041a995017c54a1d3802a0b681ca0e282ca26a8f2e6d1812a017a9b20a0870e17098491d3c38a0b285fb6808d96a81884e9d945c317098a917dc30638e89222958d961b8a0da789a76504ac2ca0b6838a38e81ca28b89aa295876e3cbaa7a29e812a14e8156a2e45d717d85faa3342cb0b681ca0e289aa00a82ca3cb9b450b2c02a01785d66d082caad482d9175c02a5f4838a0b681ca17582ca02e802a7ff97d502ec30628b8922391875283589d22958a2e24883063918a0e20e883e1d4a2aaafa89aa09da28e011a2de02e9da298386bf366a945175c5d60b282da072802a3379bb1175c02a0b282da1549b71170c38a1dfac09111df72a8642db0b6802a513ac220e242ef175a26d0b6c7767ba82cb01786bd041c60204142770a68ea5041c606a33405f00a805e5ea838a28b89aa295802a04182c6b0882760b2830683888aa5f1944e5f58a82979aa2aa8d979a0378c6269342cb00a838a041ac2209d82da5f1944e5f49766a8785c109dc02a0e28106b08944e0b697d228a8a2e30a89065f58e1609d874a0c1a0e205e82ca7d288d2a7481460558bf221d96ba2808f610b2d2ae4a99bd25e6944e3fe901e40e82ee1e1944e14c982e30f82c90bbd79a314889d0b2cd162d980de854427700a82da5f4838a0418c2a5f58e16293ac225138a2a28b976609d82f6a87aa1a75e8b9645096ba051a28641c8962111410700a955a0b6838a26a802a5f48cde0bb92a64ab8106)))) (q (q (packedGroup 6 0x42290667f886fe840953e337974e010925612b8b6610c95fe15783c622f8fa218783de3be80ee042809206343bf00f83be5cf8e56033805e36b82b2ad8a05e1c08dba3fd8ffe8249066801863218ea1e216da2690efc0ce00f973e017803e1db8dae0acac0a81787020a082860a38ff63ff8dba82490668018d3618c863a968a1e289a85ae0f784220258b6603289ba0f1861e121850613785720e399866639b7669b9b9226d83be04387ba8b149bb00f805e47f894e5a148bf0f1857612146e700a8d36365997e07d44970acab0a1de427326282a23639fcd033c0ce017802a09c8342125a20242286e65d08b6e07d872f2dea1c51b9ce2e1bd805e7bb85d334d9b55125c0ce00f802a5d784961b981f5125cd9653f434338b86f600a9c427998d3617d81f509cc0ce0d082725cb84ae395805e880908a419974e90c8d363724273880908a801802a358a37e09c976d0d0c0ce00f802a5f0975e5cf8e5a09ce79207d40cf0338342880909a402908a4198d5a017803e00a876e7f8878614c974a5cb8dfe12582721dc44971db8382205953d09cc3c65cb86de49580421bf8e9612b876e0cb81fe12582721cb85da0e38fee18d9b666ed8f6e7a740ef00a8d6a07d876e00f85d20f1805e03b860218188be27a8e122828e427f38e6a2628bf20d9aa3a148820e0d648bf96985e3945909103bc48617886067de863503ac0ca03b80ea0b7a06e0a8a00d18dcb663a78da237e45d31b78e4609c83826b1a39e6df427339186de0c18496969838e6df40cf0d0a202422a006017a26a0329eee419a1e22d98d36420a09236b82b2968a1120a382860a0909a40284ae00a876e1e1853256d86820f184860f7863616b82721878fc63ed86de3e89262033a01e15740cf88090867bd8a1e07980ce74b83210d0c03e0d0973d125ce461d4830696989b90d0cd5a00f802a1db9eea37f95525d780421d486de5e98306391877207f8492125a5a664a85da22f89ba0e385d20d080a693e4d5b3b2805e3b68a1e8809082421908a4269f727d290664028786356974e3698dfa5d28b6614ca9d28ba8bf23318c523449741356c05e880909a402878614c908a8019066420a0927f883c636ba12a84482b27bba1e289a8b460a08d362d980ca1b78d593b6c03e5cf803e017a4c25f08a4e31a9ffe8529feeaa28dba4e393923fd8ffe2728e26388828682489b6419896a2b78df93b2c76e00a86813b1e20242290660179d8205f4ea75918df93a7e7c62e68b023b14e932c0a3dd39fc3ce2e68b25399c03e5544183060a8f5393e87e5544de3477805d372d74a53f969d071c1b606981c64e14dab3bb943535fcb320faa93231b4d571c0975d335d0d65844a7774285e239e8139294c53a511499700f97c10e1d7c24a283865ef4963a3b944524fce168d6493b6418b751dccb7659ca3365e397a667d838d1d9c58205ba7d5154c96236a8e1a3b645470a6834b28ea20d0b5d6728cd978e5e981a6376849632541bb0c1875296989ba1a040bb174a05a0d082c232081b900fc0ba00a803e22b81f5080c03a2f1403f0b58202337820200f95410b5c0ba00a81f60b5a1be34d85f500fc5469e5805e02e802a07d8cde00f834a2dea1c628497550d2c03e337834a5d845470d280ba00a81f60178da60b58a3633785f634d855200f948a2de8546815a1c629e90fe28486f675f8c4a6d5947e2e58a021d9403f02e802a07d82920d282d60ee86e629e854600f46e717d8d3653f455302e802a07d805e17d8d3633782920d28da60b5910a03782e23c88f2a3ba9ef675f8f124449d062e58dfa1bd87ce20187feae397420eea3b6051a8de08145470178da68159db2a55434b0b580ba00a81f628d8b1a30d89063cba42a1bd898a17d8d5634d86fe8508a022829a7221a83660208d7d080c20215482f60b5854602e802a0d2800a84791027bd8d363fe9e56a55ac4d080c55200a834a08080ba002a256ad895061979741154c05e0d2820215185520b58a3600a982602e800a0a485f634d9e562de86026d445530b580ba00a800a563a17686fab1a5d045475588203b1082010d2c2d67d9834a02e802a08082d607da236ad8a256151434b08082d688dab02550420308086e6154834a0bd80ba00a81f60b58a361dba1360de893e24ea2526099a610d2c5520d280ba00a81f6ad89435154c34a02e802a07d82d638b805e4f49eb65168dae8748d36a648dca522434b0d2877202e802a07d82d6265a0ba84d86fe154a71d265c0ba00a81f6ad891565d0434b1dca8de02e802a07d82d638b8a361db85f634d9e5639f86f60d28a7a0559a96180886237b493f38b8a3684da8b62948cea39f8d3644047730b58e2e28da87629e853a24f87721bfa07a3af8986af08ceaac8493f02e802a07d8ffa7bd829274146e71b9945619b8a7a02e802a07d81560a4a91d1b9c2021b983363a746e70b580ba00a81f67108d361b9a72652546e70a4934e4168eea94945f72898e4e0174203) (packedGroup 6 0x6b389463fd8ffe0a08d3640da00689a8a3a8359fd22839792261882a1f988122249fd50a9c2a600f85b50a9c05200f876e0c182a61d285ca8389f5a0e3820e065822692e951a0af82f3197aa3d0afda9617f9a827068fc21359cb10a9c686017803e5cf97c231a8495034c05254640cf00f82bd014c336017805200a80ce79ba48e07d8a3e03483420a998425d840d300a8336033a48e07d9e6e86880529e4976d033c336880909a40287860f780520d080d20bc80cd0f7c0d20f7954233795610f7c02a00f805201783361b986f6046a2024228a1e03480ce9e4865e7e681f61bf82928719dd680f843227043370cd805200f876e0348382017825e0f7a88a0d094463ce97b50f7c336017876e00f80d20e0825e0aa82ea0338f5e19789610cdc0d239942bf5778cde562418fa228d5257740d3014818e1b980d21bd8e2e6d540d3063a202422906601480ce03486e61bd83ba0b1811a3a083de14c83360719fe21bf835a0d98196083819e76da83a14683d218282bd0cdc05e0cd8da6337865e37ea8de5d88b7e4fe43df403818f00a818e0148e2e1bd83de07d85d217d43df06380521bd8e2e0e2cd966d5418f033803e034a9a201480ce0ee803e22a802a1e08ffa7bd818e07da11e5d7418f01486f636580ef3128e81034c05230e80ce0b1805e0ee86f6034a20242286e6419922e03b8da637e8b6606385820e286fe0d6836608a81960838d1632785250e2c05e880908a4198da637e908675f90827dc8a1e00aa2ba384a0da07d82922e582af203a03d063c05e034a202422906603b8da637e8cde01486f630e86e648b90867bd90827dc8a1e03383ba0b1803e00a876e0e3835a1bf9dd68ae85322768e1283681f60a4831a80f8146079843245493f903bc0521bd8c3a03486e648ba202426900a4219ef628780ce84d82c600f802a1db80ee7f89fae2dca11e1e180424af86fe0a0814607d85320d6836609f9bde93b838e065819e06340ef01480ce0eea1365db40d301480ce0eea13600f88aa0348cde5d740d301486f630e8ca600f802a62582f61de8ff63fe8fda7bda11e07da0da384868e1a4848a034858205b8525034c05200a81f636586f639584ae00f876e0e39bba6ef8ae63048d2643290f2357405303380ee0ab805201780d25f6a1760e2405303382c60ab803e1db805203b83de7f886fe1c38dde3b08eba7618a0a390838e0d9aa3a08981a60838c962d5855219585e614643df03380520ab803e1db87721b7a0e27d6838e0698c9a9af9cfd0abc03e1db805203ba202426900a01780ce1e182ae0e088160bcc65e1c242af03382c603b9fe21bfa20200a8d6a07d803e1db80524219f4a28782ae0bc8dde3ae9d8627a8e122808a0a0e38e6a0d98bf208a820e21d42f301780ee880909a4028786014908a41990827dc80ce0bc8cde5f3a91219796210bcd7625db8da6152a2e90abc77217286de0c1a0e27d6a0b61b086baa65838e3848492071819e7c4a0e634d827e256861e063c08a01140530ab818e01483890abc05e03b8a1e033803e1db818e0e08816197894a53b405301482a785d80cd063c0ce014803e1db95a216b40d3a52955d014c0ce03b80d29a2802a00f876e880908675f9ef60178a1e1889fe21c3868617286de0f79cbe07d839e92a829217d8d3e4858b960a982ae80f85c60bc87b6014a19d034c03e03ba202426900a42290664219f4a7bd90820178a1e03387867f885321bf83be18c82f68f6a2427d28e1e39a8bf2051a1021a18ca63f68a4612b876e55892c24ae82c69e1818e37e8b66344a3d20e380d297046330ef802a35a81f6033803e1dba68a0f7976d0efc05e880909a402878614c908a41990867d290827dc8da63788b6637e40ef03b80ce0ef8632840803e55480ce00f805e1dba81a1d582c67ad9d862828e420e3836606982263258b3e5ed865e335463300fa1765d743bf03b80ce00f83be16dd75e33797c10efc76e1b79bc20e38382197a0e2a25822672840ef0ef80ee1a180ce00f876e840955216bcddea0687560b19eb664d9d86320a9c6282838e06d996e0d9820e0f58196a1945530b18756377a6cd0efc0ee337899503bc03e00a83be00f80ee033a68a1db975e0f7c6de4bf82c624885ca1b783068389f5a1d286c20e38226a65a0b67e88e4a071822a069819e065821a08387d28398c3213b827e04d861e011894202343bf07d8d6a5ef40ef017803e1db80ee0e08e4d03bc03e03395a25d740cf0338cde017802a0efa20288290865d39ef684781f603b974a0d08a3e610974103bc02a03383be88090867bda11e07d805e88280ee6f8974103bc05e03383be5be8d4688090867d28a1e3878e6a7bd9fae0a182f60c88056422a006419a20a49692524208a4612b8ca60638dfa03b82de25982ae3868ac2418418f34e9f4a1548e6903bc0ce0efa20a880909a402878628782f64219ef60c881e650d80ca329814614c8e1e4208fda7d28e6a2fca7865be8d367eb8282)) (q (packedGroup 5 0x8449eee3b1828234da78e28e9fd225689861f58e91063c0d239940cf03480ce3199fe1033c0d21db876a00f838206380ce2ea86e26eb40d303482720a982ae0afa13609c82a60ab82be880909a402878637590862878052a95a436014876e1be85327bd82ca2dc814671b42bf7f8a202426900aa5582be1b982f247397410bce9920afdfe2880909a402878614e8daaa5590867d29ef628782f20af91cd0bcd72e50097490afc0521db86fa880805e422a0064199082291a1e289a890e892881266a42af01482725a8a20a5a782ae19795f90abca1e252805d0a9c2720a98dd67f882ae197960233796210abd0ee2d142a709c80525a88cde5b04273880909a402908a01783060a9a9567f887861bf82ae39195a28aaa5a60af92ce09c42bf010853a14c9afe5d0833651242730ab8e4601782a67f886fe0c195a2969a2aa880909a4028786010853a14c8dd6422a006419802a09c943657f974a03a8d6a4d182be07d42730ab8e4601782a67f886fe0c195a2969a2aa880909a40287860108532375908a801906642090369a2802a7bba37e878a26a34d81f62d980ca248934628e9bd209c8a0e582a2de20aa6210abc2a6880909a402805e1e185327f886fe0c1908a41990867d290827dc8a1e014803e1db82ae0ee85ca8389f5a0e3819608a81a60bc865e6bf42f31f4a56a2fc86ce3848e6a5f68da63a6a21a37e42af880805e7f886fe422908675f8a1e9a2805200a82f238e86e21b1a43e6db81f60a48b960aba1c50bce202426900aa5582f25d397420ef97490bce202426900a017878614e85327f8a956422a00641990867d290822878a4684aa1e248794565f68b668f48bf239a89ca89242a70c1a202422a006419805201782a61d48e46568a5a65a7a1e289a900e0328b6614c84324d195f90afc63637485da7a842a71a1a202426900a42290664219f4a287805201796c23698d6237e969e0ee96be1e1a9d20ef8cc65ad40d300f82a603482be5cf805201782f21e18ffe19790668019f4658442bf00f975e4a1928e0178dae355a05e2538dba3ff97be34d9066a35a9925ed40d30a98e969a2805200f802a0c18e46568973e03497be0e186e2a269dc661ca43e0a49b6e07d40d300f82a6568973e01080d20c18752391a2aa969a68a014802a35a81f624882be14caa3ea268a5228e8a0e90f883a20f891604e43370c1a2aa419a00687880ea2d993450afc02a35a81f6248805e36b8e460c1803e1e19872) (packedGroup 3 0x3f01780ce063a202426900a1e1876e00f832e0e0825e868805219b418f09c80d238b818e37780ce0aa82ea8e39ee509cc0d200f876e033832e0e082aa0ba8052017802a0979ee61c5a86e5c594d2055853a6ffa0aa07d828228f86e2365a3b2a9a9a69063c03e53080cd034c05e033803e1db832e59e40cf063a202426900a03380d20148786545853617040cf09c818e880909a40280ce03480527f886fe6d895161b8a956a6592ce5554273063a202426900a03380d2014805e7f886fe6d89516a5591a2555953e5578dae))))
set_option maxRecDepth 524288 in
private def branch1tab1 : List (Nat × Nat) := [(2,33349019732),(7,34020360849),(10,127553),(11,34288797342),(12,23124058253),(13,55673428),(14,34154340069),(15,130113),(16,195),(29,8494025870221961),(46,1206430327786180630888080),(48,4439367835573112470),(49,245582009499920685383219223176),(51,33310),(52,129089),(53,16452050296461),(58,2586045660296250204809),(59,34021144749),(61,4042028931916840080),(65,59091645),(70,34021144731),(74,4115214007217778335),(77,40283278084814509869092375130809119894),(78,17548612031647),(79,8492377945758353),(80,12873803571851),(87,8987433864347280),(95,55624276),(96,2356273199650556355087),(97,16311795140653),(98,157494545182557694571552710148),(99,49217),(104,27971625607),(108,8315629300946989),(110,316280346300765053762657402513),(113,34142502545),(125,65120340),(127,17548748612767),(128,4584117926399158479),(133,24275053769326),(144,1034911435143677485071),(148,8317004625025161),(157,56732293),(162,16247378974277),(179,1135521116681964422524584),(181,8988532701216401),(182,59091601),(187,25140471955),(190,4041782088867314216),(194,2021525393510518287),(195,4511848055746156715),(206,603213589625130022402344090),(207,4584152902461923504),(210,32805038213),(216,17549412613774),(226,17419637979309),(233,8460700948963471),(237,4259435574110265988),(249,20218438504487),(252,17419503761055),(267,15968194596905),(273,26349814479419),(291,2818054347039240),(295,8811305308611754),(297,16105367230093),(300,1154068379266189399992877),(306,8316454741547053),(316,31859242155),(337,64072325),(340,17548881775775),(367,18501256898066),(371,15487828311694),(373,30254922419),(376,2624040142975887029852),(382,4477021454379540),(393,12845321620296708),(401,25679711887),(403,15835320110743),(428,4006951489216804523),(429,3908425483557385),(431,60146389),(449,4566138503951386741),(458,41293234551292766477086728950137886),(459,56537440853),(467,32670840503),(472,16593127023243),(473,16584655577736),(477,19533120421393),(479,34016176661),(492,6204153852401709),(510,4493340454049879174),(523,211855152051130106236900123091470),(546,5504005841420),(547,8317827512573997),(551,13979368977),(555,43551),(556,62496963),(564,14687373664515084),(574,8988057583333526),(580,1192254240421764630403226),(585,3912966606691853),(590,17548611763857),(591,26130479637037),(596,4548365023019319870),(597,3429291851276671533),(602,384037548759805757269569455122),(603,16452052925583),(611,17210123329178),(617,11152187264132),(624,4584398361439271976),(625,1173570164624520416311),(627,17409157188228),(628,13251880164581905),(633,31860279949),(662,27966624325),(666,7778344136233),(669,34274629791),(671,586208347920316429987824794),(673,7472375151231020),(683,8915965601725584),(685,8248834239844517),(686,34155127023),(687,110424617),(690,2291809877756488721),(692,16246439515276),(696,20080191621641),(700,2111103843323095560),(702,92324369),(704,8988677405264034),(727,32002907846),(730,14320815146638),(733,34274623647),(741,89172548),(745,4602131911509636776),(751,16590974835345),(753,16248457242831),(760,13079693835915),(771,25030561125925),(773,16587611526801),(776,30114135184),(777,8530935482505890),(778,17553721487007),(791,34288012990),(796,31319215753),(803,10281332988987913),(804,16524814699726),(819,16317849117352),(820,11566518702724),(860,23123008137),(862,33081648827),(863,2273762503968181766),(864,7496204831245),(865,50690608),(871,25028816327212),(876,8742242760060977),(883,1145039672581875997705378),(889,33476100663),(891,8598479468276272),(902,3816102528066761303066),(911,13975604524722),(924,2226659044520896055441),(927,8601579919083689),(930,56520102417),(936,4404007542031735441),(937,6782403066310750824),(939,62738063),(949,62574494174634778838569608296175244292),(959,10736595757700102),(960,30913940105),(962,849993458453930317832),(996,2021451102655880713),(997,2328763736210812991007),(998,8604455575611),(1003,4566241097829672106),(1012,384502664246287285276001184265),(1017,17143412384400),(1025,17413862138508),(1033,7893823371132959),(1035,4259573763872444461),(1059,13219555737644),(1060,10009158272497244),(1063,34291970785),(1065,33747742880),(1082,6855472400401717777),(1097,10281332988987908),(1110,17067436208155),(1113,3030317814890024452625),(1114,34141467830),(1116,17552641704095),(1122,14385500985993),(1129,20217631886863),(1140,50667657),(1144,1034856863838970322445),(1145,30249671313),(1148,44053077545),(1149,50684576),(1156,8918858413209773),(1175,8949360045358632),(1177,3948154335545860),(1181,8949636804935208),(1182,12528176610324),(1183,59093137),(1188,13081980261435),(1196,14689160796633626),(1197,4602448914733434018),(1201,6768549873402519),(1206,16586672261265),(1209,6836920374336134),(1212,2356526254467389125233),(1215,30115199134),(1216,38129641489),(1217,8325674312206),(1223,6026880575145262609),(1231,4258765145020390052),(1233,1182734872357273347896456),(1240,11842745355919),(1241,34273581227),(1242,34288797329),(1243,34288804035),(1244,65391317),(1245,31853726349),(1246,11548804289437201),(1248,31319214733),(1250,43862665),(1253,61153417),(1256,17349448422060),(1257,17556950864097),(1258,25953131168),(1261,17349582608037),(1263,20493046666767),(1312,17556533193247),(1353,8316455145790122),(1357,8846149422465562),(1384,34274635423),(1389,13237646356926985),(1393,65389201),(1395,8743643553297),(1424,4406445465675793),(1436,34274623118),(1451,16248046967441),(1452,13219151821887),(1458,3510001869006354273808),(1461,4600510672747176580),(1479,34022971563),(1507,34288006815),(1532,8598481082067029),(1535,17553720438431),(1546,55617600),(1568,19528694913553),(1607,4406445465678865),(1610,8987433864356511),(1615,8988535255029407),(1625,529828628533755879901712),(1627,8988606929140898),(1648,2161698419808527261243),(1649,50690225),(1653,16807654924),(1654,17280324184784),(1662,17413997955212),(1665,16524007531173),(1666,310080955790626680631388362378),(1680,2818050990807048),(1686,17141808335492),(1689,14180006304390),(1692,17417757627532),(1693,8315629300957229),(1697,1140011833899481420864650),(1698,16452051345033),(1700,17067963935),(1704,34016174240),(1705,12942115365421),(1712,16248053276300),(1729,16243074078765),(1730,3392911074172934184),(1731,12942928594989),(1734,8743644881487),(1740,66450093),(1750,13082112376891),(1760,6678158018577),(1763,4402140015747983405),(1767,8952248679317567),(1778,8319482700316780),(1781,4349788699391792304),(1783,17418832677012),(1787,141381953524299882552780919300),(1791,22298124),(1793,615326570152177948940057620),(1796,8985303023706272),(1797,4258025515680614445),(1806,16593129939120),(1812,8916789705136299),(1813,17418430019757),(1814,4565396329029785229),(1818,4421847252275388589),(1819,12942928582701),(1831,17205419931283),(1833,30254901389),(1838,8954175500116591),(1863,17060085256),(1864,1485445906190815137659963),(1876,33743276172),(1889,34273575071),(1903,2256100087165901329),(1920,13286123051117),(1923,6626779837028907)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : fits4 (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).1 branch1tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after1 : Store4 := carry4 6 branch1after0 branch1tab1
set_option maxRecDepth 524288 in
private def branch1part2 : Prog := (q (q (q (q (q (packedGroup 6 0xa9c9af20888bee01c852d294c89a3298baa73f8cf273881f215a8faa3db8c8e3199c2d226c4ae13484ce6aba6ea70b4817728840e1069c2e68e8b0a2059c3a2eb4817226939511fde0a425441712b8175104c9eeae1421f11f9cfa6ab821e10484162059c2e108857a778a13221c481700a84d657e857a598965e2378815105ca52104c21e11f9aae73e84121059c2d108c02a581441313595fa160857e2b0421f73e9c4a11f9aae0878d5e10484220129c2e73b8b0a6f08d8e07282560899ce26bc810a2499cfe1369c72131aae136ac7aa1694d5f68e87863574d8f67185a5087c47e6ab9cfa08784173578582778a5c9087dc4a70b84121059a3a73b8d0a33d9ce273f89266bc821e3574d6b27a9e211edc9ea8d4470327ba3c911fc47e1c089c61389cfa73f87b608482466bc9ce290f888632b88ba5e547b7138859d1c0c47e357823673e9c4a71c9a3a1ed857a1c09c2e4e09de21a3470313087011eddc4a00a823668e8d6a70b84fe1ed4d6b1049605358c02a6374d5f2778ac11edd3827789cee734880e1ed9a392b0c38e6f0447f11f938213f9cee00a8d5e08d859268e8ac25814d5f13f9de2734938273b8fea20380f268e447f6719c4a70b802a58184121059a3a11f9ced356cb569ad83fe008a1763274d572c29e1933ec9c69fc9e61201c806732881268a4807201880a68c4ca32d58be633e840a9ad83fead086420088c9e85d8e3e9918ca134fcd3e7394cdf3379cd9354dd6aa828ebd34fdc261309c6534ce7de5574cdf71884c27084cd70779add31ac3a23708d661798d31301cc6a3014c7b85da65531dca62abb4c6f32081b631e8c768219a0a65b487f4d9887d31ac1f20799a9d319cb3e2c28bad2d1cb4668b81e26734c1301ca6f52d7cb5e260a5e5301d9ca07b9a452facbea67281d26734beb07681e66944bab782a99d100cb4a38284012dccb4a1988bad2dbc4ce7394b4f2bba63a3234b4707c81da6b94b3b07c9de52cdc3aa76299812cac1da77948bf22f9cd12b1ced2425496f33e896e1c3aa2a2d3a3352b0c40a2b0406f01b9c2e13f8ac668e82361189de2734859e33e8a592b1caaa2654ac32039de27344aab214aa4101bc9c671c8bc21308a7268ea67a712841699e9c4a2cb89c671c84c22f08ada7909af20299a662299ce23308c0a4328f6e449806201b9b3d29ccada2b88f763b9880e3029cd2330885273844db1368be62ad4a5316989df1ea91f5271cbe61ab4893218aa45208dde2a9147ff73488626ab47b708d859d1c4c39632a8b2a2eea65e6fe8f7e428906e34e8c050c2ea462148712738830a6bc47130209e951abc4e291c462f072810111fc47e08d81010f9c21a6f0423b074a62d027dcfa73b8852027823a12b9ec2b0c423b2b69ca23318892712841e2cb83e271c80fb13a9ec1027dcd273e9cee72899b266e9cfe03e9c4a18b841e0e58b2a2ee87b62b68cc636787fe43090ca3b990b241e907642e8fb20f983ea31b8db63888b8a1568712027a3ea8ae40fb08e807202b843e03e462f12b918ab0c462b182aac5157c60e3e28ae6740422302982210f8cbc27738005028ccca0789e061579e1298a409b70b806673e9ca21338aee2d98946712840e4498f663dd90b23b98f8a73f809a147848257e409b23080ca66c99ba0499a8a6bc809a99880a20f88b36208901a417862e18a9cc21ab9cbd251c0ae11689451dec8621de49bf2d58be6229a6560caa17632849bb3e2a99e3678aea2b99c4a73b9cd27408b4a110808a7a68d8a8f149972049ce1259c2266f0496312b845e0f6487733c8875253c22a6f0400399a8002749494701a823a03e49172049ced23dcb161409bcd088c22203e48bf2019ced22acafe812489b0939bc1224c43e99d48772cf847229c481784c9ce11f4c20e6f047870929bc11e0c2326f0477b2029cd11dcc50210b46b71ad9c49100ce02100476b734880a738471792993766c340a32ce80a20fa470f2299d911c2c81268e470310495f91b9d0be73e46cf2faaa391b1c0e64fe468fa919ced170caaa2b18c4d097d862097958516dc02a17085b50bcd85e03788e62de82f119be7661f388e60b24327289a0b2416904e3d2912a0c989daa2342cb037902280182c90a2c91a2e5828a277463bac39bb9168c4ae168463701aab1118cca2e26aa57917dc8f620da98283545db2339ae5174ded28a745c76719ca1170c7225d445b70aa82ea00a910626f9d56369978116bc2eaaaa973d152e7fe730453b1c9a95114dd4e653a8fca525450b9d5aa19125ca3214285066b0448b2268c62905931e25c9042452a3290f7cb8267b43bf03780e64ff43875df8c625dc43430a082929f380350cdc14678342f3a8c9f290b2e2be7ca42bf15e86d695442af0dca58d063cdbe06342a700a978509ce24e617418f31887e627140d387aa58245140cf00a977d017c02a5e0405300a977900fd54600ac0ce00a80d20639fe2923a2961bf81f60a08a3e00f8e2e365a779) (packedGroup 6 0x9ba99a273b8aa210c9a3a196a6c5027c3e2b0c9ca210f9c7200a9cfa001848214984020ec9af24ef8f8e3e8856207881da7389a3a33c809d120dca273e8bc27789cd22ba84820ec9af24ef9dce3e744837789cd273e8d129ba847f3b39aad11bcb0a812443f73e9c720019c2e13083e2728851e57e842610a9a3aadb9ced0f8d9c6035c02a00183e2102846e10d844210f9ca2b0c9a3a5a980b21499af211f80d63489ce207c87d2528447f34480cd11bc3e273e9c722f0802a0019c2e13096a614a851e113844a73b8a7268e43e30f8802ab0c96a6149816e2b0440366f99b63448b4a2c28b721008bad103dcee9a49a390f8c02a00183e22d583faad0846d0f8c3e271c80ce00a9cfa1039aae13196a61608ac111bc6424a486ba5d4440f4e084fe343824616543e373e9c722f0802a0019c2e13096a614783e22d5a67a10383fa68ea1762d3842ead0864233d929261743e300a9c7273e9c2e13096a6147852a2bb8bc200183e2302440f70ba67a68e8b4e10b8cf600ea0490f8dcfe73e84c243090ca3e38f6e79f9af279e9cee2fb8ae268e43970ec8d5a0988902994439323ca6510c2cb460e59a11090cc7a0ca421f2d58d5a7af420b2d5aa11003c00e9b8409b12b84a1001c09a19c800501add96020806aa91409b00a9c4a73e8006102809a73b821e7288cc60829aae13496a614b846a00a9a3a079856a2b18fa9082c09a73b9cfa0879ca2331802a7128006102830a082839213a83e635c81ca0909af10e4dcfa7288cc62b68b2e71cac320f8420b0c2809a73b9cfa0879ca2331802a71280061029c2e13388026bc820a2b0430b0269cee73e821e7288cc62b6802a71280061029a3a12180960c284ea0f992ea07282426bca2d23449cfe4d58d6263a8bba35f87122789bf90c2dcfa7288cc600aac3211f421f00184760019a3a117821d08ed6a615d80cd087c21e6ab809a73b802a73e80061029c2e135aaa25a98f7614a8ee608888126bc9ce208e8d9e73f421f0269cee00a9cfa001821e08d846201a9d9670b9c7213096a615d806e73f8caa033421f73b9c4a0878caa01b9cfd087c0ce102857601b9cfe2ee830902cdca200a9cfa71cac322f0840d026c02a25b9ca273e809a6ab84d200196a611b852d026c96e7289cfa00180b23298cb23329cfe738846e2149cd22cf9ca200a9cfa001840a70b84ce0e496a63da851e3e9870e6bc8556076809a68e40b311b9cfa7129ca226d9af200a840a70b84ce5a9851e02c848268e40b32bb84ce00a804e02c9de673f81f27388cf208749b700a840a26d9c2e11c9a3a3e481da71c85663ea8ed2a6780fa73f49b700a84ce1568faa3e98ed2428a62a998496f11e8005088eaa23dc8ef6135804e08848776bb84ba6b6462b78aa99d0fbd0ae78c43e704984ea3fa43973359c8d08ec96e995422304281ce056421f2cf870d029c02a50f40a300a94a1001c21e73e9c4a72880a20299cee33180060e580720fb862a6ab83e608e82226bc43e7728841e6ab9cfa3319ce207ba62e50283e66bc462b7289cee10780a273e80060e5809e18a9ce10fbc21e71280a20299cee0019ca273e839601c84aeb0c84d20f6a42e6ab4397728841e73e8cc600a9c2e13395fa14b855a3ea8bee3b491a66bc4007728841e73e8cc6483802a598920668e83ee21d95fa02c9cfe0019aae14981e62f9a62e6bc8812a91a6567388b22a8aa0867c8400710795fa0259cfa331920a2b68b2e0e584ea1839c723a09d022f080065a38b526fe48777289cfa12bac3213488176aba42e66843ef68e9cfa2b69ca2331802a70b8a5213380ff0138b3a73840a70879c4a0289ca273e80a603f9a3a0fb96163328cb2738887673f43ef03f9a3a73e9ca222680a202995fa14b83ee73888520269cd10fbc89a18a40ff0289ca20299cfa226802a03f80b20fb440f076a6310fbcd5673f40ff73e9ca222680a657e802a70b851e3238f663da90b23e9a99e73f8b3e7868b06734880a738870e6bc81da15540b332c8ba9029c0b22ec40a37289cfa32983ee37a80a273b8d223448b2e2b6841e41f8b8a6bc90b642c8f8e02989b66a2809e71cabba6ab40a74259a39028dca273e802a22680b257e840e68e8d5e33c9ce2205852e01c80a26bc80a603f48177389ca273e862b2fb80a26bc440f02c889a3298baa73f8cf273881f215a8faa3db8c8e2029c2e734862a77e40b366f99b6103841a70b9a3a01c8e0a38080fe02a80b10fbcca67289cfa2059cee3488d122cb841e0fb89b60279aae13495fa1499a8a4789af126ddca21079cfa00a9c2e13395fa1479a8a6bc880378291a50fbc816348890e329881673b8d22728841e68e80962309cfa66c99ba00a8aaa6ab81e6134940e501856a28788023ea8a6e3b4908226d83ed2aacd222aa9ced294dcfa7289c2e13395fa14b8852a9148177289cfa00a88162268a5268e8d5e33c9ce20289af273e9ca22268c6657e8bee14b4d5f73e9ca222695fa329802a3469cfe)) (q (packedGroup 6 0x3299ca268e802a07683e273f85663e88efa0ff9ceea7caa450ffc0920008cfe7388886064880a04287fd0f8c00233a8ce62459ce1087c0c20e99a3a000845673b821e0f88d1d087c45673b800233a8995030dca20e99a3a00083fe73b843219c80c205e83b20889cfe32e967e087940a07cc1e607c84076ab8856738421f0da9506045c2aa8a640c319c9ca268e83fe73b84320e980026bc81da0309cfe32eaa4650288922138261030dca2076809210c802a2d5821e71c81161019ca200a80022c593763249aae0308882103442b042840f3bf9e39101db0e70b9e8a2b843ff0e9800211588a90fbc0020f8c84ea9143a767186727129a3a00a8002728841a0e99cfe2cc839273883ee73b8cba2ea83e22c4aa450fbdca2106809600a80022bf83ee0f8c00221580c303080010e9dc4a19c83a668e9ca2000839673b8b2e0f88996106809600a80020fbc3ea07988566ab43eb3de83e90f8c4ae8b49b0e2799aa50e9da3a728841a00a80026bc81da0e99cee2bf839673fa99e0e490b27388fa21558856030dc6e0309bf50e9dca268e81da106802a00091a642c8fa2155871612b88226fd439735d80010e4c1f20bf432b728800212ba2d21de9aa50bfccbe18a424300a9c726a983ed088c6461eb40f720180f5082c4eea7f41ef2f684ee2c58ab507adada12f9ad5035c0d667241e32c58ad635b9e4503ddcd668b880e73140d768384be67f40af03580ae03d41d712d9a9d074c2ba0bf40ff1f187ca2da40d70359a5103ddade0759c8d01bcbda01b90bd035da8e0789a9d030c4ee2f68ab502cc4ee2bf8bda0ea8b9e2e38dc20f68ad6359801235ea83d02bc1ee0749ae501bce3a0c3406b6959a9a24d9aa9019cc066849a8e07a9c8d008db8a69a40077c0a2b5000c006019843a00180020199dee01a806e2d583b2087a6b63c083fe03e83960088c9e1cca0e203d406f0018002019806a01b9af2196a6a901bdcfa00180020199dee7289cfe32c802a01b84ae13a9aae07485623e990a2157406f77b9ca200a93627789af273488162ba8cb213481d23e29e12158406b77b9ca200a806a2d583b20878f0203e8bea0e5943d01addee728802a73e9cfe32c977e73e9dee7289cfe32c802a344aa662269af25a984ea6ab81d21588faa3e98ed2428938a26e9a39019c06619c806670b9cfa01a9ca2133800200a80065a9852e04980b22d58c9e01b9ebe09096724bf406f1029cfa72884ce2bb802a32980fe34889be6bc806e0498c9e2d580ae101a1760e440b301a802a73e9ca273f8cb25df9cfa01a9ca273f8cb2019840a70b84ce00a8006344845a68e9e5a323406770b9cfa01a9ca21338002001806657e852e02c9ca21338aee0359cfe32c961502cdcfa7288aee13380d673f8cb200a80b101bc0c268e406701b9cfa70b8aee72884ce0359cfe2ee8cb2109842a68e9cee9b28b4a19a9e9a7348066499406f70b9cfa2bb9ca213380d600a96a601b852d035c02a2d583b20879af29a68ca668e8426030c04e2ca406f73e9ca21338aee00a9cfe32c806e59880b33448d1aa9988522519af27349a3a076996501bdca2109842a103406b70b8002001806e01a8b5602c856e162887e7af40b373e800201a89c66ab80062d5844a68e844e73b840a0309ebe09082226bc406b001844e73b800273e9cfe2ee8caa01a83e216180b101ac0061139cee73e9cfe32a8bba1028002030806a98f9aad01adcfe32a802a138806a90f82120919af273888ba22198b9030c02a163857601a809e5a9406f001800200a806e99e83b208289c60879a3a6bc85826ab857e32881ce4ff406f671806d02cc06a027c4d66ab406f00a960673f800673e99be66d806e3298caa73b8b4a9b98af619380b101bc00670b800200a9cfa01b842e7ac86ae6ab84d65a9809e1e185a5027c582040406f66f99b62d28c729b9864e68e865203080ce3828d0a7a68769000dcfa0018002329806e0279ca23319cee110846d027c06e0008ca673e800610d846e73b8cc273899c610da132169406f0008ca671c9cfa0019c2e130806e728851e3319cee115802a5a995fa1099a3a9b2866a2ec406f70b80023299cfa001809e102844e1129cee68e8caa3309cfe73880d6161806e6ab82226bc88a60e940d770b8006027844a68e9c7273e84c21139cee2f0802a5a98a7214a40b319480c1027d9c671c9cfa70b84c20008ca600a96a614a816e1694003001809e10e809e10280d673e9c722f0802a0019c2e1308aee0f89ca200080b273f40031568faa3e88f6e3e3800102cc4521029a3a02c86660ca9af103fc40a00a845a33c80fe68e44033ea8f6e99343e3102844a2d39a39027c0d671c802a73e800610f83e2728ac32100852611f83b26bc93be0278f8e73b8fa2156856210c81ca9199a3911fc3e20019cfa71c80d610f9ca2b0c8402149802a73f809e73b8ada11f855a3e990a23e2447f728843268e80061e08c11027c00610f809e11b440377895fa734847e) (packedGroup 6 0x2dc7e603788ce7d040b330d8b964d387ce1c1403b28c803a00a80b276b88ee20da5e62a39a0226089860de81f6766a33606b86fa125840e1f3a34e02d94a66398db223980de68640b70a48b96414905a7698eea3d29e820bd82f251e40b300a80b20dea58e07d829202d80c352998be0cc95a902dc0b6100abca52a40b70a4a4a2630833256b40b300a978200e802a02c80b6030a4a204181f5030d4aa61998ea63088e60bd937a407902a7bd8eea7a0a4fe07d8c2a60240b700a803a28ca176030837a9638a8a07d89868cca6a61bfa04e02d95a9030c03a391a17602c802a28c8a568cd830659c978e26189923688dda283817a2a0870e20a88c204e85d607d891a02d98be6018a4a1f9a2b20ac897502de4a252a98c24c1980902cc02a00e8a3290a89063cb837a68089868cd81f61be80b663c986262f82f63878a4a02c40b707d804f5e1ac265d4403b28c8a5602d8b5e23ba5e62a39a0225e89820de9d9a06b812e2638bde013803a2ae8bc639486de24440b700a978a030804e00a80b65e0a4a207d812a10180a2042949904ad77e5739771042c44625f40c301381b600a80c263b98fa52b98f6631a4a22dea28207d889e60386be04a95b1030c04e00a80b638580c252998e662f88e63189dbe42340c306da23a07d9a0296388c20de86de1af812a5a98e16030945e09080a1030ce1605588d23c890de0fba4fe5d040b752a98f263a95ce630404f00a890668081f602d804e63e98f6b099869013c02a2419a0207d8a4e030a8a60429a0201340b700a890668081f690a837a3cb86de02d96a610e84425e0443b52a980a037843902dc6de2628986838874a172865e1958eae02d85969a38d1d077d59207795c9112ce2a1a440c32418a32030444337a843f92881f5013e8a637a81f60139132415a02910ec2b205584330a4ab6a0c5442f0a0829283298d910ade820a4ab69109c1563c2440f21a851621b440700a9479100c02a4f543ef2de8ce1064d15a100893e44783ee24f912e85191323d1877606495b9100d53250a848a5bc43ff524a7f64fa43ef4f9a75652343e30a483e10fad2e621c43e316d9789002c00a0c840b32468a260a480b20c785163cd8f3e3fc904e20a83a79178b950b2e7661f383a663ea04223982c90e9c8e69d987ce0e9980a19ba4d50e9e0420b2c2ca3cf400b0c58a26002417305c87dd0e5c292adaa0410e4d5569fd97610cad4e64f99a9252343270e197890bfc8ae56b400b1df80090a2c0de4f942430639499088d7de0639851087c29228aac3d082ce1659082820a4a0ca5dd41f30a4abd102cc0b284141e336ba16d077ca228db419331888da336410b634829228c890663c8a2a1be986230f82f602ca041030ca260a48a4e1be986630f8e2a0bd831e02ccf3e3d2904e0a2409788e9785024c2920c9404f288a88d012c8ce56e400723398bd000c006000804e0198966169400368e804a73889160259cfe68e80060138066166800214380b26ab404b68e80066bc8092013806600a800201280c216a87724ff404b68e800600088566ab804a6bc809201380660259cfe03085aa12b84e671c9e7e77fa5e1030e13200140b30008afe139850271ca04a1ad9c2d025c04e0e5409302c8001013c04e73b9a3a0fb8995013c47a001c006728806668e802a0139cee10c9605013c0060008afe8129a3a7289c4a106806600a9606001c06600181ca2b04007001804e738870a73b4007115804e73880061029ca20199a3a00a9c4a025839273f832a5a9809207c9c71024c09600a800215583ea3ea8fa22a48a9a3db8f8e993a7a270b85126ab404f001806625380a5001da3a0019cee26580060fb9ced001daf21029ca20199a3a00a800673f8092110804e7388cbe5df404f000885670b804e72881da00a9aae6fd810a78e8fa63bc8159024dca26bc9cfe0009a3a076809200a99be66d9c4a0bf8b3273883ea12b81922f680c27f140077289a3a6bc81da024840a019802a000800671284420779ce2078a4a6098a60652741e370b9ca2076802a71c9b0e98c85562a58401077c002728802a077a22e92988826ab9bf610a41df70b9ca200aa3e66c388521559cd2ac78fa9001cb3e0008bce2bf9ca268e9af2076809210299be66d800603f81de0ea81f22b593a238c8a420c341df2cf80022f39ca200a9c7207784ae6c393a20e881e1077c3ea2a6a631001dca22cf80022f38afe68e81da024840a019802a2e881de0ea81f24e88a42215884e00181b6401918107cc02a00084ae13d84ee0fa85566ab9c2e2a4a86a3ea41df728840a064c0022158241019d9c601940c3290806d02cc1de0738405019c3a668e802a0009ca20308ca608781f2109843270b9cee4dd8b4a3398cfe6ab9cfe738806602c9af20829c726a98bca9a5a62502ccce633f88b24dd8b16329802a024810a22181923be8fa21589aa602c8bad07cc21e0309ca20e99a3a00083e26bc81f208883b2a998d1e08a93f10f8c0c2))) (q (q (packedGroup 6 0xd403f0ba85d100ece1e0bd8ff1002c03a002927e26c8986941836e0dd890a680802a07d803e81e86fe813954500fc02a1b8a5060dd927e26c836e0f8803d00ec00a49f89b22429a0200e81f649f89b2941836e0dd802a22b95a900ec03a002927e26c890a680843d00ec00a49f89b2941837600e802a63c403b002890a680927e26c81f6260897a941836e0dd8a3200e80962d788362109dae3218c8a76686160839bf221ba3be7f08b1200680161b79fda0c4898d025c00a94183760db927e26c890a68081f600e80a226194821be809605b810682f80c207d8d4e12b81ca2de88ca7439ab62ec840a0f1857270c9caa98d8f6a3e9802a155410700a98c1030c02a63a40a300a95ad025c6fa1609dde77e8e7100ec02a02598f9002ca3200289b295e8a3200289b22a2837a00e802a4278a3226c8a825ffaabe04180a251094aa101945e02cc2b207c40a304180de02882f602c82b210a977502cca3226c8a825ff9731028eabe5d4403b00e800a198a1ce28c89b22a088c2979802a02880b252694ae94684065178c621f98e2a1c780c102cc02a6cc8a7a28c89b22a088c2150815602c842e22240b328c89b22a088c287386626cc8a7a02c82b2055854200aa5e636f80de09c820610c98b26158f063188e2a1c7ab7502cc54200a97de037842609c8a265fe40a326ca5e647580a202c8109030c2b236f8eaa451914a40c9042966403b28c800a26c8a82230a5e6475802a00e80c252694ae0288e16063866251740c300a8a3226c8a82230a5e647580c204a8106636412b26ca5e628c8a8223091d6030810a198802a385812a088812e62c818e5fe412f00aaac636282820b2412b00a86de08296a5042c02a475810663340c300a80b219880c260380de0ac839610c986a055908d030c29200a8e1659096a61b7821e08840b30a4891a00a98ee62e8a4e03787e619897420ac8dbe8bd403b00a8a3226c8a82230a5e647598ea63098fa318803a04198d500ec02a52a80de1f9812d002c03a0028a3223b87a22a3403b030944e0028632030800a00ea52200d82921b4915a7a08f3e80180b256e82aa7ca40b31b4915a7a08f3677086ea28980b2a0795e20a2959254c88ce09040c3002863200286ee002803a0308036948a4a222b93e9030c6ee00d810a1e8a42a28986d21baa4a264388e6030410b00d82929488a321e8a42aa0da4a21ba8a7a05583163cd8f3e770902204288da4de410b627abf6579403b00286ee00e800a042991a64594b6385812a680a58e241837264295ba0ba991e14286d21ba96e904ac03a04294b6037800a00d829205d95ba0dc812905dc2ea0aa8429042c03a002810a680a58e241837205d94e653893e614286d25234177963837205d86d21ba915a06495f25ca87767b3a81d064c192578850a626417757b995665882ea0aa8ac9042c03a0028a3200d8a2604294e653881760dca42a2a38a8a53588c2262a02e8fd948e44786ea8db942905dc0361b48329042c00a00d803a02c80360a486d21ba810a04adb22985a2daa14410b1db8372315915a7a08f363d29dc244da81e57881de57b40b390a83721b4915a7a08f36770a81e556403b00286ee002803a02c94be52e86d251fac269fd80360ab93d902cc03a002863228c803602ca42a2a388c21b48a2604286ea030410b0a48a2617eac2661e40c36438a7a61d8542037842502cc0361db837203780b20558a8502cc2920c584323cf82aa413a02a56f403b002803a02c9a0296389060dc86d251583fe030850a50e40c34f4810a4f840b3002803a00d829202ca42a1b48536369a4866c694d902cc0360dc80c21b480b1030d4ea02debca4fb40b30a48a2617e93ea6a4949100ec00a02ca2ce233803a00da58e0dc80b6573937a57d902243883ee1ba953902de58e0dc95ea1b4839100ec8ce03787e600e8f3e40f9e8227582f6225817a02d86d28b3958e573959902dc37217340b31dba42a3cb890626a80360a480b603787ce00e8f3e0c58146055887230f8c5500ec29287c400b28c8a5600e80b20028b5e23b88369798a8e6808aae25e89822619d9a0d4834681e8e76080400b00a800a0dea58e07d8292030800a0dea58e07d803a02c8a3204a92f200a81760bc949904ac12a028400b00280a50bccb7a00a94ae369a3ee284400b00a800a5e0427300a827104bc29228982e248a9e1e3c7400b00a80b200e812e84d800a5dc88e600a937a40a8eea93f973104bc02a00e80de04b88e605d81f609cc6f6a6c96a60a08542123417723980de00a8a2605d86e21bd98525a98243150842505dc8e600a937a573901e7bd9e820bd86e261a412f00e80b2002c12a07d802a03786e261782f600a86f6a6c96a60a081560b89fa6002412b0a48a26037802a1b8827102cc03a28c8f2e30d890690a898226a8aae02c8836488a25a7669bd602081aa141817502cc03a2418f2e26a8a3200a81f6ac08c360a480b24168f4a7a083160bd814661488721f3947a) (packedGroup 6 0x59c978e39e8dda08381a604e8c9617c8bce06c4313002827200a95a6a5d9569088e1761a1802a002838e2dd82f2569822210042f3880908a80190664219ef6420a0927708a2a00a82ea1dda2f20c8917e45d945e0a3814e0aa8ed68a742cb00a80c2002977909cc32eab9422328a8221096ca2a75ca93d064cd36352854600d412f28e80de238a355030c6ea03096be04b86d2096819209ca20242282ca5ba951e928836a0c480350b2c27288090867d29ef64208a4628a82f6387a3da4858e6a00d82ca2fc814628a998600e882a2438ad10b2c6ea0da951509cc6ea1b4800a5c396e254aac260daa3627f7a42200d41934da86ea0ba8192880a19a42186fe7bd921600d921a09c425b1ba80c25af812e1b4825a0bca2024219ef67d282ca49292425ba95325b582f6810a242485828234d834a00d42cb1ba86d20b296a10c4e3627619fde96096c50b2c6ea5afa4a200da2024219ef65bea04234d82820b2921a010834a5b542f303081910b2dbe254b425b030832e1ba800a196a7e9064c6ea5464183300a455030c18206487a2030874655740c31ba86d209680c21e7860618085fe0b241931e881929238036860825b1ba86d2030879e09642afac39be9096c60618085fe69d87b2219aa69063e39a5d2418304b818e09687a21e286d206085921ba80c2181860217f82ae0b2da761ec803621884b10abd36a4a98271060c1821e285926e886ea1b480c217fa7ed060d36a928803609086d21e4836a06091ba09cc90e06dc1b665b425b09686d25d9812a5f1425b1e782ae090a4a200da93e42286d209682728d89d867f7a5825cb42af090a4a200d86d21e4836a0608271096e93e422a0064219ef628a82ea0aaa29a0c8817a051a97a09642736f8958d060e93e4219f4a7bda4a200d8a2a0baa2f20c882820608e6a3988e1234d8eba081c9867f4418f04b818e00297ba05482f6002a0a600d878a243936a06d81fb4a2996d06dca3a30b87d636699da9459fb9063c1520638a2a00281b6051a3da3d291368db97b506dc2f682980361b481b669b81fa1e3a56e13484b66fa84f26e441fb1ba86d20309b5906dce1e1ba86d21e9879206d8c028d691323d1a3da81082820a280c207e8c4e2f38e423af41fb72c84b671f41b700297b5054c00a1b4975d04bc6ea05496be28a800a04b942250a894a900412f1ba81525af8a2a04b86d200281b65c396ea88082f638790867bd9f4a485a3da810a24239a8036051828234d8bf228e895a89687ce6e096f106de4a200d81fa1e286ea1b4820606d82ca0eb83aa970922507ec6ea928803607ea2024219ef628e86d200287920df820606d827248982ad09cc20606d8a3a5bea04234d82827f4895a261898a1f58eba65b8a0a8ce836507ec6ea002923648e80de1e882caa9399f21e3a44618daa36a96415304b815209c944e1b4878a07e42cb28e82af65b8d9a1f5ac4907eca1e08181b607e916e524996e30ba4a225280364fe8d9a1f58e7d07eca1e08181b60bd81fa46494ba65b88c629b90867bd831e485828200d828b28e9ead07eca1e08181b6a4f96fa387a9424218d3600d9ef67d28a3a8f6a04239a828213584c62569c0a1f5996d054c1521e88a1e05586d22388afa0378f5a421908a4269ef6408a0063c683220c581fa27682ea0a4817a00d836228e95968d59f11081cc823179859054c12e00297ba054800a5ef86d2002975e00281568f68f363cf9dc2801a4fe08186fe1d087469b79575081c00a055a3da3cfa00693f828a23088ce081858aa934207081865a32098150a2c1568f68f4a44d8f3e801902238780de024803628e8a2a1ba86d28d58e6e030ab0d054c00a5ef800a0df87921e986d228a975e0378ca66208f3e3d0a0063c4a4fe05488c2233a8f6081d36e34698ca3b08c2e30692de821415305581fa05eaa565cf412f1ba86d2002812e5af81525c694265b9970aa4fa4a25be908642280367bd90228018a3a810828245941531ba86d20028152508941e50aa942082415328a86ea1b4800a0818a4623a9d2a42090864229ef6408828a491923e5ba82f63878f9a8f6a0424858bf22fd814605281520a1803628ea67e03787ce600881a25787ea3b88ff10a2c20674a908a928803628e81dd081c6ea002970e8a0865a5b341df23980de419902280181dd080d9d68f682023cf412f1e8820600286d204b94da52294c6090e20228a82f638790867bd9f4a0c88e6a060c4d2361412f5f281825f18a2a0558092a4f8036421908a28e812d060ca2a00286d262298823cd8f3e770a00693f974276198ca57581828a7422374a90867bd9f4a43a42071b482060908a2a300822208182730029445090c6d200294ce538949288082f64219ef64858209088e2024219f4a8db8e62523821f352820b6f88035081c5423614203408a0068d541df8d589d1064c00a5ef418f00297b904bdef6408a00660683162768282865412ba7da201042c02a5cc40c39598d51025da02)) (q (packedGroup 6 0xa748bf275f9ef6090c2922e583161f3ac29043c02a028810e0d89789043c02a0d8a93e4209f7287a97320d8810e090865e28697822529e8d043ca1a43d8362a4f90827dca1ea198810e920aace5fe436309083621ba80a25b0436309086761ba8a1a196a9fa9c496d10cbd78aaa1974d090c4ae1a182421be432b12b8955087ca1a880ab0e48c40c300280c25ef821e028800a03097c1087c0c20c4832a030821e0028a2a1b4988a57587226a4910643680360a0aac6650432b1b480c2002975e1ba821e030800a28a951a8db911e9d595510c4c00a014421f00280c201480c200297b603081521ba80c2546800a19d80c20878e1600282f66479445087c93e4479f7287a97ba5cfa33e1cf9791060c02a63e40c303082a603097ca03080a25f680c21b4976a0308182879955d060c0a219d80c21b4821e658818262b421f1b4976a38a86ea5af80a2aeba2024209f7208297d2514a2e61cf9cb9082e7125d240c3030832a033410f0a4a481030c0c2198820a0c4802a385810e1b486ea0d9821e7c4431300a83120cac65a03043131a186fa08280c20c48a1aa4f90867d2a9d24209f72385800a0ca838e5e08da68b9a3ba32c9ba2137850613e9b9269b8d826dd432b286a93e4219f4aa748bf62ff8bf24209f7242290227bd96fa3858622072832e34ea2e63168fda2868a460ca82f692096ca1a582860e78a9d0cbca3a05b9bf219798be47c9665082c0a2082802a63b86d262886ea0909721082c02a02883620e4820a0e686d20cb439b0289789082c39a1b498aa92882090e6d8f69289be263643931ba86de61a43630d88662030436302883621baa93e4219ef67d2a7aa5ca9be20bc436363d81836f88311030c02a028818203083921ba86d20cb97621ba86d20d896a10cbca1a62896ee300a2024219ef67d28e6a398832e857439302880c20e4434b0ba9d664219ef67a0834a8bc43935e280ce043c10e0d896a50d2c2820d0eac605f432f34d8341060c0a2030832e06086d25d841831ba86d2286834a38583660e481825b1439336fa01d0d9d6ea0d8e20275b893d0d2c6d25fda97662a432f0308a1a028832e5f797420d8980d0cbc0c202880ce286832e0d283631b796a6300a9baa74434b36fa01e618432fa5d98f503acb7e90240c302880c203a812a5d040eba4f90824219f727d2a1ea9ea97cd030c0c25cc86ea5a740c302880c2a4f90827dcaba9030c6eaa4f90827dca1ea5e240a300a80a219d80c1028c0a219880e9028c00a0289779078c8c656740a30cb80ea0d280a288090867bd81e10d2c32e03a835aa4f908277083620d2aada1bfa50a05fa49e55a4363a4f90867d29ef62868dc61a1a0427e78d920a08d3627aaafa0bc432f0cb80ea04e835b180aac50d2d7de92798550cbc0ea37186028cd97de8448292ab198550c4e2024219ef60bc43034398046065838e7b142f30b2817d03ac0ea5e042cb0bd9215078c2ea8bc92160a0aac6635413b0bda2024219ef67a0977503ac02a0028dea030977a00a8dea030978600a80ea37a80c204ea93e422a0065a986de002838207882f20c082ca0aa9e8e86180a50b2ca1a0b243031b7865e5aca19a55a42f3286800a09c956a19782cb25294f9078e93e422a00641990867d29ef64208fda8248a1a29186225ac875a65d975238782f65be832a810a3da00e839a3868d3a35182860a3811207840eb03a8dea030813a5a9810f1b7975103acdea030810e03a87565cc40eb0438deaa5081f6286a93e4219ef65be8d3603a82c6154865e0b282f20d942cb0eca81903ae93e422a00640896fa37a80c203a812e51740eb37a80c24b492d604e96a61a08a1a0bda93e4219ef60c88146422a0064198e1e9158bf25be8d361b783c615c852203a82ca0c48b661b3a6563a9410f2918a1aa4f90820ca90867bda0420bd8322015908a80190663f6a0925be8d4634e8e1e91586220c086fe0e69d4e1a485b22f0810e078e1e289a9bee078432b1ef891e00e430337aa94207d82f65be8d36030800a0ca838ea4f90867bd8a1a0cb83020d6432f45c90910caca1a0bda93e421908a8019066387a4562fc96fa34d8dea030813a5a986de878a26a2d980ca0b286810c4ca1a0bc83660c0c98a26895363ae42f328285e10b2def60c881460f1857212185220b2a5a64ac898a1b383650b2ca0a0c09092327a3c10a2eb268104223a02a24104ec02a04e80c25e141b30378af27ca413b030802a5e080c212b86fa0b2813a06c82220a287523918306969800a64a810a880908a801906639187520c1a1e289a8b6603293461a0428b0028272291802a0e0956a88090824229066801a1e289a890e892881265e422300280c206c827204e936a12b86fa00a95a246fa4a207d874ea5b86020a241b304e82ca03084ae1be802a002838e06c82222dd802a55aa00a10042237d6954506cc4ae1be868600a832e88082f2420a8fe770a6a68a7413b0b280c212b86fa85d82220c4893a2dda336) (packedGroup 6 0xe6c02a9c497310e4c02a9b4802a84497310d9c02a0e4417f0ec8a7605f4317362892228e93720808d7a29f417f05f83b20d080a20b8802a5cc805e880908a80190664208a4666ca2490b8c74a0d9417f0ec839a0289f6a05f424300aa49e5dd417f0d0817e880908a801802a3798662ab1867a0a082e2039962905fc17e00a83421988292090a11260342430d0839a028867a88090867d29d7e7bd8a1e299802a090a9d25e142430a4831600a96a62fc84d2090838e6e543b30bc839a00a83425a980a22878a666f0a2020e390867bd83b216383e20c882f65d443e3728814613486e671b43b3287802a0c7d60625297810bcc34200a975288090867bd8a1e0bd82f2ab3831d0ebe202422a0060e7c02a8df97310e6c34203383420288a660009bc20e3824e2379ce10e4d80a9c498f90d9c306028a2ed0d8c0a22a983d630ca7450d6cfbe3b48fd10d2c0ca019420702881fe7c885ee17a82050d0c0a219c8a660199bc20da81010cee3da3878e6a0519e010cdc2f68f68e1e39a83361a5432b06496d5043ca66043403b28a80390c9cca60c943130029ced068c0fe1fc400f068800d0b9c0a283642df0289fa10b2c00a2c642a3002921109cc0a2799425f028861d096c00a795422b02899bd087ced6933420b1ee8969080c9920ce41b30288ea104fc58204f40771608075062c6da3eb413b0029ca1043c13a043865a5d082b219da20219c97c64229616419a00656d82dd04ec10e287865a06c818a196867219d813906cc532028924d04ee202422a00628780a206c813a89a41b35d1a90257f418b5d3945619ca96a588413b0328001043c0a217140c3ae880a300280c202886ee01440c300a80a21bb86e25d480c2043a2024219ef60bc80a236586eea649789043c10e880a71242280a21bb97825cc8abe1979605043c0a21bb866204340c302886ee1b8975202886ee03380a21bb80c288090867bd82f228f98425e0410f0bd8a1e880a7124219ef60b2831e86c97f9030c0a21bb86e25d48a1e0bda2024219ef60c7a1b204e40a3030800a5ef80a204380c25f6410f00a810d054e29287a410f04380c25e180c21b4976a0308209043c0c21969785030c10e00280a25f0818a04381b203086d209640c308a81b204380c21ba951a0548a2a1b48e1600297ba511a5b2087988205580363cd8f4a28e9f7244da2ea39a80de0808c522fc832a23087a6346422b08a86d206c810e096c0a20029b9e385800a096988e5628da6a1e425b00297ba8a2914eaa7955108ac6d2043800a5d7810e06c80a2071865a0da86d200297ba5cf928a45aa426064a06d087ec265ee414b0bd8a2a1c78e1687a91427bd8fde7d2a3da11290d239a814a5b641b319d818b0c4810f00a80a206c810e06286d207886de00296a60ba821e63d827209694ad087c0a206286d204381b20788a1a0d241e300a95b1062c10e08a412f00a96a5043c02a04b86de1b496a607881b2002837e385810e2868a460979986880821e7c4908242186a27709f727bd9f4a6eaa9d20e78d262b98bfa0a8942e0ba87768bca29e16e83223fc917e52982860a38fc6053a2ea06288310a8c12e1b481b2551425f286a2024219ef60d293d605583160a082920d0412f043812e0d6975104bc10e06c81e25d484ae38586760d880368809f12421908a7bd9022801812e1dd943904bc12e4f441e338581b228680c200282a209786de1b496a60e09986664998aa4f90867d2a9d22fcab0e0ea86a61aa8c162439bda75f9ef61b48a4609081f628e9bd2283882a41882ea078425f0a881b2043800a0b9835a0e0825d0d6c6ea5a842e704382a203084ae1be85922438a1a88090867d2a9d22fc90827dc8d1a314a2ea5d942a306c800a0a886d20e080c21b786d25a9a2024219ef675f8a1a7d2a9d22fc824205f821e30586aa1a983aa90f86d2243834a6f48a3a476959d06cc02a0b986d206c83990b9c1b208ac10e028976d06cc02a0b9835a06c822a00286d20e39f5a1b796a6880821e422869e419a0066f19d3e0e4898a1f092d64ee935d08ace16286a93e91590824228bf24199f720d686d203083668ba8c5208a97328788b662438d0d0e4c6fe1b486de5a9821e74f83aa2f8898a09da28d08adf5a838822a0898d190d9c35a1b482e65e0435b043975204386ea0b980c21968a1a88090824219f727d2a9d25d9a0668ba835aad996c50d6cc521bf8bf2880908a419832a1e98d122d9a1e25cb42e70d681b10a8c10e19d975106cc2a206c817e1b48e167c48d4a5e041b30b982a204380c206c810e1ba80360d8ce1674c9f124218d4a7bd96ea97388d50b9c2a20308a1a0d881f50a8c36604380c200286760e381b205f86de5a98a1a74c90867d2a9d2ac3869e74f82a292a41b3002838e2868ca64be92f661586fa51e997e0a4a20212b8d42420908642290367bd9d7e7d2a00630f9e820c58b96a7482e605187ce21c88f261481b296d882d0d9c0c205f8a1a0d8dd324219f4a)))) (q (q (q (packedGroup 6 0xe80c503fc21688040c701780c619d805e19c80fe28781722529559031c65a031413f57a9582a5a93ed03fc65a49789c1031d55216b97c1017c05e0818151017c73a8cc8dd23768986391a17601786d6a659f2619ca7d2054817e15e87ae031818e06b80fe42a813e5a040ff0868232093852e03f8c2506bc60a18385e682d9fcd05fc37e4ea41530179f2600797b9017c6d61cea99639181c600d817e07f9dc606d849217b85e63afa332368805e31b8c3e14b81522d9801e82b97bd054cd222148b25017c17e0c1873a8cc8e463af81c659c8dda36882be1b581fe568867217985ea04da5a606d9dc600d993e1c381ae00e805e47490aa83c9685017df26391873a1b5a85e2e9805e05442032df97b5071c20605f41b71ea8b7505fe17605f41b36f987aa72b417f19c80c606c837e19c818e05f81b65d0a85a53c41b706d82b257593e2541a16288041b7a5d9502a0c93dd05fc37e19c817e5d0a85a06d41bb153943505fc17e19c8dae05c96121a6944506cc6721ce80c68cc8da206c81ba55d974297a94f106ed556a5d955106cc1b205c973d06dc17258c41b319c873a391a7d205f867215e818e05c96122df9cae8b8841a713418f7c98bb105fc1725ed40c715f80a21ce8e4600ba7d28cca7f2a6581361eb89a22668dda3748b020df8c1e0f5852e083823203141730288a1e299834a0504153a659f35050c2aa3cc9d6504fca1e759908a419961a57fa8d6585412b21aa4a621b41131c69749032ca6600e80ca072815d011c90e02892da30f9dde01183c63489c3a7a640cb04480ca5da4113880908277080ca044865a063411305c80cb032865a00e8a1e299894a19c82f9042c67254340cb00e801e032810a19d811252393264c89592243a19a1bf81b5044c10a19d81125f4803a29980a26f080660df824a08c865a6ab813e0f89f8e5b4411300e8676556410b19d976619d810a00e865a0448f96254411300e8a6619c82fa880908a801a861042c03a28795ee578a20204a908654c9ef67d2833a196950a29a9579032c67600e80ca65895f262a9f8e1969849032c67600e8a1e19680bb759908202ea7568bf97ed02ed5920549579023c36265b401f028801e299803a0728c21007c036007865a9279435007c08e19d8036923801e02e80361969726032408f02386760428036923865a00da49e00e958255ea8160a4aade55f410b19d8112196942e042974104dc0a2727410b50b810a5d1411300d865a00e8141032c03a04d408f023811200d817e50e859274c908a80190867bd908277082ea0a482aa8a7831a0b4817a05180ca5c4417f00e93d200e801e56586765c99591057c37e0464113044817e057867600d808e74c908675f81b2627a02a62641b300d81b274c908a1cb98a506cc03674c908675fa02a5d9417f00d808e00e9d32422a006044829219d9592ab7a4ce565a222559417300e955d057e1824c541430a4927904dc292844957d044c08e5db808e5d8808e19d9766042cda680740bb00e9559023ca1600d405f311a31a05c40570289ce1011c9ae36281b100ec03a01183ba880908a8018342015a7920e781f5015c03a01183420fc82420ee8109011c03a0d080a229980467718056017838e02e405f29980460d0803a015992aaaf817e39195a206e405700e80460d08a66057817e00e82d6011ca660d0815a0178342015803a1a1817e028804616084ae32981ca880908a8019066420a09200a97325e082b236b9eee878a4ce89a835a3ea85627284047071805600e830605f83420288a621d282c68389f5a172a996065819e086820e82d86c227e8e4a04481f6839827e01183d2097808e366894204d4113880908675f802a5e0a02a5e1405f0d08056044a202422906600a9732017a8d65df4113071805600e830605f83420288a661d282c68389f5a172a996065819e086820e06986c23848112839827e0c083d21f6808d044c0a207d811288090827dc802a0e18e9a25ca4a9015c17e00e86620d0839200a81c649b8055044c02a63b8c9a0c99cfd015c9ae36289220c18a62050a7ce4dc8a3a09d831683982021fd8c7500ec34200a975200e811238b80560bc817e0d080a20eb838a07d41130d08a66044815b0e3811b0289bc1044c2f20d0805605f802a5e1a2024219f4a2878e1ea59814639a8bf21a080a279c403b00e80560bc817e0d080a2299875e0568c3a0c7838e044a53e07d8d960b9811a38c8e360d785de670431f05f83420bc805605680a204f415b880908a419802a0e698ee603a8d663d403b0d0805605f80a200e83669c4832d044e2024219d7e7bd82f665f831a2e58d3605187ce8ed40570bc8342287802a197831d00ec2f688090867d2908212b8a1e2998a460568ca60a98e1ea59a482890805639a99b26f08ae600e8e1a0e3811230281ca189415b88090867d29ef64208fda12b8a1e2998a4600a9786a59a482890805666c9bc2000828600e838e04481ca092815a16f8335) (packedGroup 6 0x3f79ef6002a4ce0a0a8ce1839d22587408f18880b200b805e595808e59682b219d965281f803626a8a2e960914649da289023c676017802e02ca52253d93fa0ad91ee47a965281f8036939a58e1f3879a1ea80ba023964d02ec2b620940b300b80b219c961102cc05e03280b21bc9c5600740b319c80ba00b80b2196867658d96324fd9742880801e4228a3e07740b300b805e19d80da80280b259f40db4fe940600ea7164f040bb00b805e03286721968676501967e58c80b38a0968100bc05e00b86f202c814200b80b219d865a102805e03b80ba036810e03a97ee5d0811207f9579044c722044a37103ac10e02e802e02c80ee0368676017814a04f95e262683721c780e904fc02e02c80ee02e80da052810e102805e15381c619d95921c78bb24748bb604f414b1c9a3fa044e04e3d58036801a1b6a6c410f02e8676196840a04397421538b7e2ec81b1043c0b203b80ba036805e747a8325d8871e555837203ae5b247499e902ec0ee00b80b202e8676196840a01780ea52394d651b871e04493e6ab08af647480e62e0810d044c14a51b40eb017802e19680b203b818e50d865a19d8da602e840a0ac814a0448372ab09aa22308af647480ea2e180e665a88ee52c418f017943903bc02e02c80ba19d865a102805e06380da03b995a61298aa06e95f207fc372ab08af647483dd06ec2b2756a39903bc02e02c80ba03b865a5d340ef017802e1bc865a02c80ba06381ba03680ee071c37247499f103bc0da89a8f1e770a39a3ba911257a8b7e03b41bb03698a25fd8b7e89a8eea44480ef8ff8d3603b418f02e8676196840a539947653782b29348b7e05293ee0dcaac26a888c22bd91d2039996a23b94bd052e7029369f0a0a0a9b200d414315f8c3a0a89c4238d9c6904fda3e1e59a1d043e5b268f40bb19d865a1029316947825a1e5827d02cc676196802e1bc805e02c857e30e9c4234d860e365a4ee937803600781263278d122d980ba043934e75f90fe04fa1d260d413f3698df5043e1d260f40bba9281b502cc676196802e1bc805e063813e043814202c82065cf40b319d865a017803a28780ba36980b1050c14253294c603a9465050c03a8798111043c216369810e07f80da00e8a1e05081b9043c216052810e521413f00b86f2063867619681c6036820200e8a1e050813d080d94e60fa82e65141c753481c6539418f19d840a4c58e2eacba5da1e58272007818e080421762a97ee626948e62388ea00e8a1ea76959102ce06a02c9741071d4de934a5e906ec0b2563414b5219496516a4964f440b32dfa1f674a402f052802e1ea800a6f0402f19d865a02c802e052805e06e976a5f681c661182b2085995690a837257b9d5a8fe4217036871e15382161e691d2685421747499e1071d7da102a7f6081957e0dcaa4d06ed4ea51c94e25248b86902413b1c7a1ea0aca40a0859c85044d3ce4f980ea4f840b3196802e052805e02c81120bd8a2a00280da48a82820a48036a339a02939860e071411345a800a1eb83725cb80da5db9d1e55040b350e916a00287ae0dc80b251b947643693cd02cc00a0449c8606e80b200d41131c7945500bc65a052805e00b976a948955e04494520aaa3f2a008f5500bc14a948800a017813a00b8362090821a65b42430e883aa30f851d04ec242093879a04e82f628aa522295840a4f2827600d892226aa842036922a0a0a8ce09fc60e826413b002813a72181ba813803506ec00a6698a5610289aaa109c4610691d2689413b1c6974206e8139093e522002a58e1eb80361bfa04e0938277b09a4b20368395093d3e24f393e62dfa511090d43a5cb9766a0c9761086c79a90a4217451841eae7414b277814907fc1fe623420787a8e8a45141ffa11988907ec71e152414b19680a29ff805e08181fe12b836232981fa5d797be511973e05297c107ec04207e420701780c907fc05e07f80ca0638d85080db9a08097b907fc05e032818e17141b782f955106bc8b622e87ee7af405fa9e805d063d44615397b502fce82183852d017c0be01783721b5873647d87ad02fc676196805e02f84aa00d86d615e8376704818e5f6955e9aca04d063c18e06ba23a55641af0aaa04e81f87265d1418f063958290195f1063c2aa81f97d502fc65a19d80be017818e93a8035063c0be06d805e4ea87aa24c80c72418c3e28c833d02fc1b64ea867206b803602f925e0a4a04e701950902fd3aa017867206b803606d87aa1e686d606380da0a48a320408bb203190aa02f99dd06bc7aa1e6805e1b589aa680a4e606b81c7213933d063c292063a1923c79dc2515a3fa50d418f06393e1031c5e677e8e3e03186b906dc05e4ea879a8cc89863cb93aa1e6a33237689861b58e463af805e1eaa5e67648c961ae8bce54940bf0fe83f67948b5a98580be768418f4fb93ea41293e5031c4ee13a8879017c67619680c65cf8672031961201780c636f81525ee417f0f4aa5d054c2b23d3405f031805e5f040c7)) (q (packedGroup 6 0xae82c607183f62c58c1a1098d0233b821e2d880fe0108681005c01624383a2022836a074826609a80aa01c408bb10810d01cc90e00580720e8808a0d5832e109841102ac0aa085408b2438266058808901cc07e01c8261022c1d26a14077028ac31005c19601d82be0f5801602280a2089886671b408b06580760af83d600588660ad801601d885a21982be2c5890e0fc80a209b8d020f240770058a3a01d820e77ea5c901dc01628e9dfa243807602888720848d1a0d0863901dc19606783a20e6808a08140170c88382005842610a82d2101816e280883a028813aa8e81360bb83520a580760f7442b0c883820058426243832e0c088722c2821234844272c583020af4383065819e24383a226982160228872028838234082260f2dcd22969bb50e0c90e0e8819e0858196269808a0e6887202881960f59c6d0c8c19606783a20f282050adc0a21639c6d0a3c0a271b421f28089ea01f808a21b4207269860a179a26d053c38209941170338206287801e196974200b84260ba82b650b93ae4ec9d6686681164209086422a0927bd9066801a2f20c882820a3814eab1995a1c6821d109c0ce081803a555441f12b84a5106c4ae5c7440f12b9e4d059c4ae05941ff12b81fd02fc4ae02f40d312b80d103ad6ae03a40c703180e9101cbbe03a404701180e900bc02e03a42e312b82e1100c4ae18d43ff12b9b850fec4ae859406f12b806d0fcc4ae9b543ef94d80e90fac4ae17043e312ba309094c4ae09443df1d980e9088c22203a43db12b89110f5c4ae3f0400f12b800d01dc07603a43d312b9c590f1c4ae71443b312b8fe90c3c4ae0c3403312b80310ebc4ae7f143a712ba6ed0e7c4aea7f439b77780e90e5c4ae6f343938ed80e90e3c4ae688438b12b99810e1c4aea82437f12ba43d0d9c4ae42f436312b9dd90d7c4ae903435b12ba6f10d2c4ae959434312ba2d10cfc4ae774433b12ba3e10cdc4ae7b0432f12b9de10cac4ae763431f14080e90c5c3c603a430312b83d90bec4ae16542f312b85990b9c4ae16742d712b84990b4c58203a42cb15d80e90afcc3e03a42b314b80e90a8c51a03a428b12b8c4d0a1c57203a427f31280e909ddd7e0e9416f05b80e9081d7b64f1944a00b80ea05593c60029aae18dac45062c0e6a6f406b00b89ce00b860e02880123a08fc201a85e6183818901ac02e1829de21839bde02880ea081801201f8e82a0f803601a87aa5fc406b6e39b2e01a84b66c98936717420700b89cd054db2e01a84d26ce9cce24d9cf5032d3c619d97b9030c0ca19693c60818da6030827655d8672054950109dc27608193c640942774f197bd082e7f60ba82aa3698a4e1c9853a8bfa43a3f5a4da2728e2638890fa0a1903237c8dfa2b78209010c04231a4273010a5bd094c0422cd424f01092b5090c04237342230108c25086c0421fe421701092e5066c0423704193010819905cc042808410b0109d8903fc0422b540cb00e8206042817203280a24f1a202422a0060d2a269032c0422868e16196802e03a876e46b91b246a80ca00786862488a3a81980fe91a9f123148bf230081925d085922438d1625294f22e48b9a76285f61ca956d042c65a0818a1e085894a0424217880908a801942e0aaa1da19c9639081d3c65f0865a05ca20200e908a56090668788b8619c9511080da2e32d9a3107fcab2a5641fb21e824621a41f308d8251077dc262db9c91071c0420fa41bb00b9c1603a41b359a98b623298dd063cdee06384b66af99d26ac418f7209b2a24d9c7505fdaba70d84be71e41670109b863138ace2f392b5052cc3a03a41431479c0203a413f27aa54d04ec4ca14980e904bc52a84880eb00a96a619d812e03a8a7a00aa7ea5a9412f00e9519044c16220f9a71043c03a01440ef65c999d03ac65a04b40dbac39bc9034da7a7a99c0102fdde2186409f73e809e70b40bb6dd9bea1359a6d02cc2ea8e0a509023e4ea0b2405f3309c9100bc67200b91e6017802e1bc857a312816e02f405f01780ca584808e01780ca00b857a028865a19d975e5f0973e5ee916a04e408f01780ca00b857a02c91fa5a1920202e96d6004816602883d202340bb19682f902cc05e03297be19d805e03297ba02e802e15e80a202c87460da865a01780caace80d24b792e205f96d5034c222010928a0ca40bb00b80a202c836a196805e032857a4c2930e5b583d2059851a431aa5d02cc05e03280a2196975e152973e1c69551023e5ee6c2402f19c802e023865a57f408f19c80b200b808e28d80ba19d80da03a89aaa6caac20a080ee1c7a4da034950903bd5121c6a4d903ac0ba0bda47a00d40db02c808e38b825a09c8d36874803502ec05e00b9601023c0b200b808e02e867603a803626a8a2e03696920349699036c00a07e86765a580da0a240eb0ac81f25a6a1ee81c40bb02380b200ba5220ac867602e950e54281f20a28036036c282a338d3608840bb02c808e1c6a04e00da58e1ea802e8e68f568018f52) (packedGroup 6 0x4dc84e68040c70319ca1017c136332805d04ddcd63319c8d04bc02e08e9605041c236974410308f82ad031c0c6037c0a26ab40c713480b70289cf902bc3a20ea814101ec8ca041404b38e838900cc61238340230cb8871002c02294880920128032022800a01e80ad002c04a00c808a008802e00287aa33e9fbd02bd3c60128032022802200b800a034407b051800600b800a01e9ca600d86722ec81de6ff8bb5022c07e06f404b28c8022002804a009813a02b9dfa0238879012ca32008802e00287961ea80c62a2a8360d28672261812e3ae832e1ed403300c890a28c802200b800a01287961ea8cfaa0d9fbe19c81020029a3a179868a037404b00c8022012802e242800a0f9ac31012caa6008802e002814210781260cfa7f100cca32008802e00290162a3897a26187aa1e69f223ae8a0a04f8d6a2c88362050402300b800a0018a32022825a0fa80220dd87aa1e681661968b122c5a94601290162619f223ae8a0221b8032177a972097404b00b88566fd4023001802e022825a28c800a2a2a8362a3897a261885604d8b160128ec20d28021012c02e297879602d8049022ca32001802e0248b0e059a58e2a388560e38a322a2898619ca836941800600b800a81e83c67978089059c02eacb879a07f840e09c41370a2840e3908eb5024c006571809204d802e19f82e504dd5c602480063f9409326c80920598136571867a0408e06198ab460654167183809104dc00637189b200ba44e04da5fa05941377c98092002860e06e4093571867a4e9800626c80928e89f167868aa69798c95024c1ea4e980060028e46390820626c89ea2a09d9e3908e4628289fa07a93a609681e2001800a2978eb21e68136083809104dc79a2978afe0f68cce04d92c62d04093024875a2c282cd083ca5e0d380922d08b0a0934207a9b8d76355809107ad3a6001847a07a89ea36a9d9d07ade5e84b40df03786c5078c1e2948802a49b41e326c867600a95c6979917a4cea2ce46f41d711982f1071dc620759c8d06fc02e19c8301022c08a01241b32799b0d06ac0a26c341833308cb673c417724b827a78940ff07a9a51039cb160218301031cec23af898642940bf02783a6a9f40b70df86b202540af00b89aa28b867202f40970df83867a182d5024e08a050408f0df802d013c09a00b404b71b82a1009da7a0ac401b27a849d001c02a00191d6241802600694a602581b24f981760398672503401b0018026241802a006804a88e809650f404b009801a00a8006023918e52a81b24fa820a1969471009ca3288c808e00a9786081801a475a4ea88e81f5006c02a001804a28c91d6009801a539a23263d4027001804a28c808e53aa232060401b00a8006012890600694ae02581b202d401b0128a32475a23200681e20baa0a693a81f5006ca32818400790a804e02381b20a980262419a02006809202b853201391d606c802a07d8156037829203f80066904027024804e06c81ca00282ca040802502bdd9a2608f2d024c0c6241801a00281ca02b84020c2401b00680920b280c73cb804a26a80c5024c04e24181b200682be02481a9009c02668e41ab009800a68e40938c68cd1009c1ca00a83bd006c04e024834693a801a475800a072833a009829e05581f60a49a55024c04e0d1801a0729b69006c906680804e06a890620d8c7e0728a32024801a06f83b20f88082090892a8358d2e34a825d06fc83628c8906002a21221b83d677ea4e233b8b5d024c83628c890602441b30dca429013c1ca28c8906013883606c802e3cb9a022609d9a9f8809106cc1ca08340930cea3bd013c08e013809207281be241979e2339af5024c1ca34c404f07291d6241800a680809201381f6a7a81ca06f80de17695ba05582aa10c404f072804e024e42a00b8379013c90668091d603f81f5012c02a01381c6475944e01391d606c804e0719dae4758906002804a62f80de23381566a7840268b404b0719dae4758906002809694881bea7a8a260a4803e0129ae5013c9066809dae475808e07d8292085804e024a52208780ff35280fd087d79e0cc955d024c2160138156475890668081f602380925e1404f4758f2e2419a0207d81c62618a32023802e228a33601342174758f2e2419a0207d81c62618a32023821622894aa8cd8d4a9c99479085c2922899dae7c8a52208593ea9f7803d085cd4a9c9a0be4f4420f0dea429071c08e28ca2328188906680802a47581f608182fe352a02a82fa72641681c63baa37d081d1d600a8a3288c9781074c39e09841c755aa17656141b300b9781067ccb2745419742a842104dca5e18f864a7de88fa088410f00a81b103fc2924d39d764c040eb000839672840cb0289cfd030cd9677e40ab02899b5022c67201a407303080c9011c27e03a401700582d20e6804677e40430288e8d005c90e005858e0cb804201c9c0e4dd841101cc016163832e243a5ca34080a222f9ce1010c016163832e164890e0e8899e26882c2))) (q (q (packedGroup 6 0x55418f290804a010415705582bd062c84e33f83a5057db5e085415b09f81e22048055054c0260e9414f0898119050c1423328cae0d1414306782c5038c0e20e941337729df9002c00a065407b0028079048c00a0c9410b002926903ec00a49b40d300282f9025c00a0de408f00298b5021c00a55140330029789005c0323068862009801628289f627f89ee0c3828d00cc026075802600c814221483363464033214802603e8d19009c01602180820488032009832d00cc086020803200d8159021c03200580061c0890e27d89fe27b81de025830605740330058862306818a27d89fe28289ee0c3826d009c58e105401700c801602a822a789401700c801606180261638085005c0322c4884e00980d200180861638016023a9f211c8b920a3826204c8251023c00a163814e0a34087001808d00cc026034803211781d500cc0d2027402700280d20cb8032243884e0be802500cc0320cb80d208a809e02a9e2500cc32e034826e0348d6a0218d022c489fa27c89ea2f583aa0f58366004810a00c8d6a34080e603d8b8609f40330669a5a00caac6696a3c684f40870cb8085034c85e21881520348762063832e079823e0ca81e9063c0d22188852163818e2c88b060818141079c32a050418f21880d2217876205488521638d222e4825201d40d303483e6218818e01d41b70029771063c0d2062c45e0cb40d321880820348862020815b76581f9054c0aa212885e08a8a0d03dc02a03d412b0c1874a17282cd049c02a014410f2de88ca0b2410319780e503dc00a5e040f3002802a5d440a700280a5011c90a28d812a01140eb00285a1039c00a10840e333f8099033c2c60ac880a0d340c703881e102fc25a07980dd026c356078880a015408f0028159022c00a0f240730029731019c00a0bc4053002978500dc23e046402f002810d007c00a014400300283a20ea8001006c0ce002c0e603185e6019800a2808a0602382a1002c0e6031808a03d802e0028b1600693b609380e9006c036243867200280e601980c602285e600b832e07b801a21b400b022802e075809a00280e6031808a03d803600b85860cb807221e8a3a007409b0398066031808a179838a0a7837603d802e02f93b6026887902fc0e601980c602285e60e2837600d802e243886e026c6720cb408b031802e02f81260268aa6022407301c803502fc03600b80f204080be03cc9e6031c9de03140e74f18035031c266013802d021c186013403704687aa00d802e088811a1ea803600b804e929808501aca4208a8069021c03600b89de06a406b01880aa01b404f09680c60bf403719d802e19c81b600d80f206281e100dc1b600b86720cbac1e00d825e01a804e0e6832e04e80e60e3818d013c1b600b86720cbac1e097806a09082e600d802e0cb83ce054808698683022a9804d0f3c06a00b8b1ea088302004804d0e6c02e19c82e6097c00606dc02e19c825e2c581b5097c02e27780760f981d5013c04e04e41b70fc825d002c00a1ce806503dc0661798e3a0e6a7922909ff634d803600781b5028c0a203d405f028805d0f2c0a24bf40ff02880fd02bc0a202b41c702881c5060c0a2060430b0288309035c0a203543c70288d3d0f0c0a2337401b028801903ac0a203a43bf02883d10e9c0a21a3415302881510e4c0a20e442030288201034c0a2034439b028a5490e5c0a20fb438b0288e3d0e1c0a240b413b02881390e0c0a270a402702880250dfc0a29674377028a0b50dcc0a2666436b0288e850d8c0a26a6435b0289ae10d5c0a273443530289c5d0d3c0a2722434b0289cdd0d1c0a272643330289a350c8c0a273a431f02899950bfc0a270b42ef0289c1d050c0a205042d702899ad0b3c0a21b042cb0289cd50b1c0a272342c30289a9d0afc0a267242bb0289a690adc0a270842b30289a110abc0a26ba42a70289ad50a8c0a21b2429f02886b90a5c0a2683427f0289ced06cc0a271241070289af1031c4ce02d40bf028ac3200b4067028810600b8066b0c83a6031406704180be06c80a200b81de019823611880f106cc0a202f802e14c835a0f3858a03a40bf028810602f802d041c9de00b8366028802e06c9c6d018c0a26f080021ea8105000c0a20189b0e028827e09e8062000a50608fa5d109fc0a209e80621689b0d09ec0a20188c36a9f427320da9ad041c1aa01840030288106000426f028a5d1018c0a209f826e71c80a23959b3e02d9c2e2bb8c0e01883c109bc0a209f86123a0426b0288001061c0a20614267028818600b425f028806503ec0a203180fab0c425b0289ca1093c0a26a9424300193b508ec0a2975414f0d0814d088c0a26fd421f02888766b7418b0028006045821e19d8189087c0a20018dea2eca5dd085c0a2679420f0288e81081c33634541fb028aa7d07ac0a27ef41e30289a39027c0a202741df0289b05075c0a203141bf20e81f903cc0f20fe41bb09582ad065c1d60c7416728c8a8d04fcbda0a2412b0df8129) (packedGroup 6 0xa8086005982a0178a260a4803205e803d00cc01e001801a00a802202182aa00c810a00d81269e680f6369820a3c9810201c403700780060a4802a00880860ba8032446a00203c807201486fe28c883600d405317282de0e281ad012c01e02480f6004812600982ea010a0a607d404300780160179a01009c022009403b00e801d008c022007805200ec0620594023008867a039862e031402303d803a008802a8a0807100ec06e0074023198802228a80f600a801e00e982a0a4ac2680a8d4a03c90464169d7e41382e27d695a204a9f723ba90fe44a805200c8e128baa27a9068e5e3698c5204b801a2fca71a825403b03d801e28b89aa197802f20780e5008c0f600a802e007812684d83ba00c80f238a8da601e865e039802260a8d96a6c829a010801a2df9f7e83390fa44386fe7dc9eaa25fa27a005803a01281a1008c02a00c8da60008a2683b8d36010801a7df90fe7bd9d7e008407b007802a0a08292a6c982900ec062007c01e00e808901dc43e03d406f001801901ac1ca025406705b80a5018c90a029405f23f80a5015c24a02940530db80a5013c286029404b06980a5011c23202940430838002052402f00a80f9009c02a02140232e587ce0a482f6810831a04981460e440130008395003c0ae0454003000800e290ab2238e80120ef8075004c022003c22a003a4a60048009008c002290802204e4013004800206a400f0008a4202a806e0a34003009800e03480460098002290827a106ab223418055009c00a11d8065008c41aac84003000802200180e9008c00202988ce23988e229097b630d80267588051000c00e2308002044802200b833e010804e0e1818200640432308002044802e0638a42030887206f86ad00bc0222308002018802e118804208f80da030820d010c06229080a235a80c2010402f018832e07c80a1008c8c2000811200b80621199382008402f290804aac84003310800200388c2290805e05c806a08f82122a3827200b406b01788c2754800e01a88f601e405f01f805e281804e23099fa0308069017c05e02aab9901fca420da405f003801a2328015013c2360024047118800900dc292289a50a02c8f520518275004c46a4dd400f0b4811a092800b00483a6003800a11e80d1002c00a00d800d005c02a06d400b00481e200280460bb8016013880a0df404f011800a005807e078809a0a981ce029809e003401701f81e2026800a01182a607380a6005800e020805e2f6800a011831e0dc801200580a202383ad011c04e0058012003804602080a1011c0ba017804e2f6801600483ae011826902ec07e078809a00280fe07380a612f80120d4800e202837e027c2566e9409b017800e990807e005800a03a82266e9407f005800e01f81ca03a407f00380a602681e2004836220282c1017c1e2004800a02d807e017880a223405f0028016003805e03a404f005804d026c2560ae407f0d884d60bb40170028016027400b004800e01f800a3418d02028400b037800e078807e026800a004800e02880ea08b835a20382ad026c1e2073809a00380a600480ba028409b01f800a003407f004807e00380a202680ea02ec256057409b01f8152003407f07780b6026800e2c2846603484da01f8d0a03781b20328056249814e041407f01f800d026c00e10d9dee034809a06e800e004835e028409b003843600480660d78d0602840830958081023c18a01b4083941826901fc4660194013004800e00980e9004c00e0098012003801a01f8082091823e09a81320238b0621283b5023c0b60e089c60f08cc20f1407f004809e01ec26a0b69df9017c25602e4013017807e0048b1200387da2588061017c05e01f801200588622c4800e0ff884607f840e0a2884e1f68bd201e808e68180ee0df8176026813600b409b06488b9023c00e026826a023834a2048321023c01aa36822694b808e03d809202bc02a048409b00380d60cc83021198202006407b00480162138b120ff807e218800e0269a0601e409bab1826a00680f6023cb7a0c4407f0048b120038016211884e04f818a990892201b8a56297806e06b802e0b5401300588622c49dfa1f8801221383d601ec00e0df806203588120ffa96205f405f005804f03a800d005c00e3418d02056400f02f800e218804e0058269014c02a023401700380be215804e00680a20058b3e05580cd005c0a2013800e00589b2a28401749f8015013c0e2003401700380be02980160c2811e0ec8185005c00e21580bd003c0be013807e00383e60ce80b6066800e029821e0768259003c0b602f8196005801a050805e2cf816a058809a2c1aa6221781c202d805e0508b3e30080ae0868d8a003819e01e82c614f8051026c196026419f05ca125005c1960058099066c2b212e8295065c90e06540bf02f81d5062ca3609a40bf0a380be074818a06580bd062c19a02f818a0988342347419b02f839e0988cfe065c90a09a41570158cbe03240bf02980be)) (q (packedGroup 2 0x3d800228c89aa001804e00b4007007800a02480f6001801a00c88ca0008066018802a0b182c20438bb21028316155805a0ad400b0078032001801a23280622208c9a0039d15000c01e001801a018803200e80020028126015804630080b6232800208e82420714033010804a008801e) (packedGroup 1 0x7806e00080268b3802201a801e2399bda23b8015000c002007800a00481260248075000c01e0028092))))) (packedGroup 0 0x0))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check2 : (runProg 6 (evenMask 217) (branch1after1,get4 branch1after1 0) branch1part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h12 h16 h23 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xab:=zu 21 1 [23,17,53] (by decide)
  have Xac:=zu 19 1 [18,17,51] (by decide)
  have Xad:=zu 23 0 [21,7,55] (by decide)
  have Xae:=zu 19 1 [27,3,51] (by decide)
  have Xaf:=zu 23 1 [21,7,55] (by decide)
  have Xag:=zu 21 0 [20,17,53] (by decide)
  have Xah:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xai:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xaj:=zu 19 0 [18,17,3] (by decide)
  have Xak:=zu 21 1 [17,5,53] (by decide)
  have Xal:=zu 19 1 [18,27,3] (by decide)
  have Xam:=zu 23 0 [31,7,55] (by decide)
  have Xan:=zu 23 1 [31,7,55] (by decide)
  have Xao:=zu 21 0 [23,5,53] (by decide)
  have Xap:=zu 19 0 [18,3,51] (by decide)
  have Xaq:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xar:=zu 19 1 [17,23,3] (by decide)
  have Xas:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xat:=zl 23 1 [22,21,31,7,55] (by decide)
  have Xau:=zu 21 1 [20,23,5] (by decide)
  have Xav:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xaw:=zu 19 0 [23,3,51] (by decide)
  have Xax:=zs 23 (by decide)
  have Xay:=zu 19 1 [17,3,51] (by decide)
  have Xaz:=zu 21 0 [20,23,17] (by decide)
  have XaA:=zl 18 1 [16,22,26,2,50] (by decide)
  have XaB:=zu 21 1 [23,29,5] (by decide)
  have XaC:=zu 19 1 [18,23,27] (by decide)
  have XaD:=zu 23 0 [19,31,7] (by decide)
  have XaE:=zl 19 1 [18,17,23,3,51] (by decide)
  have XaF:=zu 21 0 [20,5,53] (by decide)
  have XaG:=zu 19 0 [18,17,51] (by decide)
  have XaH:=zu 21 1 [29,5,53] (by decide)
  have XaI:=zl 23 0 [22,21,19,31,7] (by decide)
  have XaJ:=zl 23 1 [22,21,19,31,7] (by decide)
  have XaK:=zu 21 0 [17,5,53] (by decide)
  have XaL:=zu 19 0 [17,23,3] (by decide)
  have XaM:=zu 19 1 [17,23,51] (by decide)
  have XaN:=zl 20 1 [21,16,28,4,52] (by decide)
  have XaO:=zl 23 1 [22,19,31,7,55] (by decide)
  have XaP:=zu 21 1 [20,23,53] (by decide)
  have XaQ:=zl 18 0 [19,16,22,26,50] (by decide)
  have XaR:=zu 19 1 [18,17,23] (by decide)
  have XaS:=zu 23 0 [21,19,31] (by decide)
  have XaT:=zu 19 1 [23,27,3] (by decide)
  have XaU:=zu 23 1 [21,19,55] (by decide)
  have XaV:=zu 21 0 [20,23,5] (by decide)
  have XaW:=zu 21 1 [20,5,53] (by decide)
  have XaX:=zl 18 1 [19,16,22,26,2] (by decide)
  have XaY:=zs 19 (by decide)
  have XaZ:=zu 21 1 [23,29,53] (by decide)
  have Xba:=zu 19 1 [18,23,3] (by decide)
  have Xbb:=zu 23 0 [19,31,55] (by decide)
  have Xbc:=zu 21 0 [23,17,5] (by decide)
  have Xbd:=zu 24 1 [25,26,28] (by decide)
  have Xbe:=zu 19 0 [18,23,3] (by decide)
  have Xbf:=zu 19 1 [18,3,51] (by decide)
  have Xbg:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xbh:=zu 21 1 [20,23,17] (by decide)
  have Xbi:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xbj:=zu 19 0 [17,23,51] (by decide)
  have Xbk:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xbl:=zu 19 1 [17,27,3] (by decide)
  have Xbm:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xbn:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xbo:=zu 21 1 [20,17,5] (by decide)
  have Xbp:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xbq:=zu 19 1 [18,17,27] (by decide)
  have Xbr:=zu 23 0 [21,31,7] (by decide)
  have Xbs:=zu 19 1 [23,27,51] (by decide)
  have Xbt:=zu 21 0 [20,23,53] (by decide)
  have Xbu:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xbv:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xbw:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xbx:=zu 19 0 [18,17,23] (by decide)
  have Xby:=zu 21 1 [23,5,53] (by decide)
  have Xbz:=zu 19 1 [18,23,51] (by decide)
  have XbA:=zu 23 0 [19,7,55] (by decide)
  have XbB:=zl 20 0 [21,22,16,4,52] (by decide)
  have XbC:=zu 21 0 [23,17,53] (by decide)
  have XbD:=zu 19 0 [18,23,51] (by decide)
  have XbE:=zl 21 1 [20,23,17,29,53] (by decide)
  have XbF:=zu 19 1 [17,23,27] (by decide)
  have XbG:=zl 23 0 [22,21,19,7,55] (by decide)
  have XbH:=zl 20 1 [21,22,16,28,52] (by decide)
  have XbI:=zl 23 1 [22,21,19,7,55] (by decide)
  have XbJ:=zu 19 0 [17,3,51] (by decide)
  have XbK:=zl 21 1 [23,17,29,5,53] (by decide)
  have XbL:=zu 19 1 [17,27,51] (by decide)
  have XbM:=zs 21 (by decide)
  have XbN:=zu 21 1 [20,17,53] (by decide)
  have XbO:=zl 18 0 [19,16,26,2,50] (by decide)
  have XbP:=zu 19 1 [18,17,3] (by decide)
  have XbQ:=zu 23 0 [21,31,55] (by decide)
  have XbR:=zu 19 1 [23,3,51] (by decide)
  have XbS:=zu 21 0 [20,17,5] (by decide)
  have XbT:=zl 17 0 [16,19,25,1,49] (by decide)
  have XbU:=zu 21 1 [23,17,5] (by decide)
  have XbV:=zl 18 1 [19,16,22,2,50] (by decide)
  have XbX:=zu 53 0 [55,61,21] (by decide)
  have XbY:=zl 3 1 [2,7,11,19,35] (by decide)
  have XbZ:=zu 55 1 [53,51,23] (by decide)
  have Xca:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xcb:=zu 25 1 [27,29,9] (by decide)
  have Xce:=zu 30 0 [31,28,26] (by decide)
  have Xch:=zu 26 1 [27,24,18] (by decide)
  have Xci:=zu 45 1 [44,37,61] (by decide)
  have Xcl:=zs 38 (by decide)
  have Xcm:=zu 54 1 [55,62,38] (by decide)
  have Xcn:=zu 6 0 [7,14,38] (by decide)
  have Xcp:=zs 9 (by decide)
  have Xcq:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xcr:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xcs:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xct:=zu 51 0 [55,35,19] (by decide)
  have Xcv:=zs 39 (by decide)
  have Xcw:=zu 55 0 [53,51,39] (by decide)
  have Xcx:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xcz:=zl 28 1 [29,30,24,12,60] (by decide)
  have XcC:=zu 35 0 [39,51,3] (by decide)
  have XcD:=zu 7 1 [6,5,23] (by decide)
  have XcE:=zl 12 1 [13,14,8,4,28] (by decide)
  have XcF:=zu 30 0 [31,26,62] (by decide)
  have XcI:=zu 37 1 [39,33,5] (by decide)
  have XcJ:=zs 54 (by decide)
  have XcK:=zl 41 1 [40,43,45,57,9] (by decide)
  have XcL:=zu 7 1 [3,23,39] (by decide)
  have XcN:=zu 14 1 [15,6,30] (by decide)
  have XcO:=zu 30 1 [28,14,62] (by decide)
  have XcR:=zl 38 0 [39,36,34,46,54] (by decide)
  have XcS:=zl 54 1 [55,52,50,62,22] (by decide)
  have XcT:=zl 6 0 [7,4,2,22,38] (by decide)
  have XcV:=zu 7 0 [6,5,23] (by decide)
  have XcX:=zu 29 1 [28,31,25] (by decide)
  have XcY:=zc 2 (by decide)
  have XcZ:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xdc:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xde:=zl 55 1 [53,51,63,39,23] (by decide)
  have Xdf:=zu 7 1 [6,3,39] (by decide)
  have Xdg:=zs 26 (by decide)
  have Xdk:=zu 37 1 [33,53,5] (by decide)
  have Xdl:=zu 54 0 [55,62,38] (by decide)
  have Xdm:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xdn:=zu 27 1 [26,25,59] (by decide)
  have Xdp:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xdr:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xds:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xdu:=zu 28 1 [29,24,20] (by decide)
  have Xdw:=zu 31 1 [29,27,15] (by decide)
  have Xdx:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xdy:=zu 39 0 [35,47,7] (by decide)
  have Xdz:=zl 55 0 [53,51,63,39,23] (by decide)
  have XdA:=zu 7 0 [6,23,39] (by decide)
  have XdB:=zu 25 1 [24,27,29] (by decide)
  have XdC:=zl 11 0 [9,15,3,27,43] (by decide)
  have XdD:=zu 29 1 [28,25,61] (by decide)
  have XdF:=zl 33 1 [32,35,41,49,1] (by decide)
  have XdH:=zu 53 1 [55,49,21] (by decide)
  have XdJ:=zs 41 (by decide)
  have XdK:=zl 26 0 [27,24,30,10,58] (by decide)
  have XdL:=zu 45 1 [44,47,37] (by decide)
  have XdM:=zl 14 0 [15,12,10,6,46] (by decide)
  have XdP:=zl 37 1 [36,39,33,53,5] (by decide)
  have XdQ:=zl 54 0 [55,52,50,38,22] (by decide)
  have XdT:=zl 47 0 [46,45,43,63,15] (by decide)
  have XdU:=zu 15 1 [14,31,47] (by decide)
  have XdV:=zl 31 0 [30,29,27,23,15] (by decide)
  have XdW:=zl 38 1 [39,36,34,46,54] (by decide)
  have XdX:=zu 55 0 [54,53,23] (by decide)
  have XdY:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xea:=zu 10 0 [11,26,42] (by decide)
  have Xeb:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xec:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xed:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xee:=zu 39 1 [38,37,55] (by decide)
  have Xef:=zu 55 1 [54,51,39] (by decide)
  have Xeg:=zu 7 0 [3,23,39] (by decide)
  have Xek:=zs 53 (by decide)
  have Xel:=zc 5 (by decide)
  have Xen:=zu 35 0 [33,39,51] (by decide)
  have Xeo:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xep:=zu 39 1 [37,47,55] (by decide)
  have Xeq:=zu 55 1 [53,39,23] (by decide)
  have Xer:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xes:=zu 25 1 [27,29,57] (by decide)
  have Xeu:=zu 30 0 [31,28,14] (by decide)
  have Xew:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xex:=zu 37 1 [36,33,53] (by decide)
  have Xey:=zs 5 (by decide)
  have Xez:=zu 26 1 [27,30,18] (by decide)
  have XeB:=zu 14 1 [15,12,6] (by decide)
  have XeC:=zu 30 1 [31,14,62] (by decide)
  have XeF:=zu 38 0 [39,54,6] (by decide)
  have XeG:=zu 54 1 [52,62,38] (by decide)
  have XeI:=zs 28 (by decide)
  have XeJ:=zl 47 1 [46,45,43,39,15] (by decide)
  have XeK:=zl 15 1 [14,13,7,31,47] (by decide)
  have XeL:=zl 31 0 [29,27,23,15,63] (by decide)
  have XeM:=zu 51 0 [59,35,19] (by decide)
  have XeN:=zu 39 0 [38,35,47] (by decide)
  have XeO:=zu 55 0 [53,51,23] (by decide)
  have XeT:=zl 35 0 [34,33,39,43,51] (by decide)
  have XeV:=zl 39 1 [38,35,47,55,7] (by decide)
  have XeX:=zu 30 0 [31,14,62] (by decide)
  have Xfa:=zu 37 1 [39,53,5] (by decide)
  have Xfb:=zu 7 1 [15,23,39] (by decide)
  have Xfc:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xfe:=zu 30 1 [26,14,62] (by decide)
  have Xfh:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xfi:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xfj:=zu 6 1 [7,4,14] (by decide)
  have Xfl:=zu 7 0 [6,5,39] (by decide)
  have Xfn:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xfo:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xfq:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xfs:=zu 7 1 [6,15,23] (by decide)
  have Xft:=zu 26 0 [24,30,18] (by decide)
  have Xfv:=zu 37 1 [45,53,5] (by decide)
  have Xfw:=zs 47 (by decide)
  have Xfx:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xfy:=zs 51 (by decide)
  have XfA:=zu 38 1 [39,54,6] (by decide)
  have XfB:=zs 55 (by decide)
  have XfC:=zu 6 1 [7,14,38] (by decide)
  have XfD:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XfF:=zl 51 1 [50,49,55,59,19] (by decide)
  have XfG:=zu 3 0 [11,19,35] (by decide)
  have XfH:=zu 39 0 [35,55,7] (by decide)
  have XfI:=zu 55 1 [54,53,51] (by decide)
  have XfJ:=zu 7 0 [5,3,23] (by decide)
  have XfK:=zu 25 1 [24,27,17] (by decide)
  have XfM:=zs 12 (by decide)
  have XfO:=zu 34 0 [35,38,42] (by decide)
  have XfQ:=zu 36 1 [37,38,44] (by decide)
  have XfR:=zu 53 1 [55,61,37] (by decide)
  have XfS:=zu 41 0 [33,57,9] (by decide)
  have XfT:=zu 7 1 [5,3,23] (by decide)
  have XfV:=zl 14 0 [15,12,10,30,46] (by decide)
  have XfW:=zu 30 1 [31,28,14] (by decide)
  have XfZ:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xga:=zu 54 1 [55,52,62] (by decide)
  have Xgb:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xgc:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xgd:=zu 27 1 [25,31,59] (by decide)
  have Xge:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xgf:=zu 15 1 [7,31,47] (by decide)
  have Xgg:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xgi:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xgj:=zu 55 0 [54,51,39] (by decide)
  have Xgl:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xgm:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xgn:=zu 39 1 [38,37,7] (by decide)
  have Xgo:=zu 55 1 [54,51,23] (by decide)
  have Xgp:=zu 25 1 [24,29,9] (by decide)
  have Xgq:=zu 29 1 [25,21,61] (by decide)
  have Xgr:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xgs:=zu 35 0 [33,39,3] (by decide)
  have Xgt:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xgv:=zu 39 1 [37,47,7] (by decide)
  have Xgw:=zu 55 1 [51,39,23] (by decide)
  have Xgx:=zu 7 1 [6,5,3] (by decide)
  have Xgy:=zu 25 1 [27,17,9] (by decide)
  have XgB:=zu 30 0 [31,28,62] (by decide)
  have XgE:=zu 37 1 [36,33,5] (by decide)
  have XgF:=zu 53 1 [61,37,21] (by decide)
  have XgG:=zl 41 1 [40,43,45,33,57] (by decide)
  have XgH:=zu 7 1 [3,15,23] (by decide)
  have XgJ:=zu 30 1 [28,26,14] (by decide)
  have XgM:=zu 54 1 [50,62,38] (by decide)
  have XgO:=zu 28 0 [30,24,20] (by decide)
  have XgP:=zl 47 1 [46,45,43,63,15] (by decide)
  have XgQ:=zl 51 0 [50,49,55,59,19] (by decide)
  have XgR:=zs 3 (by decide)
  have XgS:=zu 39 0 [38,35,55] (by decide)
  have XgT:=zu 55 0 [53,39,23] (by decide)
  have XgU:=zs 7 (by decide)
  have XgX:=zl 35 0 [34,33,39,43,3] (by decide)
  have XgY:=zu 53 1 [52,55,37] (by decide)
  have Xha:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xhb:=zu 7 1 [6,3,15] (by decide)
  have Xhf:=zu 37 1 [33,45,53] (by decide)
  have Xhg:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xhh:=zu 27 1 [26,25,31] (by decide)
  have Xhj:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xhm:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xhn:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xho:=zu 6 1 [7,4,38] (by decide)
  have Xhq:=zu 9 1 [1,25,41] (by decide)
  have Xhs:=zu 51 1 [49,55,19] (by decide)
  have Xht:=zu 39 0 [38,55,7] (by decide)
  have Xhu:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xhv:=zu 7 0 [6,3,23] (by decide)
  have Xhw:=zu 24 1 [25,28,56] (by decide)
  have Xhz:=zu 33 1 [37,41,1] (by decide)
  have XhB:=zs 36 (by decide)
  have XhD:=zu 7 1 [6,15,39] (by decide)
  have XhE:=zu 26 0 [24,18,10] (by decide)
  have XhH:=zl 37 1 [36,39,33,45,53] (by decide)
  have XhJ:=zl 7 1 [6,3,15,23,39] (by decide)
  have XhK:=zl 47 0 [46,45,43,39,63] (by decide)
  have XhL:=zu 15 1 [14,7,31] (by decide)
  have XhN:=zu 55 0 [54,53,51] (by decide)
  have XhO:=zu 6 1 [4,14,38] (by decide)
  have XhQ:=zu 10 0 [11,14,42] (by decide)
  have XhR:=zu 28 1 [29,20,60] (by decide)
  have XhT:=zu 31 1 [27,23,15] (by decide)
  have XhU:=zl 51 1 [50,49,55,35,19] (by decide)
  have XhV:=zu 55 1 [54,53,39] (by decide)
  have XhW:=zu 7 0 [5,3,39] (by decide)
  have XhY:=zu 29 1 [31,25,21] (by decide)
  have Xia:=zc 11 (by decide)
  have Xic:=zu 36 1 [37,44,52] (by decide)
  have Xie:=zu 7 1 [5,3,39] (by decide)
  have Xif:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xig:=zu 45 1 [44,41,37] (by decide)
  have Xih:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xij:=zu 54 1 [55,50,62] (by decide)
  have Xik:=zs 6 (by decide)
  have Xim:=zu 27 1 [25,19,59] (by decide)
  have Xin:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xio:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xip:=zu 51 0 [55,59,35] (by decide)
  have Xir:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xis:=zu 55 0 [54,51,23] (by decide)
  have Xit:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xiy:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xiz:=zu 39 1 [38,47,55] (by decide)
  have XiA:=zu 55 1 [54,39,23] (by decide)
  have XiB:=zu 25 1 [24,29,57] (by decide)
  have XiE:=zl 29 1 [28,31,21,13,61] (by decide)
  have XiG:=zl 34 1 [35,32,38,50,2] (by decide)
  have XiI:=zu 35 0 [33,51,3] (by decide)
  have XiJ:=zl 53 0 [52,49,61,37,21] (by decide)
  have XiL:=zu 39 1 [37,55,7] (by decide)
  have XiM:=zl 55 1 [54,53,51,63,39] (by decide)
  have XiN:=zu 7 1 [6,5,15] (by decide)
  have XiO:=zu 25 1 [27,17,57] (by decide)
  have XiP:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XiR:=zu 30 0 [31,26,14] (by decide)
  have XiT:=zu 37 1 [39,33,53] (by decide)
  have XiU:=zl 53 1 [52,55,49,61,21] (by decide)
  have XiW:=zu 30 1 [28,26,62] (by decide)
  have XiY:=zl 6 0 [7,4,2,14,22] (by decide)
  have XiZ:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xja:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xjb:=zu 39 0 [38,35,7] (by decide)
  have Xjc:=zu 7 0 [6,5,3] (by decide)
  have Xjd:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xje:=zs 33 (by decide)
  have Xjh:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xji:=zu 7 1 [6,3,23] (by decide)
  have Xjj:=zu 30 0 [28,26,62] (by decide)
  have Xjm:=zu 37 1 [33,45,5] (by decide)
  have Xjn:=zu 27 1 [26,25,19] (by decide)
  have Xjp:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xjs:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xjt:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xju:=zu 6 1 [7,2,14] (by decide)
  have Xjv:=zu 28 1 [29,30,20] (by decide)
  have Xjw:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xjx:=zu 31 1 [29,27,23] (by decide)
  have Xjy:=zu 3 0 [7,11,35] (by decide)
  have Xjz:=zu 39 0 [35,47,55] (by decide)
  have XjA:=zl 55 0 [54,51,63,39,23] (by decide)
  have XjB:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XjC:=zl 11 0 [10,15,3,27,43] (by decide)
  have XjD:=zu 29 1 [28,25,21] (by decide)
  have XjF:=zu 53 1 [55,49,37] (by decide)
  have XjH:=zu 7 1 [6,23,39] (by decide)
  have XjI:=zu 26 0 [30,18,10] (by decide)
  have XjK:=zs 14 (by decide)
  have XjN:=zl 37 1 [36,39,33,45,5] (by decide)
  have XjO:=zl 54 0 [55,52,50,62,22] (by decide)
  have XjP:=zu 5 1 [7,21,37] (by decide)
  have XjR:=zl 47 0 [46,45,43,39,15] (by decide)
  have XjS:=zu 15 1 [14,7,47] (by decide)
  have XjT:=zs 31 (by decide)
  have XjV:=zu 38 1 [34,54,6] (by decide)
  have XjW:=zu 55 0 [54,53,39] (by decide)
  have XjX:=zu 6 1 [2,14,38] (by decide)
  have XjZ:=zu 28 1 [30,24,20] (by decide)
  have Xka:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xkb:=zu 39 1 [38,37,47] (by decide)
  have Xkc:=zu 55 1 [54,53,23] (by decide)
  have Xkd:=zu 7 0 [5,23,39] (by decide)
  have Xke:=zu 25 1 [24,27,57] (by decide)
  have Xkg:=zu 29 1 [31,25,61] (by decide)
  have Xkk:=zu 36 1 [37,44,4] (by decide)
  have Xkl:=zu 53 1 [55,37,21] (by decide)
  have Xko:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xkr:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xks:=zu 54 1 [55,50,38] (by decide)
  have Xkt:=zu 47 1 [43,39,15] (by decide)
  have Xku:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xkw:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xkx:=zu 55 0 [54,39,23] (by decide)
  have Xky:=zl 6 1 [7,4,14,22,38] (by decide)
  have XkB:=zl 3 1 [2,1,11,19,35] (by decide)
  have XkC:=zu 55 1 [53,51,39] (by decide)
  have XkD:=zu 25 1 [27,29,17] (by decide)
  have XkF:=zs 30 (by decide)
  have XkH:=zu 35 0 [34,33,51] (by decide)
  have XkI:=zu 35 0 [34,51,3] (by decide)
  have XkJ:=zu 39 1 [38,55,7] (by decide)
  have XkL:=zu 53 1 [49,61,37] (by decide)
  have XkM:=zl 4 1 [5,6,12,20,36] (by decide)
  have XkN:=zu 41 1 [43,33,57] (by decide)
  have XkO:=zu 7 1 [5,15,39] (by decide)
  have XkP:=zu 14 1 [15,12,10] (by decide)
  have XkQ:=zu 30 1 [31,26,62] (by decide)
  have XkR:=zl 27 1 [26,31,19,11,59] (by decide)
  have XkV:=zl 53 0 [55,49,61,37,21] (by decide)
  have XkX:=zu 39 1 [47,55,7] (by decide)
  have XkY:=zl 55 1 [54,53,51,63,23] (by decide)
  have XkZ:=zu 25 1 [27,9,57] (by decide)
  have Xla:=zs 45 (by decide)
  have Xlb:=zu 5 0 [7,1,13] (by decide)
  have Xlc:=zu 26 1 [27,18,58] (by decide)
  have Xld:=zu 20 1 [21,28,4] (by decide)
  have Xlf:=zu 9 0 [11,13,41] (by decide)
  have Xlg:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xli:=zu 31 1 [30,29,15] (by decide)
  have Xlj:=zu 51 1 [50,55,19] (by decide)
  have Xlk:=zu 3 0 [2,11,35] (by decide)
  have Xll:=zu 39 0 [38,47,55] (by decide)
  have Xlm:=zl 55 0 [54,53,51,63,23] (by decide)
  have Xln:=zu 24 1 [25,26,56] (by decide)
  have Xlo:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xlq:=zu 17 1 [21,25,1] (by decide)
  have Xlr:=zu 53 1 [52,61,37] (by decide)
  have Xlt:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xlu:=zu 30 0 [28,14,62] (by decide)
  have Xlv:=zu 5 1 [4,7,37] (by decide)
  have Xlw:=zl 23 0 [22,21,31,7,55] (by decide)
  have Xly:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xlz:=zl 50 1 [51,54,58,34,18] (by decide)
  have XlA:=zu 6 1 [7,2,38] (by decide)
  have XlB:=zs 10 (by decide)
  have XlD:=zu 3 0 [7,19,35] (by decide)
  have XlG:=zl 36 0 [37,38,32,52,4] (by decide)
  have XlH:=zu 7 1 [5,3,15] (by decide)
  have XlI:=zu 30 1 [31,28,26] (by decide)
  have XlJ:=zu 5 1 [1,21,37] (by decide)
  have XlK:=zu 23 1 [21,19,7] (by decide)
  have XlL:=zu 27 1 [25,31,19] (by decide)
  have XlM:=zu 51 0 [49,55,59] (by decide)
  have XlO:=zu 24 0 [26,28,8] (by decide)
  have XlP:=zu 28 1 [30,20,12] (by decide)
  have XlR:=zs 32 (by decide)
  have XlS:=zu 21 1 [20,29,53] (by decide)
  have XlT:=zu 25 1 [24,29,17] (by decide)
  have XlU:=zu 12 0 [13,4,44] (by decide)
  have XlV:=zu 29 1 [31,21,61] (by decide)
  have XlW:=zu 18 1 [19,26,2] (by decide)
  have XlX:=zl 53 0 [52,55,49,61,37] (by decide)
  have XlZ:=zu 53 1 [49,37,21] (by decide)
  have Xma:=zu 41 1 [33,57,9] (by decide)
  have Xmb:=zu 7 1 [5,23,39] (by decide)
  have Xmc:=zu 6 0 [4,14,38] (by decide)
  have Xmd:=zu 23 1 [19,31,7] (by decide)
  have Xme:=zu 9 0 [8,11,13] (by decide)
  have Xmf:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xmg:=zl 6 1 [4,2,14,22,38] (by decide)
  have Xmh:=zl 24 0 [26,28,16,8,56] (by decide)
  have Xmi:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xmj:=zu 17 1 [19,21,25] (by decide)
  have Xmm:=zu 53 1 [52,55,61] (by decide)
  have Xmn:=zc 0 (by decide)
  have Xmo:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xmp:=zu 7 1 [6,5,39] (by decide)
  have Xmq:=zu 25 1 [29,9,57] (by decide)
  have Xmr:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xms:=zu 19 1 [18,27,51] (by decide)
  have Xmt:=zu 54 0 [55,52,62] (by decide)
  have Xmu:=zu 5 0 [7,13,21] (by decide)
  have Xmv:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xmw:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xmx:=zu 20 1 [21,28,52] (by decide)
  have Xmz:=zu 9 1 [8,25,41] (by decide)
  have XmA:=zl 28 0 [29,24,20,12,60] (by decide)
  have XmC:=zu 31 1 [30,27,23] (by decide)
  have XmD:=zu 51 1 [49,55,59] (by decide)
  have XmE:=zu 3 0 [1,7,11] (by decide)
  have XmF:=zu 39 0 [38,47,7] (by decide)
  have XmG:=zl 55 0 [54,53,51,39,23] (by decide)
  have XmH:=zu 24 1 [25,28,8] (by decide)
  have XmI:=zu 29 1 [28,31,21] (by decide)
  have XmJ:=zu 17 1 [21,25,49] (by decide)
  have XmK:=zu 33 1 [37,41,49] (by decide)
  have XmM:=zu 53 1 [52,37,21] (by decide)
  have XmN:=zl 21 1 [20,23,29,5,53] (by decide)
  have XmP:=zu 45 0 [44,41,13] (by decide)
  have XmQ:=zl 13 0 [12,9,5,29,45] (by decide)
  have XmR:=zu 30 0 [26,14,62] (by decide)
  have XmS:=zl 49 1 [51,53,57,33,17] (by decide)
  have XmT:=zu 54 0 [52,62,38] (by decide)
  have XmU:=zu 5 1 [7,1,21] (by decide)
  have XmV:=zl 23 0 [22,19,31,7,55] (by decide)
  have XmX:=zl 7 1 [6,5,15,23,39] (by decide)
  have XmY:=zu 27 1 [26,31,19] (by decide)
  have XmZ:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xna:=zu 10 0 [11,8,42] (by decide)
  have Xnb:=zu 28 1 [29,20,12] (by decide)
  have Xnd:=zu 31 1 [29,23,15] (by decide)
  have Xne:=zu 29 1 [28,21,61] (by decide)
  have Xnh:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xnj:=zu 51 0 [49,55,35] (by decide)
  have Xnk:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xnl:=zu 24 0 [26,28,56] (by decide)
  have Xnm:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xno:=zu 28 1 [30,20,60] (by decide)
  have Xnp:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xnr:=zl 7 0 [6,5,3,15,23] (by decide)
  have Xnt:=zu 12 0 [13,28,44] (by decide)
  have Xnw:=zu 53 0 [52,55,61] (by decide)
  have Xnx:=zu 5 0 [4,7,13] (by decide)
  have Xny:=zu 26 1 [27,30,10] (by decide)
  have Xnz:=zu 14 1 [15,10,6] (by decide)
  have XnA:=zs 20 (by decide)
  have XnB:=zu 38 0 [36,34,6] (by decide)
  have XnC:=zu 6 0 [2,14,38] (by decide)
  have XnD:=zu 23 1 [19,31,55] (by decide)
  have XnE:=zu 9 0 [8,13,41] (by decide)
  have XnF:=zl 15 1 [14,11,7,31,47] (by decide)
  have XnG:=zu 31 1 [30,29,27] (by decide)
  have XnI:=zl 28 1 [29,24,20,12,60] (by decide)
  have XnK:=zu 17 1 [19,25,1] (by decide)
  have XnO:=zl 21 1 [20,23,17,29,5] (by decide)
  have XnP:=zu 25 1 [17,9,57] (by decide)
  have XnQ:=zl 13 0 [12,15,9,5,45] (by decide)
  have XnR:=zu 30 0 [28,26,14] (by decide)
  have XnS:=zu 54 0 [55,50,62] (by decide)
  have XnT:=zl 5 0 [4,7,1,21,37] (by decide)
  have XnU:=zl 7 1 [6,5,3,15,23] (by decide)
  have XnV:=zl 30 1 [31,28,26,22,14] (by decide)
  have XnW:=zl 20 1 [21,22,16,28,4] (by decide)
  have XnX:=zl 23 1 [22,21,19,31,55] (by decide)
  have XnY:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xoa:=zu 31 1 [30,27,15] (by decide)
  have Xob:=zu 3 0 [7,11,19] (by decide)
  have Xoc:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xod:=zu 29 1 [28,31,61] (by decide)
  have Xof:=zu 53 1 [55,49,61] (by decide)
  have Xoh:=zu 45 0 [44,61,13] (by decide)
  have Xoi:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xoj:=zl 30 0 [31,28,26,22,14] (by decide)
  have Xok:=zu 54 0 [50,62,38] (by decide)
  have Xol:=zu 5 1 [7,1,37] (by decide)
  have Xom:=zl 23 0 [21,19,31,7,55] (by decide)
  have Xon:=zu 27 1 [26,31,59] (by decide)
  have Xoo:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xop:=zu 51 0 [50,55,59] (by decide)
  have Xoq:=zu 38 1 [36,34,6] (by decide)
  have Xos:=zu 3 1 [2,7,19] (by decide)
  have Xot:=zu 39 0 [47,55,7] (by decide)
  have Xou:=zu 25 1 [24,27,9] (by decide)
  have Xov:=zu 12 0 [13,14,44] (by decide)
  have Xow:=zu 34 0 [35,42,2] (by decide)
  have Xoy:=zu 53 1 [55,61,21] (by decide)
  have Xoz:=zl 41 0 [40,43,45,33,9] (by decide)
  have XoA:=zu 30 1 [31,28,62] (by decide)
  have XoC:=zl 37 1 [36,33,45,53,5] (by decide)
  have XoD:=zu 23 1 [21,31,7] (by decide)
  have XoF:=zu 47 1 [45,39,15] (by decide)
  have XoG:=zl 28 1 [29,30,24,20,12] (by decide)
  have XoI:=zu 21 1 [23,17,29] (by decide)
  have XoJ:=zl 7 0 [6,5,3,15,39] (by decide)
  have XoK:=zu 53 0 [52,61,21] (by decide)
  have XoM:=zu 5 0 [4,13,21] (by decide)
  have XoN:=zl 41 1 [40,43,45,33,9] (by decide)
  have XoO:=zu 7 1 [3,15,39] (by decide)
  have XoP:=zu 26 1 [27,18,10] (by decide)
  have XoQ:=zu 14 1 [15,10,30] (by decide)
  have XoR:=zl 1 1 [3,5,9,17,33] (by decide)
  have XoS:=zu 38 0 [36,54,6] (by decide)
  have XoT:=zl 54 1 [55,52,50,62,38] (by decide)
  have XoU:=zu 23 1 [19,7,55] (by decide)
  have XoW:=zu 9 0 [11,13,1] (by decide)
  have XoX:=zl 28 0 [29,30,24,12,60] (by decide)
  have XoY:=zu 31 1 [30,29,23] (by decide)
  have XoZ:=zu 51 1 [50,55,59] (by decide)
  have Xpa:=zu 3 0 [2,7,11] (by decide)
  have Xpb:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xpc:=zu 24 1 [25,26,8] (by decide)
  have Xpe:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xpg:=zu 17 1 [19,25,49] (by decide)
  have Xpi:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xpj:=zu 53 1 [52,55,21] (by decide)
  have Xpl:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xpm:=zu 45 0 [44,47,13] (by decide)
  have Xpn:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xpo:=zu 54 0 [55,50,38] (by decide)
  have Xpp:=zu 5 1 [4,7,21] (by decide)
  have Xpr:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xps:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xpu:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xpw:=zu 51 1 [55,59,19] (by decide)
  have Xpx:=zu 21 1 [20,23,29] (by decide)
  have Xpy:=zu 7 0 [6,3,39] (by decide)
  have Xpz:=zl 24 1 [26,28,16,8,56] (by decide)
  have XpB:=zs 18 (by decide)
  have XpC:=zu 33 1 [37,49,1] (by decide)
  have XpG:=zl 30 0 [28,26,22,14,62] (by decide)
  have XpH:=zu 23 1 [21,19,31] (by decide)
  have XpI:=zl 7 1 [5,3,15,23,39] (by decide)
  have XpJ:=zu 27 1 [26,19,59] (by decide)
  have XpK:=zu 51 0 [50,55,35] (by decide)
  have XpL:=zs 24 (by decide)
  have XpM:=zu 10 0 [11,2,42] (by decide)
  have XpP:=zl 31 1 [30,29,23,15,63] (by decide)
  have XpQ:=zu 3 1 [1,7,19] (by decide)
  have XpR:=zu 12 0 [13,8,44] (by decide)
  have XpT:=zl 41 0 [40,43,45,57,9] (by decide)
  have XpU:=zu 7 1 [5,15,23] (by decide)
  have XpV:=zu 26 1 [27,24,30] (by decide)
  have XpW:=zu 30 1 [31,26,14] (by decide)
  have XpX:=zc 4 (by decide)
  have XpY:=zu 6 0 [7,4,14] (by decide)
  have XpZ:=zu 23 1 [21,31,55] (by decide)
  have Xqb:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xqc:=zu 27 1 [31,19,59] (by decide)
  have Xqd:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xqe:=zu 51 0 [55,59,19] (by decide)
  have Xqf:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xqg:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xqk:=zu 39 1 [38,47,7] (by decide)
  have Xql:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xqn:=zu 53 0 [55,49,61] (by decide)
  have Xqo:=zb 59 2 (by decide)
  have Xqp:=zp false [29,57,63] [] 0 0 (by decide)
  have Xqq:=zp false [3,17,51] [] 0 0 (by decide)
  have Xqr:=zb 6 5 (by decide)
  have Xqs:=zb 38 3 (by decide)
  have Xqt:=zp true [7,22,41] [] 0 0 (by decide)
  have Xqu:=zp false [18,23,51] [] 0 0 (by decide)
  have Xqw:=zp true [22,26,55] [] 0 0 (by decide)
  have Xqx:=zb 47 0 (by decide)
  have Xqy:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xqz:=zp true [22,31,59] [] 0 0 (by decide)
  have XqA:=zb 18 2 (by decide)
  have XqB:=zb 53 0 (by decide)
  have XqC:=zp false [29,30,63] [] 0 0 (by decide)
  have XqD:=zp true [21,22,62] [] 0 0 (by decide)
  have XqE:=zl 62 1 [63,58,54,46,30] (by decide)
  have XqF:=zp false [15,29,63] [] 0 0 (by decide)
  have XqG:=zb 33 0 (by decide)
  have XqH:=zp false [17,23,51] [] 0 0 (by decide)
  have XqI:=zb 59 5 (by decide)
  have XqJ:=zs 60 (by decide)
  have XqK:=zb 62 5 (by decide)
  have XqL:=zl 60 1 [61,62,56,52,28] (by decide)
  have XqM:=zb 47 4 (by decide)
  have XqN:=zp false [15,63] [46] 0 1 (by decide)
  have XqO:=zu 57 1 [61,49,25] (by decide)
  have XqP:=zl 61 1 [63,57,53,45,29] (by decide)
  have XqQ:=zp false [15,20,63] [] 0 0 (by decide)
  have XqR:=zb 20 1 (by decide)
  have XqS:=zb 53 5 (by decide)
  have XqT:=zp false [29,33,63] [] 0 0 (by decide)
  have XqV:=zp false [15,39,51] [] 0 0 (by decide)
  have XqW:=zb 26 2 (by decide)
  have XqX:=zb 35 2 (by decide)
  have XqY:=zb 61 1 (by decide)
  have XqZ:=zp false [3,23,63] [] 0 0 (by decide)
  have Xrb:=zb 42 2 (by decide)
  have Xrc:=zu 57 1 [56,59,61] (by decide)
  have Xrd:=zp true [22,28,55] [] 0 0 (by decide)
  have Xre:=zb 14 5 (by decide)
  have Xrf:=zp false [23,29,63] [] 0 0 (by decide)
  have Xrg:=zs 58 (by decide)
  have Xrh:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xri:=zp false [15,23,63] [] 0 0 (by decide)
  have Xrj:=zb 23 0 (by decide)
  have Xrk:=zb 55 2 (by decide)
  have Xrl:=zp false [29,39,63] [] 0 0 (by decide)
  have Xrm:=zb 61 4 (by decide)
  have Xrn:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xrp:=zp true [22,26,31] [] 0 0 (by decide)
  have Xrq:=zb 11 5 (by decide)
  have Xrr:=zp false [20,29,63] [] 0 0 (by decide)
  have Xrs:=zb 17 4 (by decide)
  have Xrt:=zp false [29,63] [40] 0 0 (by decide)
  have Xru:=zb 23 5 (by decide)
  have Xrv:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xrw:=zp false [6,29,63] [] 0 0 (by decide)
  have Xrx:=zb 5 1 (by decide)
  have Xry:=zp true [7,19,22] [] 0 0 (by decide)
  have Xrz:=zb 31 4 (by decide)
  have XrA:=zc 8 (by decide)
  have XrB:=zp true [19,22,31] [] 0 0 (by decide)
  have XrC:=zp false [3,18,23] [] 0 0 (by decide)
  have XrD:=zu 59 1 [57,51,27] (by decide)
  have XrE:=zb 7 0 (by decide)
  have XrF:=zb 62 2 (by decide)
  have XrG:=zp false [3,39,63] [] 0 0 (by decide)
  have XrI:=zp true [22,26,59] [] 0 0 (by decide)
  have XrJ:=zb 47 1 (by decide)
  have XrK:=zu 57 1 [59,49,25] (by decide)
  have XrL:=zl 61 1 [60,63,57,45,29] (by decide)
  have XrM:=zb 18 4 (by decide)
  have XrN:=zb 53 1 (by decide)
  have XrO:=zp true [7,47,55] [] 0 0 (by decide)
  have XrQ:=zl 62 1 [60,58,54,46,30] (by decide)
  have XrR:=zb 24 4 (by decide)
  have XrS:=zb 33 4 (by decide)
  have XrU:=zb 41 4 (by decide)
  have XrV:=zs 61 (by decide)
  have XrW:=zb 14 2 (by decide)
  have XrX:=zc 10 (by decide)
  have XrY:=zu 57 1 [61,41,25] (by decide)
  have XrZ:=zp false [5,23,63] [] 0 0 (by decide)
  have Xsa:=zb 20 2 (by decide)
  have Xsb:=zb 54 0 (by decide)
  have Xsc:=zp true [7,55,59] [] 0 0 (by decide)
  have Xse:=zb 35 3 (by decide)
  have Xsf:=zc 7 (by decide)
  have Xsh:=zb 11 2 (by decide)
  have Xsi:=zu 57 1 [56,59,25] (by decide)
  have Xsj:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xsk:=zb 17 0 (by decide)
  have Xsm:=zl 62 0 [63,58,54,46,30] (by decide)
  have Xsn:=zb 23 1 (by decide)
  have Xso:=zb 55 3 (by decide)
  have Xsp:=zp false [15,51,63] [] 0 0 (by decide)
  have Xsq:=zb 38 0 (by decide)
  have Xsr:=zs 57 (by decide)
  have Xst:=zu 57 1 [59,61,49] (by decide)
  have Xsu:=zu 61 1 [60,53,29] (by decide)
  have Xsv:=zp false [15,17,63] [] 0 0 (by decide)
  have Xsw:=zb 17 5 (by decide)
  have Xsx:=zp false [29,63] [40] 1 0 (by decide)
  have Xsz:=zl 62 1 [63,60,58,54,46] (by decide)
  have XsA:=zp false [15,29,51] [] 0 0 (by decide)
  have XsB:=zp false [3,17,18] [] 0 0 (by decide)
  have XsC:=zb 5 4 (by decide)
  have XsD:=zp false [17,18,23] [] 0 0 (by decide)
  have XsE:=zb 31 0 (by decide)
  have XsF:=zb 31 5 (by decide)
  have XsG:=zp true [7,19,55] [] 0 0 (by decide)
  have XsH:=zb 59 3 (by decide)
  have XsI:=zp false [3,18,51] [] 0 0 (by decide)
  have XsJ:=zu 59 1 [51,43,27] (by decide)
  have XsK:=zb 41 1 (by decide)
  have XsL:=zp true [7,22,55] [] 0 0 (by decide)
  have XsM:=zp false [18,29,63] [] 0 0 (by decide)
  have XsN:=zb 62 3 (by decide)
  have XsO:=zu 57 0 [59,61,41] (by decide)
  have XsQ:=zb 47 2 (by decide)
  have XsR:=zu 57 1 [59,41,25] (by decide)
  have XsS:=zl 61 1 [60,63,53,45,29] (by decide)
  have XsT:=zp true [22,31,62] [] 0 0 (by decide)
  have XsU:=zb 18 5 (by decide)
  have XsV:=zb 53 2 (by decide)
  have XsW:=zb 0 0 (by decide)
  have XsX:=zb 35 0 (by decide)
  have XsY:=zc 1 (by decide)
  have XsZ:=zp false [20,23,63] [] 0 0 (by decide)
  have Xta:=zu 61 0 [60,57,53] (by decide)
  have Xtb:=zb 14 3 (by decide)
  have Xtc:=zb 47 5 (by decide)
  have Xtd:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xte:=zb 20 4 (by decide)
  have Xtf:=zb 54 5 (by decide)
  have Xth:=zb 35 5 (by decide)
  have Xti:=zb 61 2 (by decide)
  have Xtk:=zb 11 3 (by decide)
  have Xtl:=zb 42 4 (by decide)
  have Xtm:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xtn:=zb 17 1 (by decide)
  have Xto:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xtp:=zp false [15,24,63] [] 0 0 (by decide)
  have Xtq:=zc 9 (by decide)
  have Xtr:=zs 59 (by decide)
  have Xts:=zb 62 0 (by decide)
  have Xtt:=zp false [3,29,63] [] 0 0 (by decide)
  have Xtv:=zu 57 1 [59,61,41] (by decide)
  have Xtw:=zu 61 1 [53,45,29] (by decide)
  have Xtx:=zb 18 0 (by decide)
  have Xty:=zb 51 2 (by decide)
  have Xtz:=zp false [29,63] [46] 0 0 (by decide)
  have XtA:=zl 62 1 [63,60,58,46,30] (by decide)
  have XtB:=zb 24 1 (by decide)
  have XtC:=zb 59 0 (by decide)
  have XtD:=zp false [29,53,63] [] 0 0 (by decide)
  have XtE:=zp true [19,21,22] [] 0 0 (by decide)
  have XtF:=zp false [3,17,23] [] 0 0 (by decide)
  have XtG:=zl 59 0 [58,63,51,43,27] (by decide)
  have XtH:=zb 6 0 (by decide)
  have XtI:=zp false [17,18,51] [] 0 0 (by decide)
  have XtJ:=zp true [7,19,59] [] 0 0 (by decide)
  have XtK:=zb 59 4 (by decide)
  have XtL:=zp false [39,51,63] [] 0 0 (by decide)
  have XtM:=zb 7 2 (by decide)
  have XtN:=zb 62 4 (by decide)
  have XtP:=zb 14 0 (by decide)
  have XtQ:=zb 47 3 (by decide)
  have XtR:=zb 20 0 (by decide)
  have XtS:=zb 53 4 (by decide)
  have XtT:=zp true [22,55,62] [] 0 0 (by decide)
  have XtU:=zb 61 0 (by decide)
  have XtV:=zp false [3,23,51] [] 0 0 (by decide)
  have XtX:=zb 42 0 (by decide)
  have XtY:=zl 61 0 [60,63,57,53,45] (by decide)
  have XtZ:=zb 14 4 (by decide)
  have Xua:=zb 48 0 (by decide)
  have Xub:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xuc:=zp true [21,22,26] [] 0 0 (by decide)
  have Xud:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xue:=zb 20 5 (by decide)
  have Xuf:=zb 55 1 (by decide)
  have Xuh:=zp false [17,29,63] [] 0 0 (by decide)
  have Xuj:=zb 11 4 (by decide)
  have Xuk:=zb 44 0 (by decide)
  have Xul:=zu 57 1 [56,61,25] (by decide)
  have Xum:=zb 17 2 (by decide)
  have Xun:=zp false [23,51,63] [] 0 0 (by decide)
  have Xup:=zp false [5,29,63] [] 0 0 (by decide)
  have Xuq:=zb 23 4 (by decide)
  have Xur:=zp false [29,51,63] [] 0 0 (by decide)
  have Xus:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xut:=zb 5 0 (by decide)
  have Xuu:=zb 38 2 (by decide)
  have Xuv:=zp true [7,22,31] [] 0 0 (by decide)
  have Xuw:=zc 6 (by decide)
  have Xuy:=zp false [9,29,63] [] 0 0 (by decide)
  have Xuz:=zu 57 1 [59,61,25] (by decide)
  have XuA:=zl 61 1 [60,63,57,53,45] (by decide)
  have XuB:=zp true [22,31,55] [] 0 0 (by decide)
  have XuC:=zb 18 1 (by decide)
  have XuD:=zp false [24,29,63] [] 0 0 (by decide)
  have XuE:=zp false [29,63] [46] 0 1 (by decide)
  have XuG:=zl 62 1 [63,60,54,46,30] (by decide)
  have XuH:=zb 24 2 (by decide)
  have XuI:=zb 59 1 (by decide)
  have XuJ:=zp false [29,54,63] [] 0 0 (by decide)
  have XuK:=zl 59 0 [57,63,51,43,27] (by decide)
  have XuL:=zb 6 4 (by decide)
  have XuM:=zb 31 2 (by decide)
  have XuN:=zu 21 1 [17,29,53] (by decide)
  have XuO:=zl 20 0 [21,22,16,28,4] (by decide)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u76 := (R u12 (zs 11 (by decide)) 12)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u28 := (R u92 (zs 27 (by decide)) 92)
  have u100 := (R u36 (zs 35 (by decide)) 36)
  have u38 := (R u102 (zs 37 (by decide)) 102)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u44 := (R u43 (R u36 (R u12 (zu 43 0 [42,35,11] (by decide)) 12) 36) 43)
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have XbW:=bk1.1.1.1.2.1
  have Xcc:=bk109.1.2.1.2.1
  have Xcd:=bk109.1.1.1.1.2
  have Xcf:=bk113.1.2.2.1.2.1
  have Xcg:=bk109.1.1.2.2.2.1
  have Xcj:=bk113.2.1.2.2.1
  have Xck:=bk65.1.2.2.1.1
  have Xco:=bk107.1.2.2.2.1.2
  have Xcu:=bk65.2.1.1.1.2.2
  have Xcy:=bk107.1.1.1.2.1.2
  have XcA:=bk49.2.1.2.2.2.2
  have XcB:=bk65.1.1.1.2.1
  have XcG:=bk113.1.2.2.2.1
  have XcH:=bk1.1.2.1.2.1.1
  have XcM:=bk43.2.2.1.1.2.1
  have XcP:=bk113.2.1.1.2.1
  have XcQ:=bk1.2.1.2.1.2.2
  have XcU:=bk49.1.1.1.1.2.2
  have XcW:=bk45.1.2.1.2.2.1
  have Xda:=bk113.2.2.1.1.2.2
  have Xdb:=bk65.1.1.2.1.2.1
  have Xdd:=bk107.1.2.1.1.2.1
  have Xdh:=bk45.2.1.2.2.2.1
  have Xdi:=bk113.1.2.1.2.1
  have Xdj:=bk1.1.2.2.1.2.2
  have Xdo:=bk107.2.2.1.1.2.1
  have Xdq:=bk1.2.1.1.1.2.2
  have Xdt:=bk107.2.1.1.2.1.2
  have Xdv:=bk113.1.1.1.2.1
  have XdE:=bk49.1.2.1.2.1
  have XdG:=bk113.2.2.1.2.2.2
  have XdI:=bk65.2.2.1.2.2.2
  have XdN:=bk49.2.1.1.1.2.1
  have XdO:=bk65.1.2.1.1.2.2
  have XdR:=bk43.2.1.1.2.1.2
  have XdS:=bk1.2.2.2.2.1.2
  have XdZ:=bk107.2.1.2.2.2.2
  have Xeh:=bk109.2.1.1.2.2.2
  have Xei:=bk49.1.2.2.2.2.2
  have Xej:=bk107.1.1.2.2.2.1
  have Xem:=bk1.1.1.2.1.2.1
  have Xet:=bk109.1.1.1.1.1
  have Xev:=bk113.1.2.1.2.2.2
  have XeA:=bk43.2.2.1.2.1.2
  have XeD:=bk113.2.1.2.1.2.1
  have XeE:=bk65.1.2.2.1.2.2
  have XeH:=bk107.2.1.1.1.1
  have XeP:=bk45.1.2.2.1.1
  have XeQ:=bk107.1.1.1.2.2.1
  have XeR:=bk113.1.2.1.1.1
  have XeS:=bk65.1.1.1.2.2.1
  have XeU:=bk1.2.2.1.2.2.2
  have XeW:=bk45.2.2.1.1.2.1
  have XeY:=bk113.1.2.2.1.2.2
  have XeZ:=bk1.1.2.2.1.2.1
  have Xfd:=bk107.2.2.1.2.1.2
  have Xff:=bk113.2.1.1.1.2.2
  have Xfg:=bk1.2.1.2.1.1
  have Xfk:=bk49.1.1.1.2.1
  have Xfm:=bk45.1.2.1.2.1
  have Xfp:=bk113.2.2.1.1.2.1
  have Xfr:=bk65.2.2.1.1.2.2
  have Xfu:=bk1.1.2.1.1.2.1
  have Xfz:=bk65.2.1.2.1.2.2
  have XfE:=bk113.1.1.1.2.2.1
  have XfL:=bk109.1.2.2.2.1
  have XfN:=bk49.1.2.2.2.1
  have XfP:=bk113.2.2.1.2.2.1
  have XfU:=bk109.2.2.1.1.2
  have XfX:=bk49.2.1.1.2.2.1
  have XfY:=bk65.1.2.1.2.1.1
  have Xgh:=bk65.2.1.1.2.1.2
  have Xgk:=bk113.1.1.2.1.2.2
  have Xgu:=bk1.2.2.1.2.1.2
  have Xgz:=bk109.2.1.2.1.1
  have XgA:=bk109.1.1.1.2.2.2
  have XgC:=bk113.1.2.1.2.2.1
  have XgD:=bk1.1.2.1.2.1.2
  have XgI:=bk43.2.2.1.1.2.2
  have XgK:=bk113.2.1.2.1.1
  have XgL:=bk65.1.2.1.1.2.1
  have XgN:=bk107.1.2.2.2.1.1
  have XgV:=bk107.1.1.1.2.2.2
  have XgW:=bk49.2.2.1.2.1
  have XgZ:=bk43.1.2.1.1.2.1
  have Xhc:=bk45.2.2.1.1.2.2
  have Xhd:=bk113.2.1.1.1.1
  have Xhe:=bk1.1.2.1.2.2.2
  have Xhi:=bk107.2.2.1.1.2.2
  have Xhk:=bk113.2.1.1.2.2.2
  have Xhl:=bk1.2.1.1.2.1.2
  have Xhp:=bk107.1.2.1.2.2.2
  have Xhr:=bk49.1.1.2.1.2.1
  have Xhx:=bk45.2.1.1.2.2.2
  have Xhy:=bk49.1.2.1.2.2.2
  have XhA:=bk113.2.2.1.1.1
  have XhC:=bk107.1.2.1.2.1.1
  have XhF:=bk49.2.1.2.1.2.1
  have XhG:=bk65.1.2.1.2.1.2
  have XhI:=bk43.1.2.1.2.2.2
  have XhM:=bk65.2.1.1.2.2.2
  have XhP:=bk107.2.1.2.1.2.2
  have XhS:=bk113.1.1.1.2.2.2
  have XhX:=bk109.2.1.1.1.1
  have XhZ:=bk49.1.2.2.1.2.2
  have Xib:=bk113.2.1.2.2.2.2
  have Xid:=bk65.2.1.2.2.2.2
  have Xii:=bk49.2.1.1.1.1
  have Xil:=bk107.1.2.2.2.2.1
  have Xiq:=bk65.2.1.1.2.2.1
  have Xiu:=bk45.1.2.2.2.1
  have Xiv:=bk107.1.1.2.1.1
  have Xiw:=bk113.1.1.2.2.1
  have Xix:=bk49.2.2.1.1.2.2
  have XiC:=bk109.1.2.2.1.1
  have XiD:=bk45.1.1.1.2.2.1
  have XiF:=bk49.1.2.1.1.2.2
  have XiH:=bk65.1.1.1.1.2.1
  have XiK:=bk1.2.2.1.1.2.2
  have XiQ:=bk109.1.1.1.2.2.1
  have XiS:=bk1.1.2.1.1.2.2
  have XiV:=bk43.2.2.1.2.1.1
  have XiX:=bk113.2.1.1.2.2.1
  have Xjf:=bk113.2.2.1.2.1
  have Xjg:=bk65.2.2.1.2.1.2
  have Xjk:=bk113.1.2.2.2.2.2
  have Xjl:=bk1.1.2.2.1.1
  have Xjo:=bk107.2.2.1.2.1.1
  have Xjq:=bk113.2.1.1.1.2.1
  have Xjr:=bk1.2.1.1.1.2.1
  have XjE:=bk113.2.2.2.1.1
  have XjG:=bk65.2.2.1.2.2.1
  have XjJ:=bk109.2.2.1.1.1
  have XjL:=bk49.2.1.1.2.2.2
  have XjM:=bk65.1.2.1.2.2.1
  have XjQ:=bk43.1.2.1.2.2.1
  have XjU:=bk65.2.1.2.1.1
  have XjY:=bk107.2.1.2.2.1.1
  have Xkf:=bk109.1.2.2.1.2
  have Xkh:=bk49.1.2.2.1.2.1
  have Xki:=bk107.1.1.2.2.2.2
  have Xkj:=bk113.2.1.2.2.2.1
  have Xkm:=bk65.2.2.1.1.1
  have Xkn:=bk109.2.1.2.2.2.1
  have Xkp:=bk113.2.1.2.1.2.2
  have Xkq:=bk65.1.2.1.2.2.2
  have Xkv:=bk65.2.1.1.1.2.1
  have Xkz:=bk45.2.1.1.1.1
  have XkA:=bk107.1.1.2.1.2.1
  have XkE:=bk109.1.1.1.2.1
  have XkG:=bk113.1.2.2.1.1
  have XkK:=bk65.1.2.1.1.1
  have XkS:=bk45.1.2.2.1.2.2
  have XkT:=bk113.1.1.2.1.1
  have XkU:=bk65.2.1.2.2.1.1
  have XkW:=bk1.2.2.1.2.1.1
  have Xle:=bk107.1.2.2.1.2.2
  have Xlh:=bk1.1.2.2.2.1.2
  have Xlp:=bk113.1.2.1.1.2.2
  have Xls:=bk65.2.2.1.1.2.1
  have Xlx:=bk43.1.2.2.1.2.2
  have XlC:=bk65.1.2.2.2.1.2
  have XlE:=bk109.1.2.2.2.2.1
  have XlF:=bk65.1.1.2.2.2.1
  have XlN:=bk65.2.1.2.1.2.1
  have XlQ:=bk113.1.1.1.1.2.1
  have XlY:=bk109.1.2.1.1.2
  have Xmk:=bk65.2.1.2.2.1.2
  have Xml:=bk49.2.2.1.2.2.1
  have Xmy:=bk107.1.2.2.1.1
  have XmB:=bk1.1.2.2.2.2.1
  have XmL:=bk65.1.1.2.1.2.2
  have XmO:=bk107.1.2.1.1.2.2
  have XmW:=bk43.1.2.2.1.1
  have Xnc:=bk65.1.2.2.2.2.1
  have Xnf:=bk65.1.1.2.2.1.1
  have Xng:=bk65.2.2.2.1.1
  have Xni:=bk1.2.2.2.2.1.1
  have Xnn:=bk43.1.1.1.2.2.1
  have Xnq:=bk1.2.1.2.2.1.1
  have Xns:=bk109.2.1.1.1.2
  have Xnu:=bk49.1.2.2.2.2.1
  have Xnv:=bk107.1.2.1.1.1
  have XnH:=bk45.1.2.2.1.2.1
  have XnJ:=bk113.1.1.2.2.2.2
  have XnL:=bk65.2.1.2.2.2.1
  have XnM:=bk65.1.1.1.1.1
  have XnN:=bk1.2.2.1.1.1
  have XnZ:=bk1.1.2.2.2.2.2
  have Xoe:=bk65.1.1.1.2.2.2
  have Xog:=bk65.2.2.1.2.1.1
  have Xor:=bk65.1.2.2.2.2.2
  have Xox:=bk65.1.1.2.2.1.2
  have XoB:=bk65.1.2.2.1.2.1
  have XoE:=bk65.2.2.2.2.2.2
  have XoH:=bk1.2.1.2.2.1.2
  have XoL:=bk113.1.2.2.2.2.1
  have XoV:=bk107.1.2.2.1.2.1
  have Xpd:=bk45.1.2.1.2.2.2
  have Xpf:=bk113.1.1.2.2.2.1
  have Xph:=bk65.1.1.1.1.2.2
  have Xpk:=bk43.1.2.1.1.2.2
  have Xpq:=bk43.1.2.2.1.2.1
  have Xpt:=bk107.1.2.1.2.2.1
  have Xpv:=bk1.2.1.1.1.1
  have XpA:=bk49.1.2.2.1.1
  have XpD:=bk65.1.1.2.1.1
  have XpE:=bk45.1.2.1.1.2.1
  have XpF:=bk107.1.2.1.2.1.2
  have XpN:=bk113.1.1.1.1.2.2
  have XpO:=bk65.2.1.1.1.1
  have XpS:=bk65.1.1.2.2.2.2
  have Xqa:=bk107.1.2.2.2.2.2
  have Xqh:=bk113.1.1.2.1.2.1
  have Xqi:=bk1.2.1.2.2.2.1
  have Xqj:=bk49.2.2.1.1.1
  have Xqm:=bk109.1.2.1.2.2.1
  by_cases h14 : (∃ i, (z i).2.val=13 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
    have good : Claims4 f s34885 := ⟨⟨⟨⟨⟨⟨XbW,(zb 31 3 (by decide)),XbW,XbW⟩,⟨Xaa,(zp true [7,19,41] [] 0 0 (by decide)),Xaa,Xaa⟩,⟨(R u36 XkI 36),(zp true [26,31,55] [] 0 0 (by decide)),(R u36 XkI 36),(R u36 XkI 36)⟩,⟨XbX,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),XbX,XbX⟩⟩,⟨⟨(R (R XbY u76 76) u100 100),Xqo,(R (R XbY u76 76) u100 100),(R (R XbY u76 76) u100 100)⟩,⟨Xab,(zp true [14,19,47] [] 0 0 (by decide)),Xab,Xab⟩,⟨XkJ,(zp true [38,41,59] [] 0 0 (by decide)),XkJ,XkJ⟩,⟨XbZ,(R (R (R Xqp u30 30) u64 64) u128 128),XbZ,XbZ⟩⟩,⟨⟨(R Xca u16 16),(zp true [19,47] [32] 0 1 (by decide)),(R Xca u16 16),(R Xca u16 16)⟩,⟨(R u92 (R u90 Xcb 90) 92),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 Xcb 90) 92),(R u92 (R u90 Xcb 90) 92)⟩,⟨Xcc,Xqq,Xcc,Xcc⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨Xcd,(zp true [28,41] [16] 1 0 (by decide)),Xcd,Xcd⟩,⟨Xce,(zp true [21,41,59] [] 0 0 (by decide)),Xce,Xce⟩,⟨Xcf,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xcf,Xcf⟩,Xqr⟩⟩,⟨⟨⟨XkK,Xqs,XkK,XkK⟩,⟨Xac,(R (R Xqt u23 23) u87 87),Xac,Xac⟩,⟨Xcg,(zp true [26,55,62] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨(R u102 XkL 102),Xqu,(R u102 XkL 102),(R u102 XkL 102)⟩⟩,⟨⟨XkM,(zb 62 1 (by decide)),XkM,XkM⟩,⟨Xad,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u87 87),Xad,Xad⟩,⟨XkN,(zp true [47,55,59] [] 0 0 (by decide)),XkN,XkN⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨XkO,(zp true [21,59] [16] 1 0 (by decide)),XkO,XkO⟩,⟨(R u92 Xch 92),(zp true [19,28,31] [] 0 0 (by decide)),(R u92 Xch 92),(R u92 Xch 92)⟩,⟨(R u109 (R u102 Xci 102) 109),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 (R u102 Xci 102) 109),(R u109 (R u102 Xci 102) 109)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨XkP,(zp true [31,41] [16] 1 0 (by decide)),XkP,XkP⟩,⟨XkQ,(R (R Xqw u23 23) u87 87),XkQ,XkQ⟩,⟨Xcj,(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xcj,Xcj⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Xck,Xqx,Xck,Xck⟩,⟨(R u92 Xae 92),(zp true [7,28,41] [] 0 0 (by decide)),(R u92 Xae 92),(R u92 Xae 92)⟩,⟨Xcl,(zp true [28,41,59] [] 0 0 (by decide)),Xcl,Xcl⟩,⟨Xcm,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xcm,Xcm⟩⟩,⟨⟨Xcn,(zp true [7,31] [32] 0 1 (by decide)),Xcn,Xcn⟩,⟨Xaf,(zp true [14,26,62] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨Xco,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Xco,Xco⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Xcp,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),Xcp,Xcp⟩,⟨(R u92 (R XkR u76 76) 92),(zp true [19,47,59] [] 0 0 (by decide)),(R u92 (R XkR u76 76) 92),(R u92 (R XkR u76 76) 92)⟩,⟨(R Xcq u128 128),(zp false [5,20,23] [] 0 0 (by decide)),(R Xcq u128 128),(R Xcq u128 128)⟩,(R Xqy u128 128)⟩,⟨⟨(R (R Xcr u76 76) u78 78),(zp true [41,62] [32] 0 1 (by decide)),(R (R Xcr u76 76) u78 78),(R (R Xcr u76 76) u78 78)⟩,⟨(R (R (R Xcs u16 16) u28 28) u64 64),(R (R Xqz u23 23) u87 87),(R (R (R Xcs u16 16) u28 28) u64 64),(R (R (R Xcs u16 16) u28 28) u64 64)⟩,⟨(R u36 Xct 36),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u36 Xct 36),(R u36 Xct 36)⟩,XqA⟩⟩,⟨⟨⟨Xcu,XqB,Xcu,Xcu⟩,⟨Xag,(zp true [7,41,62] [] 0 0 (by decide)),Xag,Xag⟩,⟨Xcv,(zp true [31,38,61] [] 0 0 (by decide)),Xcv,Xcv⟩,⟨Xcw,(R (R (R XqC u30 30) u64 64) u128 128),Xcw,Xcw⟩⟩,⟨⟨(R Xcx u87 87),(zp true [14,41] [32] 0 1 (by decide)),(R Xcx u87 87),(R Xcx u87 87)⟩,⟨(R Xah u26 26),(zp true [14,41,47] [] 0 0 (by decide)),(R Xah u26 26),(R Xah u26 26)⟩,⟨XkS,(R (R (zp false [39,63] [40] 0 0 (by decide)) u64 64) u128 128),XkS,XkS⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Xcy,(R (R (zp true [22,62] [32] 0 0 (by decide)) u23 23) u87 87),Xcy,Xcy⟩,⟨Xcz,(R (R XqD u23 23) u87 87),Xcz,Xcz⟩,⟨XkT,(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),XkT,XkT⟩,(R XqE u128 128)⟩,⟨⟨(R Xai u26 26),(zp true [7,14,19] [] 0 0 (by decide)),(R Xai u26 26),(R Xai u26 26)⟩,⟨(R u113 XkU 113),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87),(R u113 XkU 113),(R u113 XkU 113)⟩,⟨XcA,(R (R (R (R XqF u16 16) u30 30) u64 64) u128 128),XcA,XcA⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcB,XqG,XcB,XcB⟩,⟨Xaj,(zp true [7,19,62] [] 0 0 (by decide)),Xaj,Xaj⟩,⟨(R u36 XcC 36),(zp true [26,38,41] [] 0 0 (by decide)),(R u36 XcC 36),(R u36 XcC 36)⟩,⟨(R XkV u38 38),XqH,(R XkV u38 38),(R XkV u38 38)⟩⟩,⟨⟨XkW,XqI,XkW,XkW⟩,⟨Xak,(zp true [14,19,62] [] 0 0 (by decide)),Xak,Xak⟩,⟨XkX,(zp true [38,55,62] [] 0 0 (by decide)),XkX,XkX⟩,⟨(R XkY u128 128),(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R XkY u128 128),(R XkY u128 128)⟩⟩,⟨⟨XcD,(zp true [19,59] [32] 0 1 (by decide)),XcD,XcD⟩,⟨(R u92 (R u90 XkZ 90) 92),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 XkZ 90) 92),(R u92 (R u90 XkZ 90) 92)⟩,⟨Xla,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),Xla,Xla⟩,XqJ⟩,⟨⟨(R XcE u78 78),(zp true [28,55] [16] 0 0 (by decide)),(R XcE u78 78),(R XcE u78 78)⟩,⟨XcF,(zp true [21,47,61] [] 0 0 (by decide)),XcF,XcF⟩,⟨XcG,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),XcG,XcG⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨XcH,(zb 41 3 (by decide)),XcH,XcH⟩,⟨(R u92 Xal 92),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xal 92),(R u92 Xal 92)⟩,⟨(R u102 XcI 102),(zp true [28,31,38] [] 0 0 (by decide)),(R u102 XcI 102),(R u102 XcI 102)⟩,⟨XcJ,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),XcJ,XcJ⟩⟩,⟨⟨(R u14 Xlb 14),XqK,(R u14 Xlb 14),(R u14 Xlb 14)⟩,⟨Xam,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),Xam,Xam⟩,⟨XcK,(zp true [47,61,62] [] 0 0 (by decide)),XcK,XcK⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨XcL,(R (R (zp true [22,26] [16] 0 0 (by decide)) u23 23) u87 87),XcL,XcL⟩,⟨(R u92 Xlc 92),(zp true [19,28,59] [] 0 0 (by decide)),(R u92 Xlc 92),(R u92 Xlc 92)⟩,⟨(R u45 XcM 45),(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),(R u45 XcM 45),(R u45 XcM 45)⟩,XqL⟩,⟨⟨XcN,(zp true [31,47] [32] 0 1 (by decide)),XcN,XcN⟩,⟨XcO,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u87 87),XcO,XcO⟩,⟨XcP,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),XcP,XcP⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨XcQ,XqM,XcQ,XcQ⟩,⟨Xld,(zp true [7,28,61] [] 0 0 (by decide)),Xld,Xld⟩,⟨XcR,(zp true [28,47,61] [] 0 0 (by decide)),XcR,XcR⟩,⟨(R XcS u87 87),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),(R XcS u87 87),(R XcS u87 87)⟩⟩,⟨⟨(R XcT u23 23),(zp true [7,61] [16] 1 0 (by decide)),(R XcT u23 23),(R XcT u23 23)⟩,⟨Xan,(zp true [14,28,59] [] 0 0 (by decide)),Xan,Xan⟩,⟨Xle,(R (R (R XqN u16 16) u64 64) u128 128),Xle,Xle⟩,(R u90 XqO 90)⟩,⟨⟨(R u14 (R u12 Xlf 12) 14),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R u14 (R u12 Xlf 12) 14),(R u14 (R u12 Xlf 12) 14)⟩,⟨(R Xlg u30 30),(zp true [19,59,61] [] 0 0 (by decide)),(R Xlg u30 30),(R Xlg u30 30)⟩,⟨XcU,(zp false [5,23,53] [] 0 0 (by decide)),XcU,XcU⟩,(R XqP u128 128)⟩,⟨⟨(R u49 Xlh 49),(zp true [47,61] [32] 0 0 (by decide)),(R u49 Xlh 49),(R u49 Xlh 49)⟩,⟨Xli,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),Xli,Xli⟩,⟨Xlj,(R (R (R XqQ u16 16) u64 64) u128 128),Xlj,Xlj⟩,XqR⟩⟩,⟨⟨⟨(R u36 (R u12 Xlk 12) 36),XqS,(R u36 (R u12 Xlk 12) 36),(R u36 (R u12 Xlk 12) 36)⟩,⟨Xao,(zp true [7,47,62] [] 0 0 (by decide)),Xao,Xao⟩,⟨Xll,(zp true [31,41,59] [] 0 0 (by decide)),Xll,Xll⟩,⟨(R Xlm u64 64),(R (R (R XqT u30 30) u64 64) u128 128),(R Xlm u64 64),(R Xlm u64 64)⟩⟩,⟨⟨XcV,(zp true [14,59] [32] 0 1 (by decide)),XcV,XcV⟩,⟨(R u90 Xln 90),(zp true [14,41,62] [] 0 0 (by decide)),(R u90 Xln 90),(R u90 Xln 90)⟩,⟨XcW,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),XcW,XcW⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R (R u12 Xlo 12) u16 16) u44 44),(zp true [26,31] [16] 1 0 (by decide)),(R (R (R u12 Xlo 12) u16 16) u44 44),(R (R (R u12 Xlo 12) u16 16) u44 44)⟩,⟨(R u90 XcX 90),(zp true [21,26,59] [] 0 0 (by decide)),(R u90 XcX 90),(R u90 XcX 90)⟩,⟨Xlp,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xlp,Xlp⟩,XcY⟩,⟨⟨(R u90 Xlq 90),(zp true [7,14,28] [] 0 0 (by decide)),(R u90 Xlq 90),(R u90 Xlq 90)⟩,⟨(R XcZ u38 38),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u87 87),(R XcZ u38 38),(R XcZ u38 38)⟩,⟨Xda,(R XqV u16 16),Xda,Xda⟩,XqW⟩⟩⟩,⟨⟨⟨⟨Xdb,XqX,Xdb,Xdb⟩,⟨Xap,(zp true [7,21,47] [] 0 0 (by decide)),Xap,Xap⟩,⟨(R (R u36 Xdc 36) u44 44),(zp true [26,41,47] [] 0 0 (by decide)),(R (R u36 Xdc 36) u44 44),(R (R u36 Xdc 36) u44 44)⟩,⟨(R u102 Xlr 102),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R u102 Xlr 102),(R u102 Xlr 102)⟩⟩,⟨⟨Xls,XqY,Xls,Xls⟩,⟨Xaq,(zp true [14,21,38] [] 0 0 (by decide)),Xaq,Xaq⟩,⟨(R u109 Xdd 109),(zp true [41,47,61] [] 0 0 (by decide)),(R u109 Xdd 109),(R u109 Xdd 109)⟩,⟨(R Xde u128 128),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xde u128 128),(R Xde u128 128)⟩⟩,⟨⟨Xdf,(zp true [21,26] [16] 0 0 (by decide)),Xdf,Xdf⟩,⟨Xdg,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),Xdg,Xdg⟩,⟨Xdh,(R (R XqZ u64 64) u128 128),Xdh,Xdh⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R (R (R u14 Xlt 14) u16 16) u30 30),(zp true [28,59] [16] 1 0 (by decide)),(R (R (R u14 Xlt 14) u16 16) u30 30),(R (R (R u14 Xlt 14) u16 16) u30 30)⟩,⟨Xlu,(zp true [21,55,62] [] 0 0 (by decide)),Xlu,Xlu⟩,⟨Xdi,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xdi,Xdi⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Xdj,Xrb,Xdj,Xdj⟩,⟨Xar,(zp true [7,26,38] [] 0 0 (by decide)),Xar,Xar⟩,⟨(R u102 Xdk 102),(zp true [28,31,59] [] 0 0 (by decide)),(R u102 Xdk 102),(R u102 Xdk 102)⟩,⟨Xdl,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Xdl,Xdl⟩⟩,⟨⟨(R u102 Xlv 102),(R (R (zp true [7,22] [32] 0 0 (by decide)) u23 23) u87 87),(R u102 Xlv 102),(R u102 Xlv 102)⟩,⟨(R Xlw u23 23),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Xlw u23 23),(R Xlw u23 23)⟩,⟨Xlx,(zp true [59,61,62] [] 0 0 (by decide)),Xlx,Xlx⟩,Xrc⟩,⟨⟨Xdm,(R (R (zp true [22,28] [32] 0 0 (by decide)) u23 23) u87 87),Xdm,Xdm⟩,⟨(R u92 (R u90 Xdn 90) 92),(zp true [19,31,55] [] 0 0 (by decide)),(R u92 (R u90 Xdn 90) 92),(R u92 (R u90 Xdn 90) 92)⟩,⟨(R u109 Xdo 109),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u109 Xdo 109),(R u109 Xdo 109)⟩,(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u30 30) u64 64)⟩,⟨⟨Xdp,(zp true [31,61] [32] 0 1 (by decide)),Xdp,Xdp⟩,⟨Xly,(R (R Xrd u23 23) u87 87),Xly,Xly⟩,⟨Xlz,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Xlz,Xlz⟩,Xre⟩⟩,⟨⟨⟨Xdq,(zb 48 1 (by decide)),Xdq,Xdq⟩,⟨(R Xas u87 87),(zp true [7,31,55] [] 0 0 (by decide)),(R Xas u87 87),(R Xas u87 87)⟩,⟨Xdr,(zp true [28,55,62] [] 0 0 (by decide)),Xdr,Xdr⟩,⟨(R Xds u87 87),(R (R (R Xrf u30 30) u64 64) u128 128),(R Xds u87 87),(R Xds u87 87)⟩⟩,⟨⟨XlA,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),XlA,XlA⟩,⟨(R Xat u87 87),(zp true [14,31,41] [] 0 0 (by decide)),(R Xat u87 87),(R Xat u87 87)⟩,⟨Xdt,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),Xdt,Xdt⟩,Xrg⟩,⟨⟨XlB,(R (R (zp true [22,59] [16] 0 0 (by decide)) u23 23) u87 87),XlB,XlB⟩,⟨Xdu,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),Xdu,Xdu⟩,⟨Xdv,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Xdv,Xdv⟩,(R Xrh u64 64)⟩,⟨⟨(R u113 XlC 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 XlC 113),(R u113 XlC 113)⟩,⟨(R u92 Xdw 92),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xdw 92),(R u92 Xdw 92)⟩,⟨(R Xdx u100 100),(R (R (R Xri u16 16) u64 64) u128 128),(R Xdx u100 100),(R Xdx u100 100)⟩,Xrj⟩⟩,⟨⟨⟨(R u36 XlD 36),Xrk,(R u36 XlD 36),(R u36 XlD 36)⟩,⟨Xau,(zp true [7,59,61] [] 0 0 (by decide)),Xau,Xau⟩,⟨(R u36 Xdy 36),(zp true [31,47,62] [] 0 0 (by decide)),(R u36 Xdy 36),(R u36 Xdy 36)⟩,⟨(R Xdz u64 64),(R (R (R Xrl u30 30) u64 64) u128 128),(R Xdz u64 64),(R Xdz u64 64)⟩⟩,⟨⟨XdA,(R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u87 87),XdA,XdA⟩,⟨(R u92 (R u90 XdB 90) 92),(zp true [14,55,59] [] 0 0 (by decide)),(R u92 (R u90 XdB 90) 92),(R u92 (R u90 XdB 90) 92)⟩,⟨XlE,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),XlE,XlE⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R (R (R (R u12 XdC 12) u16 16) u28 28) u44 44),(zp true [26,47] [32] 0 1 (by decide)),(R (R (R (R u12 XdC 12) u16 16) u28 28) u44 44),(R (R (R (R u12 XdC 12) u16 16) u28 28) u44 44)⟩,⟨(R u90 XdD 90),(zp true [21,28,47] [] 0 0 (by decide)),(R u90 XdD 90),(R u90 XdD 90)⟩,⟨XdE,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),XdE,XdE⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Xav u23 23),(zp true [7,14,55] [] 0 0 (by decide)),(R Xav u23 23),(R Xav u23 23)⟩,⟨(R XdF u100 100),(zp true [26,28,41] [] 0 0 (by decide)),(R XdF u100 100),(R XdF u100 100)⟩,⟨XdG,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XdG,XdG⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XlF,(zb 36 5 (by decide)),XlF,XlF⟩,⟨Xaw,(zp true [7,21,62] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨(R XlG u38 38),(zp true [26,41,62] [] 0 0 (by decide)),(R XlG u38 38),(R XlG u38 38)⟩,⟨XdH,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),XdH,XdH⟩⟩,⟨⟨XdI,Xrm,XdI,XdI⟩,⟨Xax,(zp true [14,21,59] [] 0 0 (by decide)),Xax,Xax⟩,⟨XdJ,(zp true [41,55,62] [] 0 0 (by decide)),XdJ,XdJ⟩,Xrn⟩,⟨⟨XlH,(zp true [21,41] [32] 0 1 (by decide)),XlH,XlH⟩,⟨(R XdK u28 28),(zp true [19,26,47] [] 0 0 (by decide)),(R XdK u28 28),(R XdK u28 28)⟩,⟨(R u109 (R u102 XdL 102) 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),(R u109 (R u102 XdL 102) 109),(R u109 (R u102 XdL 102) 109)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R XdM u16 16),(zp true [28,62] [32] 0 0 (by decide)),(R XdM u16 16),(R XdM u16 16)⟩,⟨XlI,(R (R Xrp u23 23) u87 87),XlI,XlI⟩,⟨XdN,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),XdN,XdN⟩,Xrq⟩⟩,⟨⟨⟨XdO,(zb 44 1 (by decide)),XdO,XdO⟩,⟨Xay,(zp true [7,26,61] [] 0 0 (by decide)),Xay,Xay⟩,⟨(R u102 XdP 102),(zp true [28,38,55] [] 0 0 (by decide)),(R u102 XdP 102),(R u102 XdP 102)⟩,⟨(R XdQ u23 23),(R (R (R Xrr u30 30) u64 64) u128 128),(R XdQ u23 23),(R XdQ u23 23)⟩⟩,⟨⟨(R u102 XlJ 102),(zp true [7,28] [32] 0 1 (by decide)),(R u102 XlJ 102),(R u102 XlJ 102)⟩,⟨XlK,(zp true [14,26,41] [] 0 0 (by decide)),XlK,XlK⟩,⟨XdR,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128),XdR,XdR⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨XdS,(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),XdS,XdS⟩,⟨(R u92 (R u90 XlL 90) 92),(zp true [19,41,55] [] 0 0 (by decide)),(R u92 (R u90 XlL 90) 92),(R u92 (R u90 XlL 90) 92)⟩,⟨(R (R (R XdT u16 16) u44 44) u64 64),(zp false [5,17,20] [] 0 0 (by decide)),(R (R (R XdT u16 16) u44 44) u64 64),(R (R (R XdT u16 16) u44 44) u64 64)⟩,(R (R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30) u64 64)⟩,⟨⟨XdU,(zp true [41,59] [32] 0 1 (by decide)),XdU,XdU⟩,⟨(R (R (R XdV u16 16) u28 28) u30 30),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R XdV u16 16) u28 28) u30 30),(R (R (R XdV u16 16) u28 28) u30 30)⟩,⟨XlM,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),XlM,XlM⟩,Xrs⟩⟩,⟨⟨⟨XlN,(zb 48 5 (by decide)),XlN,XlN⟩,⟨Xaz,(zp true [7,38,55] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XdW,(zp true [31,38,41] [] 0 0 (by decide)),XdW,XdW⟩,⟨XdX,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),XdX,XdX⟩⟩,⟨⟨(R XdY u87 87),(zp true [14,26] [32] 0 0 (by decide)),(R XdY u87 87),(R XdY u87 87)⟩,⟨XlO,(zp true [14,31,62] [] 0 0 (by decide)),XlO,XlO⟩,⟨XdZ,(R (R (R Xrt u30 30) u64 64) u128 128),XdZ,XdZ⟩,bk43.2.2.2.1.1⟩,⟨⟨(R u43 (R u12 Xea 12) 43),(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),(R u43 (R u12 Xea 12) 43),(R u43 (R u12 Xea 12) 43)⟩,⟨XlP,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),XlP,XlP⟩,⟨XlQ,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),XlQ,XlQ⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R Xeb u26 26),(zp true [55,62] [32] 0 0 (by decide)),(R Xeb u26 26),(R Xeb u26 26)⟩,⟨XlR,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),XlR,XlR⟩,⟨(R Xec u100 100),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),(R Xec u100 100),(R Xec u100 100)⟩,Xru⟩⟩,⟨⟨⟨(R Xed u76 76),(zb 57 2 (by decide)),(R Xed u76 76),(R Xed u76 76)⟩,⟨XlS,(zp true [14,19,26] [] 0 0 (by decide)),XlS,XlS⟩,⟨(R u102 Xee 102),(zp true [31,59,61] [] 0 0 (by decide)),(R u102 Xee 102),(R u102 Xee 102)⟩,⟨Xef,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Xef,Xef⟩⟩,⟨⟨Xeg,(zp true [19,41] [32] 0 1 (by decide)),Xeg,Xeg⟩,⟨(R u90 XlT 90),(zp true [14,59,62] [] 0 0 (by decide)),(R u90 XlT 90),(R u90 XlT 90)⟩,⟨Xeh,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xeh,Xeh⟩,(R (R (R Xrv u28 28) u44 44) u64 64)⟩,⟨⟨(R u45 (R u14 XlU 14) 45),(zp true [26,62] [32] 0 1 (by decide)),(R u45 (R u14 XlU 14) 45),(R u45 (R u14 XlU 14) 45)⟩,⟨XlV,(zp true [21,38,59] [] 0 0 (by decide)),XlV,XlV⟩,⟨Xei,(R (R (R Xrw u30 30) u64 64) u128 128),Xei,Xei⟩,Xrx⟩,⟨⟨XlW,(R (R Xry u23 23) u87 87),XlW,XlW⟩,⟨Xej,(zp true [26,28,61] [] 0 0 (by decide)),Xej,Xej⟩,⟨Xek,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xek,Xek⟩,Xel⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xem,Xrz,Xem,Xem⟩,⟨(R XaA u87 87),(zp true [7,19,47] [] 0 0 (by decide)),(R XaA u87 87),(R XaA u87 87)⟩,⟨(R u36 Xen 36),(zp true [26,31,59] [] 0 0 (by decide)),(R u36 Xen 36),(R u36 Xen 36)⟩,⟨(R XlX u38 38),(zp false [17,20,53] [] 0 0 (by decide)),(R XlX u38 38),(R XlX u38 38)⟩⟩,⟨⟨(R (R Xeo u76 76) u100 100),XrA,(R (R Xeo u76 76) u100 100),(R (R Xeo u76 76) u100 100)⟩,⟨XaB,(zp true [14,19,55] [] 0 0 (by decide)),XaB,XaB⟩,⟨(R u102 Xep 102),(zp true [38,41,61] [] 0 0 (by decide)),(R u102 Xep 102),(R u102 Xep 102)⟩,⟨Xeq,(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xeq,Xeq⟩⟩,⟨⟨(R Xer u16 16),(zp true [19,55] [16] 1 0 (by decide)),(R Xer u16 16),(R Xer u16 16)⟩,⟨(R u92 (R u90 Xes 90) 92),(R (R XrB u23 23) u87 87),(R u92 (R u90 Xes 90) 92),(R u92 (R u90 Xes 90) 92)⟩,⟨XlY,XrC,XlY,XlY⟩,(R u92 XrD 92)⟩,⟨⟨Xet,(zp true [28,41] [32] 0 1 (by decide)),Xet,Xet⟩,⟨Xeu,(zp true [21,41,62] [] 0 0 (by decide)),Xeu,Xeu⟩,⟨Xev,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Xev,Xev⟩,XrE⟩⟩,⟨⟨⟨(R u65 Xew 65),(zb 41 0 (by decide)),(R u65 Xew 65),(R u65 Xew 65)⟩,⟨(R u92 XaC 92),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u92 XaC 92),(R u92 XaC 92)⟩,⟨(R u102 Xex 102),(zp true [26,59,61] [] 0 0 (by decide)),(R u102 Xex 102),(R u102 Xex 102)⟩,⟨(R u102 XlZ 102),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R u102 XlZ 102),(R u102 XlZ 102)⟩⟩,⟨⟨Xey,XrF,Xey,Xey⟩,⟨XaD,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),XaD,XaD⟩,⟨Xma,(zp true [47,55,62] [] 0 0 (by decide)),Xma,Xma⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨Xmb,(zp true [21,59] [32] 0 0 (by decide)),Xmb,Xmb⟩,⟨(R u92 Xez 92),(zp true [19,28,41] [] 0 0 (by decide)),(R u92 Xez 92),(R u92 Xez 92)⟩,⟨(R u45 XeA 45),(R (R XrG u64 64) u128 128),(R u45 XeA 45),(R u45 XeA 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨XeB,(zp true [31,41] [32] 0 0 (by decide)),XeB,XeB⟩,⟨XeC,(R (R XrI u23 23) u87 87),XeC,XeC⟩,⟨XeD,(zp false [9,33,57] [] 0 0 (by decide)),XeD,XeD⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨XeE,XrJ,XeE,XeE⟩,⟨XaE,(zp true [7,28,47] [] 0 0 (by decide)),XaE,XaE⟩,⟨XeF,(zp true [28,41,62] [] 0 0 (by decide)),XeF,XeF⟩,⟨XeG,(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),XeG,XeG⟩⟩,⟨⟨Xmc,(zp true [7,47] [16] 1 0 (by decide)),Xmc,Xmc⟩,⟨Xmd,(zp true [14,28,31] [] 0 0 (by decide)),Xmd,Xmd⟩,⟨XeH,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),XeH,XeH⟩,(R u90 XrK 90)⟩,⟨⟨(R u14 (R u12 Xme 12) 14),(R (R (zp true [22,47] [16] 0 0 (by decide)) u23 23) u87 87),(R u14 (R u12 Xme 12) 14),(R u14 (R u12 Xme 12) 14)⟩,⟨XeI,(zp true [19,47,61] [] 0 0 (by decide)),XeI,XeI⟩,⟨XeJ,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),XeJ,XeJ⟩,(R XrL u128 128)⟩,⟨⟨(R XeK u78 78),(zp true [47,55] [32] 0 1 (by decide)),(R XeK u78 78),(R XeK u78 78)⟩,⟨(R (R (R (R XeL u16 16) u28 28) u30 30) u64 64),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R (R XeL u16 16) u28 28) u30 30) u64 64),(R (R (R (R XeL u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u36 XeM 36),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u36 XeM 36),(R u36 XeM 36)⟩,XrM⟩⟩,⟨⟨⟨Xmf,XrN,Xmf,Xmf⟩,⟨XaF,XrO,XaF,XaF⟩,⟨(R u36 XeN 36),(zp true [31,38,62] [] 0 0 (by decide)),(R u36 XeN 36),(R u36 XeN 36)⟩,⟨XeO,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),XeO,XeO⟩⟩,⟨⟨(R Xmg u87 87),(zp true [14,47] [16] 1 0 (by decide)),(R Xmg u87 87),(R Xmg u87 87)⟩,⟨Xmh,(zp true [14,41,55] [] 0 0 (by decide)),Xmh,Xmh⟩,⟨XeP,(R (R (zp false [54,63] [40] 0 0 (by decide)) u64 64) u128 128),XeP,XeP⟩,bk107.2.2.2.2.1.2⟩,⟨⟨XeQ,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),XeQ,XeQ⟩,⟨Xmi,(zp true [21,26,28] [] 0 0 (by decide)),Xmi,Xmi⟩,⟨XeR,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),XeR,XeR⟩,XrQ⟩,⟨⟨(R u90 Xmj 90),(zp true [7,14,21] [] 0 0 (by decide)),(R u90 Xmj 90),(R u90 Xmj 90)⟩,⟨(R u113 Xmk 113),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),(R u113 Xmk 113),(R u113 Xmk 113)⟩,⟨Xml,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xml,Xml⟩,XrR⟩⟩⟩,⟨⟨⟨⟨XeS,XrS,XeS,XeS⟩,⟨XaG,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),XaG,XaG⟩,⟨(R (R u36 XeT 36) u44 44),(zp true [26,38,47] [] 0 0 (by decide)),(R (R u36 XeT 36) u44 44),(R (R u36 XeT 36) u44 44)⟩,⟨Xmm,(zp false [17,23,53] [] 0 0 (by decide)),Xmm,Xmm⟩⟩,⟨⟨XeU,Xmn,XeU,XeU⟩,⟨XaH,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),XaH,XaH⟩,⟨(R XeV u100 100),(zp true [38,59,61] [] 0 0 (by decide)),(R XeV u100 100),(R XeV u100 100)⟩,⟨Xmo,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xmo,Xmo⟩⟩,⟨⟨Xmp,(zp true [19,61] [32] 0 1 (by decide)),Xmp,Xmp⟩,⟨(R u90 Xmq 90),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Xmq 90),(R u90 Xmq 90)⟩,⟨XeW,(zp false [3,23,30] [] 0 0 (by decide)),XeW,XeW⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R (R (R u14 Xmr 14) u16 16) u30 30),(zp true [28,55] [16] 1 0 (by decide)),(R (R (R u14 Xmr 14) u16 16) u30 30),(R (R (R u14 Xmr 14) u16 16) u30 30)⟩,⟨XeX,(zp true [21,47,62] [] 0 0 (by decide)),XeX,XeX⟩,⟨XeY,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),XeY,XeY⟩,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨XeZ,XrU,XeZ,XeZ⟩,⟨(R u92 Xms 92),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xms 92),(R u92 Xms 92)⟩,⟨(R u102 Xfa 102),(zp true [28,31,41] [] 0 0 (by decide)),(R u102 Xfa 102),(R u102 Xfa 102)⟩,⟨Xmt,(zp false [20,23,53] [] 0 0 (by decide)),Xmt,Xmt⟩⟩,⟨⟨(R u14 Xmu 14),(zp true [59] [16,32] 0 1 (by decide)),(R u14 Xmu 14),(R u14 Xmu 14)⟩,⟨(R XaI u23 23),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XaI u23 23),(R XaI u23 23)⟩,⟨Xmv,(zp true [55,59,61] [] 0 0 (by decide)),Xmv,Xmv⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨Xfb,(R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87),Xfb,Xfb⟩,⟨Xfc,(zp true [19,28,61] [] 0 0 (by decide)),Xfc,Xfc⟩,⟨(R u109 Xfd 109),(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),(R u109 Xfd 109),(R u109 Xfd 109)⟩,XrV⟩,⟨⟨Xmw,(zp true [31,55] [32] 0 0 (by decide)),Xmw,Xmw⟩,⟨Xfe,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),Xfe,Xfe⟩,⟨Xff,(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xff,Xff⟩,XrW⟩⟩,⟨⟨⟨Xfg,XrX,Xfg,Xfg⟩,⟨Xmx,(zp true [7,28,62] [] 0 0 (by decide)),Xmx,Xmx⟩,⟨Xfh,(zp true [28,47,62] [] 0 0 (by decide)),Xfh,Xfh⟩,⟨(R Xfi u87 87),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),(R Xfi u87 87),(R Xfi u87 87)⟩⟩,⟨⟨Xfj,(zp true [7,61] [32] 0 1 (by decide)),Xfj,Xfj⟩,⟨(R XaJ u87 87),(zp true [14,28,61] [] 0 0 (by decide)),(R XaJ u87 87),(R XaJ u87 87)⟩,⟨Xmy,(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),Xmy,Xmy⟩,(R u90 XrY 90)⟩,⟨⟨(R u90 Xmz 90),(R (R (zp true [22,55] [16] 0 0 (by decide)) u23 23) u87 87),(R u90 Xmz 90),(R u90 Xmz 90)⟩,⟨(R XmA u30 30),(zp true [19,59,62] [] 0 0 (by decide)),(R XmA u30 30),(R XmA u30 30)⟩,⟨Xfk,(R (R XrZ u64 64) u128 128),Xfk,Xfk⟩,(zs 62 (by decide))⟩,⟨⟨(R u49 XmB 49),(zp true [47,61] [32] 0 1 (by decide)),(R u49 XmB 49),(R u49 XmB 49)⟩,⟨(R u92 XmC 92),(R (R (zp true [22,38,55] [] 0 0 (by decide)) u23 23) u87 87),(R u92 XmC 92),(R u92 XmC 92)⟩,⟨XmD,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),XmD,XmD⟩,Xsa⟩⟩,⟨⟨⟨(R u12 XmE 12),Xsb,(R u12 XmE 12),(R u12 XmE 12)⟩,⟨XaK,Xsc,XaK,XaK⟩,⟨XmF,(zp true [31,41,61] [] 0 0 (by decide)),XmF,XmF⟩,⟨XmG,(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),XmG,XmG⟩⟩,⟨⟨Xfl,(zp true [14,61] [16] 1 0 (by decide)),Xfl,Xfl⟩,⟨(R u90 XmH 90),(zp true [14,47,55] [] 0 0 (by decide)),(R u90 XmH 90),(R u90 XmH 90)⟩,⟨Xfm,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Xfm,Xfm⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R (R (R u12 Xfn 12) u16 16) u28 28) u44 44),(zp true [26,31] [32] 0 1 (by decide)),(R (R (R (R u12 Xfn 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Xfn 12) u16 16) u28 28) u44 44)⟩,⟨XmI,(zp true [21,26,61] [] 0 0 (by decide)),XmI,XmI⟩,⟨(R u113 Xfo 113),(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),(R u113 Xfo 113),(R u113 Xfo 113)⟩,(zb 0 3 (by decide))⟩,⟨⟨(R u90 XmJ 90),(zp true [7,14,31] [] 0 0 (by decide)),(R u90 XmJ 90),(R u90 XmJ 90)⟩,⟨(R u102 XmK 102),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),(R u102 XmK 102),(R u102 XmK 102)⟩,⟨Xfp,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Xfp,Xfp⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XmL,Xse,XmL,XmL⟩,⟨XaL,(zp true [7,21,55] [] 0 0 (by decide)),XaL,XaL⟩,⟨(R (R u36 Xfq 36) u44 44),(zp true [26,41,55] [] 0 0 (by decide)),(R (R u36 Xfq 36) u44 44),(R (R u36 Xfq 36) u44 44)⟩,⟨(R u102 XmM 102),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R u102 XmM 102),(R u102 XmM 102)⟩⟩,⟨⟨Xfr,Xsf,Xfr,Xfr⟩,⟨XmN,(zp true [14,21,41] [] 0 0 (by decide)),XmN,XmN⟩,⟨(R u109 XmO 109),(zp true [41,47,62] [] 0 0 (by decide)),(R u109 XmO 109),(R u109 XmO 109)⟩,bk49.2.2.2.1.1⟩,⟨⟨Xfs,(zp true [21,28] [16] 1 0 (by decide)),Xfs,Xfs⟩,⟨Xft,(zp true [19,26,28] [] 0 0 (by decide)),Xft,Xft⟩,⟨(R u45 (R u14 XmP 14) 45),(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),(R u45 (R u14 XmP 14) 45),(R u45 (R u14 XmP 14) 45)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R (R u14 XmQ 14) u30 30),(zp true [28,59] [32] 0 1 (by decide)),(R (R u14 XmQ 14) u30 30),(R (R u14 XmQ 14) u30 30)⟩,⟨XmR,(zp true [21,59,61] [] 0 0 (by decide)),XmR,XmR⟩,⟨XmS,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),XmS,XmS⟩,Xsh⟩⟩,⟨⟨⟨Xfu,(zb 42 3 (by decide)),Xfu,Xfu⟩,⟨XaM,(zp true [7,26,47] [] 0 0 (by decide)),XaM,XaM⟩,⟨(R u102 Xfv 102),(zp true [28,31,61] [] 0 0 (by decide)),(R u102 Xfv 102),(R u102 Xfv 102)⟩,⟨XmT,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),XmT,XmT⟩⟩,⟨⟨XmU,(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87),XmU,XmU⟩,⟨(R XmV u23 23),(zp true [14,26,28] [] 0 0 (by decide)),(R XmV u23 23),(R XmV u23 23)⟩,⟨XmW,(zp false [3,30] [40] 0 0 (by decide)),XmW,XmW⟩,(R u90 Xsi 90)⟩,⟨⟨XmX,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),XmX,XmX⟩,⟨(R u92 XmY 92),(zp true [19,31,59] [] 0 0 (by decide)),(R u92 XmY 92),(R u92 XmY 92)⟩,⟨Xfw,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Xfw,Xfw⟩,(R (R Xsj u30 30) u64 64)⟩,⟨⟨Xfx,(zp true [31,62] [32] 0 1 (by decide)),Xfx,Xfx⟩,⟨(R XmZ u87 87),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),(R XmZ u87 87),(R XmZ u87 87)⟩,⟨Xfy,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Xfy,Xfy⟩,Xsk⟩⟩,⟨⟨⟨Xfz,(zb 48 2 (by decide)),Xfz,Xfz⟩,⟨XaN,(zp true [7,31,59] [] 0 0 (by decide)),XaN,XaN⟩,⟨XfA,(zp true [28,59,61] [] 0 0 (by decide)),XfA,XfA⟩,⟨XfB,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),XfB,XfB⟩⟩,⟨⟨XfC,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),XfC,XfC⟩,⟨(R XaO u87 87),(zp true [14,31,55] [] 0 0 (by decide)),(R XaO u87 87),(R XaO u87 87)⟩,⟨(R u107 XfD 107),(R (zp false [29,30] [40] 1 0 (by decide)) u30 30),(R u107 XfD 107),(R u107 XfD 107)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u43 (R u12 Xna 12) 43),(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),(R u43 (R u12 Xna 12) 43),(R u43 (R u12 Xna 12) 43)⟩,⟨Xnb,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87),Xnb,Xnb⟩,⟨XfE,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),XfE,XfE⟩,(R Xsm u64 64)⟩,⟨⟨(R u113 Xnc 113),(zp true [55,59] [32] 0 1 (by decide)),(R u113 Xnc 113),(R u113 Xnc 113)⟩,⟨Xnd,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87),Xnd,Xnd⟩,⟨XfF,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),XfF,XfF⟩,Xsn⟩⟩,⟨⟨⟨(R u36 (R u12 XfG 12) 36),Xso,(R u36 (R u12 XfG 12) 36),(R u36 (R u12 XfG 12) 36)⟩,⟨XaP,(zp true [7,59,62] [] 0 0 (by decide)),XaP,XaP⟩,⟨(R u36 XfH 36),(zp true [31,55,59] [] 0 0 (by decide)),(R u36 XfH 36),(R u36 XfH 36)⟩,⟨XfI,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),XfI,XfI⟩⟩,⟨⟨XfJ,(zp true [19,26] [32] 0 1 (by decide)),XfJ,XfJ⟩,⟨(R u92 (R u90 XfK 90) 92),(zp true [14,55,61] [] 0 0 (by decide)),(R u92 (R u90 XfK 90) 92),(R u92 (R u90 XfK 90) 92)⟩,⟨XfL,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),XfL,XfL⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨XfM,(zp true [26,55] [32] 0 1 (by decide)),XfM,XfM⟩,⟨Xne,(zp true [21,28,55] [] 0 0 (by decide)),Xne,Xne⟩,⟨XfN,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),XfN,XfN⟩,Xel⟩,⟨⟨(R XaQ u23 23),(zp true [7,14,59] [] 0 0 (by decide)),(R XaQ u23 23),(R XaQ u23 23)⟩,⟨(R u43 (R u36 XfO 36) 43),(zp true [26,28,47] [] 0 0 (by decide)),(R u43 (R u36 XfO 36) 43),(R u43 (R u36 XfO 36) 43)⟩,⟨XfP,(R (R (R Xsp u16 16) u64 64) u128 128),XfP,XfP⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xnf,Xsq,Xnf,Xnf⟩,⟨XaR,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u87 87),XaR,XaR⟩,⟨(R u109 (R u102 XfQ 102) 109),(zp true [26,47,59] [] 0 0 (by decide)),(R u109 (R u102 XfQ 102) 109),(R u109 (R u102 XfQ 102) 109)⟩,⟨(R u102 XfR 102),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u102 XfR 102),(R u102 XfR 102)⟩⟩,⟨⟨Xng,(zb 61 5 (by decide)),Xng,Xng⟩,⟨XaS,(zp true [14,21,61] [] 0 0 (by decide)),XaS,XaS⟩,⟨XfS,(zp true [41,59,61] [] 0 0 (by decide)),XfS,XfS⟩,Xsr⟩,⟨⟨XfT,(zp true [21,47] [16] 1 0 (by decide)),XfT,XfT⟩,⟨(R Xnh u28 28),(zp true [19,26,59] [] 0 0 (by decide)),(R Xnh u28 28),(R Xnh u28 28)⟩,⟨XfU,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),XfU,XfU⟩,bk109.2.2.2.1.1⟩,⟨⟨(R XfV u16 16),(zp true [28,62] [32] 0 1 (by decide)),(R XfV u16 16),(R XfV u16 16)⟩,⟨XfW,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),XfW,XfW⟩,⟨XfX,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),XfX,XfX⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨XfY,(zb 44 2 (by decide)),XfY,XfY⟩,⟨(R u92 XaT 92),(zp true [7,26,62] [] 0 0 (by decide)),(R u92 XaT 92),(R u92 XaT 92)⟩,⟨(R u102 XfZ 102),(zp true [28,38,61] [] 0 0 (by decide)),(R u102 XfZ 102),(R u102 XfZ 102)⟩,⟨Xga,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xga,Xga⟩⟩,⟨⟨(R Xgb u78 78),(zp true [7,31] [16] 0 0 (by decide)),(R Xgb u78 78),(R Xgb u78 78)⟩,⟨XaU,(zp true [14,26,47] [] 0 0 (by decide)),XaU,XaU⟩,⟨(R (R u43 Xgc 43) u44 44),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R (R u43 Xgc 43) u44 44),(R (R u43 Xgc 43) u44 44)⟩,Xst⟩,⟨⟨Xni,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Xni,Xni⟩,⟨(R u92 (R u90 Xgd 90) 92),(zp true [19,41,59] [] 0 0 (by decide)),(R u92 (R u90 Xgd 90) 92),(R u92 (R u90 Xgd 90) 92)⟩,⟨(R (R (R Xge u16 16) u44 44) u64 64),(zp false [5,17,23] [] 0 0 (by decide)),(R (R (R Xge u16 16) u44 44) u64 64),(R (R (R Xge u16 16) u44 44) u64 64)⟩,Xsu⟩,⟨⟨Xgf,(zp true [41,61] [32] 0 1 (by decide)),Xgf,Xgf⟩,⟨(R (R (R Xgg u28 28) u30 30) u64 64),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Xgg u28 28) u30 30) u64 64),(R (R (R Xgg u28 28) u30 30) u64 64)⟩,⟨(R u36 Xnj 36),(R (R (R Xsv u16 16) u64 64) u128 128),(R u36 Xnj 36),(R u36 Xnj 36)⟩,Xsw⟩⟩,⟨⟨⟨Xgh,(zb 51 0 (by decide)),Xgh,Xgh⟩,⟨XaV,(zp true [7,38,59] [] 0 0 (by decide)),XaV,XaV⟩,⟨Xgi,(zp true [31,38,47] [] 0 0 (by decide)),Xgi,Xgi⟩,⟨Xgj,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xgj,Xgj⟩⟩,⟨⟨Xnk,(zp true [14,26] [32] 0 1 (by decide)),Xnk,Xnk⟩,⟨Xnl,(zp true [14,38,41] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨(R (R Xnm u76 76) u100 100),(R (R (R Xsx u30 30) u64 64) u128 128),(R (R Xnm u76 76) u100 100),(R (R Xnm u76 76) u100 100)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Xnn,(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),Xnn,Xnn⟩,⟨Xno,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),Xno,Xno⟩,⟨Xgk,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xgk,Xgk⟩,(R Xsz u128 128)⟩,⟨⟨(R Xnp u26 26),(zp true [55,62] [32] 0 1 (by decide)),(R Xnp u26 26),(R Xnp u26 26)⟩,⟨(R u49 Xnq 49),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87),(R u49 Xnq 49),(R u49 Xnq 49)⟩,⟨(R Xgl u100 100),(R (R XsA u16 16) u30 30),(R Xgl u100 100),(R Xgl u100 100)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨(R (R Xgm u76 76) u100 100),XcY,(R (R Xgm u76 76) u100 100),(R (R Xgm u76 76) u100 100)⟩,⟨XaW,(zp true [14,19,28] [] 0 0 (by decide)),XaW,XaW⟩,⟨(R u102 Xgn 102),(zp true [31,59,62] [] 0 0 (by decide)),(R u102 Xgn 102),(R u102 Xgn 102)⟩,⟨Xgo,(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Xgo,Xgo⟩⟩,⟨⟨(R Xnr u16 16),(zp true [19,47] [16] 0 0 (by decide)),(R Xnr u16 16),(R Xnr u16 16)⟩,⟨(R u90 Xgp 90),(zp true [14,61,62] [] 0 0 (by decide)),(R u90 Xgp 90),(R u90 Xgp 90)⟩,⟨Xns,XsB,Xns,Xns⟩,(R (R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28) u44 44)⟩,⟨⟨(R u45 (R u14 Xnt 14) 45),(zp true [28,31] [16] 0 0 (by decide)),(R u45 (R u14 Xnt 14) 45),(R u45 (R u14 Xnt 14) 45)⟩,⟨(R u90 Xgq 90),(zp true [21,38,62] [] 0 0 (by decide)),(R u90 Xgq 90),(R u90 Xgq 90)⟩,⟨Xnu,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xnu,Xnu⟩,XsC⟩,⟨⟨(R XaX u87 87),(zp true [7,19,26] [] 0 0 (by decide)),(R XaX u87 87),(R XaX u87 87)⟩,⟨Xnv,(zp true [26,28,62] [] 0 0 (by decide)),Xnv,Xnv⟩,⟨Xnw,XsD,Xnw,Xnw⟩,XsE⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xgr 1),XsF,(R u1 Xgr 1),(R u1 Xgr 1)⟩,⟨XaY,XsG,XaY,XaY⟩,⟨(R u36 Xgs 36),(zp true [26,31,61] [] 0 0 (by decide)),(R u36 Xgs 36),(R u36 Xgs 36)⟩,⟨(R Xgt u38 38),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xgt u38 38),(R Xgt u38 38)⟩⟩,⟨⟨Xgu,XsH,Xgu,Xgu⟩,⟨XaZ,(zp true [14,19,59] [] 0 0 (by decide)),XaZ,XaZ⟩,⟨(R u102 Xgv 102),(zp true [38,55,59] [] 0 0 (by decide)),(R u102 Xgv 102),(R u102 Xgv 102)⟩,⟨Xgw,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xgw,Xgw⟩⟩,⟨⟨Xgx,(zp true [19,55] [32] 0 0 (by decide)),Xgx,Xgx⟩,⟨(R u92 (R u90 Xgy 90) 92),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 Xgy 90) 92),(R u92 (R u90 Xgy 90) 92)⟩,⟨Xgz,XsI,Xgz,Xgz⟩,(R u92 XsJ 92)⟩,⟨⟨XgA,(zp true [28,47] [16] 1 0 (by decide)),XgA,XgA⟩,⟨XgB,(zp true [21,47,55] [] 0 0 (by decide)),XgB,XgB⟩,⟨XgC,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),XgC,XgC⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨XgD,XsK,XgD,XgD⟩,⟨Xba,(R (R XsL u23 23) u87 87),Xba,Xba⟩,⟨(R u102 XgE 102),(zp true [26,59,62] [] 0 0 (by decide)),(R u102 XgE 102),(R u102 XgE 102)⟩,⟨(R u102 XgF 102),(R (R (R XsM u30 30) u64 64) u128 128),(R u102 XgF 102),(R u102 XgF 102)⟩⟩,⟨⟨(R u14 Xnx 14),XsN,(R u14 Xnx 14),(R u14 Xnx 14)⟩,⟨Xbb,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xbb,Xbb⟩,⟨XgG,(zp true [47,59,61] [] 0 0 (by decide)),XgG,XgG⟩,XsO⟩,⟨⟨XgH,(zp true [21,59] [32] 0 1 (by decide)),XgH,XgH⟩,⟨(R u92 Xny 92),(zp true [19,28,47] [] 0 0 (by decide)),(R u92 Xny 92),(R u92 Xny 92)⟩,⟨(R u45 XgI 45),(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 XgI 45),(R u45 XgI 45)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Xnz,(zp true [31,41] [32] 0 1 (by decide)),Xnz,Xnz⟩,⟨XgJ,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u87 87),XgJ,XgJ⟩,⟨XgK,(zp false [9,39,51] [] 0 0 (by decide)),XgK,XgK⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨XgL,XsQ,XgL,XgL⟩,⟨XnA,(zp true [7,28,55] [] 0 0 (by decide)),XnA,XnA⟩,⟨XnB,(zp true [28,47,55] [] 0 0 (by decide)),XnB,XnB⟩,⟨XgM,(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),XgM,XgM⟩⟩,⟨⟨XnC,(zp true [7,55] [32] 0 1 (by decide)),XnC,XnC⟩,⟨XnD,(zp true [14,28,47] [] 0 0 (by decide)),XnD,XnD⟩,⟨XgN,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),XgN,XgN⟩,(R u90 XsR 90)⟩,⟨⟨(R u14 XnE 14),(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),(R u14 XnE 14),(R u14 XnE 14)⟩,⟨XgO,(zp true [19,47,62] [] 0 0 (by decide)),XgO,XgO⟩,⟨(R XgP u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R XgP u128 128),(R XgP u128 128)⟩,(R XsS u128 128)⟩,⟨⟨(R XnF u76 76),(zp true [47,59] [32] 0 1 (by decide)),(R XnF u76 76),(R XnF u76 76)⟩,⟨(R u92 XnG 92),(R (R XsT u23 23) u87 87),(R u92 XnG 92),(R u92 XnG 92)⟩,⟨XgQ,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),XgQ,XgQ⟩,XsU⟩⟩,⟨⟨⟨XgR,XsV,XgR,XgR⟩,⟨Xbc,(zp true [7,47,59] [] 0 0 (by decide)),Xbc,Xbc⟩,⟨(R u36 XgS 36),(zp true [31,41,47] [] 0 0 (by decide)),(R u36 XgS 36),(R u36 XgS 36)⟩,⟨XgT,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),XgT,XgT⟩⟩,⟨⟨XgU,(zp true [14,47] [32] 0 1 (by decide)),XgU,XgU⟩,⟨(R u90 Xbd 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Xbd 90),(R u90 Xbd 90)⟩,⟨XnH,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),XnH,XnH⟩,bk107.2.2.2.1.2.2⟩,⟨⟨XgV,(zp true [26,28] [16] 1 0 (by decide)),XgV,XgV⟩,⟨XnI,(zp true [21,26,38] [] 0 0 (by decide)),XnI,XnI⟩,⟨XnJ,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),XnJ,XnJ⟩,XsW⟩,⟨⟨(R u90 XnK 90),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),(R u90 XnK 90),(R u90 XnK 90)⟩,⟨(R u113 XnL 113),(R (R (zp true [22,55,61] [] 0 0 (by decide)) u23 23) u87 87),(R u113 XnL 113),(R u113 XnL 113)⟩,⟨XgW,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),XgW,XgW⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XnM,XsX,XnM,XnM⟩,⟨Xbe,(zp true [7,21,26] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨(R (R u36 XgX 36) u44 44),(zp true [26,38,55] [] 0 0 (by decide)),(R (R u36 XgX 36) u44 44),(R (R u36 XgX 36) u44 44)⟩,⟨(R u102 XgY 102),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R u102 XgY 102),(R u102 XgY 102)⟩⟩,⟨⟨XnN,XsY,XnN,XnN⟩,⟨XnO,(zp true [14,21,26] [] 0 0 (by decide)),XnO,XnO⟩,⟨(R u45 XgZ 45),(zp true [38,59,62] [] 0 0 (by decide)),(R u45 XgZ 45),(R u45 XgZ 45)⟩,⟨(R Xha u128 128),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xha u128 128),(R Xha u128 128)⟩⟩,⟨⟨Xhb,(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),Xhb,Xhb⟩,⟨(R u90 XnP 90),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R u90 XnP 90),(R u90 XnP 90)⟩,⟨Xhc,(zp false [3,23,39] [] 0 0 (by decide)),Xhc,Xhc⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R (R u14 XnQ 14) u16 16),(zp true [28,55] [32] 0 0 (by decide)),(R (R u14 XnQ 14) u16 16),(R (R u14 XnQ 14) u16 16)⟩,⟨XnR,(zp true [21,55,59] [] 0 0 (by decide)),XnR,XnR⟩,⟨Xhd,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Xhd,Xhd⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Xhe,(zb 41 5 (by decide)),Xhe,Xhe⟩,⟨Xbf,(zp true [7,26,28] [] 0 0 (by decide)),Xbf,Xbf⟩,⟨(R u102 Xhf 102),(zp true [28,31,47] [] 0 0 (by decide)),(R u102 Xhf 102),(R u102 Xhf 102)⟩,⟨XnS,(R (R XsZ u64 64) u128 128),XnS,XnS⟩⟩,⟨⟨(R XnT u38 38),(R (R (zp true [7,22] [16] 0 0 (by decide)) u23 23) u87 87),(R XnT u38 38),(R XnT u38 38)⟩,⟨(R Xbg u23 23),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R Xbg u23 23),(R Xbg u23 23)⟩,⟨Xhg,(zp true [55,59,62] [] 0 0 (by decide)),Xhg,Xhg⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨XnU,(R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u87 87),XnU,XnU⟩,⟨(R u92 (R u90 Xhh 90) 92),(zp true [19,28,62] [] 0 0 (by decide)),(R u92 (R u90 Xhh 90) 92),(R u92 (R u90 Xhh 90) 92)⟩,⟨(R u109 Xhi 109),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 Xhi 109),(R u109 Xhi 109)⟩,Xta⟩,⟨⟨Xhj,(zp true [31,55] [32] 0 1 (by decide)),Xhj,Xhj⟩,⟨(R XnV u87 87),(R (R (zp true [22,28,41] [] 0 0 (by decide)) u23 23) u87 87),(R XnV u87 87),(R XnV u87 87)⟩,⟨Xhk,(R (R (zp false [9,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xhk,Xhk⟩,Xtb⟩⟩,⟨⟨⟨Xhl,Xtc,Xhl,Xhl⟩,⟨(R XnW u87 87),(zp true [7,31,38] [] 0 0 (by decide)),(R XnW u87 87),(R XnW u87 87)⟩,⟨Xhm,(zp true [28,55,59] [] 0 0 (by decide)),Xhm,Xhm⟩,⟨(R Xhn u87 87),(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),(R Xhn u87 87),(R Xhn u87 87)⟩⟩,⟨⟨Xho,(zp true [7,62] [32] 0 1 (by decide)),Xho,Xho⟩,⟨(R XnX u87 87),(zp true [14,28,62] [] 0 0 (by decide)),(R XnX u87 87),(R XnX u87 87)⟩,⟨Xhp,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),Xhp,Xhp⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u90 Xhq 90),(R (R (zp true [22,55] [32] 0 0 (by decide)) u23 23) u87 87),(R u90 Xhq 90),(R u90 Xhq 90)⟩,⟨XnY,(zp true [19,61,62] [] 0 0 (by decide)),XnY,XnY⟩,⟨Xhr,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),Xhr,Xhr⟩,(R Xtd u64 64)⟩,⟨⟨(R u49 XnZ 49),(zp true [47,62] [16] 0 0 (by decide)),(R u49 XnZ 49),(R u49 XnZ 49)⟩,⟨(R u92 Xoa 92),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xoa 92),(R u92 Xoa 92)⟩,⟨Xhs,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Xhs,Xhs⟩,Xte⟩⟩,⟨⟨⟨(R u12 Xob 12),Xtf,(R u12 Xob 12),(R u12 Xob 12)⟩,⟨Xbh,(zp true [7,55,61] [] 0 0 (by decide)),Xbh,Xbh⟩,⟨Xht,(zp true [31,41,62] [] 0 0 (by decide)),Xht,Xht⟩,⟨(R Xhu u64 64),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),(R Xhu u64 64),(R Xhu u64 64)⟩⟩,⟨⟨Xhv,(zp true [14,61] [32] 0 1 (by decide)),Xhv,Xhv⟩,⟨(R u90 Xhw 90),(zp true [14,47,61] [] 0 0 (by decide)),(R u90 Xhw 90),(R u90 Xhw 90)⟩,⟨Xhx,(zp false [3,9,54] [] 0 0 (by decide)),Xhx,Xhx⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R (R u12 Xoc 12) u28 28) u44 44),(zp true [26,41] [32] 0 1 (by decide)),(R (R (R u12 Xoc 12) u28 28) u44 44),(R (R (R u12 Xoc 12) u28 28) u44 44)⟩,⟨Xod,(zp true [21,26,62] [] 0 0 (by decide)),Xod,Xod⟩,⟨Xhy,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Xhy,Xhy⟩,(zc 3 (by decide))⟩,⟨⟨Xbi,(zp true [7,14,38] [] 0 0 (by decide)),Xbi,Xbi⟩,⟨(R u102 Xhz 102),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u87 87),(R u102 Xhz 102),(R u102 Xhz 102)⟩,⟨XhA,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XhA,XhA⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xoe,Xth,Xoe,Xoe⟩,⟨Xbj,(zp true [7,21,59] [] 0 0 (by decide)),Xbj,Xbj⟩,⟨XhB,(zp true [26,41,59] [] 0 0 (by decide)),XhB,XhB⟩,⟨Xof,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),Xof,Xof⟩⟩,⟨⟨Xog,Xti,Xog,Xog⟩,⟨Xbk,(zp true [14,21,47] [] 0 0 (by decide)),Xbk,Xbk⟩,⟨(R u109 XhC 109),(zp true [41,55,59] [] 0 0 (by decide)),(R u109 XhC 109),(R u109 XhC 109)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨XhD,(zp true [21,28] [32] 0 1 (by decide)),XhD,XhD⟩,⟨XhE,(zp true [19,26,31] [] 0 0 (by decide)),XhE,XhE⟩,⟨(R u45 (R u14 Xoh 14) 45),(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),(R u45 (R u14 Xoh 14) 45),(R u45 (R u14 Xoh 14) 45)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R (R (R u14 Xoi 14) u16 16) u30 30),(zp true [28,61] [32] 0 1 (by decide)),(R (R (R u14 Xoi 14) u16 16) u30 30),(R (R (R u14 Xoi 14) u16 16) u30 30)⟩,⟨(R Xoj u23 23),(zp true [21,59,62] [] 0 0 (by decide)),(R Xoj u23 23),(R Xoj u23 23)⟩,⟨XhF,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),XhF,XhF⟩,Xtk⟩⟩,⟨⟨⟨XhG,Xtl,XhG,XhG⟩,⟨(R u92 Xbl 92),(zp true [7,26,55] [] 0 0 (by decide)),(R u92 Xbl 92),(R u92 Xbl 92)⟩,⟨(R u102 XhH 102),(zp true [28,31,62] [] 0 0 (by decide)),(R u102 XhH 102),(R u102 XhH 102)⟩,⟨Xok,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Xok,Xok⟩⟩,⟨⟨(R u102 Xol 102),(zp true [7,26] [32] 0 1 (by decide)),(R u102 Xol 102),(R u102 Xol 102)⟩,⟨Xom,(zp true [14,26,31] [] 0 0 (by decide)),Xom,Xom⟩,⟨XhI,(zp false [3,51] [40] 0 0 (by decide)),XhI,XhI⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨XhJ,(R (R (zp true [22,31] [16] 0 0 (by decide)) u23 23) u87 87),XhJ,XhJ⟩,⟨(R u92 Xon 92),(zp true [19,31,62] [] 0 0 (by decide)),(R u92 Xon 92),(R u92 Xon 92)⟩,⟨(R (R XhK u44 44) u64 64),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R (R XhK u44 44) u64 64),(R (R XhK u44 44) u64 64)⟩,(R (R Xtm u30 30) u64 64)⟩,⟨⟨XhL,(zp true [41,47] [32] 0 1 (by decide)),XhL,XhL⟩,⟨(R Xoo u87 87),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u87 87),(R Xoo u87 87),(R Xoo u87 87)⟩,⟨Xop,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Xop,Xop⟩,Xtn⟩⟩,⟨⟨⟨XhM,(zb 48 3 (by decide)),XhM,XhM⟩,⟨(R Xbm u87 87),(zp true [7,31,61] [] 0 0 (by decide)),(R Xbm u87 87),(R Xbm u87 87)⟩,⟨Xoq,(zp true [28,59,62] [] 0 0 (by decide)),Xoq,Xoq⟩,⟨XhN,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),XhN,XhN⟩⟩,⟨⟨XhO,(zp true [14,26] [16] 0 0 (by decide)),XhO,XhO⟩,⟨Xbn,(zp true [14,31,59] [] 0 0 (by decide)),Xbn,Xbn⟩,⟨XhP,(R (zp false [29,39] [40] 0 0 (by decide)) u30 30),XhP,XhP⟩,bk43.2.2.2.1.2.2⟩,⟨⟨(R u43 (R u12 XhQ 12) 43),(R (R (zp true [22,59] [32] 0 0 (by decide)) u23 23) u87 87),(R u43 (R u12 XhQ 12) 43),(R u43 (R u12 XhQ 12) 43)⟩,⟨XhR,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),XhR,XhR⟩,⟨XhS,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),XhS,XhS⟩,Xto⟩,⟨⟨(R u113 Xor 113),(zp true [55,61] [32] 0 1 (by decide)),(R u113 Xor 113),(R u113 Xor 113)⟩,⟨(R u92 XhT 92),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),(R u92 XhT 92),(R u92 XhT 92)⟩,⟨(R XhU u100 100),(R (R (R Xtp u16 16) u64 64) u128 128),(R XhU u100 100),(R XhU u100 100)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Xos,Xtq,Xos,Xos⟩,⟨Xbo,(zp true [7,61,62] [] 0 0 (by decide)),Xbo,Xbo⟩,⟨Xot,(zp true [31,55,61] [] 0 0 (by decide)),Xot,Xot⟩,⟨XhV,(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),XhV,XhV⟩⟩,⟨⟨XhW,(zp true [19,28] [16] 1 0 (by decide)),XhW,XhW⟩,⟨(R u92 (R u90 Xou 90) 92),(zp true [14,55,62] [] 0 0 (by decide)),(R u92 (R u90 Xou 90) 92),(R u92 (R u90 Xou 90) 92)⟩,⟨XhX,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),XhX,XhX⟩,Xtr⟩,⟨⟨(R u45 (R u14 Xov 14) 45),(zp true [26,59] [32] 0 1 (by decide)),(R u45 (R u14 Xov 14) 45),(R u45 (R u14 Xov 14) 45)⟩,⟨(R u90 XhY 90),(zp true [21,28,59] [] 0 0 (by decide)),(R u90 XhY 90),(R u90 XhY 90)⟩,⟨XhZ,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),XhZ,XhZ⟩,Xia⟩,⟨⟨(R Xbp u23 23),(zp true [7,14,61] [] 0 0 (by decide)),(R Xbp u23 23),(R Xbp u23 23)⟩,⟨(R u43 (R u36 Xow 36) 43),(zp true [26,28,55] [] 0 0 (by decide)),(R u43 (R u36 Xow 36) 43),(R u43 (R u36 Xow 36) 43)⟩,⟨Xib,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xib,Xib⟩,(zb 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xox,(zb 38 1 (by decide)),Xox,Xox⟩,⟨(R u92 Xbq 92),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xbq 92),(R u92 Xbq 92)⟩,⟨(R u109 (R u102 Xic 102) 109),(zp true [26,47,61] [] 0 0 (by decide)),(R u109 (R u102 Xic 102) 109),(R u109 (R u102 Xic 102) 109)⟩,⟨Xoy,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xoy,Xoy⟩⟩,⟨⟨Xid,Xts,Xid,Xid⟩,⟨Xbr,(zp true [14,21,62] [] 0 0 (by decide)),Xbr,Xbr⟩,⟨(R Xoz u44 44),(zp true [41,59,62] [] 0 0 (by decide)),(R Xoz u44 44),(R Xoz u44 44)⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨Xie,(zp true [21,47] [32] 0 1 (by decide)),Xie,Xie⟩,⟨(R Xif u28 28),(zp true [19,26,61] [] 0 0 (by decide)),(R Xif u28 28),(R Xif u28 28)⟩,⟨(R u109 (R u102 Xig 102) 109),(R (R (R Xtt u30 30) u64 64) u128 128),(R u109 (R u102 Xig 102) 109),(R u109 (R u102 Xig 102) 109)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R Xih u16 16),(zp true [31,38] [16] 1 0 (by decide)),(R Xih u16 16),(R Xih u16 16)⟩,⟨XoA,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),XoA,XoA⟩,⟨Xii,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),Xii,Xii⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨XoB,(zb 44 5 (by decide)),XoB,XoB⟩,⟨(R u92 Xbs 92),(zp true [7,28,31] [] 0 0 (by decide)),(R u92 Xbs 92),(R u92 Xbs 92)⟩,⟨(R u102 XoC 102),(zp true [28,38,62] [] 0 0 (by decide)),(R u102 XoC 102),(R u102 XoC 102)⟩,⟨Xij,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xij,Xij⟩⟩,⟨⟨Xik,(zp true [7,31] [16] 1 0 (by decide)),Xik,Xik⟩,⟨XoD,(zp true [14,26,59] [] 0 0 (by decide)),XoD,XoD⟩,⟨Xil,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Xil,Xil⟩,Xtv⟩,⟨⟨XoE,(R (R (zp true [22,41] [16] 0 0 (by decide)) u23 23) u87 87),XoE,XoE⟩,⟨(R u92 (R u90 Xim 90) 92),(zp true [19,41,61] [] 0 0 (by decide)),(R u92 (R u90 Xim 90) 92),(R u92 (R u90 Xim 90) 92)⟩,⟨XoF,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),XoF,XoF⟩,Xtw⟩,⟨⟨(R (R Xin u76 76) u78 78),(zp true [41,62] [16] 0 0 (by decide)),(R (R Xin u76 76) u78 78),(R (R Xin u76 76) u78 78)⟩,⟨(R (R (R (R Xio u16 16) u28 28) u30 30) u64 64),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R (R Xio u16 16) u28 28) u30 30) u64 64),(R (R (R (R Xio u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u36 Xip 36),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u36 Xip 36),(R u36 Xip 36)⟩,Xtx⟩⟩,⟨⟨⟨Xiq,Xty,Xiq,Xiq⟩,⟨Xbt,(zp true [7,38,61] [] 0 0 (by decide)),Xbt,Xbt⟩,⟨Xir,(zp true [31,38,55] [] 0 0 (by decide)),Xir,Xir⟩,⟨Xis,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xis,Xis⟩⟩,⟨⟨(R Xit u87 87),(zp true [14,28] [16] 1 0 (by decide)),(R Xit u87 87),(R Xit u87 87)⟩,⟨(R Xbu u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R Xbu u26 26),(R Xbu u26 26)⟩,⟨Xiu,(R (R (R Xtz u30 30) u64 64) u128 128),Xiu,Xiu⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Xiv,(R (R (zp true [22,62] [16] 0 0 (by decide)) u23 23) u87 87),Xiv,Xiv⟩,⟨XoG,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),XoG,XoG⟩,⟨Xiw,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xiw,Xiw⟩,(R XtA u128 128)⟩,⟨⟨Xbv,(zp true [59,61] [32] 0 1 (by decide)),Xbv,Xbv⟩,⟨(R u49 XoH 49),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),(R u49 XoH 49),(R u49 XoH 49)⟩,⟨Xix,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Xix,Xix⟩,XtB⟩⟩,⟨⟨⟨(R Xiy u100 100),XtC,(R Xiy u100 100),(R Xiy u100 100)⟩,⟨XoI,(zp true [14,19,31] [] 0 0 (by decide)),XoI,XoI⟩,⟨Xiz,(zp true [31,61,62] [] 0 0 (by decide)),Xiz,Xiz⟩,⟨XiA,(R (R (R XtD u30 30) u64 64) u128 128),XiA,XiA⟩⟩,⟨⟨(R XoJ u16 16),(zp true [19,47] [16] 1 0 (by decide)),(R XoJ u16 16),(R XoJ u16 16)⟩,⟨(R u90 XiB 90),(R (R XtE u23 23) u87 87),(R u90 XiB 90),(R u90 XiB 90)⟩,⟨XiC,XtF,XiC,XiC⟩,(R (R (R XtG u28 28) u44 44) u64 64)⟩,⟨⟨XiD,(zp true [28,31] [32] 0 0 (by decide)),XiD,XiD⟩,⟨(R XiE u78 78),(zp true [21,41,47] [] 0 0 (by decide)),(R XiE u78 78),(R XiE u78 78)⟩,⟨XiF,(zp false [6,51,57] [] 0 0 (by decide)),XiF,XiF⟩,XtH⟩,⟨⟨(R Xbw u87 87),(zp true [7,19,28] [] 0 0 (by decide)),(R Xbw u87 87),(R Xbw u87 87)⟩,⟨(R XiG u100 100),(zp true [26,31,41] [] 0 0 (by decide)),(R XiG u100 100),(R XiG u100 100)⟩,⟨XoK,XtI,XoK,XoK⟩,(zb 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨XiH,Xia,XiH,XiH⟩,⟨Xbx,XtJ,Xbx,Xbx⟩,⟨(R u36 XiI 36),(zp true [26,31,62] [] 0 0 (by decide)),(R u36 XiI 36),(R u36 XiI 36)⟩,⟨(R XiJ u38 38),(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),(R XiJ u38 38),(R XiJ u38 38)⟩⟩,⟨⟨XiK,XtK,XiK,XiK⟩,⟨Xby,(zp true [14,19,61] [] 0 0 (by decide)),Xby,Xby⟩,⟨(R u102 XiL 102),(zp true [38,55,61] [] 0 0 (by decide)),(R u102 XiL 102),(R u102 XiL 102)⟩,⟨(R XiM u128 128),(R (R XtL u64 64) u128 128),(R XiM u128 128),(R XiM u128 128)⟩⟩,⟨⟨XiN,(zp true [19,55] [32] 0 1 (by decide)),XiN,XiN⟩,⟨(R u92 (R u90 XiO 90) 92),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 XiO 90) 92),(R u92 (R u90 XiO 90) 92)⟩,⟨(R u109 XiP 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u109 XiP 109),(R u109 XiP 109)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨XiQ,(zp true [28,47] [32] 0 1 (by decide)),XiQ,XiQ⟩,⟨XiR,(zp true [21,47,59] [] 0 0 (by decide)),XiR,XiR⟩,⟨XoL,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),XoL,XoL⟩,XtM⟩⟩,⟨⟨⟨XiS,(zb 41 2 (by decide)),XiS,XiS⟩,⟨Xbz,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),Xbz,Xbz⟩,⟨(R u102 XiT 102),(zp true [26,61,62] [] 0 0 (by decide)),(R u102 XiT 102),(R u102 XiT 102)⟩,⟨XiU,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),XiU,XiU⟩⟩,⟨⟨(R u14 XoM 14),XtN,(R u14 XoM 14),(R u14 XoM 14)⟩,⟨XbA,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),XbA,XbA⟩,⟨XoN,(zp true [47,59,62] [] 0 0 (by decide)),XoN,XoN⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨XoO,(zp true [21,62] [32] 0 1 (by decide)),XoO,XoO⟩,⟨(R u92 XoP 92),(zp true [19,28,55] [] 0 0 (by decide)),(R u92 XoP 92),(R u92 XoP 92)⟩,⟨(R u45 XiV 45),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 XiV 45),(R u45 XiV 45)⟩,bk109.2.2.1.2.1⟩,⟨⟨XoQ,(zp true [31,47] [16] 1 0 (by decide)),XoQ,XoQ⟩,⟨XiW,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),XiW,XiW⟩,⟨XiX,(zp false [9,51,57] [] 0 0 (by decide)),XiX,XiX⟩,XtP⟩⟩,⟨⟨⟨XoR,XtQ,XoR,XoR⟩,⟨(R XbB u23 23),(zp true [7,28,59] [] 0 0 (by decide)),(R XbB u23 23),(R XbB u23 23)⟩,⟨XoS,(zp true [28,47,59] [] 0 0 (by decide)),XoS,XoS⟩,⟨XoT,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),XoT,XoT⟩⟩,⟨⟨(R XiY u23 23),(zp true [7,61] [16] 0 0 (by decide)),(R XiY u23 23),(R XiY u23 23)⟩,⟨XoU,(zp true [14,28,55] [] 0 0 (by decide)),XoU,XoU⟩,⟨XoV,(R (R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64) u128 128),XoV,XoV⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u14 (R u12 XoW 12) 14),(R (R (zp true [22,47] [32] 0 0 (by decide)) u23 23) u87 87),(R u14 (R u12 XoW 12) 14),(R u14 (R u12 XoW 12) 14)⟩,⟨(R XoX u30 30),(zp true [19,55,61] [] 0 0 (by decide)),(R XoX u30 30),(R XoX u30 30)⟩,⟨(R XiZ u128 128),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R XiZ u128 128),(R XiZ u128 128)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R (R Xja u76 76) u78 78),(zp true [47,61] [16] 0 0 (by decide)),(R (R Xja u76 76) u78 78),(R (R Xja u76 76) u78 78)⟩,⟨XoY,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),XoY,XoY⟩,⟨XoZ,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),XoZ,XoZ⟩,XtR⟩⟩,⟨⟨⟨(R u12 Xpa 12),XtS,(R u12 Xpa 12),(R u12 Xpa 12)⟩,⟨XbC,(zp true [7,47,61] [] 0 0 (by decide)),XbC,XbC⟩,⟨(R u36 Xjb 36),(zp true [31,41,55] [] 0 0 (by decide)),(R u36 Xjb 36),(R u36 Xjb 36)⟩,⟨(R Xpb u64 64),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),(R Xpb u64 64),(R Xpb u64 64)⟩⟩,⟨⟨Xjc,(zp true [14,55] [32] 0 1 (by decide)),Xjc,Xjc⟩,⟨(R u90 Xpc 90),(zp true [14,41,61] [] 0 0 (by decide)),(R u90 Xpc 90),(R u90 Xpc 90)⟩,⟨Xpd,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Xpd,Xpd⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R Xpe u76 76),(zp true [26,28] [32] 0 1 (by decide)),(R Xpe u76 76),(R Xpe u76 76)⟩,⟨Xjd,(zp true [21,26,47] [] 0 0 (by decide)),Xjd,Xjd⟩,⟨Xpf,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xpf,Xpf⟩,Xmn⟩,⟨⟨(R u90 Xpg 90),(zp true [7,14,26] [] 0 0 (by decide)),(R u90 Xpg 90),(R u90 Xpg 90)⟩,⟨Xje,(R (R XtT u23 23) u87 87),Xje,Xje⟩,⟨Xjf,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xjf,Xjf⟩,(zb 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xph,(zb 35 1 (by decide)),Xph,Xph⟩,⟨XbD,(zp true [7,21,28] [] 0 0 (by decide)),XbD,XbD⟩,⟨(R (R u36 Xpi 36) u44 44),(zp true [26,38,62] [] 0 0 (by decide)),(R (R u36 Xpi 36) u44 44),(R (R u36 Xpi 36) u44 44)⟩,⟨Xpj,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),Xpj,Xpj⟩⟩,⟨⟨Xjg,XtU,Xjg,Xjg⟩,⟨XbE,(zp true [14,21,28] [] 0 0 (by decide)),XbE,XbE⟩,⟨(R u45 Xpk 45),(zp true [41,47,59] [] 0 0 (by decide)),(R u45 Xpk 45),(R u45 Xpk 45)⟩,⟨(R Xjh u128 128),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xjh u128 128),(R Xjh u128 128)⟩⟩,⟨⟨Xji,(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),Xji,Xji⟩,⟨(R u90 Xpl 90),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Xpl 90),(R u90 Xpl 90)⟩,⟨(R u45 (R u14 Xpm 14) 45),XtV,(R u45 (R u14 Xpm 14) 45),(R u45 (R u14 Xpm 14) 45)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R (R (R u14 Xpn 14) u16 16) u30 30),(zp true [28,55] [32] 0 1 (by decide)),(R (R (R u14 Xpn 14) u16 16) u30 30),(R (R (R u14 Xpn 14) u16 16) u30 30)⟩,⟨Xjj,(zp true [21,55,61] [] 0 0 (by decide)),Xjj,Xjj⟩,⟨Xjk,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Xjk,Xjk⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Xjl,XtX,Xjl,Xjl⟩,⟨(R u92 XbF 92),(zp true [7,26,31] [] 0 0 (by decide)),(R u92 XbF 92),(R u92 XbF 92)⟩,⟨(R u102 Xjm 102),(zp true [28,31,55] [] 0 0 (by decide)),(R u102 Xjm 102),(R u102 Xjm 102)⟩,⟨Xpo,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Xpo,Xpo⟩⟩,⟨⟨Xpp,(R (R (zp true [7,22] [16] 1 0 (by decide)) u23 23) u87 87),Xpp,Xpp⟩,⟨(R XbG u23 23),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R XbG u23 23),(R XbG u23 23)⟩,⟨Xpq,(zp true [55,61,62] [] 0 0 (by decide)),Xpq,Xpq⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨Xpr,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),Xpr,Xpr⟩,⟨(R u92 (R u90 Xjn 90) 92),(zp true [19,31,47] [] 0 0 (by decide)),(R u92 (R u90 Xjn 90) 92),(R u92 (R u90 Xjn 90) 92)⟩,⟨(R u109 Xjo 109),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u109 Xjo 109),(R u109 Xjo 109)⟩,(R XtY u64 64)⟩,⟨⟨Xjp,(zp true [31,59] [32] 0 1 (by decide)),Xjp,Xjp⟩,⟨(R Xps u87 87),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87),(R Xps u87 87),(R Xps u87 87)⟩,⟨Xjq,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Xjq,Xjq⟩,XtZ⟩⟩,⟨⟨⟨Xjr,Xua,Xjr,Xjr⟩,⟨(R XbH u87 87),(zp true [7,31,47] [] 0 0 (by decide)),(R XbH u87 87),(R XbH u87 87)⟩,⟨Xjs,(zp true [28,55,61] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨(R Xjt u87 87),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),(R Xjt u87 87),(R Xjt u87 87)⟩⟩,⟨⟨Xju,(zp true [14,19] [16] 1 0 (by decide)),Xju,Xju⟩,⟨(R XbI u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R XbI u87 87),(R XbI u87 87)⟩,⟨Xpt,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),Xpt,Xpt⟩,Xub⟩,⟨⟨(R (R Xpu u76 76) u78 78),(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),(R (R Xpu u76 76) u78 78),(R (R Xpu u76 76) u78 78)⟩,⟨Xjv,(R (R Xuc u23 23) u87 87),Xjv,Xjv⟩,⟨(R u49 Xjw 49),(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),(R u49 Xjw 49),(R u49 Xjw 49)⟩,(R Xud u64 64)⟩,⟨⟨(R u49 Xpv 49),(zp true [47,62] [32] 0 0 (by decide)),(R u49 Xpv 49),(R u49 Xpv 49)⟩,⟨(R u92 Xjx 92),(R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87),(R u92 Xjx 92),(R u92 Xjx 92)⟩,⟨Xpw,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Xpw,Xpw⟩,Xue⟩⟩,⟨⟨⟨(R u36 (R u12 Xjy 12) 36),Xuf,(R u36 (R u12 Xjy 12) 36),(R u36 (R u12 Xjy 12) 36)⟩,⟨Xpx,(zp true [7,55,62] [] 0 0 (by decide)),Xpx,Xpx⟩,⟨(R u36 Xjz 36),(zp true [31,47,55] [] 0 0 (by decide)),(R u36 Xjz 36),(R u36 Xjz 36)⟩,⟨(R XjA u64 64),(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),(R XjA u64 64),(R XjA u64 64)⟩⟩,⟨⟨Xpy,(zp true [14,62] [32] 0 1 (by decide)),Xpy,Xpy⟩,⟨Xpz,(zp true [14,47,62] [] 0 0 (by decide)),Xpz,Xpz⟩,⟨(R u45 XjB 45),(R (R (zp false [3,9,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 XjB 45),(R u45 XjB 45)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R (R (R u12 XjC 12) u16 16) u28 28) u44 44),(zp true [26,47] [16] 1 0 (by decide)),(R (R (R (R u12 XjC 12) u16 16) u28 28) u44 44),(R (R (R (R u12 XjC 12) u16 16) u28 28) u44 44)⟩,⟨(R u90 XjD 90),(zp true [21,28,41] [] 0 0 (by decide)),(R u90 XjD 90),(R u90 XjD 90)⟩,⟨XpA,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),XpA,XpA⟩,(zb 0 4 (by decide))⟩,⟨⟨XpB,(zp true [7,14,47] [] 0 0 (by decide)),XpB,XpB⟩,⟨(R u102 XpC 102),(zp true [26,28,31] [] 0 0 (by decide)),(R u102 XpC 102),(R u102 XpC 102)⟩,⟨XjE,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XjE,XjE⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XpD,(zb 36 4 (by decide)),XpD,XpD⟩,⟨XbJ,(zp true [7,21,61] [] 0 0 (by decide)),XbJ,XbJ⟩,⟨XpE,(zp true [26,41,61] [] 0 0 (by decide)),XpE,XpE⟩,⟨(R u102 XjF 102),(R (R (R Xuh u30 30) u64 64) u128 128),(R u102 XjF 102),(R u102 XjF 102)⟩⟩,⟨⟨XjG,(zb 61 3 (by decide)),XjG,XjG⟩,⟨XbK,(zp true [14,21,55] [] 0 0 (by decide)),XbK,XbK⟩,⟨(R u109 XpF 109),(zp true [41,55,61] [] 0 0 (by decide)),(R u109 XpF 109),(R u109 XpF 109)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨XjH,(zp true [21,41] [16] 1 0 (by decide)),XjH,XjH⟩,⟨XjI,(zp true [19,26,41] [] 0 0 (by decide)),XjI,XjI⟩,⟨XjJ,(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),XjJ,XjJ⟩,bk109.2.2.2.1.2.2⟩,⟨⟨XjK,(zp true [28,62] [16] 0 0 (by decide)),XjK,XjK⟩,⟨(R XpG u23 23),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),(R XpG u23 23),(R XpG u23 23)⟩,⟨XjL,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),XjL,XjL⟩,Xuj⟩⟩,⟨⟨⟨XjM,Xuk,XjM,XjM⟩,⟨(R u92 XbL 92),(zp true [7,26,59] [] 0 0 (by decide)),(R u92 XbL 92),(R u92 XbL 92)⟩,⟨(R u102 XjN 102),(zp true [28,38,41] [] 0 0 (by decide)),(R u102 XjN 102),(R u102 XjN 102)⟩,⟨(R XjO u23 23),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),(R XjO u23 23),(R XjO u23 23)⟩⟩,⟨⟨(R u102 XjP 102),(zp true [7,28] [16] 1 0 (by decide)),(R u102 XjP 102),(R u102 XjP 102)⟩,⟨XpH,(zp true [14,26,38] [] 0 0 (by decide)),XpH,XpH⟩,⟨XjQ,(R (R (zp false [3,63] [40] 0 0 (by decide)) u64 64) u128 128),XjQ,XjQ⟩,(R u90 Xul 90)⟩,⟨⟨XpI,(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),XpI,XpI⟩,⟨(R u92 XpJ 92),(zp true [19,41,47] [] 0 0 (by decide)),(R u92 XpJ 92),(R u92 XpJ 92)⟩,⟨(R (R XjR u16 16) u44 44),(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R XjR u16 16) u44 44),(R (R XjR u16 16) u44 44)⟩,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩,⟨⟨XjS,(zp true [41,55] [32] 0 1 (by decide)),XjS,XjS⟩,⟨XjT,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u87 87),XjT,XjT⟩,⟨(R u36 XpK 36),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u36 XpK 36),(R u36 XpK 36)⟩,Xum⟩⟩,⟨⟨⟨XjU,(zb 48 4 (by decide)),XjU,XjU⟩,⟨XbM,(zp true [7,31,62] [] 0 0 (by decide)),XbM,XbM⟩,⟨XjV,(zp true [28,61,62] [] 0 0 (by decide)),XjV,XjV⟩,⟨XjW,(R (R Xun u64 64) u128 128),XjW,XjW⟩⟩,⟨⟨XjX,(zp true [14,26] [16] 1 0 (by decide)),XjX,XjX⟩,⟨XpL,(zp true [14,31,61] [] 0 0 (by decide)),XpL,XpL⟩,⟨XjY,(R (zp false [29,39] [46] 0 1 (by decide)) u30 30),XjY,XjY⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u43 (R u12 XpM 12) 43),(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R u43 (R u12 XpM 12) 43),(R u43 (R u12 XpM 12) 43)⟩,⟨XjZ,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),XjZ,XjZ⟩,⟨XpN,(R (R (R Xup u30 30) u64 64) u128 128),XpN,XpN⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R u113 XpO 113),(zp true [55,62] [16] 0 0 (by decide)),(R u113 XpO 113),(R u113 XpO 113)⟩,⟨(R XpP u128 128),(R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u87 87),(R XpP u128 128),(R XpP u128 128)⟩,⟨(R Xka u100 100),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),(R Xka u100 100),(R Xka u100 100)⟩,Xuq⟩⟩,⟨⟨⟨XpQ,(zb 57 0 (by decide)),XpQ,XpQ⟩,⟨XbN,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),XbN,XbN⟩,⟨(R u102 Xkb 102),(zp true [31,55,62] [] 0 0 (by decide)),(R u102 Xkb 102),(R u102 Xkb 102)⟩,⟨Xkc,(R (R (R Xur u30 30) u64 64) u128 128),Xkc,Xkc⟩⟩,⟨⟨Xkd,(zp true [19,28] [32] 0 1 (by decide)),Xkd,Xkd⟩,⟨(R u92 (R u90 Xke 90) 92),(zp true [14,59,61] [] 0 0 (by decide)),(R u92 (R u90 Xke 90) 92),(R u92 (R u90 Xke 90) 92)⟩,⟨Xkf,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xkf,Xkf⟩,(R (R Xus u44 44) u64 64)⟩,⟨⟨(R u45 (R u14 XpR 14) 45),(zp true [26,61] [32] 0 1 (by decide)),(R u45 (R u14 XpR 14) 45),(R u45 (R u14 XpR 14) 45)⟩,⟨(R u90 Xkg 90),(zp true [21,28,62] [] 0 0 (by decide)),(R u90 Xkg 90),(R u90 Xkg 90)⟩,⟨Xkh,(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),Xkh,Xkh⟩,Xut⟩,⟨⟨XbO,(zp true [7,14,62] [] 0 0 (by decide)),XbO,XbO⟩,⟨Xki,(zp true [26,28,59] [] 0 0 (by decide)),Xki,Xki⟩,⟨Xkj,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xkj,Xkj⟩,(zb 30 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨XpS,Xuu,XpS,XpS⟩,⟨XbP,(R (R Xuv u23 23) u87 87),XbP,XbP⟩,⟨(R u109 (R u102 Xkk 102) 109),(zp true [26,47,62] [] 0 0 (by decide)),(R u109 (R u102 Xkk 102) 109),(R u109 (R u102 Xkk 102) 109)⟩,⟨(R u102 Xkl 102),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),(R u102 Xkl 102),(R u102 Xkl 102)⟩⟩,⟨⟨Xkm,Xuw,Xkm,Xkm⟩,⟨XbQ,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),XbQ,XbQ⟩,⟨(R XpT u44 44),(zp true [41,61,62] [] 0 0 (by decide)),(R XpT u44 44),(R XpT u44 44)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨XpU,(zp true [21,59] [16] 0 0 (by decide)),XpU,XpU⟩,⟨(R u92 XpV 92),(zp true [19,26,62] [] 0 0 (by decide)),(R u92 XpV 92),(R u92 XpV 92)⟩,⟨Xkn,(zp false [3,30,51] [] 0 0 (by decide)),Xkn,Xkn⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Xko u16 16),(zp true [31,41] [16] 0 0 (by decide)),(R Xko u16 16),(R Xko u16 16)⟩,⟨XpW,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),XpW,XpW⟩,⟨Xkp,(R (R (R Xuy u30 30) u64 64) u128 128),Xkp,Xkp⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Xkq,XpX,Xkq,Xkq⟩,⟨XbR,(zp true [7,28,38] [] 0 0 (by decide)),XbR,XbR⟩,⟨(R u102 Xkr 102),(zp true [28,41,55] [] 0 0 (by decide)),(R u102 Xkr 102),(R u102 Xkr 102)⟩,⟨Xks,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xks,Xks⟩⟩,⟨⟨XpY,(zp true [7,31] [32] 0 0 (by decide)),XpY,XpY⟩,⟨XpZ,(zp true [14,26,61] [] 0 0 (by decide)),XpZ,XpZ⟩,⟨Xqa,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Xqa,Xqa⟩,(R u90 Xuz 90)⟩,⟨⟨Xqb,(R (R (zp true [22,41] [32] 0 0 (by decide)) u23 23) u87 87),Xqb,Xqb⟩,⟨(R u92 Xqc 92),(zp true [19,47,55] [] 0 0 (by decide)),(R u92 Xqc 92),(R u92 Xqc 92)⟩,⟨Xkt,(zp false [5,17,53] [] 0 0 (by decide)),Xkt,Xkt⟩,(R XuA u128 128)⟩,⟨⟨(R (R Xqd u76 76) u78 78),(zp true [41,62] [32] 0 0 (by decide)),(R (R Xqd u76 76) u78 78),(R (R Xqd u76 76) u78 78)⟩,⟨(R (R (R Xku u16 16) u30 30) u64 64),(R (R XuB u23 23) u87 87),(R (R (R Xku u16 16) u30 30) u64 64),(R (R (R Xku u16 16) u30 30) u64 64)⟩,⟨Xqe,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Xqe,Xqe⟩,XuC⟩⟩,⟨⟨⟨Xkv,(zb 51 5 (by decide)),Xkv,Xkv⟩,⟨XbS,(zp true [7,38,62] [] 0 0 (by decide)),XbS,XbS⟩,⟨Xkw,(zp true [31,38,59] [] 0 0 (by decide)),Xkw,Xkw⟩,⟨Xkx,(R (R (R XuD u30 30) u64 64) u128 128),Xkx,Xkx⟩⟩,⟨⟨(R Xky u87 87),(zp true [14,31] [16] 1 0 (by decide)),(R Xky u87 87),(R Xky u87 87)⟩,⟨(R Xqf u26 26),(zp true [14,38,61] [] 0 0 (by decide)),(R Xqf u26 26),(R Xqf u26 26)⟩,⟨Xkz,(R (R (R XuE u30 30) u64 64) u128 128),Xkz,Xkz⟩,bk43.2.2.2.2.2.1⟩,⟨⟨XkA,(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),XkA,XkA⟩,⟨Xqg,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u87 87),Xqg,Xqg⟩,⟨Xqh,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xqh,Xqh⟩,(R XuG u128 128)⟩,⟨⟨(R XbT u26 26),(zp true [61,62] [32] 0 1 (by decide)),(R XbT u26 26),(R XbT u26 26)⟩,⟨(R u49 Xqi 49),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u87 87),(R u49 Xqi 49),(R u49 Xqi 49)⟩,⟨Xqj,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),Xqj,Xqj⟩,XuH⟩⟩,⟨⟨⟨(R (R XkB u76 76) u100 100),XuI,(R (R XkB u76 76) u100 100),(R (R XkB u76 76) u100 100)⟩,⟨XbU,(zp true [14,19,41] [] 0 0 (by decide)),XbU,XbU⟩,⟨Xqk,(zp true [38,41,55] [] 0 0 (by decide)),Xqk,Xqk⟩,⟨XkC,(R (R (R XuJ u30 30) u64 64) u128 128),XkC,XkC⟩⟩,⟨⟨(R Xql u16 16),(zp true [19,47] [32] 0 0 (by decide)),(R Xql u16 16),(R Xql u16 16)⟩,⟨(R u92 (R u90 XkD 90) 92),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R u92 (R u90 XkD 90) 92),(R u92 (R u90 XkD 90) 92)⟩,⟨Xqm,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Xqm,Xqm⟩,(R (R (R XuK u28 28) u44 44) u64 64)⟩,⟨⟨XkE,(zp true [28,31] [32] 0 1 (by decide)),XkE,XkE⟩,⟨XkF,(zp true [21,41,55] [] 0 0 (by decide)),XkF,XkF⟩,⟨XkG,(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),XkG,XkG⟩,XuL⟩,⟨⟨(R XbV u87 87),(zp true [7,19,31] [] 0 0 (by decide)),(R XbV u87 87),(R XbV u87 87)⟩,⟨(R u36 XkH 36),(zp true [26,31,47] [] 0 0 (by decide)),(R u36 XkH 36),(R u36 XkH 36)⟩,⟨Xqn,(zp false [17,20,23] [] 0 0 (by decide)),Xqn,Xqn⟩,XuM⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part1) (a:=branch1tab1) (depth:=6) (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1check1) branch1part2 branch1check2)
  · have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [13,22] [16] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u81 := (R (R (R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u33 := (R (R (R (R (zp true [13,22] [32] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have u97 := (R (R (R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u23 23) u78 78) u87 87)
    have good : Claims4 f s13751 := ⟨⟨⟨⟨⟨XbW,(R u90 Xhw 90),(R Xgl u100 100),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (zl 5 0 [4,1,13,21,37] (by decide)) u14 14) u38 38),(R u92 Xjx 92),Xgw,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XkE,(R u102 Xkb 102),(R XqP u128 128),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16)⟩,⟨Xay,(R (R XhK u44 44) u64 64),Xrz,Xay⟩⟩,⟨⟨bk1.1.2.2.2.1.1,(R XdK u28 28),(R Xgt u38 38),(R (R Xuv u23 23) u87 87)⟩,⟨(R Xky u87 87),(R u36 XiI 36),(R u90 XsR 90),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfx,Xhg,Xia,(R (R (R XuD u30 30) u64 64) u128 128)⟩,⟨XbS,XhS,Xrb,XbS⟩⟩,⟨⟨Xfz,XjZ,Xks,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XcD,(R u102 (zu 37 1 [39,45,53] (by decide)) 102),(R (R (R Xrv u28 28) u44 44) u64 64),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16)⟩,⟨(R (R Xbp u17 17) u23 23),Xkz,Xrq,(R (R Xbp u17 17) u23 23)⟩,⟨XaZ,XgC,XtS,XaZ⟩⟩,⟨⟨(zs 4 (by decide)),XcF,Xcw,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R (R (zl 9 0 [8,13,1,25,41] (by decide)) u14 14) u26 26),Xjs,bk109.2.2.2.2.2.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16)⟩,⟨XbJ,Xdh,XtR,XbJ⟩,⟨XbA,XiX,XqI,XbA⟩⟩⟩,⟨⟨⟨XcB,(R u90 Xgp 90),XgW,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xik,(R (R XcZ u33 33) u38 38),(R Xde u128 128),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XiQ,(R u102 Xep 102),(R Xsm u64 64),XtI⟩,⟨(R u92 Xae 92),(R (R (R Xge u16 16) u44 44) u64 64),(zb 33 2 (by decide)),(R u92 Xae 92)⟩⟩,⟨⟨XdO,Xfc,XdH,Xsc⟩,⟨XcV,(R (R u36 Xdc 36) u44 44),Xrg,(R (R XtE u23 23) u87 87)⟩,⟨Xgf,(R (R u43 Xgc 43) u44 44),XsC,(R (R (R Xur u30 30) u64 64) u128 128)⟩,⟨XbC,(R u113 (R (R Xfo u81 81) u97 97) 113),Xqx,XbC⟩⟩,⟨⟨Xiq,(R u90 XcX 90),(R XcS u87 87),(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfs,(R u102 Xdk 102),(R u92 XrD 92),(R (R (R Xtz u30 30) u64 64) u128 128)⟩,⟨(R (R XbV u81 81) u87 87),Xhx,XtZ,(R (R XbV u81 81) u87 87)⟩,⟨XaH,Xjk,(zb 55 0 (by decide)),XaH⟩⟩,⟨⟨XeU,XeC,(R Xhu u64 64),(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xiv,XdW,XqL,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16)⟩,⟨XbP,(R u109 (R u102 Xig 102) 109),Xue,XbP⟩,⟨(R XbG u23 23),Xjq,XqY,(R XbG u23 23)⟩⟩⟩,⟨⟨⟨XgD,(R u92 (R u90 Xes 90) 92),XhA,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfj,Xki,XsO,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XfV u16 16),(R u45 XgZ 45),(R XuG u128 128),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨(R (R XbH u81 81) u87 87),(R XgP u128 128),Xse,(R (R XbH u81 81) u87 87)⟩⟩,⟨⟨XeE,(R u92 (R u90 Xgd 90) 92),XiU,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XfJ,(R u109 (R u102 Xic 102) 109),bk43.2.2.2.2.2.1,(R (R Xrp u23 23) u87 87)⟩,⟨(R (R Xja u76 76) u78 78),XgN,Xqr,(R (R XtL u64 64) u128 128)⟩,⟨Xau,XfN,XqM,Xau⟩⟩,⟨⟨(R u36 (R u12 Xjy 12) 36),(R u90 Xkg 90),(R Xds u87 87),(R (R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xie,(R u102 XdP 102),bk45.2.2.2.1.1,Xqq⟩,⟨Xbx,Xkf,Xum,Xbx⟩,⟨XbK,XjL,Xtq,XbK⟩⟩,⟨⟨XjG,Xfe,XhV,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XgV,Xcv,(R (R Xsj u30 30) u64 64),(R (R (R XqQ u16 16) u64 64) u128 128)⟩,⟨Xbz,(R u45 XgI 45),Xru,Xbz⟩,⟨(R XaJ u87 87),(R u36 XeM 36),Xts,(R XaJ u87 87)⟩⟩⟩,⟨⟨⟨XeZ,Xdg,Xib,(R (R Xry u23 23) u87 87)⟩,⟨XhO,(R u36 (zu 35 0 [34,33,3] (by decide)) 36),Xst,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XcN,XfS,(zb 0 2 (by decide)),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨XbM,Xhr,Xqs,XbM⟩⟩,⟨⟨Xfg,Xjv,(R XdQ u23 23),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R Xca u16 16),(R u102 Xex 102),bk107.2.2.2.2.2.2,(R (R XuB u23 23) u87 87)⟩,⟨(R (R Xai u17 17) u26 26),XhP,(zb 9 4 (by decide)),(R (R Xai u17 17) u26 26)⟩,⟨XaW,XiF,Xty,XaW⟩⟩,⟨⟨(R Xiy u100 100),Xce,XdX,(R (R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xdm,XeF,bk109.2.2.2.1.2.1,(R (R XqZ u64 64) u128 128)⟩,⟨XbD,Xgz,XuC,XbD⟩,⟨XbQ,Xkp,Xqo,XbQ⟩⟩,⟨⟨Xey,(R (R (R (R Xio u16 16) u28 28) u30 30) u64 64),XiA,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XfM,Xht,(R XuA u128 128),(R (R XsA u16 16) u30 30)⟩,⟨Xar,(R u109 Xhi 109),XqW,Xar⟩,⟨Xbn,XfF,XtN,Xbn⟩⟩⟩⟩,⟨⟨⟨⟨Xem,(R u92 (R u90 XdB 90) 92),Xix,(R (R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R (R (zl 5 0 [7,1,13,21,37] (by decide)) u14 14) u38 38),(R u92 Xdw 92),(R XiM u128 128),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xcd,(R u102 Xee 102),(R Xtd u64 64),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16)⟩,⟨(R u92 XaT 92),(R (R XjR u16 16) u44 44),XsF,(R u92 XaT 92)⟩⟩,⟨⟨Xfu,(R Xif u28 28),(R XiJ u38 38),(R (R Xqt u23 23) u87 87)⟩,⟨(R Xcx u87 87),(R u36 XcC 36),(R u90 XqO 90),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XhL,XhI,Xut,(R (R (R XqC u30 30) u64 64) u128 128)⟩,⟨Xag,Xgk,Xtl,Xag⟩⟩,⟨⟨XhM,(zu 28 1 [24,20,60] (by decide)),Xcm,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xhb,(R u102 Xfa 102),(R (R (R XtG u28 28) u44 44) u64 64),(R (R (R XqN u16 16) u64 64) u128 128)⟩,⟨(R XbO u17 17),XeP,XtP,(R XbO u17 17)⟩,⟨Xby,XcG,XqS,Xby⟩⟩,⟨⟨Xgu,XeX,XeO,(R (R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u90 Xhq 90),Xdr,bk109.2.2.2.2.1,(R (R XrZ u64 64) u128 128)⟩,⟨Xaw,XjJ,XqR,Xaw⟩,⟨Xam,XcP,Xmn,Xam⟩⟩⟩,⟨⟨⟨XeS,(R u90 XiB 90),Xjf,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xcn,(R u102 Xhz 102),bk49.2.2.2.1.1,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XcE u78 78),(R u102 Xgv 102),Xto,XqH⟩,⟨XaE,Xkt,XrS,XaE⟩⟩,⟨⟨XfY,(R u92 (R u90 Xhh 90) 92),(R u102 XfR 102),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xfl,(R (R u36 Xfq 36) u44 44),bk43.2.2.2.2.1.2,(R (R XrB u23 23) u87 87)⟩,⟨(R (R Xin u76 76) u78 78),Xil,(zb 5 5 (by decide)),(R (R (R XtD u30 30) u64 64) u128 128)⟩,⟨Xao,(zs 49 (by decide)),XrJ,Xao⟩⟩,⟨⟨Xkv,(R u90 XjD 90),(R Xfi u87 87),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XhD,(R u102 Xfv 102),(R u92 XsJ 92),(R (R (R XuE u30 30) u64 64) u128 128)⟩,⟨(R Xaa u81 81),(R u45 XjB 45),Xre,(R Xaa u81 81)⟩,⟨XbE,Xdi,Xuf,XbE⟩⟩,⟨⟨bk1.2.2.2.1.1,XgJ,(R XjA u64 64),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XkA,Xgi,XrV,(R (R (R Xuy u30 30) u64 64) u128 128)⟩,⟨Xac,Xkn,Xrj,Xac⟩,⟨XaU,Xfy,Xsf,XaU⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u92 (R u90 Xgy 90) 92),XjE,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xho,Xej,Xrc,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R Xih u16 16),(R u109 Xdd 109),(R XqE u128 128),(R (R (R XsM u30 30) u64 64) u128 128)⟩,⟨(R (R Xas u81 81) u87 87),(R XiZ u128 128),Xth,(R (R Xas u81 81) u87 87)⟩⟩,⟨⟨XgL,(R u92 (R u90 Xim 90) 92),XcJ,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XhW,(R u109 (R u102 Xkk 102) 109),bk107.2.2.2.2.1.2,(R (R Xqw u23 23) u87 87)⟩,⟨(R (R Xeb u17 17) u26 26),Xhp,XrE,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨XaP,XhZ,XrX,XaP⟩⟩,⟨⟨(R u36 (R u12 XfG 12) 36),(R u90 Xgq 90),XfB,(R (R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XgH,(R u102 XfZ 102),bk45.2.2.2.2.2.2,XrC⟩,⟨Xaj,Xeh,Xrs,Xaj⟩,⟨Xax,XdN,XcY,Xax⟩⟩,⟨⟨XdI,XjT,Xkc,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (R (R u12 Xfn 12) u16 16) u28 28) u44 44),(R u36 XeN 36),(R (R Xtm u30 30) u64 64),(R (R (R Xri u16 16) u64 64) u128 128)⟩,⟨(R u92 Xal 92),(R u45 XiV 45),XtB,(R u92 Xal 92)⟩,⟨(R XbI u87 87),XgQ,Xuw,(R XbI u87 87)⟩⟩⟩,⟨⟨⟨Xhe,Xft,Xkj,XsG⟩,⟨XjX,(R u36 (zu 35 0 [34,39,3] (by decide)) 36),Xtv,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xhj,(R (zl 41 0 [40,43,45,33,57] (by decide)) u44 44),XcY,(R (R (R Xrf u30 30) u64 64) u128 128)⟩,⟨Xaz,(R u49 (R (R Xjw u17 17) u33 33) 49),XsK,Xaz⟩⟩,⟨⟨Xhl,Xdu,Xga,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R Xer u16 16),(R u102 XgE 102),bk107.2.2.2.2.2.1,(R (R Xqz u23 23) u87 87)⟩,⟨(R Xbi u81 81),XjY,Xsh,(R Xbi u81 81)⟩,⟨XbU,XkG,XqB,XbU⟩⟩,⟨⟨(R (R XkB u76 76) u100 100),Xeu,Xgj,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XhJ,XcR,bk109.2.2.2.1.1,(R (R (R Xtt u30 30) u64 64) u128 128)⟩,⟨Xap,(R u109 XiP 109),XqA,Xap⟩,⟨Xad,Xcj,XrA,Xad⟩⟩,⟨⟨(R (zl 5 0 [4,7,1,13,21] (by decide)) u14 14),(R (R (R Xku u16 16) u30 30) u64 64),XkC,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨bk45.1.1.2.1.1,(R u36 Xjz 36),(R Xqy u128 128),(R (R (R (R XqF u16 16) u30 30) u64 64) u128 128)⟩,⟨XaM,(R u109 Xjo 109),Xel,XaM⟩,⟨(R (R Xbu u17 17) u26 26),(R XhU u100 100),XqK,(R (R Xbu u17 17) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Xgr 1) u17 17) u33 33),(R u92 (R u90 XfK 90) 92),bk49.2.2.1.1.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u102 XjP 102),(R u92 XhT 92),(R Xha u128 128),(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xet,(R u102 Xgn 102),(R Xud u64 64),(R (R (R Xsp u16 16) u64 64) u128 128)⟩,⟨(R u92 Xbs 92),(R (R (R XdT u16 16) u44 44) u64 64),Xia,(R u92 Xbs 92)⟩⟩,⟨⟨XhG,(R u92 Xch 92),(R u102 XgY 102),(R (R XsL u23 23) u87 87)⟩,⟨XgU,(R (R u36 XeT 36) u44 44),(R u90 XrY 90),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XjS,XjQ,Xrx,(R (R (R XqT u30 30) u64 64) u128 128)⟩,⟨XaF,Xiw,Xuk,XaF⟩⟩,⟨⟨XjU,Xcz,XeG,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xji,(R u102 Xhf 102),(R (R (R XuK u28 28) u44 44) u64 64),(R (R (R Xrt u30 30) u64 64) u128 128)⟩,⟨(R (R XaX u81 81) u87 87),XcW,XrW,(R (R XaX u81 81) u87 87)⟩,⟨XuN,XeY,Xsb,XuN⟩⟩,⟨⟨XiK,Xjj,XgT,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u43 (R u12 XhQ 12) 43),XfA,bk109.2.2.1.2.2.1,(R (R (R Xup u30 30) u64 64) u128 128)⟩,⟨XaR,(R u109 (R u102 XdL 102) 109),Xsa,XaR⟩,⟨(R XaI u23 23),Xff,XsY,(R XaI u23 23)⟩⟩⟩,⟨⟨⟨Xdb,(R u92 (R u90 XkD 90) 92),Xda,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XiY u23 23),(R (R XdF u97 97) u100 100),Xrn,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XjK,(R u102 XiL 102),(R Xsz u128 128),(R (R (R Xuh u30 30) u64 64) u128 128)⟩,⟨(R (R XuO u17 17) u23 23),(R Xcq u128 128),XsX,(R (R XuO u17 17) u23 23)⟩⟩,⟨⟨Xkq,(R u92 (R u90 Xjn 90) 92),(R u102 Xkl 102),(R (R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xhv,XhB,bk43.2.2.2.1.2.1,(R (R Xuc u23 23) u87 87)⟩,⟨(R (R Xcr u76 76) u78 78),Xco,XtH,(R (R (R XuJ u30 30) u64 64) u128 128)⟩,⟨XaK,Xhy,XsQ,XaK⟩⟩,⟨⟨Xcu,(R u90 XdD 90),(R Xhn u87 87),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XjH,(R u102 XhH 102),XqJ,XsB⟩,⟨(R (R XaA u81 81) u87 87),XfL,Xsk,(R (R XaA u81 81) u87 87)⟩,⟨Xaq,(zs 50 (by decide)),Xrk,Xaq⟩⟩,⟨⟨Xjg,XiW,(R Xdz u64 64),(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xcy,Xir,Xta,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16)⟩,⟨(R u92 XaC 92),(R u109 (R u102 Xci 102) 109),Xsn,(R u92 XaC 92)⟩,⟨Xaf,(R u36 Xip 36),Xti,Xaf⟩⟩⟩,⟨⟨⟨XiS,(R u92 (R u90 XiO 90) 92),XdG,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xju,(R (R XiG u97 97) u100 100),(R u90 Xsi 90),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R Xko u16 16),(R u109 XhC 109),XrQ,(R (R XsZ u64 64) u128 128)⟩,⟨(R XaN u81 81),XcU,Xsq,(R XaN u81 81)⟩⟩,⟨⟨(zs 2 (by decide)),XeI,Xdl,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xkd,bk109.1.1.2.2.2.2,bk107.2.2.2.1.1,(R (R XrI u23 23) u87 87)⟩,⟨(R Xbv u17 17),Xdt,XtM,(R Xbv u17 17)⟩,⟨Xbo,Xkh,Xtc,Xbo⟩⟩,⟨⟨(R Xed u76 76),(R XiE u78 78),XhN,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XcL,(R u102 Xkr 102),bk45.2.2.2.2.1.2,XsI⟩,⟨XaG,XiC,Xsw,XaG⟩,⟨XaS,XfX,XtC,XaS⟩⟩,⟨⟨Xid,(R (R (R XdV u16 16) u28 28) u30 30),Xef,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (R (R u12 XjC 12) u16 16) u28 28) u44 44),(R u36 XgS 36),Xsu,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16)⟩,⟨Xbf,(R u45 XcM 45),XuH,Xbf⟩,⟨(R Xat u87 87),Xhs,XrF,(R Xat u87 87)⟩⟩⟩,⟨⟨⟨Xjl,XhE,Xek,XtJ⟩,⟨(R XdY u87 87),(R u36 Xen 36),(R u90 Xuz 90),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xjp,XgG,XpX,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨XaV,Xdv,XrU,XaV⟩⟩,⟨⟨Xjr,(zu 28 1 [29,24,60] (by decide)),(zu 54 1 [55,52,38] (by decide)),(R (R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xgx,(R u102 XiT 102),Xtr,(R (R XsT u23 23) u87 87)⟩,⟨(R (R Xav u17 17) u23 23),XdZ,Xtk,(R (R Xav u17 17) u23 23)⟩,⟨Xab,Xcf,XrN,Xab⟩⟩,⟨⟨(R (R XbY u76 76) u100 100),XgB,Xis,(R (R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨XdS,Xfh,bk109.2.2.1.2.2.2,(R (R XrG u64 64) u128 128)⟩,⟨XaL,XeW,XrM,XaL⟩,⟨XaD,XeD,XsH,XaD⟩⟩,⟨⟨(R (R (zl 5 0 [4,7,1,13,37] (by decide)) u14 14) u38 38),(R (R (R Xcs u16 16) u28 28) u64 64),XbZ,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨bk45.1.1.1.2.2.2,(R u36 Xdy 36),(R XrL u128 128),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16)⟩,⟨(R u92 Xbl 92),(R u109 Xdo 109),XsE,(R u92 Xbl 92)⟩,⟨(R (R Xah u17 17) u26 26),(R Xka u100 100),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R (R Xah u17 17) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨XiH,(R u92 (R u90 Xke 90) 92),XcA,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R Xgb u78 78),Xje,(R Xjh u128 128),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XgA,Xiz,(R Xrh u64 64),XsD⟩,⟨XbR,(R (R (zl 47 0 [46,45,39,63,15] (by decide)) u16 16) u64 64),XqG,XbR⟩⟩,⟨⟨XjM,(R u92 Xez 92),(R u102 XjF 102),XrO⟩,⟨Xjc,(R (R u36 XgX 36) u44 44),Xub,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XdU,XdR,(zb 5 2 (by decide)),(R (R (R Xrl u30 30) u64 64) u128 128)⟩,⟨Xbc,XeR,XpX,Xbc⟩⟩,⟨⟨Xgh,Xjd,XgM,(R (R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xdf,(R u102 Xjm 102),(zu 59 1 [57,51,43] (by decide)),(R (R (R Xsx u30 30) u64 64) u128 128)⟩,⟨(R (R Xbw u81 81) u87 87),Xfm,Xtb,(R (R Xbw u81 81) u87 87)⟩,⟨Xak,Xhd,Xtf,Xak⟩⟩,⟨⟨bk1.2.2.1.2.2.1,XfW,(zu 55 0 [51,39,23] (by decide)),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R u43 (R u12 Xea 12) 43),XjV,bk109.2.2.1.2.1,(R (R (R Xrw u30 30) u64 64) u128 128)⟩,⟨(R u92 Xbq 92),XfU,Xte,(R u92 Xbq 92)⟩,⟨(R Xbg u23 23),Xhk,XtU,(R Xbg u23 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xew 65) u81 81) u97 97),(R u92 (R u90 Xcb 90) 92),Xfp,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XcT u23 23),(R u43 (R u36 XfO 36) 43),Xsr,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R XdM u16 16),(R XeV u100 100),(R XtA u128 128),Xqu⟩,⟨(R (R XbB u17 17) u23 23),XeJ,XqX,(R (R XbB u17 17) u23 23)⟩⟩,⟨⟨Xck,(R u92 (R u90 Xdn 90) 92),(R u102 XgF 102),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XdA,(R u109 (R u102 XfQ 102) 109),bk43.2.2.1.2.2.2,(R (R XqD u23 23) u87 87)⟩,⟨(R XeK u78 78),XeH,XuL,(R (R (R Xqp u30 30) u64 64) u128 128)⟩,⟨Xbh,XdE,XtQ,Xbh⟩⟩,⟨⟨XgR,(R u90 XhY 90),(R Xjt u87 87),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XfT,(R u102 XjN 102),bk45.2.2.2.2.1.1,XtF⟩,⟨XaY,XhX,Xtn,XaY⟩,⟨Xbk,XhF,Xso,Xbk⟩⟩,⟨⟨Xfr,XcO,XfI,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XeQ,Xkw,(R XtY u64 64),(R (R (R Xsv u16 16) u64 64) u128 128)⟩,⟨Xba,(R u45 XeA 45),Xuq,Xba⟩,⟨Xan,(R u36 Xct 36),Xrm,Xan⟩⟩⟩,⟨⟨⟨XcH,(R u90 (zu 25 1 [29,17,9] (by decide)) 90),XfP,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XfC,(R u36 XkH 36),(R u90 Xul 90),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XeB,XdJ,XsW,(R (R (R Xrr u30 30) u64 64) u128 128)⟩,⟨(R (R Xbm u81 81) u87 87),Xfk,Xuu,(R (R Xbm u81 81) u87 87)⟩⟩,⟨⟨XcQ,XgO,(R XjO u23 23),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xeg,Xcg,bk107.2.2.1.2.2.2,(R (R Xrd u23 23) u87 87)⟩,⟨(R (R XbT u17 17) u26 26),(R u107 XfD 107),(zb 9 0 (by decide)),(R (R XbT u17 17) u26 26)⟩,⟨XbN,Xei,Xua,XbN⟩⟩,⟨⟨(R (R Xgm u76 76) u100 100),XkF,XjW,(R (R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xfb,Xcl,bk109.2.2.2.1.2.2,XtV⟩,⟨Xbe,Xcc,Xtx,Xbe⟩,⟨Xbr,Xii,XuI,Xbr⟩⟩,⟨⟨Xkm,(R (R (R Xgg u28 28) u30 30) u64 64),Xgo,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨(R (R (R (R u12 XdC 12) u16 16) u28 28) u44 44),(R u36 Xjb 36),Xtw,(R (R (R Xtp u16 16) u64 64) u128 128)⟩,⟨(R u92 XbF 92),(R u109 Xfd 109),XrR,(R u92 XbF 92)⟩,⟨(R XaO u87 87),(R Xdx u100 100),XsN,(R XaO u87 87)⟩⟩⟩,⟨⟨⟨Xdj,XjI,XbX,(zp true [7,21,38] [] 0 0 (by decide))⟩,⟨(R Xit u87 87),(R u36 Xgs 36),(R u90 XrK 90),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨Xdp,XcK,Xel,(R (R Xun u64 64) u128 128)⟩,⟨Xbt,XfE,XtX,Xbt⟩⟩,⟨⟨Xdq,XhR,Xij,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XiN,(R u102 XcI 102),(R (R Xus u44 44) u64 64),(R (R XtT u23 23) u87 87)⟩,⟨(R (R XaQ u17 17) u23 23),Xiu,Xuj,(R (R XaQ u17 17) u23 23)⟩,⟨XaB,Xev,XsV,XaB⟩⟩,⟨⟨(R (R Xeo u76 76) u100 100),XiR,Xkx,(R (R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u87 87)⟩,⟨Xcp,Xhm,bk109.2.2.2.2.2.2,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨Xbj,Xhc,XsU,Xbj⟩,⟨Xbb,XgK,XtK,Xbb⟩⟩,⟨⟨(R (R (zl 5 0 [4,7,13,21,37] (by decide)) u14 14) u38 38),(R (R (R (R XeL u16 16) u28 28) u30 30) u64 64),Xeq,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78)⟩,⟨XiD,(R u36 XfH 36),(R XsS u128 128),(R XqV u16 16)⟩,⟨(R u92 XbL 92),Xfw,XuM,(R u92 XbL 92)⟩,⟨(R u90 Xbd 90),(R Xec u100 100),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R u90 Xbd 90)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p13751 ok13751)
