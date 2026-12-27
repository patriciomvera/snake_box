import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s31412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 139651399532616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 6051198665889813790732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 92918464454789) (lf 102265857007656) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 1008900885134966814) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 139650863153278) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 7010555462912068419604) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 123158188548192) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711688361) (lf 16912810024) (lf 16711688361) (lf 16711688361)) (node (lf 16711950553) (lf 8855365006862502707272) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583272) (lf 91270471270436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159239) (lf 1008908580776837136) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 109963646435400) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 14966718512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 1116994972370796568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405532684431) (lf 136354475212896) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 139651064365182) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766673) (lf 9150404802561591132190) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 1080980471284629588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 134150351650836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844559503) (lf 1144030866671910996) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004372998013082) (lf 1116994973444538408) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 9150666047623862812768) (lf 1810643) (lf 1810643)) (node (lf 17114833147) (lf 7674638259462424887334) (lf 17114833147) (lf 17114833147))) (node (node (lf 14563877013) (lf 8265069165716397735952) (lf 14563877013) (lf 14563877013)) (node (lf 99135754527523827993837576) (lf 1080976072298594380) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 107214867136528) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 1135020365996212248) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 1144016572148334646) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 81373390077966) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774698310208405636) (lf 2064579) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177395601554) (lf 7822320294045380313118) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 1080973874617516104) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 801737501433020464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638256168252833928) (lf 9150296708473952649232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1144019871287689398) (lf 9371864816135868874792) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321741) (lf 14966439950) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 114361021104176) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960965571011592206) (lf 7379409281792660979736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560226109437932765320) (lf 138555109507192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1044923083607834632) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 40134925950983) (lf 1116982327987077144) (lf 40134925950983) (lf 40134925950983)) (node (lf 15637815465) (lf 6715371534432717832222) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595529) (lf 9150539923744552026166) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856929871) (lf 792721505279934484) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124955787) (lf 131953878917232) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388647) (lf 1135039058096816158) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 1008922877649223764) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1044949473497514064) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 1144008873016803344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 42336097181701) (lf 13825835086) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 8781695128555888640080) (lf 3252619) (lf 3252619))) (node (node (lf 106113677910161) (lf 918828892184739864) (lf 106113677910161) (lf 106113677910161)) (node (lf 59928820162629) (lf 16107651184) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 96766150443016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 136353133035596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 738678309214519308) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001391241) (lf 927833893154439208) (lf 92919001391241) (lf 92919001391241)) (node (lf 792728653582860428) (lf 1144008873956327454) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609772716176) (lf 1117002671233892424) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 9002812830075578630164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389090457605750796) (lf 16913031360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 136352328237224) (lf 7600878305864728363048) (lf 136352328237224) (lf 136352328237224)) (node (lf 16711884953) (lf 8855365009061525962828) (lf 16711884953) (lf 16711884953)) (node (lf 1693419988130267224) (lf 96768029491236) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573011789929414664) (lf 1144016569598197776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 131953878990960) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 1071972723750453328) (lf 1876163) (lf 1876163)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 819747502366670982) (lf 918839887301017624) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8781650092566125265038) (lf 139654083887216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 91268860657676) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 1572899) (lf 11476787339) (lf 11476787339)) (node (lf 132503030800529) (lf 918836589168787486) (lf 132503030800529) (lf 132503030800529)) (node (lf 8117540287063797563540) (lf 1117015865373425760) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 855774099891798052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97317584773261) (lf 139654889758846) (lf 97317584773261) (lf 97317584773261)) (node (lf 69823216672799) (lf 918839888374759464) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 1144052858850623584) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 104464745218086) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969714099905612644488) (lf 8855446040869469945872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 110514274869385) (lf 1008919577772163150) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 78074452492296) (lf 7852630117) (lf 7852630117)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 1080971122617221136) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 1135023664531144728) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 954868686333313078) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 1071944681774759950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 107215270101046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417813) (lf 7822338308443889827870) (lf 417813) (lf 417813)) (node (lf 2023641) (lf 927853686309896268) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 1062946279820984368) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 864783497095872528) (lf 12013723795) (lf 12013723795)) (node (lf 1144019321196298398) (lf 9150539916047970631720) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 761933) (lf 950356288330924052) (lf 761933) (lf 761933)) (node (lf 14093884496544902398014) (lf 8781713125362212110384) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282395) (lf 9150296712871999160344) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663051) (lf 12886392886) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455)) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342130965958639626) (lf 7527028273677414498334) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595473) (lf 1135030263614275638) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 1044923084413141012) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927820697673220230) (lf 16912957603) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819292311) (lf 1144052854421438494) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 1080987068757049440) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 1071984265401319528) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 16644407416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1044957720103157796) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 129756331606096) (lf 3514795) (lf 3514795))) (node (node (lf 123705863905425) (lf 1144008873553674264) (lf 123705863905425) (lf 123705863905425)) (node (lf 100344827939109294114947140) (lf 13423345736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 107761266884616) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 9371765728147973521432) (lf 125905692565637) (lf 125905692565637)) (node (lf 100949364644900102929465358) (lf 16913121358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 936836692819181580) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6198790635083801870468) (lf 1409187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062944631225090188) (lf 116558836432926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 1117004870257147980) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 7674728321559367811092) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520417992845) (lf 139651064529022) (lf 88520417992845) (lf 88520417992845)) (node (lf 136352328122520) (lf 9371765736944066543656) (lf 136352328122520) (lf 136352328122520)) (node (lf 761883) (lf 9150593979034708475980) (lf 761883) (lf 761883)) (node (lf 16712114409) (lf 107763145932836) (lf 16712114409) (lf 16712114409))) (node (node (lf 1261056275853246472) (lf 1080969473349779472) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13893165191) (lf 927851485944463432) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 1099008065611399276) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 138551351246872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412365) (lf 105565600006198) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 7674728317161321299980) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 13423370312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961228892078224) (lf 1116994972773449758) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 729159) (lf 1144046259230720112) (lf 729159) (lf 729159)) (node (lf 1085498367650955440) (lf 792724804620124198) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114909770817673) (lf 837753103238496272) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115691372703) (lf 1080969474960392232) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 1004393985495842824) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 134151559610406) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579275) (lf 1135043455203868688) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 1008922876307046484) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 7231790284410349322248) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 878301993096364056) (lf 13355786375) (lf 13355786375)) (node (lf 15637749927) (lf 1135030261601009688) (lf 15637749927) (lf 15637749927)) (node (lf 53331750363153) (lf 138551351492662) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590605) (lf 97866064740366) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 12886425763) (lf 43432789794827) (lf 43432789794827)) (node (lf 958485) (lf 9150512888952648220702) (lf 958485) (lf 958485)) (node (lf 1728663) (lf 138552156880972) (lf 1728663) (lf 1728663)) (node (lf 136905641205973) (lf 855781796473192498) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704425491) (lf 9371702673355143708688) (lf 5704425491) (lf 5704425491)) (node (lf 106115624206496) (lf 9371954888128416448552) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832804045) (lf 14966489108) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 134152364916786) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191075032088930599054) (lf 864783497632743448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893214411) (lf 136351656640566) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 90169080578056) (lf 16577798375) (lf 16577798375)) (lf 3457357))) (node (node (node (lf 79791760605869320014209028) (lf 918841536971112478) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053944578930204834) (lf 9150341752166807830558) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132506252353741) (lf 109964049203272) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 10738630676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 109964250579016) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 12483625000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 138554572800112) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 15839002732) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893331) (lf 136349106503696) (lf 10268893331) (lf 10268893331)) (node (lf 125908377247941) (lf 900819992575541302) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 1004399485067329574) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 134155988795496) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114897932) (lf 15033958496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 127552476479496) (lf 132506789404873) (lf 132506789404873)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 927843788020891672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 136353669906516) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052578913616040) (lf 6125057699778824273932) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793767399558) (lf 112161730093132) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369155862660448272) (lf 837769596852682782) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1744981) (lf 1080977172749746254) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 114359142055956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97316511015049) (lf 954875284275494988) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001528610987) (lf 927843789094633512) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 1135030265627541588) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 9150485859658302554128) (lf 10268893321) (lf 10268893321)) (node (lf 44535120437257) (lf 138551888281672) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 720652915320127496) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1135017067461279768) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434569) (lf 954865387798429750) (lf 62127843434569) (lf 62127843434569)) (node (lf 1639371844329701452) (lf 129751768203276) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 112711552835723) (lf 15033983072) (lf 112711552835723) (lf 112711552835723)) (node (lf 133603213631667) (lf 918839887703670814) (lf 133603213631667) (lf 133603213631667)) (node (lf 679959) (lf 918844288031883336) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 1044926383753330726) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 1134990678644949008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 140200551866551) (lf 7822338313941447966760) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 14966390792) (lf 2056347) (lf 2056347)) (node (lf 1139548161054703836) (lf 107763951239216) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 837756402512576650) (lf 86871619387416) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 119311039013001) (lf 1144037462198173792) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 738678308946083848) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 11208417415) (lf 11208417415)) (node (lf 11342749833) (lf 1135043455740739608) (lf 11342749833) (lf 11342749833)) (node (lf 123709085573325) (lf 9150503894947532996662) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167116) (lf 114358739402766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113809185431691) (lf 112163273785420) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544503578646) (lf 1135023664933797918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 1080977173152399438) (lf 2023623) (lf 2023623)) (node (lf 1135043461982863572) (lf 12751994942) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 696341) (lf 1008900884195442704) (lf 696341) (lf 696341)) (node (lf 1663171) (lf 1523884) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 122609506451536) (lf 794719) (lf 794719)) (node (lf 1148555359906676926) (lf 129755526299716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140077751713934) (lf 9371702677753190219800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893197963) (lf 13691732044) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 8781397851398063046664) (lf 16040911047) (lf 16040911047)) (lf 3490127))) (node (node (node (lf 92919001325703) (lf 138551552622622) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390292621) (lf 102266125402142) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 123158188736608) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796814) (lf 90169885884436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175854089) (lf 113262583898190) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282306713) (lf 116559507521576) (lf 12282306713) (lf 12282306713)) (node (lf 14564368585) (lf 7600977402648716738632) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 864791193677381648) (lf 10671546515) (lf 10671546515)) (node (lf 7822338331541218279556) (lf 1080963977670688822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 14161362986) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375385)) (node (node (lf 1008911880453030032) (lf 123155503644696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 130306155323589) (lf 17047224446) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 720654015100207116) (lf 128108608430249) (lf 128108608430249)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 837769596450029592) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 6124985642184786214924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110510650499205) (lf 107214867333160) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 1080958479173025822) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855378520966094717072) (lf 927851486883987528) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398541) (lf 123158390112352) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711688345) (lf 139649252048936) (lf 16711688345) (lf 16711688345)) (node (lf 15101272217) (lf 8855446071655795523656) (lf 15101272217) (lf 15101272217)) (node (lf 1693419988264583256) (lf 93469494558756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6715326495144419672198) (lf 1080966174814896144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5302198343) (lf 112162669690956) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1099000916571226162) (lf 1892581) (lf 1892581)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 138550948593688) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 16913268832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 6494001588452941152268) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 1135007172259135518) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771093) (lf 1117009268303659092) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507191877809) (lf 747687708834709540) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520417976457) (lf 1080987068958376032) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126002723126591642) (lf 138550948724776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 1135039062526001248) (lf 1810635) (lf 1810635)) (node (lf 16980599027) (lf 8560081975002093977638) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805780617) (lf 8855364976076177129488) (lf 10805780617) (lf 10805780617)) (node (lf 99135754527527676485877768) (lf 1117004869317623884) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 105564056190992) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395977) (lf 900825490804768822) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 738678309348737038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918813498284261508) (lf 17047249022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376418857106) (lf 8855337962174994251806) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777875) (lf 1117002671636545608) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 882802294725836848) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1134993977179881488) (lf 10134659219) (lf 10134659219)) (node (lf 9371810785588751548574) (lf 8265069178910537269288) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794717) (lf 116009215361044) (lf 794717) (lf 794717)) (node (lf 139104597410012) (lf 8707908134668730171440) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10551960982613777399830) (lf 7822131139562495524888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262138234951729288) (lf 1144050656337707128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1098966279136378888) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 1116999920173121560) (lf 40134925950981) (lf 40134925950981)) (node (lf 15637749897) (lf 837761900271173662) (lf 15637749897) (lf 15637749897)) (node (lf 114912858284177) (lf 1135023666544410678) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856897103) (lf 801728704534691860) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124955783) (lf 131954483085424) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282388631) (lf 9372026940224896368670) (lf 12282388631) (lf 12282388631)) (node (lf 6510288981) (lf 1080980471687282772) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 1071971071261786192) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558434312338) (lf 100065222246416) (lf 116558434312338) (lf 116558434312338)) (node (lf 55531042086981) (lf 14228488276) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 1004399484933111844) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 127557308317776) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954577) (lf 954857689203769368) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535388872717) (lf 16644522104) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8560090965708674318344) (lf 1908841) (lf 1908841)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 8264961083723387158552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898083468) (lf 16913104972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 747685508469276684) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187435657) (lf 1008898686447255592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062946280693907620) (lf 100066161770526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 138551888396360) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 97866467393556) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605750792) (lf 139650862661667) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 136352328237208) (lf 8264961092519480180776) (lf 136352328237208) (lf 136352328237208)) (node (lf 9150593986187708924056) (lf 8855392030659290234956) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905775554793) (lf 9002812838871671652388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1261056275853262868) (lf 900825488254631952) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503794375) (lf 136351925502072) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 14966980688) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981128999074) (lf 927847086555775000) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092016033906830) (lf 16913465464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 7674638245168773726220) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 1573027) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607889) (lf 954865386187816990) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406036) (lf 1144037463137697888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 1044925284241702948) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114909770817677) (lf 6198790635077291409424) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115691405495) (lf 927847087629516840) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 1135043461646319728) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 8560226090190170095654) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 9150666003643397701648) (lf 1269787) (lf 1269787)) (node (lf 128107132035271) (lf 1117005968829251662) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 720657313366704136) (lf 7315693637) (lf 7315693637)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 138551552507920) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 9371900836136794882072) (lf 11879653543) (lf 11879653543)) (node (lf 53331750395921) (lf 1008911881861857334) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091597) (lf 10738581518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891648401540) (lf 900827140072210486) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 958515) (lf 9150503881753393463326) (lf 958515) (lf 958515)) (node (lf 1777815) (lf 954875284074168396) (lf 1777815) (lf 1777815)) (node (lf 139104664576213) (lf 1071953479075741744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 7600815242275805528080) (lf 12013756563) (lf 12013756563)) (node (lf 12953575601) (lf 8855446054063609479208) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 950357387842568212) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 134152230699056) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357582479) (lf 1134993977716752408) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302231115) (lf 116560447045686) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 6567779555349635563528) (lf 7047274535) (lf 7047274535)) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 107214867251230) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431499) (lf 7822176178857304195102) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085556937) (lf 9371954895824997842998) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 1062937482922655764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927828394321764490) (lf 16913031354) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282290327) (lf 11544100904) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 138553499058272) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 1099005863165591656) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 2064556) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1099000915631702052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 130855843250256) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 100344237589254090412032012) (lf 13691781196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 774711505958748292) (lf 105565599760408) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100949364644900102929432590) (lf 139651802185806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855486620552901755048) (lf 1044923083876270092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379382255801213173892) (lf 1597612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693858444) (lf 123155906297886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 138552156831820) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 9002893894868871446548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316511015053) (lf 954873085252239432) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015911276715) (lf 105565599891496) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 9372062994310682837068) (lf 680011) (lf 680011)) (node (lf 16712114393) (lf 8560226089090658467876) (lf 16712114393) (lf 16712114393))) (node (node (lf 88520954929301) (lf 1116998270368808976) (lf 88520954929301) (lf 88520954929301)) (node (lf 15503777927) (lf 1008916279237279816) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 15839518828) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1144019868669952024) (lf 1384489) (lf 1384489)) (node (lf 62127843434573) (lf 900822192269885494) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722662989) (lf 107761535320076) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 1080969475564830864) (lf 138550948642846) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974937) (lf 138555109621880) (lf 974937) (lf 974937)) (node (lf 1085497268139327664) (lf 801732003874881574) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114910844559497) (lf 864774701002719248) (lf 114910844559497) (lf 114910844559497)) (node (lf 140200686117047) (lf 1116998271979421736) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 1004399483054063624) (lf 1728667) (lf 1728667)) (node (lf 9372081034555501134010) (lf 7231979457584931782704) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550660251) (lf 9372062961325334003728) (lf 12550660251) (lf 12550660251)) (node (lf 128107668906181) (lf 1080987067414872160) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 107214867202072) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 9150666008041444212760) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843385361) (lf 1144019870683217974) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590573) (lf 104463134605326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794823) (lf 13087801530) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852040213) (lf 8265096195010743402526) (lf 7852040213) (lf 7852040213)) (node (lf 1827015) (lf 1144026468424073292) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 1044932980823097394) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 204821) (lf 11543904272) (lf 204821) (lf 204821)) (node (lf 565315) (lf 1135039058767904808) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 97867272970290) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388927) (lf 127556100358206) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772262603) (lf 16912924726) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6494001586253917896712) (lf 15638257863) (lf 15638257863)) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 954870333990141982) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 1134999475677626398) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085556881) (lf 112163072458828) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 6567779561946705330196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9346855575561) (lf 112163072270412) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953510057) (lf 12886278184) (lf 12953510057) (lf 12953510057)) (node (lf 5973286937) (lf 1144046259633373296) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 1099009161700474990) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671562903) (lf 16912613392) (lf 10671562903) (lf 10671562903)) (node (lf 117111747289221) (lf 918834391085056054) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 1044957720237375526) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 134156257230956) (lf 3375377) (lf 3375377))) (node (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130306155323595) (lf 16107700336) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 129751499767816) (lf 132506789404841) (lf 132506789404841)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 954865385785163800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131405666967695) (lf 16913170516) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 6493992581253686394892) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399556) (lf 112163273670732) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751766697) (lf 864791194616905758) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 1117005969768775758) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 127553281785876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059465) (lf 1008922877850550356) (lf 114908697059465) (lf 114908697059465)) (node (lf 855786745484361882) (lf 954865386858905640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 1135039061720694868) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 129753378816036) (lf 8523833459) (lf 8523833459))) (node (node (lf 88520954912905) (lf 7600977371862391160848) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259970569) (lf 1144024268058640456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 94568939913232) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 7822338305145354944536) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523123217) (lf 1008908583326974006) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 954868684722700318) (lf 133603213598867) (lf 133603213598867)) (node (lf 974919) (lf 927851487286640712) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 1062940782262845478) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638247921714299016) (lf 9371630615761105649680) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 140200551866527) (lf 8265060171711282511912) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 14161117196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105000128748) (lf 8560226095687728234544) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 172045) (lf 6715326495137909162008) (lf 172045) (lf 172045)) (node (lf 128107132035209) (lf 1117024660526923888) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 747685508200841224) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 954852741401444376) (lf 13356032135) (lf 13356032135)) (node (lf 15637749925) (lf 9372062965723380514840) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595533) (lf 9150512902146787754038) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 130851414065166) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365063) (lf 116561320296532) (lf 87420906365063) (lf 87420906365063)) (node (lf 11437512780695877238806) (lf 9150593953745941037086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 1117005970171428942) (lf 1630359) (lf 1630359)) (node (lf 1117027414004498644) (lf 936856485370658884) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117108257235091) (lf 1080958478233501712) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 1573036) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 134154579869812) (lf 778319) (lf 778319)) (node (lf 1148553160883421374) (lf 130855037943876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521357598865) (lf 11543969816) (lf 88521357598865) (lf 88521357598865)) (node (lf 8634004080183119200394) (lf 13825949774) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (lf 3539279))) (node (node (node (lf 110511187370119) (lf 1144021518340046878) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 900814494077878302) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178546321) (lf 131954281758832) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374734) (lf 8560036929110215540756) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 44531361898505) (lf 113262583201859) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711606441) (lf 123156577386536) (lf 16711606441) (lf 16711606441)) (node (lf 16711885013) (lf 8265060189303468556360) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 7674593222366639472676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159251) (lf 7822239221555506102288) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 1116992774689718326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 14966669354) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408153)) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 114912724033677) (lf 112163608428616) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 6493893502061884063756) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 7231790286609372577804) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187370117) (lf 105564391890984) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 1116987276192055326) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855446076609906966672) (lf 1008916280176803912) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 7010564470111323176980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398537) (lf 131954281570416) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711491737) (lf 837769597523771432) (lf 16711491737) (lf 16711491737)) (node (lf 16711885001) (lf 9372062992111659581512) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 7674638258362913259556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 1116994971833925648) (lf 1253401) (lf 1253401)) (node (lf 6912811079) (lf 116560716202068) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1144016570135068696) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 139653010145376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 6567788564747913576460) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 1523875) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833297) (lf 9371765731446508404766) (lf 132503030833297) (lf 132503030833297)) (node (lf 134704470204565) (lf 138552693702740) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 792723705108496420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 97316510998665) (lf 138553499082848) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227823600260169882) (lf 1144016571208810536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 9372026976508780085344) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 96768163708966) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942553) (lf 9150512881256066826256) (lf 14563942553) (lf 14563942553)) (node (lf 99135754527527676485861384) (lf 138552156717132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 107215269789712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 8855392002071987912728) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 918839889314283574) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 792721504877281294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046280383705464964) (lf 102266796531766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273685835922) (lf 9150485867354883948574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827033) (lf 138551888445512) (lf 1827033) (lf 1827033)) (node (lf 8121131093) (lf 936845490254381104) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 92368640737296) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287689374) (lf 8265096200508301541416) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820749) (lf 122606285127700) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 8781695110963702595632) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 8264852997332330070040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769480) (lf 139654889570430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 10738532360) (lf 15369543845) (lf 15369543845)) (lf 3375433))) (node (node (node (lf 22541666230281) (lf 138551552573464) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 864783498035396638) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353743) (lf 9371900852629469298742) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 882793497827508244) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 711647915559436422) (lf 136351925428344) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16577388723) (lf 1135043456143392798) (lf 16577388723) (lf 16577388723)) (node (lf 5973385289) (lf 138552693751892) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 13959954512) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 12483428368) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681079912863791333380) (lf 15033794656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 950357388916310052) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 8781713142954398154832) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 1008900884732313624) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928820162573) (lf 2064570) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 97865662087176) (lf 66528037642313) (lf 66528037642313)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 9150404799263056248856) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929465414) (lf 139651667968076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 792721504743063564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261177481) (lf 1080956280485314600) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 12483543070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 942163) (lf 1008918479200059468) (lf 942163) (lf 942163)) (node (lf 62129856716849) (lf 8560145015501272629268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035389090457605734408) (lf 139650862964862) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 136351657033880) (lf 9150404808059149271080) (lf 136351657033880) (lf 136351657033880)) (node (lf 761931) (lf 9150539935839179931724) (lf 761931) (lf 761931)) (node (lf 16712130805) (lf 97867541135396) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330573011789929414664) (lf 918839886764146704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13490512007) (lf 139650460385406) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1099005866588143720) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 954868684320047128) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 139654620758136) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 8560081960708442816524) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 1572931) (lf 11476885643) (lf 11476885643)) (node (lf 864788446778294416) (lf 1008908581716361246) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9002984002601856041108) (lf 1117024661466447984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 1098968479770247204) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559501) (lf 774702708455309328) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115691405471) (lf 954868685393788968) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 1144052860461236344) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 8781695105466144456742) (lf 17114816699) (lf 17114816699))) (node (node (lf 253979) (lf 1135039057157292048) (lf 253979) (lf 253979)) (node (lf 114912455614601) (lf 138552290934862) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 6051198663690790535176) (lf 7315693605) (lf 7315693605)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 1144021517400522768) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 8855446045267516456984) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843418129) (lf 1080969475899916342) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091565) (lf 7674638246268285353998) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 954870335600754742) (lf 1171471) (lf 1171471)) (node (lf 303125) (lf 1135019266887221278) (lf 303125) (lf 303125)) (node (lf 1728711) (lf 1008918479602712652) (lf 1728711) (lf 1728711)) (node (lf 139104933028069) (lf 1098975076840013872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 8855193839290336739344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575585) (lf 9150593959243499175976) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 1044951121959649300) (lf 15101305037) (lf 15101305037)) (node (lf 14093884494345342271550) (lf 104465550524466) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 105014166282391) (lf 92369177608216) (lf 105014166282391) (lf 105014166282391)) (node (lf 7181279307) (lf 123157516910646) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 79791760605869319544422404) (lf 107215269904414) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 8264898036627138740254) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579145) (lf 1135043457754005558) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 1071944682177413140) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394321764486) (lf 139651064479870) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16577388711) (lf 1116987276863143976) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 1144037463540351072) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 15570567272) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 123154966773776) (lf 3691192343) (lf 3691192343)) (node (lf 125908377215173) (lf 17047060606) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 14161313828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 8781713156148537688168) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454609) (lf 12483493912) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827885064449117683724) (lf 13825998926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487820840) (lf 114358336749576) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102818) (lf 900822190256619544) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131405666967755) (lf 123159530176596) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150634525732254580904) (lf 1098966279404814348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454313395251101828) (lf 12483657891) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 136350046027806) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 1144026468021420108) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 107762072190996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059469) (lf 1080973874818842696) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015911276699) (lf 900822191330361384) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007699) (lf 8855446074954330406990) (lf 1007699) (lf 1007699)) (node (lf 16712016089) (lf 114360215797796) (lf 16712016089) (lf 16712016089))) (node (node (lf 10268893333) (lf 138551351181328) (lf 10268893333) (lf 10268893333)) (node (lf 8486430125394151096454) (lf 1080973873275338824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 15973736558) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523155985) (lf 918836590779400246) (lf 44535523155985) (lf 44535523155985)) (node (lf 1639371844329750628) (lf 114358605185036) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5167521805) (lf 13826023502) (lf 5167521805) (lf 5167521805)) (node (lf 1466419) (lf 1144016570537721886) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 1144050657277231224) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 882796797167697958) (lf 8255348851) (lf 8255348851))) (node (node (lf 114910844690577) (lf 7822104113566684741648) (lf 114910844690577) (lf 114910844690577)) (node (lf 140200686117023) (lf 138551351377960) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 1044957718224109576) (lf 2056395) (lf 2056395)) (node (lf 139105067245805) (lf 8560145030894435418160) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 6198817661073102192664) (lf 12550627475) (lf 12550627475)) (node (lf 128106595131529) (lf 1117015864433901664) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 8781316786604770230280) (lf 16443580645) (lf 16443580645)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 107215269855256) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 1135039057694162968) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 9150485880549023481910) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307497500845) (lf 7674728318260832927758) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593089371192508422) (lf 109964250529864) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 954876383585796174) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618513108) (lf 1098976176351641650) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704458261) (lf 819749699845537808) (lf 5704458261) (lf 5704458261)) (node (lf 1614019) (lf 1135043456814481448) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 116011631378500) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 8707800059272789360708) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843104910) (lf 8855193843688383250456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758980235) (lf 1573050) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 6567788562548890320904) (lf 15638257831) (lf 15638257831)) (lf 3440975))) (node (node (node (lf 92918464454791) (lf 1080971123556745246) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 11544018974) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178579089) (lf 113262584086606) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 7010501419716539875348) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26939175854093) (lf 112163273834572) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953510041) (lf 109962437656616) (lf 12953510041) (lf 12953510041)) (node (lf 8120901657) (lf 138555109671032) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 15973220462) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893319) (lf 139647641436176) (lf 10268893319) (lf 10268893319)) (node (lf 125908377182341) (lf 927841590339813430) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 14161330214) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457297) (lf 134156391448686) (lf 3457297) (lf 3457297))) (node (node (lf 1008911880453079184) (lf 113259898847256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912724082829) (lf 16644571256) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 130851011411976) (lf 136904835915977) (lf 136904835915977)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1008908581313708056) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 139652204838996) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255299691) (lf 6567779557548658819084) (lf 8255299691) (lf 8255299691))) (node (node (lf 2885804043) (lf 123156846370912) (lf 2885804043) (lf 2885804043)) (node (lf 97318390276241) (lf 7822239229252087496734) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632900) (lf 1144027567533047886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 129752305074196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97317584773263) (lf 1080980471888609364) (lf 97317584773263) (lf 97317584773263)) (node (lf 1126004372998078634) (lf 1008908582387449896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 1135043459767271508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833451) (lf 130852890460196) (lf 8523833451) (lf 8523833451))) (node (node (lf 10805780629) (lf 8265060158517142978576) (lf 10805780629) (lf 10805780629)) (node (lf 99135754527527676485877828) (lf 927853684967718988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 6493884492663606050824) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 107213927612432) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 9150503878454858579992) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192783) (lf 1116994974384062518) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 720657313769357326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552868493) (lf 16644595832) (lf 112711552868493) (lf 112711552868493)) (node (lf 837769598262853778) (lf 1080969474289303582) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 581655) (lf 954873085050912840) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 1098969579281874982) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638256168252850316) (lf 774706006990241808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 140200551833759) (lf 8855355982071061905448) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 14966423564) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 8707800048277673082928) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1279072873453092876) (lf 837756402310299672) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8560262142083443769540) (lf 138554572636272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 792721504474628104) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 954870333587488792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1144052854018785304) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858316945) (lf 8265096208204882935862) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298226494919463764140) (lf 738678309751390228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113809185431687) (lf 123157785895008) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544503480342) (lf 1135030262003662878) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 138552291098702) (lf 2023575) (lf 2023575)) (node (lf 1135041812513980628) (lf 1044942876427747396) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 1116987275252531216) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 13423181896) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 1728672) (lf 1040479) (lf 1040479)) (node (lf 9408965512754617893054) (lf 134153572876356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910169) (lf 819749700382408728) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679437) (lf 14228602964) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 7010555456314998652936) (lf 16577781927) (lf 16577781927)) (lf 3375445))) (node (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 918828892587393054) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 136352328269944) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341966) (lf 91269397528596) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44533509398543) (lf 116561118781524) (lf 44533509398543) (lf 44533509398543)) (node (lf 16711606425) (lf 131952670539816) (lf 16711606425) (lf 16711606425)) (node (lf 14564368537) (lf 8855355999663247949896) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 9150404794865009737744) (lf 10671546503) (lf 10671546503)) (node (lf 8412670170696942895236) (lf 138550680322102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 1044957720908464176) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424537)) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 116561655005256) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 7674485122781442850828) (lf 132506789388489) (lf 132506789388489)) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7527091320773662916632) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 131955086458956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 81373255860236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261111941) (lf 918826693899681832) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 138550009118750) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 1080973874214862920) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 8560090972305744085012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389073414974177288) (lf 131954483134576) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105565331456152) (lf 864791195287994408) (lf 105565331456152) (lf 105565331456152)) (node (lf 14564270233) (lf 8265069198701746569292) (lf 14564270233) (lf 14564270233)) (node (lf 1693419988264484952) (lf 8560081973902582349860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261021641035644936) (lf 138550948528144) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4899528711) (lf 123157785968736) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 14966882372) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3244411) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 900825488791502872) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125297806) (lf 16913399920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 8560036924712169029644) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 1597626) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607913) (lf 105565599809566) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406084) (lf 1080987068354396256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 801730904363253796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114908697043081) (lf 1144037463741677664) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564735) (lf 900825489865244712) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1135043460572577888) (lf 1810587) (lf 1810587)) (node (lf 16980598971) (lf 8560090982201348735014) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563877001) (lf 9150539902853831098384) (lf 14563877001) (lf 14563877001)) (node (lf 128106595147973) (lf 1144026467081896012) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 6493893499862860808200) (lf 7047258149) (lf 7047258149)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 900827137522073616) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 9150539907251877609496) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388905489) (lf 927847088569040950) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 801728704132038670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401546) (lf 105565331415094) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 417829) (lf 1135017067863932958) (lf 417829) (lf 417829)) (node (lf 1777863) (lf 1144024269400817736) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 1044931881311469616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 837761899331649552) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656606) (lf 8855392010868080934952) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761941) (lf 950349691261059092) (lf 761941) (lf 761941)) (node (lf 14093884496544902529118) (lf 127555160834096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357615247) (lf 8855148807692109463576) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262142083443753096) (lf 12483739702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 6125057697579801018376) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 1144021517937393688) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130965958639626) (lf 7379454321087469649950) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573265) (lf 9150593966940080570422) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 936836693356052500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600770206283894702214) (lf 136352529596536) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 9372062969021915398174) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 1144030866470584404) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 1062977066146562152) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558434312324) (lf 12886081552) (lf 116558434312324) (lf 116558434312324)) (node (lf 97926681115941660810297348) (lf 16107536496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 1004400584444756004) (lf 1826975) (lf 1826975)) (node (lf 3482023) (lf 9003074071839315427408) (lf 3482023) (lf 3482023))) (node (node (lf 106113677861009) (lf 1116987275789402136) (lf 106113677861009) (lf 106113677861009)) (node (lf 59928551661581) (lf 17047175294) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 7674728314962298044424) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 1135007171856482328) (lf 125905692598437) (lf 125905692598437)) (node (lf 100948774286038799349235726) (lf 116562057658446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063176) (lf 882793497290637324) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261243017) (lf 1116985077504344104) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907596) (lf 12886196254) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 679955) (lf 1080976073238118476) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 104463537258516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 139650862661699) (lf 79724190736521) (lf 79724190736521)) (node (lf 1116998272919339160) (lf 1135007172930224168) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1007709) (lf 8855446073854818779212) (lf 1007709) (lf 1007709)) (node (lf 16712130793) (lf 104464611000356) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261056275853262856) (lf 927847086018904080) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15503843527) (lf 918844286689706056) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 15571083368) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1080969473886650392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523156041) (lf 17047715966) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 96766418878476) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 1597632) (lf 13624500363) (lf 13624500363)) (node (lf 1080969475564863656) (lf 1080966175754420254) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002017000365523092) (lf 138554572750960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 11007164452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 97317584773257) (lf 83572547584016) (lf 97317584773257) (lf 97317584773257)) (node (lf 140200686117051) (lf 1008911880922333224) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 1004392885984198664) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 127554489745446) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 9372026932528314974224) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035269) (lf 1144027566593523790) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 6493920521460625080328) (lf 7852564549) (lf 7852564549)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 9150593950447406153752) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192777) (lf 1116998272918945846) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 96766553096206) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789811215) (lf 138551552819254) (lf 43432789811215) (lf 43432789811215)) (node (lf 958501) (lf 7822347315643144585246) (lf 958501) (lf 958501)) (node (lf 2023635) (lf 1080976073640771660) (lf 2023635) (lf 2023635)) (node (lf 139104933028053) (lf 11812470832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 1134999474738102288) (lf 1220629) (lf 1220629)) (node (lf 12953460897) (lf 1135030262674751528) (lf 12953460897) (lf 12953460897)) (node (lf 16980386013) (lf 14161182740) (lf 16980386013) (lf 16980386013)) (node (lf 140204578889919) (lf 127555295051826) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 105014032031895) (lf 837761899868520472) (lf 105014032031895) (lf 105014032031895)) (node (lf 5167996939) (lf 131953610063926) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 8781388844198808289288) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 79791760605869320014209030) (lf 900827138461597726) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 837764100167843978) (lf 8855193846986918133790) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724066449) (lf 1144052856032051254) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 1098966279941685268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 109964049014856) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841239) (lf 100066832859176) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 1117024661869101168) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 1071986464424575084) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691241495) (lf 131951059927056) (lf 3691241495) (lf 3691241495)) (node (lf 117111478853765) (lf 102266796605494) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 14966620196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 129757942218856) (lf 3293449) (lf 3293449))) (node (node (lf 864779649745617040) (lf 12886147096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 100344827939109294114947084) (lf 14228652116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 8781695088973470040072) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 918836588766134296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858300559) (lf 131955623329876) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579047833768) (lf 10738565132) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454317793297612932) (lf 13087752364) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695639569) (lf 16912728094) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728659) (lf 1008919578711687246) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 8707800032884510294036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520417992841) (lf 138551888470088) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015911211163) (lf 918836589839876136) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 9372062995410194464846) (lf 1007691) (lf 1007691)) (node (lf 1121531563521933528) (lf 8781695104366632828964) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780631) (lf 8855337954478412857360) (lf 10805780631) (lf 10805780631)) (node (lf 1646665) (lf 1117002670294368328) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 5239505895649074839560) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150485864056349065240) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 927843790034157622) (lf 53331750412361) (lf 53331750412361)) (node (lf 1639370194860933196) (lf 127552744914956) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 900825489194156062) (lf 102816619585683) (lf 102816619585683)) (node (lf 680007) (lf 139654889685118) (lf 680007) (lf 680007)) (node (lf 16577896691) (lf 936839992696242214) (lf 16577896691) (lf 16577896691))) (node (node (lf 6493974569610265067656) (lf 9150269686876188377104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015911309471) (lf 1144019869743693864) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 14161084424) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 104465416306736) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 774706007527112728) (lf 12550627467) (lf 12550627467)) (node (lf 128107668971721) (lf 138553498894432) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 9372026936926361485336) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858317001) (lf 7822338321638029361206) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127393965) (lf 107761669537806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365067) (lf 112162669617228) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 9150539910550412492830) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 1008919579114340430) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863588) (lf 11946688562) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5704458261) (lf 102266125287440) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 12215222326) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 116012436684880) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1148555360443547838) (lf 114362363281476) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140627843072142) (lf 9150341748868272947224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772278987) (lf 13423296584) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 8560036922513145774088) (lf 16577847527) (lf 16577847527)) (lf 3457359))) (node (node (node (lf 110510650499207) (lf 138549405138974) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 819749700785061918) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 116561118969940) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 9002749779680795328532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44531361898509) (lf 113262583201827) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711688375) (lf 113260972589096) (lf 16711688375) (lf 16711688375)) (node (lf 15101272277) (lf 1144050657679884408) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 16375873652) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282175639) (lf 837769595913158672) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172896167502018) (lf 1008906383632629814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 14966636582) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522833)) (node (node (lf 8265006124671624741008) (lf 116558433779736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 130305886871693) (lf 2064576) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915945) (lf 134149546344456) (lf 136904835915945) (lf 136904835915945)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 10847144912192706764834) (lf 1080966175351767064) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 131405532717199) (lf 131956428636256) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960491) (lf 8560027917512914272268) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 123158389948512) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 8264961087021922041886) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762089264516544363790356) (lf 1008922877246570580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 130851816718356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114909770817679) (lf 138552693776468) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004372998078618) (lf 1080966176425508904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 9372062998708729348180) (lf 1827037) (lf 1827037)) (node (lf 1702429936633921642) (lf 134151425392676) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 10268876937) (lf 8855355968876922372112) (lf 10268876937) (lf 10268876937)) (node (lf 99135164195684672269221896) (lf 1008918478260535372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 13087408144) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 9371864807339775852568) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 138550948839478) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 8781316789903305113614) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 2064547) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089973376620322978) (lf 138551351296030) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974871) (lf 1008916280579457096) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 11141382182) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850312) (lf 837756401773428752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 864796144299327646) (lf 1135019267558309928) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 1098994317085540366) (lf 6510321749) (lf 6510321749)) (node (lf 139105000063196) (lf 8781587024572645507120) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1302559) (lf 864778000074522648) (lf 1302559) (lf 1302559)) (node (lf 7969930299079227113608) (lf 1144046258291196016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 801728703729385480) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 1122313) (lf 1080971123154092056) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 92369580261406) (lf 11879653513) (lf 11879653513)) (node (lf 123709085573321) (lf 8855392018564662329398) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 747685509006147604) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 123158390063200) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292339) (lf 9150666011339979096094) (lf 12819292339) (lf 12819292339)) (node (lf 9076798002143725928598) (lf 1144027567935701070) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982748884) (lf 13154648132) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83572884127876) (lf 138550009004048) (lf 83572884127876) (lf 83572884127876)) (node (lf 55530505183301) (lf 13691617356) (lf 55530505183301) (lf 55530505183301)) (node (lf 778271) (lf 1826976) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 8707908152260916215888) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954585) (lf 102266125352984) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 15033909344) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8560081958509419560968) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 819747502097350696) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 927836091842150430) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966728) (lf 16913006778) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144045712696983758) (lf 93468420816916) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175837705) (lf 116561320345684) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953395353) (lf 136350717116456) (lf 12953395353) (lf 12953395353)) (node (lf 15101272265) (lf 8265069196502723313736) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 8781397866791225835556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 1135007171319611408) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172895966150788) (lf 1144014372453990454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976446263456) (lf 1098994319367241776) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473689)) (node (node (lf 352291) (lf 16912678936) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 78074720927756) (lf 132506789388457) (lf 132506789388457)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p31412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f60c590270e0543ee2a3815502d6414a7cfcf9f038543e637b90db8aca436a87bc5250a4e0c7a82fc56720bd40b619c902ca1eb106c07550f38ac2433a878cfbd103143be03f8073004943b63628702a1d7122c1ae849c8f6720b43d950e987061f9e41687e70981439e37886f50b3d439628d9060895713f425550e38d861c0a870c56108ee13fc2bb50df90661f5e40887d6a1bb192c23a8406a1b71c843ab50d980ce063a86bc1550315435605a8e16a1a70cbc1a850d189da150c2b750cf88fa15f2866c56706763e3a865c4f12193179438350c7892a14ea862c5d50c25430e7be8024a18311a421450bf8a9a11c42bb50bd80ce062285dc63b0e4a1ce285cc5b9042942d62b390b4a16f13ac228856c89ab135426e90b5865a3e3a859c553095542c62a1905ca027124480950afa0ba05ac3fe81c30f2f1eec3cb50ad8a9a11cc2bc50ab8a721cf2854c2cf1e19429e3c882d90f6b20743da50a58a8613bc82e90a3831642863fa909f903a1df284ec6ed0dd2167a84dc54f21331c9c39e50978cde108a83bc565066a074c29c87568f1b41dc3c650958e561ca42cf50938072057c00d80c8a123125439486c0a11f1594396833b0eb9423624885510955422e24884aaa1130dac25350878922129a842c7fb0ff1420e0a382bca1031e1c3bd507f9f42062a04dc38d09bd026604c8009013541f62a7873ca08b17ec8224ff98b9e16cc7fc507b8dd6159436386cd0e421d5483cc6670cd6167a83bc82d0fe141d62b3833102fe074a82dc56120b541ce0d880d703a1414e274848b20a541c63f8906f905a20aa836c6070d6541ae07981bca0d31c9c833c5550c961cfa832c1b30ace3e3c18f817902fe0b02831c15920a941862ae86e706521d2282fc33702fe3e3a82ec4ef0add416e27d854b0af541262b09048a0b30e241e25057816a019c6cc47df874a1f1e3ef88290f8d41562a3848b09c612847df8f84a0a712840c590518fbe20a43bd504f8e5a1bac826c565065e1d5a825c7df10521e3a824c5012081411e2e78754a08b1bac2b285ef0b3e1cac3338754a0871b1c366859e8f2b1fec3ca478790521e1a820c54f0af540fe381903d8ff21fec410503b8f1a20b43c2503982e63e3a7ecc5611fb1082e017820aa06f15441b584a8a06b0f647d7503381463f6a818c5df0bba137a817c62b0ced40b6396902b8dee1d5a814d00b0d76008c2cf405b8406177c02d5027904240963fd8780a04716cc30850218b6a184280fc0ad0a75032e15580c7818e002c065501d8c4a09c280ac2072029406e2e086d6a033039402984de8aeb131c2648574a02f1c8439e5015828e3f72133c09d04cd404e2a584aaa02302a4139500f8aa61cf21b4c35307ce0da2806c00901c9402e10386bb05811f063f787c0a013051c803c03902bd18de30d8636a00b0d2c1595003871a0092800c14702c93ffe27c84de9ffb010425281649ff70e9c3094ff98d36184a02dc05b045d18a602086289faf06dc0da80248f5b155439e47618f5a1d847eb4ff78b2a19da7fac1b5063d3fce316853a87ff2054404437f86aa0ffc1bf4783831e1dae3b587828e8714d4203473b8e7614943a14ff186aa0dfa7f7c05b09bd3fb62e786129fd7173c308482380aa08b2405c01502c91ffe2c087a1104a1ffa3b2c76510151e7e411879e8f47080402185c504311d863b087a28f631e7c41187b09fd30e4c0124fe7803609ac1614fe58402170c35d821b001a0b023d5c8250f553f8e3128272854f2d6c1538aea9fc30d5402185c506f53f7e1aa80430b8a0df23d4c8230f51102e312865a880b102c29184049fbb1aec16148018ec220042c04fdb8c5609ca7ecc54b09ee15e27ebc1ff009208827eac82d0f1903b62de873881d703ac00980ec9fa71aec36d4fd19fa23dc2576caed0bd22e5a7e8cf730d063dd27e7c0af0a752b162cf866d0cb50fde310835907ee167c33983da958702a431282748ed3176c310867e8aeb15842ba87550a6a108a30cc61914ce2b142f38ac28ecf207c41087670ed21f2c3c083a31f9b12f40c64fcb903e3f2640887ca94df158427f84790af1271e4e089c70bca272230cc61914e2179453746198bd217ac56f46178c32160c30b4dcd847a08d46e64fc78ac214042bd43b38ac211641e88424874f0ecc1d384de9f8b18ac33c4fc38c4e19d2398c7310e5e167a7e0c1b100490f1e1c5838d04610f061e384c7078118a61aa84a50b820dfa313c6290c4e14ea7dfc7f31f7b20a43ef4fbb836202c27dcc547093e06f43f0c7e10f1320743c44fb78a8606f42b68fb58f0e20a43f94fb387960faa3a7c56509be1d3c29d47d98ed21f627d8c4ff0ac2117c7d785230aed3ebe1c4856108be10927d6c72d0eb13eae2b0846b0a9a15da7d4c7270e813e9e1e884009f4b0c0c17f8a708cfb18ac13a467b8cfa163433d4fa3831e3e863c6882d0ef13e7e3a48f9d8f2a1fec41a4f9b8df2167a18ec62f0a750c6e18e853906353e660bc81af03b13e5e31f8f958ca2167a7c9c0b502113e4632086530b3d3e3e0d981d29f1b1364264808f07853e2e1a9844f08920d927c4c4f50e053e1e04483089f0b1564271853f0add3e0e0e981af02bd3e060b781c29eff156422a84ef0ae515ae277856a9efb0284052853a9ef7051c1604f7983f6082a7bbc0390185) (ReplayFast.packedGroup 6 0x2094358501d8c0e3f9e1c483bc9f7300cc01b84a89f6f0604028c05109bd3e0e1b890869b9b152c2bb4ac582f60092416c7d30f9920a62ad91ae904f12448ad48258c422b1240ed16122c90fde2ac90a4814b02941fb476789e61d9a40dc48b1f7120562ac8fb69023159c7c14805840e40a2401c461212d1fbe2b190c08fdb156485b420b8b62082a3f5c55921a1099e102901c83fb07f413343698b560da22b9c23b1b990d9600e8fe684d315642b9422183fa088210fc1fd043d07fe0ff826886a70d4c1b2436786a60d9a207c55b081d128624584a0893b122c24e45718ab215c23a4c55d0e9107162af81c48383157c0e0474b8aba1d2a3a3c55d0e8d104e2ad8412881b156c20644118ab61042003c815000d1ef641287bc8f3320943cc47d190221f423bac8110ee9130640e84c08fd3207440d475f90521d7a3e7c8290f9d1476416851c8f731ee440247c38f721f0a3b7c7ef0edd1c7e413871e8b03200c2c0451d8fd614723afc7ed0a3913063f484c0800f1d7c00351bb82de070e2af81c2a37313bc2b6c5590ad946de35d814905c60b02844c4f90aa242223a6c55d0e993e263728f88a237154c88d50478aca411a856c561215945ce2839172a107081c84150398ace40e2820c5652081404610290109047080c4115033840a40ca561c20515853f4e2e18fd29fbb081c7ee43c784060f1a7d6c5651f5919f6102867c8437080410d4219840208621bbc35506ed0df61aa837c8d831254360414d892e053210ac2010429085e100821684270804109422f840608ba118c203046109be102826e8afb15842be457b8ac215ea2bcc5610af115de2b08576845b080c116422b840608aa114c203045112be24884ae8953124425444ad892212b21edc35907b50de61aa837886f70d541bd44258ac610922bfc5610afd0e561ab839484eb081413a4271840a09c2139c20504e5109e2b184268847158c21144298ac610a2215c56308551d762b2875c8eab15943aa47598aca1d62161c20705850b1610382c48583081c16042bd840e0af215fc207057d3dee1038f7a83af159c0eb41d18ace07427c7c5671f1d074e2b381d283ab159c0ea47578aca1d5a3adc5650eb5417627f905ca21b0cdc88651b58e42446287cc33321f1424637890909f5713fc7d54f998ace3e628d9c171035107662b381d8a3630e2c26f51af8382146420751ad8712118c1e251ab82da15ae2778559031e42842b551a987a2101a3c1c7830ff9469e28286070e2d46968398024a34704c404c51a18b1e184288dc4910da6446a823c6f5208d467e36986cb20f14676390902aa31f055c8aa44a78bd6129a8bbc63b21cd44762e88614a17f158c1c484dea0e7159c83950b182da414a82ec5610a9a11ac2bc47fb8ab244723dfc2970d310ffe1ff87be8ff3158485f47cb8f8e0e723bec55920ba1fe43fa87fb103a20843be91768f03156485844a7892201ac27a918f097e12ec0c7877f0f0220443fd87cb10420e84384835b0d86129a8cdd0f10e09466606b80db004945de27a806b0bd645da053c0a70371465e1e083bf0b6a174c308519581160efa8c9c173219915be2ac856ea3231b94381518f892213d42f5918f0e0e12f440f882110221fec3e587810742061c1ad814f0951463e27a806b0bd646360c790270e0d462e1e8854d08b210028c4c1df20bd461e2af816b038542e610090b8a30b0eb404c5183829e422a8c0c5eb0e0d45fe39287230b3d45f629385390e811f2640e87c8a2f742840c351758b3e410c3748716a2bf19148ba47bba2be0e723c5c7bb0f1545e63fd8781030d433e2a790cea2ef45340c751758c76167a8b9c17303b6022c0d451718a9e43828b7c42f173d20ae416855d10561d228b6c561208145ae81e8706a2d302d46d15167835e3f02867c56103c6433a8b2c5650cde1d543ac86f7067d458e3728706a057159c19e902aa2c3159c33780df0eaa1364860515f8fa61f1224fc48b093d457605a844b1c69456e253908906da196a8acc16b02a6455e2a391558d8a414a8a9c47d03dd45462a3914f82aa414a8a6c4bf0e0d452e31090e6972b179c2f58b94a2930e0c1d151478a92442a8a2c6cf201d42ce27d90b2a2731594375875522721c5a8a1c35d07391d8e00387ef0ec545062a181ad215f157c857513f863606dc7edc2051fb544f60b5818a895712442a984aaa277022c23d813ea2731a6c39d513792c202d45d3513592aa02d45b94f818abe0ca47c0502d8aca40b2899c2971d9d44c60d481770611425e1c49096a25f141c0458141027e027c064803d00720efc896c4db035137667e4877e8eef1eec3bb4dcf9bde373c11c8dd88fa720b43e9512b8a9e3f8e2b081df0a0615ea0c8c2051fc5061e0c884b5030d44a638b9091208942ce24890b2a24f122c27381590d8a151c250508989224222892c0b5086a042281bc491206d203e408880ea24715543258738a24314ec39c90bb0c960f6a88fc6ed0bde1c5a88ec16d2149446e1b684a6a23315943758756a1671b3c859511789d2435a88ac5550e7d444e2aa87409f3f15747cf50fd89ea43f23c4c1890a9202d43be8789037944468788702a21f1b0c39e510d8ace05fc0d981d8a21702d40de51098d861cea883c3d10a7544160ad8024a2071b2c2cf510189da43fe7c286c5207d)) (q (ReplayFast.packedGroup 6 0x2ebc5bec3832465102e2058b6293cb054c1fb440b93b62ec45ad840b13ca2df487c92c703c20bcc57592e5176a2ee42f392b9224e1b148cd52e582aa3e141fb87f5097e427c0c3806522022572963cb5b16fa279487c840b1c4338845408bb5177248260b587b69c4305547c283f70fe605ac7de9127150927962058b7d1762279471089daa1cb02a40124e2196b62d947c287f5213e05542a387f31f7a1284361818b02d205b45b7872703660cb419081d92022189439d49e596b607c40788e2113ca2ddc5da91ab0dca4822710cf850fe63ef4710912713cd388607890e516b526de91f8b7e925b16cc39d440b96fa2ec45ad82f70a8e26dc0f0892d13ca2ddc0aa816d081627863619052881705543408b8712b21c9c0d9832d2132102c18f85550b0e2e7c06380b51ef6381a496c5471f0a1fcc7de892d02b21282496c6810d864b1c49689df2132102c39d85550b7e278406380b5059e3882963d2e716ad102e39381b3065a4264190873b0aaa102a4dbc1f1136e27945408b7713bb05540b581ad20fe3e045c3904f177126de07889dd136e43960aa92e493bb3e143f892e320de3f544ee90e5258e1bac4f44bb782d60fda5becb7d16c62edc7c287f31f7a449c5e04b7d96c6276c5be82f716b52df65b281550ff62df2973c1550ff54b968d583f6a5c705ac970c15507ed4b7e90f8412a5bb148c2bb52db8fd23e2296cc0a304e54b5e90587f0a5ab00dc7f852d386b214ea968c53f0ad94b3e33784228f1b1e347c252cd8d8642627cecf9d0e994b2e1a691b4a593173c84a51f980ce17948fc4b8da0de3f548728b8ca58f43944f490db065e277a962c62f015e09ca3dbc6e324111e563db87b50f2a4b0e41890e4a5831b8c38152bf8bf218142cf52bd8e7e16ec86d914b0eb14aee2dd86daa5731b8c3738bb505ee2dda95bc5bb256b18842cf52b3a07a3e22958c06515d515ae032856aa55f179c3845249819e492420852ad819e041a955c0cf175d4aa606781c0a35705b40b5895503c229da5d8d1ab13c613bc5d851ab89d2138c4f247c380ca46aa3cec7c30f393ce679c849b1d054a9e33986710b3d4a9684590870e720574951c5bd06f54a863728704a53f05643e5529d836203840e8529b8bca13c437183cb07061994206928b0fa94a660d68f80a52f1f4c2075295835a070a949c39509bd479e06791e6a52312748f083f0905b20b41f7528f816a0d74707528d8faa20c4907528b8fd21c1a928d25103814496892868707dd4a262c786d6a50f17041bb52858e42154c27e908b233e1d5426e91770352098c12f86aa9f6b3ed42b752838d721b5a940c64b0c8a0dea93fc72d0eb949f61c4842280f301e40ba81a8a2ef19148bb527b8796147293cc4c909ba06a293bc64b08ea1aca93ac03d06f149ce01e85c106f949c61c19160a4df14fc271844306ba47728f2d1e5094149b61be85bd080d49ae91587409f4f116c7d3526982221092933c39b1bd949963c6856ca4c71c84930c6eb0ea9496e2b384d9099a496a92fc2b90d81497605a8e30a4b71d740e4853aa4b3180c2cf52578b8a3fc292ac6e52201494e3eb87f6a4a312f4207524f88624582926c607078a0f0426c8629234d492e3328413082212f4924c5190381491e1c48484a48b0d6c3619086a4871e1c0de5241816a485291fc16d222d48f61ad83eaa4771f5c419874c8fbf0d742a287df093d48e688884a0a147428c2b652378d86128291ac40d21be1d1a919c16b019e06248fed09f23f948c626e81d2a45b0e0c067922d23f948be8df84a0a45b1f241d1439f8f920e7a7e6c3a50746126c7e6522b8a6a1022112c2250df21782414c16b019e20a2914c4f306ba05548f185191035489e19d9220a44b024c911c01502bd48863968756a43f1f5c3c9409b80a6026a90ec18b243712fc38152198a6a101c90bc401007a0df290ac5490f0e1f3c0de851907d5484e8939051a0a2061a908d1270d8a44427cbcf9707a61002907c40d241b145c3a3520b9faa41bc872d0e51f014826362815721f9373627b8dcca40f167c902c3d70cd2108a901c6e30e8d47e68fc902722c548060d981d8a3ff006c0af47c78f8e12727edc0a91fb547f63c887d510511d263718748a3071b0c8c1441f8c4e107c1ed51fb8712109288fd11f22fe1cf28fcc16d031d47de01b8378a3eb0aa4046860b028204fc1e0803d013e03228f9c5010afd2b160c08ac4a3e314042bb51ef82d606b40e051ed9f7e12728f5c5430ade06b48f4c7f11faa07027d0cfa10381479e0de903ba07607028f2cfbd0fe615ba8f1c35d093e0fa48f0c7d10fc5477e29f86c523a5477624f8fbd0fe615b23e5c54506ba1f2c24f47d9881a1a5c3ec8812a3b705e40124e6586ba39928ecc5c106f53a461ae8e90a3af43c424e46df87a2108a36cc6df0b0e1b628eac3cb081d474e2b68fbf094147460bc814ca39f1f1c1cf51cd8bb608c28e5c6310e7542de39087588ec715240aa911706ba42da2c0c7630b01472637b8756a38f16dc1bd51c58d0610328dfd051031146f63f491bd237e0d6c36184aea387010c2e2821aa38340f413451bf8bca1c228dec7c90fd217941ce84bb0e0d46be3908754a2cb467c3aa5161879610328adc54323714346020837aa1830f4421250b7a0a2127a852c6650819425e2db8376a053) (ReplayFast.packedGroup 6 0x3fc2756c6e71419391603392329c43143c2b74e1f8e9a41c42b64e1b89ce13d45214da58a8a12826c2c3b70756137a6c1c5d30ba2137a6b5c53f0941359e22287de98d7170c36d4bc5a1e212825e0c54507de4784250492d8b6a24b2544ca89059642a2544ca891e3d2dfe5be8b7e977f1b145dc482b905615b25bec2cb16f92ef62df828704352ee629f923896ff2dfc76a4bb589ce2ece362854524712ec627385450d8a1b9491c4baf86ba127a5d6c32917952eae37186e518c92e9e3719238974b1c0c5d1d03d0ad92e8637186e514212e7e37186e518d52e6e27a87e9213e1c1c25f818a9733002c1394b9788d205025c6c7270e7e2dcc1914b8182d62a825bfc2c71d592df61678ea696f311942be4b7796ee360c1678d6696ef0b2c1638d6a96e70a040c84b719ade0b1c6c24b6f8a22143c7cf4a89858e3d42543c29b05252a0e136859e950305b487e4a7f88e215f253ec4ff0af529ee3628a4893d30e6c76f49dd9bf2369407f8e4492c30e2423083c492b711542b8440b88162d8a4acc4c70aed24f696a83bc913f054c0c5440b8816276a41ed1710a9e11c4325921920cd20ee3258fa68ec717ac6f8440b96b61d8c0f281ed0a8e102c0aa84e910762dac8b8883d127a29ec033889f22124144250489f8a8e18c43258a7d016a111c914483da2e2153c0aa854702d6414c0b581ad09d205542a386c32132255c5c0806703121cec3bd864b0f0e442c5c1483b83ca07b44ad8a8316ea1b0c5de854f21322e223b1c76313b520ae41587f090073efc893476396d62ec45ad8803107620f43b1489980ca061a41ec89905ee2ed40aa889f03c220f44ac489f91320bdc5da91591501059e2aa864b0801058e0b3800d02c5226644c81e102aa0bcc575895300ca45ec7c2489985ee1d14710476382aa151c5ad889916ee05b43b1915517691d8e4ee8a8103c22564373816d02aa151c1a6834f0602445c8298aeb0ef21b0c3d9873b0c9619145c38b9f018e085484c80b50ec643dc5c982b5059e181c16d8e1b047a387a44ccb5b1132227a4afc44b016a205244fd2e1097e05b48808b7a913b4ac40c3489982aa151c1808aeb1132078444e816d235601940c3877b213e3ef43fa84a10ada2dbc361844b0e4e448c5b9489d82aa151c88b90530ef6427c3618fbd0fea1cec24f856d0c960d6c21689530fda10fc2258b8f173a141480e489982aa151c0f880f12356445c82987790ef6427c36187871f7a1fd439d849f0ada192c44c8a7716e606b41f181bc91333f5494c8a749077102c5b3480396d62ec42058b5b12be27a440190f9178620ec0f0896102aa20f61798aeb00ca484a41dcbb925c62a22401c1550a8e200c44f889d16ee2ed45dc816d0dca48fc39090530ef21b0c3d9873b0c8a45dc86d8755064e41e416c82b52121200e40181e102aa151c1a6883b107a05b45ab483d82aa151c88b9053213e1b0c3fa873b0ada112c44c483b869a20ec41e91ab12c2414c86d86c322ee1cea401c1550a8e07c407891ab25c62a2453b85650e4248fc829877b213e1b0c7de87f52246127c2b68a7d06ba10c439e8a7b14fe148c40148998c962e9c44c889b22ee436a4f4cb5b16d62a1c17b89e8950f4b2c5dc49e996b6102c5d88b6b12be05542a3834d236a2dfc858816d0d86445c39d877b213e192c3c38fbd0fea2e9c24f856d08960f8c4b081bd03c206b4544495f82aa151c5d98bbf21f21c845bc816d247e414c3bd909f0d861e1c7de87f5093e15b439e85551742112c1f1895b037a07840d68a8292ab141430383bc8817102c5b147b78e420cbc95e909888172d6c20587b713b6257c0f681e512aa27a49048a7493d327a417b89e693d32dc42a7895316ea1b0c84c82f71715257e4aa90f903ca07b44f4896115122dd45cd86c517851ede4ed8b5b081625540f281ed12be1edc5434b7185ee2a123dbc16b0f6e2dc44aa4b7582d606b427481550a8e48bc25087dd0fca3f543c5906b0381257e5438b5b02d606b42af84e902aa151c5ba895f178a1bdc19987570eb6149438c865f16fa2e6422980670bca06243bc877b0efe3f543c3880f038206f407a869896fb151c24584ff1f5615dc5d2845f016a2eb40de83cb0a3a1e125bacb5b16e30bdc5e049e18d86472a4dbc4e523c525565b5895513b525760ac86c5247125560f281ed12ba255453b81550a9e151c53c816d13c242624aac4e902aa153c2a381ad02d625544db8b7516e2019c91786c321322dba4dbc16b035a13a40aa85470dce4a64194878f1f3e3ef438c910f094125564aa8f810f1e255c7de9237213125762a781e512ba29dc544872125962e8c542495d82aa153c2a381ed12ba2e5c5be87270e422dfc4db8b8d0ef12df60b584e902aa153c2a38ba316ea2dc4033910f245d2dd60b581ad09fe15dc5be845f037a2ebc5ba4ba389d205542a386e5221e48e25cbc4e912aa258437292390e42443a4aec16b09d205542a7854712ba2e6c5d18b9700ce48bc361909917152e8e0d684ff1f5615dc5d1845f016a479c5d54baf819e40ea5cdc16b035a13a40aa854f0a8e07b428091f125962ebc89b8ba7037a206c1ae878517363f5422f92ab0381412e0e1904b094125760f6895d259625825bed1350a9a3eac2bb8b71085a11640338b7d16e92ebe2a68fab0aee2e6c216845900ce))) (q (q (ReplayFast.packedGroup 6 0x3e56396904c9e6f023409f4e6383c2386e19683509a1714d42004c6d83660752633c4cb09b60f0a631c46f07811e363c691ba98bf3e2481e878098bb0e4406e84249773055429f84ef23c92ede2ca86da974f02348874b818dc62ee2555caab15b70b248aa4aab9cc60b347534a4b835e05e40e94a498a7e4792505c47b028128260d791d093770cb40ea483782f242d23dbca09137620dc3db82ff05e6386c50589f902de054c0c5877b1f7a449c60a4a0b9416317480e90fa94870b0400d8272941328242a182ff0f6e26ec70d856f0fe63ef489389f6941320dc4e2c16b13c926ee41b830105fe0bcc85289c513762edc50649bb85fe0c044e290a50ff626ea4e2c3010f6e30824bec6211f2920de4e282ff060220dc85287b705e625f456d8b8107ed25f64be83010f6e20dc17f90a5138a1fec610497d85e60c043db883705fe42944e28c6718c231b461e8b7b0e4e25f485a816907ed25f60f0897d138631644f1c55513c3195c39f49c5906e26ea4e1c4e30a8e112c05a856d102a1fcc28c87cf1f7a0fbc4f084a093770bfc18089fc92f7195c204483785e60bfc3db883712f60d3495e497b9c3625ec5d089bb065a271487f89c29377286c5d08e1b0d8a05647d3497b866a0cbc4de486388f647d242dc16d13c920de3db82ff106e218c4f1840b12f6290c2a18a4905e60bfc50486e510ba216c3db8a431c36436c37a86f11f221cec2b786c3207d25ee3db8863182a0bcc17f8301226e1edc41b886313c6054c2058e1b0a8625ec07881f1149642a486d87211376149c2aa84dd0eb2076455584551d32106c2424aab98be342c0b6844b2145292e3fd8c6292f70bcc43189e302a625ea4ddc34f06020bcc85490db0a4e155437a86f1137525ee4bd81e10ff62a724bdc7fb12f526ee39087590c9a199c39d86db0bfe170c35989bb22120a2c132812b014628fe01880c294770f2c20849e390c644dc17f835105364ae44f149bb85160a4c051823104ea005449ac2c1063d218e41b82ff0f6e44dc1808e1b0d8a151c0ac92391d421b8486d86d8906f0bcc17f87b71c3620dc5e586c502b2218c5058ba11771218e8938fbd10321f943b581590d8a386c90e483785fe1edc70d91370dca20dc1a8829b257248444f148379c3620dc0b6889f0ef63ef4893816d02a60fdc60a48378dca386c41b9211149120de3728e1b106e290c4e1854303c2286c2b789350fe61fd43e787e90e061b0c84c873b0aaa18c451d844b016a0fbc28c82d1102920de3728e1b24211ede89b830105fe0bcc3db834f069a07944318837147e153c68f89bb0dca292c97989c294971b9427a815302da227c3bd8fbd224e292c55549bb93762a745528ad989ea054c3628547174d28fe4e58aa309ea05b444f877b1f7a449c56c483790c620dc68f8a3f02de3cdc27a889f0ef63ef48938c1a9e6f292473ac6e525e528fe507816b02a6455c631483790c620dc51f84f502d6054c0c5877b1f7a449c6318bab0a9e30e4525d099148b1b0c87e4a3f97424bcc504493b8c9a1cfa41bc8631e6e1b940d681ed12760ca494c878f0f221e5c7de87e9106e449c5248a1b0a9e4bb4393873f147e29143a68e750e0128fe326840a9277292c52e893b144a151c89381590a9e1c9c3f2873f0f16102c0de8657016a28fa79bc16f035a13d444f815320fe1dec1948fbd224e3072742c727063d39d63458f369a3f153c8544a47836a0b02431c1ed03ca4294615854f2152291c68f8727194630f44318cb49a3f2e0439e873f0d8616ec36d86bb20a6318468f8ad706523a1465182c708160c6c13f8e74a0a7151c8294b8182da2e02523ca47141a272449b8547035a296c94c878f0f0e28840de840b0e4e02d439f8657147942a686d87210de21cf495d873ea14b054c0ac8a46a02f1afc1604e6582fa476a503c44507960e0c85249c7888a0f2c8e291e28f6f0bcc17f8301226e271c95c87b6940b153490c4863a1522ac4430c15509d206b483f47b7941a28843db86c3213629623dbca4702b2151c4308863140a153c8b687b70996138452d90b50942272490587dc940b291c0ac92b0938f158489b830105fe0bcc95e89f709ce1b140ac91270fba3ef47ea881925e24b94974854f22da1c842be8a7d0986132480b90db0eaa0c9c39f85bb0c421a7436d858f0cf2116420a83770a7606ac50292a12376271a502ca051cca281a974c2ff06024af44fb86c502b244dc97452f182b2151c36284e725e14bce2739210a5e32e8491c52ef88ce15f2874c16f21d128d627384f114694bb6361909b14f54bae16482d8a5d31b6475052e5a46215ec96ac4c9099641da918c5270a4a0cd491892c7866a1d5a95ed1372573054c73852b18db239ba53fc54d14fd4aae23c808d09fe0f12948c4ff08f215fa91bc4e72337466c250514f8a8e05b48a75233835a461a914c64d0e754866239857ca42713fc23b857ea413017c1df5111a22212728f3c5950cb547861ed853aa3974b7c0e251ab8a8a0d749485155858e397289bc2ff02c541fe0b7907f237539161c18e44a26b0a245618292a21f182c23d83c098df1b943718c6ea217132c2bd51098c9a0a4a854c329156141c60a18182a0d7163c36d50518b86086a80ec6c518b9386e2768e1a9f7f19341454fa7943a2ee450d4f5182d641fc8c34ed58082) (ReplayFast.packedGroup 6 0x9cc8cc4adb95d62e545768bba92fb25f412282391ba925f679382371bc525767538eb304723b4a096c72121b61324076892d0b0a029c378875921f2419c3db869f05460aac575873f0e76170c4ae919923ca04b456d8e1c825b0b340968239046e3a1c6f1819f02c504b656d8e2481971c8409690670546032a096c72121b6132461c80ed125a161405386f50de213643ac90f9025a1cfc39d85230a9e15542e085c3170e0a6c15082790cf246648f2897d09120f0c0188b890036059478687210e7e466487c91e5014e323e1668e8a92fb1c8439f85550a4e148c86d84d909ba109404f8b8900124cd4072412d8b0a194c4be85bb018e1cf4089812d0a46109433c4a43828e0b124aeca4312b92e1e86d86f509b21c843ac932305562e1c33c4c39a1b61bc43908759236a439c310873f17471cec5c5c5530db52e2615880c305212e0e86d87210eb243e45c4862117061cfc2a987b69713436c873872121b6132407686f521f21edc1154b87822604b42124b8589da11245d24b838dea08aa58dc69b20452b6e4ab80b517052576950932e91bb16fc9888216912b16fc10b402d805a00bc0148e04856b138c8e940a7a1b61bc48da80a70aa622542c586db04020ad45444895856a029c87b85550a9e154c46e889505460aac4ae4895814e154c46e8895056a43dc2aa854f21b61bc48da90f926662574326828b18d61cea4aecb8312ae2e1c99c8b8491bb029c2a987b711b923963bb87fc91bb0ad405390f70aaa153c2a9853d21b61b8447288dd12ba46d487c8c8f15b62e22472c2b5014e43dc2aa854f0aa646d487c8ca91716239456dc2a12665237686d82b5014e43dc2a785530a7a1b8446e48e183ba074a46ec8dd0d8a0b2491b48dd993e32849968b1a912b0ad405390f70aaa153c2a9853d21b61bd437886e10e421d648da90f911ba0d4499987b7061a06744709337191e2b6c44a822b05923a3416b8e7a912b0ad487b85550a9e154c44a4adb92ba32a4472cc91130a4ce465148e1a65e19f4326801f01461cec83c85c30525237615a80a721ee154c3908759265e09dc33e800b003605941a78ada91af13b45d18704912b25dc61c8c35267230ea086c0b50219029e15a90db09921c843ac91b521521cfc31080a7040a452c1aa84a9110609ec89f932e9107436c1a8819d263d029e15a831b21b61c843ac873f0c4213248da90a901da4c742678565014e452c98f801f06b24cf429d81b903ba0d4417f869f21b61b848da88e711c2220c46e85432659029e100801d014e0ad418d90db0e421d6439f8621099246d485480ed26221b8444a864d0cae030c98c8289267a0a6c47288e1110223748e088d6a63346d485490db09921c843ac873f0c4203b498890f9056a0c6c44a8201003a029c061828905360c32053c2b50636436c39087590e7e18848da90a9014e0a841a881e7114a4c7a053d0db0e421d6439f8621099246d485480ed263a1bd426c84cf0aca029c39087590e7e18848da90a921b60d440f38895263d029e34f865b0cf211741e8853b084a4c64053533f88b215da99ec1eb22d9237646e88df2295238647088e322954cee2e18214991f329c6508983191e4ce60ac89c292bb179c58e8b1b09da257299bc92d0c214cd61a781d2a383179c22491c0a6670d440f393258f6e0c328a5d0db09921c843ac91b521521cfc076914aa27f1c843ac913f063d4c8e86d84cf09921c848da8565018e155499190a8a63f13243908553263e03b62a986d301da421a98fd31f003e4c928e0c4ed23821c1a998cba30e0d4cbe3158270a63f154c39090e70da64c7c39c4ef9847e3be2996c4ed0bce4cae8b5856ea653006c0b2532782b248da992c4c926224c748738019261d4c8e7be90a501814c868438164a63f13248e290870b7a4c76010802321cd4c6e2f39236a633037c33c53178d8a48da98ac5bf04294c4e01c8164a623003c00890e69d5b174437d4ba18e8a2e84756530f82be00941aa84a8a61b13b42b752bb8e42154c95d530b8aa64c2632286d30e7125863058960a60f15042b65305866a4132981c541089215b2980c03d25ff027c06152fd8146030a97dc6b308361aaa97cc5e318cd4bde01f804309514bd62c885970cf14bc62c5800f0b3a057c36b908aa5db161433c52e984621bd42ed875ca5af0dac5d34b6f82de1b94276832916de4af696b856ea0a7467c82986aea5771cfc829873ca57311b432586b2a5633d040958e2e9f131fa484f8f88a06f13b422791c121912a0627c9089206e1b0c0a78a80a5430c6c18f81b704e5144e3c987d70f22157c06783830982144c20752438f1e02d42a49242831713d40c551f989ee152c2bd518389ea47e27c4c4f523063e22907c6650706483a941c5170819460e8c1818aa43313dc2a591d10d763dec8ed4a818dca2a02908c4f70a96471684391c5211547d67c8873ea3cb0afc35f86bd0ead478e0d981f0a3b71b5c2e084a8a3a3422c8438147238b01040af51998a4a149c1904f9d86523e7494c515788f6182c1e25155a2fe4a0a89bd0310461443e27c9036a1ff113405a8e2aa14b00e401e84a8a09b292c82650a39cca0742829c72122ee4592826d1991f83292c0eb81d502fa3f0281fd0e70eb501d6040807500492ef601d8bbca07b027c074501da38609927d3c4ef0add)) (q (ReplayFast.packedGroup 6 0x124c1ab92d18dee4b42988c7270a754b3e22d816786aa0d640b34f2386aa0d5c0458507077d3c1e234835906ae4b3a6efc0cb1bbe3c1c11b8f2292ab0d541ab8954a61f13ec25452e98a12124c1ab86ef25a305dc26f504b82b206b482552ad84f6196a950c18309bd496647a835d11fd47963719100a3a703641ec84248c472e2432c86230ea9271e1c1854909e60d740aa849f0f961f743e989c69fcf11847f351c18cbe178c35551ab8a9612a28c6c4a506f9452e2fb9258a27f140c82050a9a1522d82857c16f038142b62b0856703e142a60678952a023143c28d90ae86ff00f42de837ea01b00247bcc00b01dd22fe45f88c10b3d3d3e103820506452dce0518b729e4f1b042cf4d339aee35bc11b8d389a5f34bc6994dd38a5a14ac2b285671ba60c7a77ccaeb1aee360411a823b047a35bc69c8d631b1d3bbe00780c8912b00ec44a42178b0a085a774c0a304dd3b2e09181f49afb17541154d698baa0b9c1154d638b72097401a821684a7094c7654d358b1a196a697cd2f1a6a09046b44d2f848634ba699cd631a6609146be4ecb8baa3a9e027822e9d1b05ac8c64d2f848e34ba743c665182135c62ed822a9ac301541144d319a6235c469982371ac534c66988235047634ba698cd310482358273dca8f17da033c4b3422d809e08b2735c04f045135ce7358e7b1ac2090c6b94e7b847a08d46b44e6b9ac635f411c8d709c4b14ac28f893a9c3b158c2b28b030cca2bda70cca5f15f62c0c5778b6f15fd38162758cbc9c07150c27592bc954f0ca45534e018bb608b204ec09d03fd371e2b185671b8d378e02580ee9bab158c2b2867a9ba70b9c1a34dc981e2030a6e3c10f01d5347e2e682209a23190c2cf4cfb8c5633ea686c0a90cf934060d68543037933f627192d099f7176c33f47b9965e2cac2188b288f4f1ee43d34cf98bb6208a651c0a900aa03ba3d8c5030af50a66312827b202100a60148f78809301242e582990f620882650c50303d242b2647c383086e103a61cc031021e4bfa5c5cb8b19fa10dc68442ef82920bbc1604b9588922e525ddc433087233ea5cac43d089e33e25c5c431088634025c4c6210cb12e1e27d85530d9e421a5c1c66d071e108a323c55107a2116c323837108010ed61da85b7006e0df25a3c43525591f8625087e1228d2d1627291aa967b16cc2dd8716967313ac21b856c95db01549744adb82fe0cc40f081d68e8f10f433288350e8e12cc25d856d24a6103241ac833106a1f5c842840d096215b24d3c4fd00fe05740d4489784e209d40518292910700dc2db83b506f5201631285bf04fe196a3cdceef1d961a44774469f84fa00ec06440a784fe4c52016d0db0de246d4053873b0f3600b42c4872117161cfa053c0a70aa61edc3cd802d06aa436c26484d9236a1c843ac86f51636201405385550b12165c32d8019003e0d642a7869f09ba149c470867911060a84072842509120f0c01190f90de209ec8cc82c5050a068c0cf8aaa91070d440f381a3134d2016053879b005a165c00f864d04e646645ac469f814e154c8da90f92649029e44b88050aca1e6c016835921b6133c390853b06aa165c011801f0b12006405386f50de213243ac91b521f242a416084a911061a7c32d829b04f60a141178b1b063606e40ee895d10f9269e07283c30912109244bc79b005a0044011801f0032436c264930f236a42a2402c79b005a165c00f865704e6195c3cd802d21b61c8439e85970b121bd487c88050f3600b418d889691bb154c2aa8ff08f83067c0af479b840a081c18d88a4825b16f42e0873a8197032c121823d048e371a065cadb048a08e46e9402d8e4230e48da875921b61bc437a802d025a1edc46e87c101961e6c39d8f9122ee16f44d34adb9df237224d3c7b706a2436c26c84c9236a43e418689a703460f0a3cdc721172a16143db835121b61bd426c84dd09921d648da90f90b76170439f8d1f26660c34291852711c2068c1e1879b0cf2122421289a705160a4c051900d0185269e8da8ada92df1b6c39d48dd925a41e499b47c18dea1bc4635873b0c423e4446e40cb825a00b486d86f50de21c843ac91b521f2032c3e08f9105161cfc31580a30a4e155413a831f26660b0446bc00d01851f068da90f926664c8a065c0cb025b154c8a540cb805a029c86d86f50de21c843ac90f9229604b4065873a8f3719bc24086b2825b18847c88b86819746d439b86db052616145768f4e805b2e0c86d86f50de21b842648721236a30e42d080ed019604b45ca8b891f220a6c150873f0e761b0c2e085c3052200b42a7853d0f3625bc60b8c072672307a3cdc79b183230244b8933918411e6e3e0879b264e30523e0d32718051e6e22488d6805b1cec36187210e7e153c29e852721b61bc437091b521f22eec18f8f7b005a1f042f3879b047239e40ac8c188f371e6c59c89a702b239f259cc0b51a22343422a8c8e8f831f044b780b5180d1f063cd82391c02056460b479b9c320b34701402d967a2ce40ac8e79005a3de43cd87c1168a1a3c74c8e951c0e12241f3839706a52d161a78e6a96732d2459c8b8516892cf64a68b4b168e2cf42258c8f82b20ad25ddc721014e1d6487c91e50cfa002c00d8165191e3c325cac5550ca21cfa5c4cc3921b6161437890f922962e1e57690f716b12bb616082bf0036) (ReplayFast.packedGroup 6 0x5106844836b011611bc8cb5361817a050236fc54d08b24d8436f543f88f23f62a1ec5030af150ee1b88efe873f0e7c3fa54398a2215baa1bc4ed1749486e25a921aa86b106426f501b8952406c845543388f61acaa18cecf1b8a0904757542f8bca13c43f487090976432aa16c47d0afd50ae371932ca3ab10c48ea5429a5363352a13c3291861509658a85e7190d127627385450939508e0ba93c69c5f38bc6f080f31c9d508637c91b0818b09f4062541f8dee0ce493f541d8b7a0ddaa0dc2a5141550661c484630f8d34663628d18a82f11946e654158ae62baa8a1c4452285504ea038a2ca82313fc22f8576a8073f84a01837aa81f179c259540d8c5e0f6aa05c4351f655026398853aa80f0d749fd501389ee404aa02c4ff0712117c1df500386ae400aa01c5bd0515500677f93ffa5461d029fec4f7214a4f329f8d17f27e124f622f838909fe24f47b352458b7a16cc1de47098fd21f243849245073932961ae8ca4a7f73b6c84b8ee08aeb19bc2328b790aea15da25bc55f096d3d5683c8754896f0f2c06784351eaa070425b875f0f1d4fe62338c5ca7ef33642f28cbaa7eb19347d4475d8dea1d729bcc6d30ca61d02853cfd520de4de283fc16b20fe46ec16490a6a7e71c8449d53f18e7e1cf43658f90a7df02341e253ed8282106c09b53eb80764e7a944c58325114fa62c4859b0dad346e3628d1aa7cf40c411753b78b064eda9f2c5910b361bec9b9460f9b06183a796c59106ae165c1ac8f2ca7c7160c76a523989ce48e29f0c04b01c9282e0458a0aa7bf179c77652578086495a9eec12d06ed4f6e82393368f2b00fc10c42d98f2a0ca416c53d980ca3a321ddc3bb0c2d4f5e01f93a4a7ab051c16153d38df21bcc7c853d18b16166432d53cf9b06408a02cc2290456016481853cd89ee404c8ec91aaa7970d2c76c53c9815e09d29e3c38d1ffd479e2c391e687e30804102828887db0fb428683f0a78b32ac1948c3a9e9b0b247a653c38bca3d8a9c5c32f271615ea8e3c3af238d4e762f38707273a20829e0c147063d4efe13d9198a77b16fc10c53bb8c4a19629dcc5b5251218429dbc58d0cb14ed60b590fca76305ac9d853b38b0a165436b53b18dc643f29d7c989065225da8e4c04b01210cce19991c896231b943718b10a75b170401e8ff0a75705ac95444c5898a14ea9d4c5870b2a196241ac8350e9945e68bc8820a74f10c498353a58b7e086a062c0a301894e8e1358320a7431e8c1e0539f8b8608629ced02522794b0e3c892c2a7370e4421553998e421cfa9cbc56307123ffa8ebc5eb0a8a0d748eb51ed89da150436291eca72b0b347574c339866019c4bb463d8c7a167a9c9c43119b14e46276856f0fea1fa484f921ca71f1b9487e52478786491c1e0538d86fe0f029c5c4c924414e262de8ed4a3db110c1ae91ed0ad94e1e2e186d6a70b109c215838909114e0e2b2872d1f9e0c825dbc585176d4e0636284a0904f13e4413537f8d861d029becfb903514a2e2f2928aa43f002400580e49ecf13fc22f90589eab0f2c06781c1243e103a74bcf671d2e126c7aa537b85860bc28c7c545231d4de63a4851b230d3a3627a8e8ca6ef1b943718c52a6eb1b14672537386ae124c26f53718aca12442a987211ef94dbe05b80bb004946ce27e815b2365475e27391d6a6db0e4423f536b8b0a163430a536982e205329a3c17500b94cd698a82150b861ce2896c4c7225943b61c6805c9343022c9a393348f8f0f141df87018b6e3fc2319c5070352023c18443e989ce43b2038c44d089210cc4d0406f8f8e0e72000c06f000201c21afc4450c660d7c1f444b38e0212cc38450df8cca1d3486f8a3aa6cf151427385e506ba475e8eb8708a5f30d6c97c487790ee21e4012536582ea01ec0d4511189e215141ae86c52221442e0ea81d70a4e442a8fdc46323f54d8e37b86f105814d8626385789e6f11ec79b535f8aba41bc3f385150e914d762338579098e132c212853703a12ebe2a28bae809308f402453498a864af2957c6e526592e062768b80913f05b444f4d6789ca359a956c4f5255d432627590c8883f148c20f51df89da477a3efc4e50fbd1f2e27287ca9c3b18949564afd9c3a2bf25c5cb9517152eee21e8bba856b14fc15a533f8aca4d228c6c5c123192c6e2e78b1a946b153499f48e182e6238234fc0a30d3d0da627a8a34841702a413741fb83f6082a015c02b06d14776271853f23b94d560b99354a35713dc8d5533d8a064cf2972c1e525c94d6e2a791f0a23713e488d52cba59641229acc66525061d2a9abc1eb23f14d560ee90b4a6a71bd4378909520f21d627ffc4911ffd4d4629d841f8156107a9a7c1b30ace1c9c2aa853aa69b06cc0e8534b8796323a9a4c49306ae142437584dea68f16442c486151bbe18429a0c6c5123d3bfe27b854b210d37be1ac859706ae164423393409b9f37bc6e7823f048a3bfa9a2c5010a9a15ea9a1c46f1e453d861aa859b0b1213f436b90869ebf3d7c79d86871ec14d0633b84229e5b19dc2154f178a721cfa77ec8bb0cca230a6f7cdef1e5a08dc78b4b858a822e126efc47b1e45375e10c85738196377c2b98efd0482375a4bec2c712f94cd61aa83570a0e0f0a999c4bf03854c9e23a8166862f0c5c29d5323912e0a2a98fc7270e7d412e2a3904aa63b0c0410c53198aca)))) (q (q (q (ReplayFast.packedGroup 6 0x414e0c6850709da05dc17c905319a62ca437185430ade4cb43f98ccf0f0e51d2829c18d01162fdc88d8553091e0be410c84ed0a8215bc6e28eaf0fea1fa4167870309661b8c1228b36978b15040c6808b0a0e05dc0d4814f09da15bc3f9878728b52e162768cc7170a4d246214bb3a6120dea5c2cb8523ca32f25c2c18d02ee1b8c65c854109da2fdc2a984fd134e0be4593856f265a31c43fa8cc10e4e1fa438186c326120dec843409b81362fc23c5c4e71765026e0c6809b01162fa204dc09b17d51276276853f0d8a2f14a07409b89da06342a0809b0f160be48298b85035a15bc3f887f31faa1e1c24e814f1a0202cc5ad829d028204dc21680cd215e458a24ec54109da15bc3fa87e9031a1bf4319849d0dca0fa45f752f987d2338a8b1d1df189112763fa87e90fe63ef462486c5093a4be42594b859886330465e86e50d8a2e12829c18d01361e2c17c854109da2fdc390905322c6053c0d6856f0fe21fcc7ea87d30f0e34040598b5b053a050409b8463019a070425e816f188e0f2c2075163831a2fdc2a984fd0a8213b484586c30ade1fd43f4945ea0a713f42a98c4319821b945c286c3210e422c02093fe8f171bf4184902d17a9026e2a084ed031a2fdc0df878b05520be404d88f111de310c3728da5197a2ece0ac8bb29b4b1c842a984fd254a1b0c829842d286d1e2e37e916317de0c240c686fd02ee2fa42839131029e063428384ed0d8a36943f2878b28e9458e5fb818d0dfa06fc18491b309fa154c24887210aca1bdc81693190eaa1d5c40e866705be458c00e81b923c1458e390930b233e424483c51179faa41bc9af81c50e9a0e041c180cd0cbe1fbc66b5027a6923112746c5e30d2d354e2768c3126923202519c5e722c506364f79491140a0632250c155094128be2a192ae940f003c010815e831b2fdca49854f21e629bc0c68a29145e289c22285e51aa628cc5038a2b08ce3f64a094a078dc613c42f2844507960e0c3328a070fb248d43ea86310e321fa49bf86fe9aa7153c5378a2721e628bc2f284450e4241048fc857d099228b4233875526ce28ac32f86c307960e0c39c86310fb106365f58bf7292643cc2a78a6f222e06345f48bf30bca354c2228ce706ba271c9fd846719bd0636a49911717ee43cca4a818d19a6333c6a9c6e309ea054c813913c831b5254a4991170abe2fdc879816b09ea3f6423384f70a9e129ca4b8a6f031a4fdc66f81530dc644f4a328e8c831b157c5fb90f302d613d47ec846709ee153c2539497085a0e0c6a985e509ea05ac0c64d5389ea05ac2af8cf30dc6054c89e90fd0ef21b0c3f391d10596354a0c6c153227a0634a32c05f28c9525e59b8b3116561b8c2605495a9262fdc9b0c54f230f29bc5f4511782d62fdc2a78a6f035a1c84820936123f215f4264832708ce1d548c3865f0f1e1e443c98fbd213e1f5ca4a91171995525627a8be924e233540aa8bae903b1c8440e549393de52464e28bf0a91f1c849859352a8cb15240d687790ef63f543c381c1037a03340599464a8c70e5ca3152bfa13e445a7cbc08d053a0d822fcc55508de0234844836b0d960f042fc8f97257d13062228a070cca0f2c1c187d5246a1454260548da11612bc27c8fe0a6a74d4c3ab548b8a7e055c3629390a8ff1c84154947e99b310dc66c54898b7a3fc23ffceaf046a3afa03cc4fd00f212a41b98024870f051c1c2c03f02c90d7e1c3838506be1ffa384c4fd0e114636020918ca37b113c27885532379521e2278268a04f409c86554858d86520e843908b008252069408740a8ff11d482991229c43205c7108820a8fb0a94884514d895247648454d338fe21fd47ea87e9229a070a113c6f90726089c69984dea3af1b148eb53ef82aa3d421bfcdc51d5e08dc75f409b81360dfa4b0c1370282118c077437f88f62e9c30582a902820dfc359448f8a0e0574a22409b88f612442b285070116123c9f7896128ae026c9b880eea8f70ae42cf4e21a0de4214710440f826e0504066842d081d43ce2a790f2a6c3410426490da9e6f06b40a98f508cc31b2c92f448f85523cda111c22321d91236103820506350e760968ff086c311bc9b040d38e42448a068d271081e1234247835f073a198c33080d101a60d82a3cc14f01663402a3bc5250ead51d604581a9029e516e68080b328b551ce332867b1de951b617c946d165d51c60dd8e16a7bf1bf430b8cc127be2c9aa37c64f054a0a4aa36d12721e2503aa35c055045d51a68d980249bb3179c372916a8fb716f42dd9086831b06346ec91488f2f00e40b045818fb61e5c0e0436186c216029f7c4d90992182c9f750c188ba4302a33c47b078948f61e5923ca8cb04dc14e8b5aa8c71bf430b8eed28c317942f58b30a8bf1c0ca2ec6e51791320e641844f086e3262641cc83087a321aa2bc08928ad516ea0d8b5aa8b31b94a1b5457855205027d1c16b1f460702a2ac04b0049514e23d83be9a3f11d40a047ff8ffe347aa28c16b02de283aa27c0b506ba206a652cc8b194a324a710ce210e9149b69368402842f00ec051827d042e09ca608cc11019e25caa26c07326de04f2a25c503285951262a684710af1511e85280c2a88b0dbc7dc90a525ee01122bac5750cde11942918525084613643aa5271885e49c2a1cc7f128723e7aa21c5eb0965318e1b5808b18c5) (ReplayFast.packedGroup 6 0x150c2b687f5285e2fca06cc42d089e1e2c483890507a2034c62e80b3004a036409c4079a36613f42aa912d211a1b0c03c854309e250dc2b686e50fea46f4626407989fa12a41aa842d089e1e2c48291d300f1221638e82f9031920764018ce28f17113c66c471d81a2518c38dc09b031a11d438d855f28ad1c6e5fb809b0c9611d406884f10aaa06b42a1856f0fe21fd47ea87d30fd21c2409c8407019a0f241e881c1191e12fc8c08b2a8e13026c2afc0bd16b5103e6f58f13046e3caa1afc17709fa0dc426f86f31f35034e2a18fb51a010346068809b17d21bf41848f9716b5034606980d1031a026c650835f19d23384362946c86bf06345f4808b0a0e05dc0d4814f05f2026c23780d301a213b40d685430ade1fc43f987f51faa1e1c3f48d01016604e406681c1097e4be4996880316590b7621e8cba81a7063404d8be916b602f4a0d40d1831a026c6508bf70dfa13f406880d317d2022c9a1846f21120dac8cb86c3077e17e41c48901120a231c47c84ed0dca10f42a18ba481a703440c684fd01361bf417c944101a2063417c93de81a3026c37e80d101a64b5c18440d38dfa2fdc0c6809b01a2034c6508cbf198e2dbc62140d388ea059c184947f25ae23ba068c18d01362fdc2aa84750c9605dc4d381bf01a2034c37184fd19420b742f18c63197e13b42a1856f18e21fd439387e917890b760c6809b17ee155423a864b02ee269c27e8ca105ba022c844836b23661b0c1df840109660f5440c90030f0e51d448042dd831a026c5fb855508ea192c0bb89a7037e034406986e3194232fc2768bb281a713f44868cc701160dac8d983bf08020f5480140d188ea059c39086f7205a1d54069881d233e005c00e88ef01de318c350913a813706345fb840f013613c40688ccd0a9e140c89f90f30af2334c667842d08ce1b8c66483830cca4a2c94640d1813603440c68bf705ba0d7c2a78503227e43cc2bc9377085a119c8888ce72852338a1afc2dd081e03446258ce10dca1e2a16ec09b01a206345fb82dd0abe153c281913f0af20be421684670e120d7ca148ce68e13338c8eb8b308abf026c068840f19d233841afc6c526cd0b762078bf721e62fc204dcbf726c2026a113c4d102ea430a068c40f031a2fdc2a984fd044e1c240688ccd188a44fc8798fd919a6333c2168467065250bc66487d510620e0c9ac40d18e1213c41138bf7031a2214479913f1fb24ddc21684670a9242bc1198c53102e206440f87e90f6641bc3e78fc901a2157c94d88f7188e23ec0b7832920c24d7c16e874d0a2e1c7438d835e8abf4b0c62640d18fa64ddc278890f121633cc66f855f0bca0e0c1e580d098a744fc9bb90cb09e20e5c62691910d8631ec77f90130e4e0104699455f8abe314c8748cde91e7103c5f84885881e1c242788397044e2fdc0c684fd0aa643cc62581ad02de1b944428ced065231e439388f3102e52148c848f389e2445a442c40f17ee43cc48089030e120e5c0c685530e4222148bb873e844f2fdc0c6840f09fa154c3848227199a44fc8798fd919a6333c21684670dc650bc66487d51062483a113cbf7031a1c2417c840f11e6089c6658fd9085a119c5fc8bf325362fb2699c5532801332e1cb86fd0c2e05dc27e85530922240c4808b2f19da33a42f584452536363c66b8c790e4e1cf439f8b5b0d964f4c7c88bbf871e137a113c18d17ee154c27e8177134e1c241cb914d02b60be4207849121e6240c4808b2f18f21c9c984821906f6421c3658b5b054a1934884828b016e4dbc13690ef044e167a479cbf7031a103c89f8bf0910b1c8427e8553177d1c265fb8553230e026a207c40f0e12332c401c8031f091c262b4809b081e47b45f7440f8ad2026c1cb84ed031a2fdc2a98709081e23d44798c450dca150c2b79037110a333c1548da52692334a207c7090ad2026c1cb84ed088615042b687f50fd2103c9bb87070bca34cc67992bd189934ce5fb8d530e4e4ddc0c684fd09da2f1687185532905103e27685410ad2026c221856d0e121fd43f4840f17e61794a2e8706881f2fdc0c6856901361c242768541088615b43fa87210aa6221404487e90fe61e1c3f887d309fa0e5c15492a51dca1b0c2349191188e2324463838307964a14a3c840e910b1fd43f484fd072e13b444286c3210e422c3d1804106f6161c7bd8b7e910b510c8c88b068e1306345fb8569013613b417c8709110a334c59486e30bd62ece2a1932a910b06342b4809b05f2518c2a0818d0ad2026c5fb855302ee13f417c8709110a1b8c22189a709da15b43fa87e90aa60e5c38394370bd61b0c58990870e4e2eca442c4ed0a82110c2b687f50fd22cdc2f5870709762f12384c55309fa05dc24884ed0aca1bdc98c84df070222145e288f3035a150c2b78d330fea0c9c384948f089e333a5e2c4ed088615042b687090fe9221639084fd0aa60e5c2f285eb110a2cc45dfd16525492e16332923b22c1026e5f8809b09da2e145df9027177e403c27685410ade1fcc3fa8fbd0fd2449c5e2934918912f169bb83e919cd2efe807818d0a0e022c27681770352053c5e28cd319961b8c5df4bc5831a0be480784ed0a822f142b787f31f7a449c6738ce328562cb2807c4ed20a6403c813d02719a5403e829937709da2fdc2a08d530ade1c9c3fa87e921c6403a857c6fd0611)) (q (ReplayFast.packedGroup 6 0xa8405b85070116079c82980bb02ea0bfc6ec855306c2446c8ed86292476193417a943f092248bc57d83af23da34bc02c523b85161d047d4872504e948be0ba808b2366124428383c52046163c6c1921d85822dda40ac4ed035a2052907c4ed266148369068c2b0116079c8d98ac326de414c0a780b3287e308c27680d2a07706b481d8d00a41b022c0f391b315864dbc28380bb016e400c17f82f509222d0c54b4b4b959a13b45518ae1169629ca86fc5431a021e1c3f985709687159c06d8059268d2b0e0f3808b23660a841b08507283604dc56182ff168633cc05490031bb20a4c312865906da4edc81183c29bb31e8c10c85b907852d2e6ec93069687022c283836f134e057425693b918cd2cee27691ea9587022c0f382a10282118c23c842d026e506c1b085072236154c24780cd2366124417f82f504320a4c1448ac301524d54869802502ea01548f68aef15fe2c449068a6d16a22cec5a58b430652437a906ca5f09da05bc8f551ed9a624f3c2b951db8116141c1df83c308f6045430885d5268d2396409810991ca04228ebc33b036648847d684dd1fb607628e9d3bd051e084a8dec19f06fd41de0ee81730dd641da8cfc035233716e410c5197892e12440b2518789fa05749be51818d760afa8bbc17320e6074409f81af21dd440e2a9930b22061ce28b2c25f034602428b1d135007e4ef410c828f0b0a44960548274a243002c07443a3896a12f41d1511180d2111c6f64b6da5ca07945b691111ab22d9a88bc4f9288944468fc8b6309ce1b8c8888b6b0a9e29f45ae85e50a8e1b148cd511182aa2d8a6acca7f018d2d5e5b28b6916ae29d26abcd571ab214ea883c4ed04d1104e3e9906f0825423627e855123b64232880c66f24c543ce211842707220392878c6dd261e1b5a014c243005143a68189292a1c71c8483e50658c5a09c2409c541089615c2206c80d10261f4c842857104d21434258840c9ecf156c2a0927a9b4b05140af47938922125436e463f811e3d9a25dc4510c7d104e2098411097648323bac0df20ca078c2918527084a136c0e84511887e1c243f885111b4916061e58435019e152405a81ad038216043c787930f9e1dd4892500f8e5a1d523ddc2e70f752e16189867c8f770924114455d8aa61b3c84c40c78aba254c5af80c721a915768798b6a86d30da4260c54f16d50da65b3836916da2d7c5378b5d088a17943dd89db09822d8423390e2898313c422286e30aba0e0c2608b59170a05a40b583271f1e29d23ddca6f16ba140c807857908ce2d821b4cb6716be2dac89f90410e42153c8fc929106d213242be8b6316ba1d5421684670bca0d7432f8b6124e20e0c3dd50e396ba2d7c7ec940716c5437623e91f296af2d645b589c513b62d5c0168b6d09da150c2b787f50fd21b8c4018b630aa64b343814b57a1ba29d45ac832b065e2d5c5b78b6ca1bb4d545ac50c78a8615ba861c6010bea4252857c46d0c0e192c35447098fa63f543844da58ae209a42868da4802f005c00e80e49f071b4427d8f82a14f4c94185506583c64d7220fc537083d35ae2718d6a921706d448550618de6497a5d7c4e5175d414e2839364a04f18bc9e4501197664482807c43325353f362798fcc8fc3151c3f04fcb80424bc27dac4f52439144e21d85129f3f14149264f9b89ca4a7a726c4e9245d38862469064938f10cc4e34dfd8bea1c5a6f5c6cf2111345e35d86dc98c705bc6314c5b9a2e482c62d4da5896a1602288c5110ae1160606785810821354e9058cec8e973f54837874b0e9a146c9994d338b861b72679c28f277a0a22676c7f10ae133a639389e099c316ec36e4cd98e4e0c82667c35906aa1022666cdfd01fe3932665c497092a0b02660c38f08491e2e1e8939a85bb0b743c58cc085bb113c16e4ca189de05ac19486e7257a40442888f9e98c71b9c7cf4c5d8c0e0f0262bc5c10801314e00c801f06ae039421248f389da23ca626c4ed1c41312e8808c56989340440b584ed0dc6429ca1c4c458bae1bea2f8c5fd0be1031601d80c4978b13b489e45f18be2167a5d9c49325a52e9622a82689663262c21f8cba931f176433c490f88a210dc4c7490b856e4da2480c3d1084d23ee32b874091ef1b148c848f38a7e4e02463c60b07790e86248856307a2116c5c183a0910b158c883481d8fa63f5428d851724a10dce1b984a88e3b033c9254709819e492425e84128c8f0f4422b927c8c7f019c085455f8ac62e0c0c643a18c8e50220c6c59f0e62431a06cc3cb019e4942068c12b02521aca04dc38f0fdd01e65fb818d0136034403c805f011203642af819f19422cbc2f583a119c20e96362912721e212ca1d0cca1165e17ac2aa84fd211a12a4361835b07420e0c66b83d10e36518a06cc0d910062fba1afc2b7029903660c6807901121bf4184818d00f2067c5fb818d0136034403c808909fa124402f84f10aaa423425486c306aa0d6c06c87090e36518425983a1103e0e047e483a5085a113c3c58407120a158c31f835e8e37155486e40d986b613c41e880d9074217ac5958543073f10dc1cf8b38874313c42598fcb074103661e983d10a520d542488381070623e41af4079831a026c6508bf100f2221438d80d1103a200c81b86e5189101e604d80d109e21c6c0c691b317ee221438e8079029e057406c84fd0aaa) (ReplayFast.packedGroup 6 0x79c150887f05fe0a349aa8021026e0d84399896086c3002c25a4021851a079c1508351065e4a441d7935505fe268417a83ab004221fc04583610a0e02ec05b874f283205943998195097203bc24b8145227619ec57d881d06461c9c36c8887277a08642dc8c211a323f446914887a3da0a2a40ec26d06321a7c1ed881d0a3e155c2b98d83266d20765c6853b0db22dda399c009002a059482943af85fe268417a802110fe079c04582a106c2141c1d7881d20a606a40b882c10b0e163c2ca88870f463fc4144800b0e65207604581e7054221fc01082ff13420ebc0a08463026e506c146935505ea0d8428381471ef6161c2c786111daa0f0c1c68f7902c90ebe05d90010e9d0a360f392910756022c1508361191a079c146887f00420bfc4d0874f029e0eac17a83ae8e9f022c2839053035205c49b743afa52232a461d8bb1193d0a3617f83ab0542079c045814108f22c740f382a106a2022c0f382a105fe0bd4a0d8137051a1d3c1d783488e9f141c39093db22c6358489683c30f4615ca1d7c2a103ce022c09b916322e50a3604581e70542050423c813728360bfc4d082f5075600841b08507103a45cc829912d035205c458e828d1bb2002c4b0428d851a08a42b9428d875e1d3c02290e50519207604581e7054204dc17f9162902b1d3c14944b9845e4f8c25c475f828a06e23a7d3b720450eae43f87b70042079c04582a113420eac0b4817302e205d49b785430e9e2a540a0842d026e03343a3474f89da079c04582a110fe00844d083ab02ea05c49b78543028210b409b80cd283605dc0b981690ada1fcc3fa8fbd0fd2449c2768b3b14d62a745198ad48e8f06b48f485708757079c04582a10a0e06a41d580bb007e0a4c045850703ce06a41d58009007e0a8405d800b05121894399c1e7011625849aa82748973016c11785d5078512d60548cf28757022c0f3887f0a0e06a444485850756059439982a106c2506400d83db0b060bd400a822f028a125c0a78569096a15943a39433097215cc9cf87a30e760f042ab842d0a761cb444688148973022c0f382a106c221fc44483ab0a0e50642c281a902ca006c1ed8733096a15943a38145092e053c17a85690e9e4e7c3d1873b0782155c216853b11161c640598137019a29cc2a18559035a15c43f887f31faa070425c84bf02de1d7c5868c4b07962c223a7c08b03ce0a8443f88890756141c2c281a902ca1ccc25a874721a64c8a3a3c2f50a0e06a42c38f7b277a16ec5bf4733828a0a8441b81d10e9e458c08a938c896b22242c181e705ea022c28381a910fe059400a822f0036150c1d582a106c2053c25a84ed0e66223406947338e8e15cc3d183c1085a11ec53085e70e651d1e5888a6b176a29a2399d1df15a912d6444858303ce0bd40458507035221fc0b28015045e05142a183ab0b0e3dec15083612832053c25a80cd027e44ec09b842d0166437c5738acb15a23e9456f83cb0ae62ac43a3869f0e320c8a25ac5430116141ca0c81e70352053c17a8733096a06b40598141085a15c43f88fd518b620740e084b902de3d9c62c474f828a006c150883703a2458c13a811527420a2a399c50715962b447d28ad7079610c42b98cfd1bb21fc41c092968757079c17a808b0a0e06a444485870b0a160c150836110fe50644d080210b7217f42d985b502ca005400d8497028a08bc1ed888f0e9e0eac09f896f0e761cca530d20f23be2eaa25ac0d3096a40ea399c13f07b615a42ab853b0e664c14077496fa6aa03ba40ac81514c234723a7c5070352051424b82f509be3ab439d84970ad2155c3a78350911f15946988675111e36046ca8d930d0e2d4a447c52b0a3e1d02444c1e70116141c0d4887f05420d8476a82191112163c1c586db07860bd42c78f7b02ca125c5bb8d82911b02cc4b0488b85ea223a444c1e705ea022c28381a910fe059400a822f028e051424b801b04320a841b08ed52832053c4d08021111202cc446828b12de45fc7c8864d0c2247b41e083c3085a045426c84d303a2222a4b7c1e70432022c28381a910fe05940a386d9151122360f3808b05420d8428381a910fe3b540b2801b092e05140a3888905ea0054117821928320a04446847b12dd298627180d3156125be357862b0cfe434c13a488d850202cc0f3808b05420d8428381a910fe3b540a782f513420084308857307820f0c216811509b2134c0e8888d111f2d5440ac815169522368bf896f11170bd42ca86c107b61b0c29d853d11160ad45a4488b89da50dc37280d314c1222610c81e701160a841b0850710fe50644d0802128360a4c67986110c4a0f0c1ed859f0cb2136426987230d821cdc29d402190fe079c04582a106c2141c2c58593001e008417f8ff1110e05940d448878116141c26d8c6728a6184243fc2a103ce21fc561859d040a08042c582070516193436b8b7e90ff022c1508ac305fe079ca1f887f0402080c2c9858b111618442b9487f9586080410185930b16081c0f3808b05420d8428382ff05ea18448d68573111221fc4478887111a10cc372854116fa50da561cac305fe2682561c1e7011646cc24882a106c2141c56180b3017602dc9b7900320a605d40a782ff05ea3764906911b0aa6476c3148b4324761934917921d21da47b40668a5f15de05bc81d521d80b208ac2c7921ca45f))) (q (q (ReplayFast.packedGroup 6 0x42d419681d5063e0c8414c8e628a2f10f43328516a507437c26590b4968b02d45a24fb79f6e3ee40485203870610e4332928324050e8e03385e508a6432c40f88211f9240941d152eb883219ea96fd25704c91dce21a8772a3af11942bf508182a6451c84090bca39f151c27991cf23ad47f61c18665019e4b7c9544785835a1e148a350bd89e642f221dc0cf08760e0c0b591fd11154b762a6881c9bf302d46fc52d788ce45ba969d2f720a148b6033922ca5a315a406350e989b21ba49034fef9fde43a2037c4e506ba10bc1c1806ea593056415a47b5816a1b9c94c816f06521e3c3c887870f6a4bac680431d863a0c9241dc55510754b0e35d8f7aa3cf1acc95b86b08f5b1c8c3d691e6a44b00cc91252b98032008c0c19372a5671bac3ad92c90ead4a9675182431d714a7e1208ea2a5370aac1a852978e2a15ca946d0bf0c254a2e1738d70a50b07a486e527d8c0e4ae293dc4ef113d0e862a883a0a23f2e1c3678553025a447a14cd1b7053149ae1158d710dea46ba92fc1d703aa137429c92c69f8308ac6b082290b2200247e05251803e008c0dc8bb2a49b1b9491d45d180d6174291dc1592475492e1a6802c91e7055c4795249a62a4cec39d481189f2421c845836f102148ee2a39316a45f07b4977521d83ca417a8b7c1e915cd454e2388dcc993f06b464f478980ce1e227a8c1ad1ea12e4e8fc91531b992e3e5c7843722dd2e3e5c98431171d48363db834d23f147b687980eaa3d3109433f50c589be0bb49f34edf89fa421a026c04d03320242126c24d2189172e24d8ede8443172c1105129806e4a8a5a5c7170dde1e7637482c087470e8c44545b189fe117c96e927c86cf16c41b3879d03f51f763ee8bae906707e40fa817324011f5e73284de838b05bc37383290389145e5a58cfc8a1f1bac894450d89da10dc2868c8f0fa61f5c3f888330ada143c3a4450d89da1b8c28b850d1055476e959930c99d3155467451d782aa127a3eec7dd0fa649c28e5c6eb2441464e0f68fc6a2f706cc29d51638e2e452c18344a18a8e12825a3c51917811dce05a87750ee62d1a89dc0310126004c06150ed86b64902872c54702aa06f286fc1e522d924062a584912876240444283b30bb21cc286cc549016a502a854c6eb244d414e2a9853aa07b07a4824503b836605cc0ed81d2a04705cc0ed934c81b310d406c500186360c840da900a9f4b360c3094109821215c23c2c7750f093de62db87169ecf160c2e786dd0e2d3c362aa865724d53c2e28283c492df106c33d47a78b861e522f6c6eb28ee3f1a2e6c5cd0c3e25ba207c2610c2508261048efb047e103a104c209048a103a110c2210f4e17b276ac1ad019e3e8a745c6e3241d1d761158d710eb93a26326931e9cef0cec8da4e738aa20dac2004e5da3f206748094e4d85122d6a6acd17b0add34ae36292388f7f179c3df4d1b81e60622050c0a10185144e10382050649071628981c4815702ac0744b6d9c1a03cc6de4b678aca4b42028c17500a12d964d88b618d8a25aa53ad37519e9263e68d8d2a92a70b5c5e3482989be189c4c744c1875a0252113c171044d1056313841507b50fa637183e8818f2d9426089db018e07ac5ad47df816a37fa260c4c116c91f162f393d8898313045ad47898706156c279848b02aa151c72681890d861de43bf87e71f921b848a485e30e2d13060c280c703da0794205895314ea37342a5816b0982054c0c280c7081637340f28a75035a05ac0f6895309e6019c3e284590f122d7a3e2c95300ce13cc8548fa289832d74870845f08d62d9c5b0858116bd0e9e8eb8369867606cc3968320818f0e9c4ed80c720ba15345ae84f31ab22d9c502857b0afa254c280842d08b2019c5b48b610bca0e0c8a487c51faa1f4c4148a7516da2d6a063c0c716be0e9c4ed8b6709822da41b48953089a2dac2a791f914fa2d8c5ae85e500ce17460aa87de898341245b543a789821ec21bec5d11b060e9c1be84fb0c2d382627481ad27dd364e06f8ada96a71a845a94d638e424f6a14cc2990e75348e197802c9a3b00947eb93a2993f0e0c21d80cf2395316e039808b03324a4a62bc1db2325312e2aa86571f5130e60ef8ae6976b06940cb84de937707944dd4bb182e6077c9a64bab84d600925c6c03302c92dde193874896ab02646db490188b224025a9d0450e5249825a5c4130fe120f6238864b0a9e1cfc39d883d0a6a315a5a4d0850fd50e7e2758383073d2d0e7dc914c9623152c7dc93cc961b02e405f80248ec3155484c41fd8ec207f23adc6eb0eb52c262ea8822813b186c04e4ae78a0615fa56ac6170b6a46dc35d86111b0613e436d4ad18c9e1012565c01300160252561c27f1ac529ae5358e611cba08d472f4a6b94d606ec7044a6b8376383411a8e0a94d329a416682cf058e3a22534ca6905920b447854a699ce60b2c73b4a618026002c0484a33835e05321dbc715076e185a4b7c221000a07fa4b0d30118720efa447c47909fe15da446c1e90f61222e27990d89113141c801802500f60efa443c335005921fe025903c903b07ac3d847758fa63f540d680d88e9f119c3ba470b82ea076c06d81d085b31b9c16c46d7846e090479244b9897239e41648f0c89730b341638e8a896b0e2c1e143af8a0a140424443ab8b6a1c2c36b428d802a006c07440218116) (ReplayFast.packedGroup 6 0x64073891b267e07c40b088a10a0a233c48b887302aa32846a286eb25ce4ae248bc0cf1c952286277843f0ada1fc47ea8011004605842b481f10032024c450816b035a4aa2450c86f10e6019c45048cf88da2552450c1551b5504e645388a105fa15a49db8139119e07ca43cd319117504e600893c900464cfc0b088b50b2e164409c84750cea230c45d81898cca39b448b884e827300449e48023267e05842b48879123622d42cb8591031219d49d187f30fea1e1c84f8139087a399c771866502a6219a09cc85f027224720c4d33f0ad2246c98c93a30fe61fd43c3909f031204e445b418990ae10dc772413989c606b40b590e502aa47ac0c480b3019a017c09c4ca190f622d42cb85910cea4c3443a48cf85ee228643c856912364f2445a85970b22228465088cf264e19d499948a1925233a445053338ad2246c9e78ca1835a0ca49a4920b19421e3427587f126664d0c9ac53cf86aa00440118bcf119e19945c388cd02ca4f3a43cd3c9276e21ec45a83550022165c011859110f221dc5c393270cea21d40b28665279f056474f533f86aa0044011815f261f154498741c3835a45040e191bb02d24cfc42853c98b22165c39692610cf24c649db91cb064e15a448d88b527924cfc0b48869252a3f543f88b3911614f268e58327109e450443453b7a76e417c45188af26aa216c42753b9a13e227a9dbc1e106b2124c9a78908a7471e0499953a1836626ea9cdc01f00324e36074910ca70307b48fc52438aca490a9bfc5970b3616442c488bea487221c921537d89f24dd62a983550022008c0af84a8a0eb41d49b2c33511c141d683a9364a6e7193435549a1887e10f442448c785f22682048c35500220d5c00c84ff118e11dc048530381864352929d30324a649c29b2c17327c949b6936916ca1b30d7486c5361819e3962568c475017a2b42048c091077d49b626492f5235d39060aa8e40918f0d541ab84ff08ee231a060c35500220d6400f854d0ff23eac23884f724da100432780c0923f03a40ec486581e200440118019119e44cc27d8505123e0584049886502aa36da48bc155116d21964328067122d4d7e45a85970b221a043328675090a3daa423c437108d4d763f893a6a4cb499494a487786aa0044011801f003221cc5c388769237150c2a3891aa6b30d544898b87122d37e60678df88f131e2447844b782d612da999cb390ae2215c216843d12aa217a998c47712a924569958fab12294cae28087f8a63311ec4aa49e993d23bb298bc35512422e1c494491b86aa246a986c6651cd9246e4928b8712350cf619e91b4a6170d54008802302be46aa984c6ef237d2ece3938bb2a60f40b491392b89767159c0d98bb2a5f31c9c1aa80110b36008c2c4873d02be46ac36d52e7a5ea507a921c72124a146fe2b0850126e5467e12e919e8533078414c51338dde159c0bf9372a24306b49219294a23f14c429584de9f13147c2908d829e2f149c78b4f7f8e4e43dc39f4c0da5ee466a5c0c553210d290e2a685768c7b192431e4a338a9e15da4e1c5010e2d1f0e2a1932d097e0fda3a4c5c31a2d0df612c939e82f30d343a4832d17c21f0c4e18179181a154c519832d06620cd41be8bdf178e2f9c3738543265a447a1becbdf13da25947bf87f5178e05b48c18bd709f23e220bcc7c3065a2f941968be30aa612443a4832d0662159c27d86cf21662e1c1aa80410e7a04b43918a43170245fc376830106061c5c1be817902bd2e061008a888f871d241968be122422e04519833106961edc3e1896322662bba3e1c7b714660cb44b2845517ba2f8c578853f06061f0c4f64b8193862e02890c9c3065a44845ef832d17ba0cb419892e7178d44864e1832d06622f1c5ef8bdd13da14fc957911f85fe2bc24e1c32d06622f1c3a48be1146625944e1916d17c9270e281850109fe27b45f1918317ad1d263a4920d0e9228cc1968af1223e270c4f6511f94660cb44b2874903ca484c5eb806923f22f7453f8bd906622f1c0b68155219f13948df8baea16303d46cc4c4da73e1c5a4e1c1e523f2484c0b98c39103a140c232852703a20a344e181a91853059400491209387012c56580e88fa31f441f5481b82aa206a47bc8f7139a019c57a48f780ca01a44f84749865a270c5ef8be311ee2f9419a832d17ce0c9c2a98543261a1fc483787490e3224ec5ac48f7865a2f8c276833517ce0cc45e3832717ba313447b49c393862e02609d11f06aa2e1a606c32d17c9270e519832d066225945e388a7114a2f9488f8bdd1386055460649c3914e229488f8bdd0a86270c5ec864b0e761b0c8588c0d860627b2600c6090d552e061968bde946728cc5c081e1066a4be46128c2f0e9e437c8678c1309fe13dc6148a05180230744e38c0ca5f32e040f0832d066a2f7c5f2874f219e2f6c33d8be122ef199477a4a3394660cb44f64b8194660cb44f6885b1701447e27d911e97030cc41968bc694670c0c519832d066a2f9c5f186c502b22e045f2933d17bd28ce1968331178e22942b38173066a0cc4181832d03c24be45ee84fd27ca269c1a5907317ce2f8c373854317ca154c519815b004a1c2c06d853922ee1cf421693018d8650da519c4fd02e641cc0d4908b21de460451952f9865a2f7c0f0933d23f2306a978c59505814bbe0f08b5916d62d6c14cc1b30e4e)) (q (ReplayFast.packedGroup 6 0x156c42893071251156e1c184ed0ab61b8c3f3848b116d21462c88597003e0064074920109ba489c33f88b5108e06cc2b4835909264d3c393848106423dac13992291df9211e21f88469067226c43b813910a220cc42b489b8fbe21dc0f0832d02721bf400f801901d24804265886490ef417c09c86fd214e21d685a84cb0fbe219242cc1390dfa229c42c887710ea0cb40f0905f036621e62cd802305823a149a0487790b2229c19681b302721bf42cd8023003e006443a88a12681216645381390dfa216443ac7df09f221961aa80110046057c9f484ac90b3229c09c884f10b20784419939b10ad21760a99390906704e4276883290b313b482f883310af317c46648518272150c45a81e1107210fc9cd945910a120ce0aa8a488fbf154c5d9478989363a7a28ac83318d912de3f8856c838b0cec0d9801f003205cc62b891e8387244c465923f10ad04e609c8869117a070c2808561116a12dc0e2878912221bac8e5900f0a2a46fc98383270cbe4cc40b4928511e2327c4224789838a12dc0e188bd0fbe1e22425c1ed21b91f7e8279049267a153c84c931703da219c3618b7510991e2625b88bd209e24a40e2c4b7117a07143ef87890b36008c17b834d058243da3c4c1c3038a004400f854d1096030c00c813901ce22f43a288b510b21e246fc883e90b322d442c8e49019e20fa42cc5970b2219fa425c1c3117a1f7c3a288b50b2e16440f690dd0cea233c77a484183da4a423efc1c3038a153c48441c5838a22f40e18501116a15dc3ef88ff1082223423e847908e6215448388f1138e23d2420c1c50fbe22d442280cf003204e400f80e7038622f41aa884126564cc447892591cad1f7e3ef88bc90831d1445a85970b22241c33a86651cb51f7e1aa8b871211071645e81c30a0204e445a801f0032464c40e857701ce4c2c21681c512d621740d6816b0fbe4cac7d5891d23fa244a3efc0cf0022007c06187df123107160e188bd038a464c41f41c58022070c45e881d00464c2c0b085010aee10b400c8139003e464c07388b5019e071406187df019e390442c41c5916a033c0d68745038622f42cb859126563eac33a884110be215c8fe84e5038a05a498488509083033c27481551c8a38fc3328914896f22f40e185010ac204e445a88d3035a212c429930b11b613a42a3815510ca464c928857710821c6421684b71c8a23647d588d490cb153c475484ba67a23aa41ac8d506ba2362415d2bf0f211e26467932b11651c262b083590926153c9884515917a165c2c886eb0cf2403a09cc515117a04e4280878921be212c3c48011003e07947e3854d01861c2486a88d88f13234c3c4886510aa20ac0088023261623fc0b08155122d1e2642288b51056241c2208501226623240088023003e077c42a930b02c205b447f81550f123eac06188f5016a381a3c4c855108a14043c4482b86aa004400f801926564cc4061882b108a23d447880b5106a077c42a930b0126019c92c8d9e906b211447a80b506aa47e492c8e0e9057079482d8011003e4cac061933106aa1c2446c884111aa4a3c46d4709803e006407493a08273145409c88df120632844924515827222f445c81e3209223020e1c8b9027322f40e18139114e42a44614139914e22f409c8709038622cc45a84310a820f2c43b88750dce20d43738877086215042ad8665113613bc0b6856d10561fc428a87e7070621e244dc87b09d610c42a0856d0fe21f4c9a580cd2046213a43dc84f1176377c4584875886221d44514877864e21dc218854118da40e442780cd09de15b43f887d308264d2c332887990f222c243bc1e1115d21d62b383550022008c82f9133221a4ba408f84fb0a0a057c42788b71162054c7484871882633b2437c0cd204510360668412838704e445988a7117a04e4384886f081a21a437588b525ea507c93f8327086215042b887f11faa070a206c8bb0b2e164433a88c3116a19942b488b508620d541ab840d1dea3d6c7b58131025611fc71d850507ce3a341e1486f90d222d445e81390e1222bc98c88b109d622cc9d387f5213e21ac436c303109d21ae277815322791dce27592710fa64d72384c139117a392c9bf886b0032007c073883f0ad222d41aa835710da120428286070786017c6a2843f0e1221c443b854109c615b405a87fd0eee041a384c355170e10fc4378cfd0ee61fc43fe87090eee197c085829526e6226a437c773123121b61aa843f12aa21b40678e5506aa2e1c45b88b306ba22c2436c3550022007c438887710de0d74061925c90d722d441f886b10ea033c43648758ad2121400c801f01ce22d472c883e90d715a42428019003e039c45a883f087e21d49b0886a90eb15a42428019003e039c45a883f087e413c72c80cf10ea4d7c43d4e59887e3962725c59b0046007c00c88a7036622bc19688a126fd328619681b30b36008c00f801911431c9c18f938d058121960b9801f0032328209cc8bd0272219441f418982c20622432c8bd027215a443288a11c960c0c0fa4e4b916a22846a280190272007c0738e4a9a8b033c43448a19142229a650c0e9269922861ac8493269e2302432c84f09de22d421f88bd0ad2229c450891b0ada1fd484f835909264d3c93d8864922f22d485492f51dfa39b2467c6651175228645381390ad222d40088023003e) (q (ReplayFast.packedGroup 6 0x70c45e8b8712aa22dc458835d1db647740f3855b82aa213a0e1c1090386229a25dc09106b20d5c212845701be21a408480cd021622e434085970b3616442c488bf02ce22cc22188b110f625540b58b3b1179115e08588b9107e042400885970b36007c2c88589117e059c45980c322b9042e084809108ca042c45781ed03ca1cba085c091021221344604109918204242a7810b118e22ba085c09102120d5c1ac85970b2219dc211845f116221dc41f80190022042c427809300ce024422c88b3107e004400f80c322d1042e084887701220d5c1ac85970b2219dc2118459116620fc00c801f10f2039400881df260504264578109117202441ac810b10d2115c23191fb1e460334427845d89de05ac8f54457821621a408485910b2e22ec45c809106b20d5c458844f09d6236433b88791186108c066845d1166150495e88a30e8e0bd40b5884e8217042404880df10f9042604883590b2e0d5c2c888af0212191c085848908ae108a085c8af0c8e16442cb88bb1172042445888490fea1fa443e80cd021619dc46184bb117a1b8c86544bb917220fc45888490ffa1ddc3fa909f0f921fcc7de84550022008c00c84bb0ab6213c049933f00ce22dc0b08155094236d43458fcc897712ec436410b8c8e042c4574647915e007c00c8646821322bc00f80190212191e07288da821322ec41f88af117211543238109019a21f608588788c8f150c2b84109917620fc084829710fa22bc32383011179191e45788bb107e042414b887d0c8e13e43db46479172191c45985410ffa1ddc45d883f115e11541aa8357016a041c02f83c30bc64dfc4698e8b1185191e45785910b2e024432384578cee042e44388c0821322e441f88bb08aa02441aa835711aa22f428288df019a246c46581090ffa02d43bb88b30216115c90448df915e236e46c887891ab22bc45c88bb107e115488387fd0eee235446cc8d31181235604885970b2219dc43c8647019a3e4c45948d39a46229a467c6310e7d232e2b888b8919307849824361813e0d823a3c5430e8d231e691924280df15140374367866a497a017c02f06cd22d627b8b10914304bc8b245ad8b5a18da44dc1e52505225637589c2894313a4250489384a235a21d5c6b7075521362a78b788e5f0d6442642238e5e088a03ec18100f921e6796809090ef37bc048441f8a5e107a1bec03506f921d6143889490cf02bca06485f8aa23e0a42ccf070121215e967809085b305bc16c4855836e4e0a429c545136d214605e946e909b314c048484989d6521a423c4ef22791986046915684471bcc330407d80fa088a41cc54f127520d62a593fc9067150c932483188962392400c16b245918e60b989a720991696397906087ff096c9cf402b8b4a0f9c015869107fe18e23f3cf6f1e3609146f9479b868205e41a443738aa20dca3c4cf391e951c7e38f87891e0a08f47894789847208d479d471f9e563c841218efa8e3b10c44d146878f361c74343868b1dcd1c7676486831d8d0216283808503511c262c391a08a23433426e908e84d30cb406f8c6c827307a4a254091a6fe229c09c80910387224c39386fd0b3616243268ba3127506262a78e8881cf153c2be8a33019f140c0f74091914e062469180e70386024409c88b500f2240c42284ed0a22033c8f5865f02de507c4644189917622d409c80910386039c2cb85910cea230c45c86650dfa004401184ed218e14443f887d320de480c060883f1162231c9be818881cf070c45381390b2e164413486750e12229c04881bf027222d400f80190e3a4cf4488866500f2039c42280cf1c911c76985854f21321b0c8bb886721f62482384c54f0dfa241c99e92f884d3070c93641c590021c7a0e1c8af012204e445a81c509da1c2438e89a104d21fc47ea87d303851c760f384ed218e1fd484f886b109d1c264538d23118507162cb8591114e348c33a872701221c240e289270a9e4cf40f6873d2616219c42686c316ea2482384c9230a9e4cf40f6873d2616217c42486c316ea24720e2c091037e22d40088023003e006433288b9267a07b498580e702c2396c74f80cf107205544b541c3934222ec38e883e8183228c5b788c28123071404888530386237c3f3930b11b60554008802302c221a41aa8e711d2a078c38480c122e220d2384c139012222d443481c50386237c38488ed0dc6214c98588db02aa151c91c86c30022008c0b083550b2e164447186750cca1e223f3c09111d51c2697288d2812320c4434801f0032024482f883322191b560338da28123024445a813910d207143f3884709ba06cc38492f5211e3bf448481b30dfa166c2c4832d10ea1b5443c8ef2812321a43f38847099650b443481c503661f9c26588472892007c00c809110a203a44dd485180220064049801f0186215447a884520ae23c23c4cf750f123d6a423c1e503661c24484483383c603a23f3c86903661c243f390b512111f9e0f28908838b21a42b381390dfa05cc3f381c51062140c8c493e49063070c45c41c590d207143f3c8690386237c09c87e711a51f563ea883124051f9e2b3850303be1bf483a85271039070e43488af0386156e9aa88a68387229c42c813909da15a42b386fd116a007c00c832d10ee078444d850b108e09a43f887f5213e03a488692011066070c0b484dd0d86) (ReplayFast.packedGroup 6 0xbdc2a98fd299db0aac35986af1852173c315832b28f63dfa650c131233e1aca614c13b1a1a1aba5ebc535170645fa064c01b001a0322077c0ef18520aac1798c9f0c9a1cec1be939f017604da5cbc163140e2f5a077d29b06620aac6148ca10c9a1cec179836106fa4e7c00480bb172e03ba650cc29193f0bcc9244c29a5360cac1558c9f05e630a264fc2ab0c9a389478b873b05160bdc9918bb7204e1c94629c49120a530a657582e704dd301e2c786f926f51ffe5758ecf1d7e09bc11e90b91dd909be3ff8ece84173ba4137820b027a04dc009800b08f6025a5fdc46908492f6623d912e97af45fc8814ba3802a00240b24a1b82b2054c50d4b898aa6470c9698b80895f154c2574b858fd630ea5bccd830c292dd600593289697066c5a4c03302bd2c462f7904290a70f2c4294a7f852a041407c8ccc812737342a584f7092215847dc809308d650441d891ab14cf238c6d291e09493413c19786111fd61bd493f49e185c20c6a4e1c16b09de20ca4ddc06714cd26de02580eb01d206c44708a60934719ec2cd893c91af006c46b49a1a3f205924b2c5390a4e2782494c58f1fed23fe18d9017064123ee2aa88fa9003161c10c41d385420a8c14d834b279624a440082f70bda3f1c21d8af10a4e074c0be910b1496149428091f3233243dc710891920162d2c2c3858f08be184a400c29b160225941a5892905360a8c15093cb100247e4853916d0a9e1324265873d0e7e1b0c32986db0b1e1aec1788823221623fa4b2c29b16021c9c578495391420cca400c2f515ce4cf440e88010a4a10ec3ab87590dea1bc4591919921ee3f141608f7b08be0054006809524f124a69e5834b053624a417a8af126aa10ec0168b00925324a414d89cd14be271457d49298536273457d8af1124f42d443bc16913c920461638ed6900323842938fe28e071bac4508756887721dc57743f7851a30a216bc2d7267a13dc86f91f91b9a4e044f68a8d249625940b58be707ee2f844008bd71f56117c5ec858117b50fdea0b847717b610ec5eb42d797be0b5c5ef89ed0e06053c40883f702f205ac546470389da154c49387810fea1fa484f87030d86422c27c8bd71252227c5e3481193da13b42a985430f020fdc6ac87f502d205ac0b687e9151a2f1c90d892905e61b0c5eb8af1102201940f0896485af254c0ce82d692a70bd45e384fd09da154c84586c3114b46443cdcb4910410b5e99e8bdf05ea2f1c17f8af1114a03040d0908312a62f742488543255e2f8495d879b1db2357c76b805905ae3afa4a9d33d17be0bd492a8bc68a8315043be4929924e13ac86387f50fd21c1c2f582f315e1249e37186e517ce43e45e3492383c64122400c80103da25941d1c6e3074520064008923088a2f62491c92517b6248c493846712ca019c8fc8bd90bca2f740aa8d66924f2f642f283971fb2501c5ee4923924a2f6c4918bd4924b1b8c3ea87e9219520064918bdb14fe41745f08bd709e21794400947317cd20064918bdb14fe2f8482e8bd708721534972881d151a28144f6880112c9248e22c854d245e15f44b281e5151a2f940d681eb13da05ac7d58bd708b237345198bdd098e05541d990bd019a3e82490c273258a09c40db853a8c0b18147c6491fa6a2076248eceff21a2404a48dc46523e5246605480e8922f1a8435183c4922b160c69a46c18d8e1b02489c6570fd9101e2aa840692231e4c38b4909840a2e1479349078aa22212481c4fb09bd23fe4a289cd14be2dd457c48f591ea301c2278bfa91eb110c225896891db1cfc2aa80c28e531ca43959079207d23ae004922291631e9c45848e582b2054c51648e3801647fa46fc1771fde0bc246dc70b2349236681882f091a713ec46948d586ae024442c80190cde10aa469c5b50da21c5a465c9531d7d230e8e98e4c91830cd40f0929a8b6b16dc2da9086917f003404a48bd839a0cfa45dd0ef035122e62ec8394916f281c25c48b3911e07ba458c7a30b8643c2453c03f2335228e3d184a891431c843968be490fb11641e89217235121ee6ba8d6d046e34da43bcb030652297a162c495092e0c4c16f82c490db0ec48fb486984924a2a249c49509264ada427c1172391212612d919a870b124424b8384907f0bdc36d47ed806e52222d9c5b30d4a184a397c5cf0e5d1d2e1738e6a8e8f04d42bb472f892a124c2d992b48dab00e48cb41618922125c0198160813f00c42498497013e51520b0c19b02c1131626184c48c8f3f843d390868b37160c2c286768b133cc47b8823f1bed006600c801f01c9156e02588a087cb139487543e387c638cc7ab83e51eb110762b184cd083a14ea1f1c55b1ed20f8c71c455b87c20f9c71a44bb888e379a22bccc506ba33921bbc0e703e90d56272904a8633005400d80e4862f15342a78b8883870c6418b416785f60afa085c377250e3de2084d2a724c5030645781090122059c234883f0182116c45984611162004400f8019018602d470b81dd109e024c36a40c1838622f408588b9012204240b3845b11661504234883f08c222c41ac8357003e006443480e508561fb432f866f0d461fc446180c10e9622bc193835105ea07c20e1c10b1172059c216835511822e1c45b810901221184458845b11660d7445791dd0606156a0b3c8af118212ec22b810b117204241aa81671166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c24892770e7e18ec676915f07b6299c29d8009001a02041329031030607840e78350856b1cd48aa86ab0bb2175c88f414b81de02bc10d82ab25a2150416b8aeb02960ad4137414b95d639ac15582b52861008e04b82ab043602bc0778541104a008c1a684b905820afc0a58cd88047086c15580ef015e49dc1ab8541116e20942a985f30c7619141a8830d0972218c16082bf062a006c00680230e4e453467683db0989150620587b70a8117ce155821b015e42cc20583010a832bac7578eed04863b3a1abc2ab043602bc077873b0d560d5c367840b06a20c0494587fe86af4c942a9931f104a0afc25c421b812e03bc1ab8fe504363c5c29e8b5884370d5c2e1821b006a00449248201015e0aac31d854102821edc124869d104a2e242cf84c7099217822a0c2ab015e49dc1ab85c30436002c01a863b0be61cdc39a9249001a03bc7f2809703c215040dc834d063517ce29483db08d21ac420f813a8a83131496987b686af470c39d93d706ad14f6393832286af492425787b684170d645fd40af815e096c92440af81de0aac0578aeb06ae0784105840a85af22dc609420ba5a222446098b56815f0aac10592d1015e0c041318141056b07845ab42538baa094ca35813e841702bc105869b0c76192c07782ab056a2bac16b882508160d5e137825328610b5e155820b0c9602bc31d869b056a33f45758271125a167c2f785d30baa09bc08887ef0a810ad6138892d0f6e17cc4128cfd0b3d09c61ab835908460242105c0af01de1cec388830d0f6e154c412931f0e7e0afc29a84b9094a100484940af8d4a1cec234809108f603bc15580af0e22082c12d830c84171cec496820b0f6e14f457585d504dd082e39d8711125a154c105873e815f1a9439d8469012224b4077840b0aa61b3c39f80af041722dc8bf85f3061902be1008ca10429025e0578097041607b40f0873b04e2348c98f85530f1d09c610582d704e2102a105c09705ae03bc155820b263e1cec28f85210aa61edc853871300b21ffa105c2d70556082c138c55305ae2d72057c2ab015e154c04b873b056a11ec13886ab125a14f43b9c58f0bde1b6a138c2d704e24cba15ac2d705561abc7ed9033081604f2138cd230532025c39d80af0aa60ad454f420b8f6e082a04bc2d7015e154c2058096815f02bc39f809705ae18ec077827104e602b400d873d20160d3418f40af85ae1c9c832409785560d4416b864b0c762dcc13980a9015e04f423d80970f6e154c6ba873510e50ad616b82b504ce0ad4325863b0ee611ec234886710d60b5c15587b71582025e1398b73069a004c00580a9012e04da435c72705ae154c43982728ee70a642a184ef05ae081407787730aa6304c84c86c30ade21ac53b8c5f15091dce16b82b50c760aac3b98ac104e602a41a6813c8ee72dcc15ac2d7040a0aac15a8773154a4c7c39d852313861abc359883f0c563f6c4968bfb172e167c35d8273001623324e1c42d13860c9c560c40b06a12a9616b82b505562a94216932f0d5d2a962a184ef0ada21ae3fa909f10d52336828840b15551dce16b8772856b0b5c3b982b490e7002c05688e3098a45323b9c553263e2d7215ac73b05560ad42c2858d0c561abc355847b0a7b1edc3888614856b0b5c10280ef056a09c42a182ab1cc641a43b98a9c856b0aac3618155056a10b40778ba885af081407782ab0c9a1cec36182d71cc641a40c48d23263e09b429e85530f1e2a7c4668aa5229e1dce36182ab159221cc8ed8ad716221acc355943308d2197c5608773159d2a96277864d0e761b0c87d8c1d25324ee43c848cd8e761b0c4668c6521f62a92466c73b0d8623345dc8a9c919b1cec36190fb175a23344e18c49085a318458886b2953f03bc4f589f7140226e427186c302de0ca4825478f81de30944fc86c30f1e2b4c8a78a9e8f1f1b0c5e6878f1f7a128460a4bcd835a3e045e64ba98d661c4485343e58a8a0f925c8d323224a09f41be813685af0aac16b830117210b5e07790a705ae2f8a5cec64d0e7603bc42c907b2576429a5c8c64d0e761c44355862b0cfa4c8c5c7c00b273d2d7e27a8f3696bb099c832873e907f1abc2e786b2904b154c39186cb0e7903be41f82f7193e03bc0f682ab069a0bcc69b864d0c96191431d8d6d0e4e12341118d9b06420c6c296853705ca0b8c1708b5f104a045c57585730a824e5c5c186148a8302442a0482596be2fec2cf882516ba1a6c2ec8fff15d61c7c5c78ba9173a110c5c84b5f82621a94a0a4b5d8d6215062f8854093b70b3473f454195d62da45ae8b5f13b61504063482597f611a441284269b3720fc2a98d6d01de0d343938d370c76193417984910556366c1394bfb86ae2fec0484d9b836e0c7c49082e11df135d6471801b0016154c8e284af09f24a8a6b6cd370c9a2d6269bc83f0aa6327c155873f0e4e1c9469ac89705162d6245bc207116d20fe64f80ef0556102c3269109051602dc39d80d1025624b4357867d1a6a0ae441f4cfd803a3bba676c469205132862f9917e993f03bc64f864d1942034405d884899430aac0778c9f0c9a328439d85c304020a3c179939f001600340088ced08f633f469a8d370cfa1aaa6b4cd69047a08ec6d04d699b36091c7134d459b3a388c11f8e2c9a6f193469a828f05ee4dac13a4d3586563dfa67ecfdd263e) (ReplayFast.packedGroup 6 0x1bca485cf7d288d236697b82888de713643799206863b0c7437c88d888db056c485436b8c9611b41b58e729413282445d488989d632221eac5630df22efa1b5c3d5221e0dac236815b1111320e0d9872d0676144c3ef948e917705cc0ed907311751ce63698fa8822b1b3c859855321761c9c08a873898cb1b3ca408b868bf71bac2fd86c90dd622847aa4c61a2fe20e262fc2e91f490c76398831d0b3d1b463678e5c862f1bac2808b3d062d17ee27d86d10bf61c5a62dd2f704310dce0ae8372948f0c6c5238320989312447db4c29889a4902612c28d1f31307633792609837176426f4c198aa642622ccc17303b641cc2b381b30e4e2f34385853b0b320f6a60bc721228923561b684ac811302241548661174e182c46a4c158a4e42aa607c1ad15612ff637686e90c792fee060802497bb181c2828fe697b3181c28291a7078a1ac436385d923cd2f3606f9022978b1b9c7ce487d8a9a21f2566cae1159a29cc5e28ac697973a6474f868d1d052f162f48d66975b1394a2746558caa34425d4c12b05251f2e1c1842f0f952e76450902a9723489c5c88b708bff0a7c2ff4b978d862ee25c8c6f51f892e268d7864121cd2dc619d8fac864b0cec0d9832496c73ac4763823f1b792b2e0188acb018523b6476829096bb3c5c7a74b5985fa024428486eb0aca181c38890450a1e125456b82bc95f30a2c169828e95af00540b8929295a70a2c9f5828e91ab0f1c96f435986b22352568c54f27312b3e59e854f0d9a1ce254ec58f15392b2684a9260958314cc0e84aa5a08e14c46c14a9f9906329c6418c85190610e464b4613a5da184a54ec5950cf12a4606f90c094ef155c9a84a0b82c60564738447388e6290a071d29d01c600922ffc6490bfe1aca4adc0db00b922ce14b90fe8a2b0cec28a478f916629f23a9c10717dd16060f3944a820f041c5ee87530b02041c5ee8c1b1a46256c181878e901700cc40580948b03041c2c08c1a93ef4bf4145495b85ea041a2c0d33d1829041e083858117ba306c45bc18925a118ee1c5867e8bfb19242fe86b28b0322dc601863b12d602d42c08bdd020e07941968f8f09964b442bd8351233209e470b463b820e2f742c081e5065a3e3c26593a10afe0484731458193ee305c54888b71806041c5ee8c1b0c7625ac2a781ad02d61604607941121022ff231dc54f1a4607b4917863a9063117c2bf463b8cf63bd460e8c0f0cca305a311c6eb167a188a2f9c0b51061041e4fb8bdd0be622dc6018c150c761e043fe877720be44340f080cd12d602d4225810700ca256a502d385090917ce60a8bdd1836348c2f98c1505ee30640a987810fea427c5e28a908be717cc60e49c38a6a14dc18f495b8f6e2be2466c5230a6a1cf241dc17906a1116e22d883b025a2f5a394c72926a522de1ee8736912307b450248738a86256a435cc29051d16662cc8024876b11d43278ad1076a1aca431c5550cae4e62428c2a306a11ffe0ed905e8fdf228493047378e6e2f721e9c47507a51e3e5e58c1916de30723b9cad10f46214239bc73718051d4e9aa8a908e6f306c6748b62882710f4209471b8d86312a323c40b1ce10f4e325871b0d66448c1e98b108c8b0fec149426983c209a231dc85b179517ce27787810fea427c2f98bad228117ce44f8a9c8baf153c2be454185260a243ed93ba898b219c0e144bf85da0bac7f744a39d0e30ba20ed2f70c8e4e7ca4640ab80ae133429d841d01550d5e8d583fb1b990c562b382c1057a332c35f917a85af0b04534409b8cda026a169c03b23350ad6103820114d1094e821873a843713bc6ac40ef8e4e4264057c5270645008e01180af0606193499e92ef16ad032627e819f168502be011830305ea0bfc0f382ab06a21cec05786b30d5611a4945809101de086c28f85210aa62edc0648253039e04dc33f832f110e44948068cf323a65052129c7530d6e1bea064c73b0556008c0f383030436154c5db835105ea02bc3598469012203bc35582ff27d603247df8b911a4619fa10dc2ab0046079c1a882f5060602bc3598469012203bc355873f27321c9433f41cf834e316a077c6ab0e76160c2c785930cd61b6c2a984fd263e1cfc1a48173056902be39d802306060bd417f80af125a447430a87730ba6154c27e8c0d263e1cfc8c0911f032a12e2057c0230556079c50580af017a11ec17a92770c16094c3ff40af80460c0c01181e7055600845ec4023804602ba04bd18f02ae12fc91b402380460aac04b864d051e02ec39d8fbf263e154c3db939e815f0aac01180971f7e193414780bb0e7602bc1ff80d0815f0aac01180971f7e193439d8201051e02ec05b8f1701de0d445ce83ff015e082c851834882973bdc1698e70822b19143258b87213a01048d392a28103358473581368047008c040803b274a414439d40af855604545de86b2810303bc0578023010203261558aeb0296073c7a38239048a3c940648de0839f0aac1218241046a37c40648f2e82970aac78c8f09048e08f46e88f010193049c02791cd0d61020607780af0f6e209401182ab24ee424c25c80c90581008e05780ef0556086c0118541104a0b5c7bd814b116e238c54486d309464dd4040873522aa0ad435581430bb601d603a82648103086c155802301de02bc2a088251ef6052c5b88a8909464dd436988e3116e)) (q (ReplayFast.packedGroup 6 0x1b0c8ea8c5319a60f248448c8f198d0c7639387810fea1fa43f887d309de0fa44aa875318a60f24647855304461244393851302a6150c5fa8be92722446c27c86c323a20c724aad1e517e90fa63938cdb25820fa43618d9f19a90e6639381150dde0f4c0b189551b2e3a646db8e9517160e6465c492788222f52438c9ef082307540f08411124e1e043fa909f09de227c5e380231be62f92208c1d5004627fa0eac41110e21e043fa909f09de07544fac89f179110460ea8bf303aa21c44fa87810fe21f4c553910d20be033408f80df0cf6215c5f6843d1476104c2088d8919a60f249a74aa783aa2f524faccf117aa443482f811f01be19ec42b8f6b087a3372438c9ef03ab27d40ea887105322a9a4fac1d5053227b2227c44f0bca483a438c1e120be2b6c6c980cd10e22f845f387810fe2104c5ed487193f62b6c06682f71b26150c50084b793ea27f421e841309da12da0eac1e10a8633d40d9832d04d242d40ea8169019a27944384cf599ea2a9c4f64d1f8f021fd484f84ef113e30fa67ac1e11b2619ec77a84a3195d2a9e42d8bc690e327ec50089f50cca10f443844078c9a02f42034a7b9fc2347a422c20b10890436225810c833713f40cd48578d022a9a026c24f0099182e154860a89cb13948a14545893229ea1b5c85706d5116e22d9066812f151404b49b5899e35a2490c92113692f662a58cf49767141c6cd44158a5210525acc6d31cd92aee0838aba9377043c4dd46c18e461b02533d19714cd16665d985988bdf17bc5ac49098c5624224aac95517b1022617c808886d70dcc1b5445b90ae116a56bc49715ad025e36280969ad3130c4884c658aa63192567c501159d02ae26980aa9a8b35a46a243b5854a0ed2743ccb518824abc5924b97972e041a742c297139939fe15092ee9ce72ee40834e6d86ea12ba733cbf317f22fbc28b8bec9c0b138c7024e6389363b0a468c207040a0c944684e1789f61c5a6fdc0c1229536ce060909488a311442258cb89523037c54884db03ad235627c88d480df17a403747e38b0641aa3e8cdcd020d14663f185190fa1365e84b941d0d65340e0a790b311c92d0e24c88e482af1b8c0ab45cb9ce2172c77b419b83362d0a65fc15303152e5670b83b296c317a46d94aa7923a2fe254dc06b219d09166de8ec7048a3a92229c45319011d9e5b0899288a7509c54d406788a61794033876721952a6e5538a9a93334a2433c498f8d86404c4c7493781fa040c6cb4101820237ea32ec65d00ca01a451b465d933201ac49b42d78892263201cc00d00720b5a1d6c2eb07590a1e2df82870cb926a638e89a8971732fc2218431197521fe087887e936b2e2c6818d0f085e34520a4c149057924865ca89b484cf189413387271241335e1ea8866997f32fc2178cd69cbb0b0429e47ad8d8e1eb272dc5e120852e263298b888d6f1adc9c34e5984fa3ba272bc5d5266d3956389873a9c9b028c725c123147d070e29d81c3015a19f24e0c5cf1381392601a939e9c8b26540348cc497330d3c1594215a36e137a109c215042616145cc47438a4a1d0a720c5252455101e8338535080d24d61a582f7126918ee2828f0b20b218ea3c5c4870f16122271fc5b91fd938ee3eb901891ef23dc4a2892e9c6b304454b49038922240a719c12b0a4a15da67ac4f70839184e2338612898b219c2628cf49c5b163c7b347d78ace1f5a713c5cf0b721852711cd0d0c56409c8f44e17898e28d23d4c7170dde0c1a3aac4cf0a621d522e6c7a90b9901360278031024e013267fc0f101c92eee13c92d881eb03d4024499f834607e21d6c2ed09bd01360268095075a0ee4862471d8e3a267a584c23316112e9e0b184b88c1702345d3860b2039270620d8fc4937700c48e4483189fe20c2316c62d224926d65dd8cff088a341a499c933144e01a44e849699376270403489b4928b25a40358944937701944dd4e0f8c4a409c67ad01f04e9168e8138ff284431a442d1822080f333d403c8abe9b4b057c6d293c09bf308ec7804df383c2417a53dca7b14b1236646c8cf298c70ca4631490b8922242a544cb870d9e420c020812d263a2a224a4cdf3129201ac4c54df380ce0194593491d97e619945f647318e6224726f7c1432389379e0f283509b6b443c04a4da38dc64bca6d0c5e51909367e24885532021247e2b3891e9b37022ca334d6d89fa0162105c09101be082c43c4d679f0e34da6acc5e7074934de4d394689a5745cc0ad90029a3f4a8c1494d1189224f1c9b684de8c2316d43084cfd8cde309480549f193e213e48e844138cca104a676c2a5017a347a43ec5470a92300a073c46501cd20362cd887c887310e42f2880c99b34c7c2468f9099431c24756413fa89a04fa406c6650d3220343e9906f24052d7691e91aa923b2a0c19048b589ee152c843891d1fc216dc1324835a44a22d23ddc4f70a96429406188e3106918e60ed86388f0b10d43c244158a5e10523bac72716b91ba621a8774864b1cb419246c18dd21b022d3c0550f7500a62d3802886e713f41b9441f8a52107a335d2630cce19ac88080912085327e09090f4992f1bb4874422789ae089a56ac71115a91056291841496db13ac92949dd84063f023d6c7ad0e75082602f820882af055c69540f993ba2db407c90b0977f152c27b82930516028ca2346f38df2) (ReplayFast.packedGroup 6 0x31020d0c55309fa1b0c255908302b6104c5be417980ea4d545f2412180ea044e9aa830317c5036e03a82ff022e01d419984111cfe15a403a93550666044c08b8b1f04160fa497780210c2e05e40ee817311c2292c0eb89dd0a4e14dc06d80df024215ca089c07505fe01d419981170822044c199807507d2045c2b48179034114465de93eb0e75068601086170542082c9aa81dd02e6238452581d713ba149c29b80db01be04842b9913511024dba090c2010f464dbc0a0897b08fd044e03a8333022e104403a81dd02e6082c1f4833303420d2c4708a4b03ae149c29b8c151e2e0484089851108063ff41cc45118b764f4432d8639176d068603a83e90666045c0d0817903ba238452589dd0a4e14cc28885130ae62c0a289c1730ace185c8b985070be506860bc807503ba05cc1f48333022e159c4708a4b03ae27742938533019a037c2888513034250542f9c6170e12360c30886fb262636140a0451380ea07740b991730352185c27e81070a2e15cc57b45118a72149c99a44b78d063cfa1f4c07526aa0fa44c3444f8ace3584560805888271e9c3d1803f264110460bc807f041607740b9856711c2075c826853301be164c2ce86fb039d0fa603a81dd16d60a8441d4399a8e239c2199c30300e9064637691b0822f0bd403ac11703221e0403a84ef073101d62b48075022e07e482f8bd4832327bc08bc1170322221c27787810fea427c44f833317a50dbe26486f120350cce4a9819084e700ec061419186660fa40c8811709de1e043fa87e9213e054c44f827306de104c2ae8553096e2dea139c1170f021fd484f84ef113e054c3f483e9065a06cc1998727064206442088273089e154c5e884b7a59a3ed2227c7810fea427c277889f020e522c5e8427382a615746748273020e058c4028bb9059e39e2208c191022e1e043fa909f09de227c0a987e907d20ccc2088b7b29163ed408386c31831104e083816302aa191a139c55d04e5104619687270aba1eb42058e2087d30644199811709de01d42a187810fe61fd43f4909f02a6227c620897711322c141808c3d23ca3ed4083821b0d8630cc84484f9186a2e041ad844b248109ce5cb873a83230ccc13983e906620bdc0d987270642443405481170ace0dbc0c843e9866609cc08b815300ea150c3c082f70fea427c17983e90c9a1cec3619391130a226459043e982a622744ab427385e609ca1e9c0c10e6109ce1e9833103660ccc3938321022e0bdc0a9827307d209b418f82b9221a12340bf80750ace150c20881070aa60d9c05586f91ffe23dc10d44118f021fd484f815311321fcc7de88f315fd0fa619881b30e4e0c8482f856707d109ce179827287d31c9c9628c53081509ce08b833305ee0f4c0a9807504e60fa420889ae87d30cc40d98727064209b408b87810fe20bdc18f82b9221a12340bf80750ace150c20981070aa6314c1b380ab0df23ffc04c83e9135625343be899687d303341f482ab082e23d44a28dec88271e043f98fbd11e625c2139c33305ee0f4c19881b30e4e0c8488680a904e510464d987c312a10fa620989a52856252a1e9c075022e0bdc2a183d305e61e043fa909f02a622643f487f30a8615a45928b1f164211548f286e31f6a2e6c033810704361b0c2f1942500be422427c924721da2c5a1e9c9851312260c371932d05e6251a1d5c62d204e44946298bb686df48a474486c30aa639ca1b3c7df0aa63e4439c859e84e7159c0c8d2c5032209cc6298bb70e750cce19981170f021fd484f815311321e043fa909f09de227c5e982f316010cce03a8972864b09ac47f4117822e221c4ff42ab8922241a08bc9ed0366159c15589ff0e4e0c9408b8a1114b639d427687eb020e1fd462987e923221b0c4664117822e0c9415589ed065a27fc0d98727063e0c842b3833313fa1fac3f98fbd224e041c2a98c53258a24ec4fd4333974221cc3f987f51f7a1fa44fe9127020e154c27689eb232240dc36189f0864b28044f6832d036627fc39383210556159c4fe87eb0fe63ef489381070aa6314c962893b13f6045c4ff89ed03660aac88680cd13fa1fac3f98fbd224e041c2a987270922150c25b888513e617cc1798e84855727b419681b313fe1574393810702c60c840ac90551ce21b0c167840b18961cec73c9229100909a654490b2822f01d449740d78cda19a4129407580ea0f4c18583d300ea045c06b84ef0f021fd484f889f215230c206bc9ef00eb045c03a826907a6221c0f08d1f10ee433203ac3350e060784525888711422164155923106664b1c1b392d5061a429c37880d715da47147e59387075601d2134c3d3022e0cd438181e11496221c45085670a8615a420883e903661444866826918da144c32f84cb09a2136c04888c914ee283c52a844f06de020c63383bf0b9e270433c92f10649113e52088710dca113c51c4871946e2db451e441187a6045c19a870303c2292c443856715220fa40d98511219a132c26890a70aa2189c4cc91c487d3045c4438a2287a72e7408bc117082221c4277878107331fd484f89f4863b19341528475017a1d0c1e941d58c0e50ca08bc17f082207542b385430ad221c43c087f10fe61f4c7de89270366443419b905f0416033406b811f01be045c08e811102a62fdc393851307320c7466f8cf713ca23cc9c884bd19ce))) (q (q (ReplayFast.packedGroup 6 0x145408a88af11a22dc433890e70836197c37084d909fa11543df90c917d20db4302924512c20f8c59441138112037c3a98113100633ba089c0df022a1154044875309c6150c2b687f31f7a044a090c0df01122fd208cc33301c62e441b4411580ea038c1998c57035d038e01383c68113009c06f8335066639dc5fc40278e8a01d40b980df0ace150c19981b30112141c013811901c60cd439387df0aa6446c62983c902420454409844b016a1fc43f981a10f0e1f3c36786cb07d60d6c254814f228e146c7a7819b272e11847f386f31d59066e837886717ea2ddc190411580ea0ccc0d98089004e046419a811502431c9c7a7836a81c7046401380750112037c45580e312cd046601383330366159c09083350e4e314c1e481190aa6150c409844b016a1fcc3e788cf07dd046619a833301be04645f54121804e01d404485070666037c2a183350aa6123c3ef819b07ba06c40ad846d216645cc84589791326264436186e7024250da0d8c8ab0366191a0cdc7df033622ac308419b8aa6123c24890b31bd6056c2cc898c822b037c5f5402781be2fbc01383350336037c99c8bea8227449c5fa40278e8a037c455802681130ccc0898115036209c406f845105ba13ac2a185710fea1fa43f9807509fa12440d9817301be159c45580c117d60cd405a80890e4e1b0c36986cf0d96314c5fa83d72322167c1ea8bc885bb150c06f84510ae21fd43f487f300ea13f424881b302e6159c47888ef19720cd405a80890e4e1b0c36986cf0d96314c66183d709da167c8c883d5188509c624883d1269e0cd20d8c19b0362037c5f78beb0417056493741d78b22165c33b827083370ccc19a80df023333a45ad4115866606cc08980df01e2082c19a87270ace075c62983c90232150c2b887f50fd21fc43e9809105ba066c4558be9022a13ac64781a117ea0334361910d28bd066e2b381d7022603c419980df04160cd4393855300ea13f44858569090206cc62983c90232150c2b887f50fd21fcc3e78091197623e466484eb022a02d40d083eb19b6384436186e30336499c37f42dd866606cc08980df01e2082c19a87270ace075c62983c900ea04642a185710fea1fa43f887d306e631942088be917ea13ac64780cd221a2f248c8871b16b5075e06f8543022603c410585710fe61f3c5f781d708222fa486c8bea83af046408983350666192c39380df01e2082c88986c3259104662b4811301e2121c06f820b0e8a19ec48e8f6a82270ccc3a2807501be044c08c8bcd108a210c19a8027022a264c371854301be01d45e6898b0366210c1d0898d088604544c993010343154c9fa8b5a8233037c4558333066a0244089874501be01d401381150c21044e19980df00ea0fa4199874500ea037c2a182dd022623e44778843120a2ce48118857081a1fc2089c113066a154c19980750922037c16e856903422e1c85981190082056c2cc81ae83431c9c27e8491012205cc2b385f301da262c4c884871326183c9e14119822601d41b9833501220ccc0d990b302b618e40d7411386661d1406f8075004e23e447e8843120a21bc28b408989fa12ac5c0814f06b64852013c07502320ccc0448bcd004d022606f896b0ece418a013c0750342141c1cb80df030a150c81d87ff22e6022c19385130612053c27182330226022448e867b1bea00043b687bd03ae1b9c70f874d105e3ef424f8d6b0b5e009c7c5939306a5075e6d18c4e8227159c03a81730ffe022c0d9870b22e6141c06f83090226408c06681db1f2e182c73341a181be075c4c9896b041606820ebc0df00ea408c81d87ff019a0c9c2898bf503ae143473a8c428233037c03a833307d206bc32d8091066a0ccc39381b300ea037c8118119011603342898bed0a2e0c743308bf2863b0cd42aa807502e60c1428482fd03b6113c045809101be159c5798e67063a18ec99a887a8cc311ec7cf463b8c0e155423790af0c4e18ea32dc0df12ce0cd4199865b029e01d406f9023019a144c5f4926f17d60244733831d16b5196e04880df00ea259c08cc50902e6076c18290232076282445d81a90626003408c810f1185191e4b3863982e6076c46d461192ce17ce0d9817303b641cc3ff870b1acd144e06f8bee8823037c5f643e9979a259a1e3c0df17f10cd606f8bf68667037c5ea42d7854a0752128cd830ae5082e4878b3081c745cc0ad808b1bbe05cc0ed89a709fa41cc31c8d2b01c61984173844e83af39d462341b181be2fa20d7c0df12cd048622a82d6822f27dc149411384a20f1c89b83c30082465a071c0252006256a06fc11301be01d49b28539066a1d6433781dd25aa045c0b981d715da06c40d78527110e4d5446080e905fe012c0d4841306fe2c8a06fc113110e045c03a93550a86037c090820b020e23a40ee817326ca149c8c39077110e3d8427e833503ae06c40d7853326aa159c2b480e3004a0bfc4db805709be1b8437a86110666483c65785e716450cce21683c5153d082e0ac8e7523be2f3c22a897681bf01d40ee817302260cd40eb888726aa037c048820b024239d408388e90c71082e03a81dd02e6044c19a81d701be024483b811726aa2f3c61e88c5186e18e421e8107034305648ef417987560742089c11700ea4d540ee82ff02f2044c27687eb0fe61fd47de87e9224e041c0d091912582) (ReplayFast.packedGroup 6 0x40b439692210de2291c136904f0db2041c27380751a320f847b885e7183d0f8619792210dc21cb43ac865f205a1d7482785e3149216e42db8b1b0e0a207c4078f311e3e3d747b98c1f046a1a647a5842d07c22eec2028c0487df39d45854121a09e024c09083b3a6aa0c34396902a8383054c3e14121a05a0704197848d209e024c09082a306b21ca41a892210b0e19240f38319833a42341b790f726c6003414d81168243024c0e084fd063a0ecc5e7831915de179c09083db9dda0d3c7a3431da09e0cbc384831d14923dec87b85b486330ecc5e780930382413c0108617161e179c18c43b381262c046138a2f18450c660f38eec85374e7c1d341c1a09e06fe049830c82430a5c4b140ff85420d42049c7b709220a6c17f82f3037e154c39380ff0ac213dc98593811136483404940ff81fe04840e0832d152507060908301184206fc69181210f6e154c393893b01fe124414d82ff05e62e7c54985670366314c18f832104d609b44fc815307de33a4361900b258646dc1ed90fd1f32247c20b816d17962f3a0dfc0ff024206fc196920d15b906fe07f82ff05e61edc18081bf24320c6c13681c113fe054c6158c6f152e079485a883702d2291490841c189ee21942a5848d05364b94396844f07d21d6491092890cf21adc1d990e6837f048461140ff82420bfc17987b7060203fc2a98d23037e483484c86c313f2054c18c41bf81fe1c9c3db8553037e124414d82ff05e607042b084f726164e04049d16d07d2209498f8cd9148e190413f8093063e12e40da88eb169641c489b8d8304c9024e27b85610922402c8db80152062360c0498264838303fc691812105e60c040e0815307de1b0c18ccc21173e4ed20e0c12105fe27e207fc12105fe0bcc18080ff065e483420d40ff8f6e0bfc0df8319089e06b4090829b05e60c04a28841b09ee152c9c0921921c237343fc84650f7620d460880eb1bfe36a472881c11c9e03fc1658791127226c496d897e883706b420d444f891a0a6c1ac8729089e17fc324820f270211c45df43b38a964e0451a87db177d0c660d6812105360bfc17987b706020ecc20d84f72702486443289c313fe054c615854b09ee1584a28848d037e1244637818b276a1de43618fd507d2484480991ef0a7200540a18319182244dc7d78901244a22d220dcd291a4e31a452883290dce13d483f43b382421edc1d9854b18450ece39681bf02421edc248829b05fe0bcc180885508361b0c9d9928908a213dc9c08dcd0eb2488487a867909b21adc1d983c888a327e4610815302d643f43728c6888371cb417f87b707d213247ca412182420bfc179841b02420bfc138444f86b2113a16cc5430fd615c416c8a52889f0a6c39483510bfe19241078ba903e1106e01384119396054c3fd8aa2881b39bc0dd8e1482430bfc179830102420fbc3618027081a1fac3c089c8881b009c2a187f5213e26e42778153113e4e4455043ef98321eda1f4d1d11fea4712090c7b70aa6348c17f82f306024264361812109da13bc4fe4121a18e1fd409087e9138a4b0450043e387a23abc7bd881087a34e5473843c9a88e1502167c55121ee4664805826b001a030c08b85bb059d0f1e3d187a7273e12a4006900b21ed0dd627e855121ee0dd4256815d1ef64ea408b4375878e0dd401e82ce878f030c08b85bd059d0e9e27e87a31dbe12b487b815d10023dea00cc01910f10c7630b8a490b060c721d0c1f106a10db67708eb7047a3b121b4c48d1a390d4e216812b2562091c71b4335885224847b182471e810c76524902111a90b76277816b0f063e9a16cc4491479017602e8bfa859f0a24149826d0cb1075e43c811f03ad09c64e289fe836317aca12419b83622892089c027137a216c54c40898606066c4e28a2280eb041c4018115020e01d406981130e4e138c04481ad02b241544af86c3181223ec5b4408981a60222105c015117d06be16582d8822b041c0ac84e3022a01d42a1856f035e41543628be513fe30ac08384e3209e0bf45e992bd185d06c62a192bd140506be3fa909f0fe61e1c3f88fd5035a05540b591ef1a3643920d0c8991395066e0138a8c80eb041c03a80d3100625c203ac19b00ea041c271854301a606840ac880320aa1b0c97181af1a461c9c0d88271257a2f0c47d80211a26082c682427196f623ec0108c59041631520d8ca0d257a296a0d7c107100630aa0d0c0d3020e066c40192e305ea27f2069c19b00ea041c271904f02b2034c82a82cf01661b0c97182f70606058c0d090990e760e6473c8301069a029c8cc41a194ba4d24507419b8336041c0ac802720aa1b1454a419b86060bdc0838159004e2a2c3fd89b8824330b49a48bd082330c9c4194115804e2a5a03ac10700ea044e4018be28113009c54a40758606041c03a8f850fea427c4f68155108d01d60138f850fea427c27189bd113e0bdc54c40278226037c013833301c6320c5fb40278226022406f8075066a009c390919d022a06cc1d3833b18ae2dc49148cfd063d045663e8c771cea30c2013c089004e037c67b880319cd044e03a811309fa037c07185690666315c28a817311a204545ad872d0366159c6298553092202ac1b484df0c5e1bd43788366822b037c67880e300ea0ccc08c811303661cb415581210fd61fdc40787f50fd215a406f922718ae)) (q (ReplayFast.packedGroup 6 0x5f4028834d0196154c98f82ab84fe09ba0bec0511a4621e43938093091a05f42ae8ce906060d440f885610a9e4d6c2809099263e1b3438886c70e1a19048ba8a4704fe0aac2b9831913460262155c1a10556016218cc573230a1782128cccb058200340b8821909be069c2b9417d81260c340288d2310f21c9c0be90f7063e14cc29680cb09fa0a6c02c8351104a065c0d1825119b109c6276879b258105f60288093061a4cf46918ccb03420d440d1819d003e0a6c2558d3115aa15ca065c09300a20c3499e8d23003f041c00f8075173e4bca04acb6f179d014602880cb03ca42d40be84cb274220dc26a832d012648740d99355012a0a8c150857b0afe149487b9199236e246422f830d0e2e24d42c3858f081d025602880cb03ca386a028c0931602032c02882a103da4e040838093012a09c48f9884b268a11e41a8832702aa3824563806b159909c604a80cb00a20a840f690d32702041c1388ad9185509c6696915915d1084627f87c6812b025418189fe812b032c0289381020e0a840f690d30a8e025417a8a5d14b215140ac86e3247102560658051054207b48699381020e30ac63792f280a3024c5808051012a25cc54b82f7019606b40a988990ef21dec7ea878723de451c6088c2b1816456422c87d083d7282c083409580a20bd44ff40518196024c028834d069e07ac1ac904f012a10ec4e68211129e09c41d9831914e509c6827843b129e14041388fab14be0c660b592330f22427c4458af48423041c7048a72812b024c065856100a20d64280836d209e07ac1a7834d07c2084499583b301320c64083816302aa02540328db68633024c197421187c2024c065805106b214041a6904f03d60d3c1088271020e058c0aa809506323a0a138c2710a960f243d183c7210d08461f080930196158402883590a020db482781eb069e3eac2a68a4301320844083816302aa025403283191b5d02560aa84e9012a250a108c85f18b615cc1088711210d0cbe2a58dcd083a0cbc5df43e1819601440f589fe87674cac280904f091a438499884770c0e152c8cc906d0bfa1ac41368bfd127a38b433f436d845635f402c85830dda24421acc0cb00a207ac0df432f8d4a15ca192cdf71bd2126c6db42f184ee374411a8dda84ef378436b8f0884230fe43224095a27a1de47ea89752532258a028c0cb0126014482d8fc70606041c0b18211064e0d2c13b82f12426026404a89fe85e30bc40aa8e091cc229cc18cc297184d0bc64fd8e851d9d09de193905b020e24bc70489428423058c8cc8351036b09e41cc409582aa38244b48daa80a3032c04a91f906960cbc2b08093061a1b64281881d15ce4b74290827700a206d40ca8b7517463ddc3ca803f059e03e42c185870b7e16e44d08b650df6137c108921323ae2b5a108d2eb1fa226b20dac0930196158404a832f061a140c573881d0a4209dc02885270a4a47e436c834b035205d40b882cf042209f401d81b5064501461868199006a08642c185870df6014426084de84ef024c065830d0a06158404a881d0a42016496e8ae723f21b64083834b04ee484c8eb80eb06320c945ba8f7701f20a4c35282f0864b0c9c0d4816906fe05645398b3f2242253a18cc19f15960a241898a6884ef0c34281856100b247e41e8819f16ea2e8c7bb8277059e03e4178c573129d09de30b905d1eee205204ac0cb0ac2024c1868503012a09c41a882a303a64d5c40e92dd020e148429190f72332016413b91bd0db22b9c28182f1225a06a40ba817101ca0b0438489291b9e10ac2c484a3131d0bc643686d90b9509c60db8270859f0d8407242ab8a660c7a138c01b0649084607c8b65081906d640082c0812b140c049872d271648841a8875915ce148c87b919909ba1bd49b181b50546327c0d48015001a3f147d78094836b1af47bd41a1845608a42c78115802a0b02065cc23004e308c06582f7042209c420840cb81262c041088543022a032c0d082a1036a09c44e58ae50f0250ac3be81530fea2b84563821b173613e423d805f048e08fc2f182aa836b06d457442ab8d661ac48d687691e49084661180cb06060bd454b8c2f17a62dbc61541a18342349c2a18211139225040a98065043508464e289fc8343308c3f587f5213e09c44a189cb02a606820dac9c514b9032e049904f205a032c9aa830c81970cbc816904f0126032c150835103ce0c32065c2ab065e488437886f5205a1234827809301960a8c1ac83510c7a0c640f840cb8196413c0498aff01260cbc827902d0e5a1d743ac92210dea1bc45238fc504da0aac186829b042213240da834f177646f41cc41b5861a0a6c3968013036a0b3a15bc0271699020e23f892106d900ce0198da480ef020c03b8ac5004a0adc17843a7969a29c44e289d6863b248438f42ab8196413c00fc0751841004e00f8012853713f418e41b589fa1cb42b2855105560a6c1b781b5033e104c2b94375847a36ea18ec3c7074d004e009800b00360da214dc373063a0a6c2b9431d86e613f4248819f00a236d2167c3c9059e0dd2108d04f0c2e13e418e40cba09e024c1d980ca8243091412182411b81032e0908093019601d45a740cb865e40b439692210dc2136426480930eba048482790a7020e12341f082a306b21ca41a881a300ea48ec2f580cb042237645ff43e1865e) (q (ReplayFast.packedGroup 6 0x41c2a7873b069a0cac39388fb002e024c1818021283a020400c80cb277a00fc2e540198032041a040c73b054202040d0828101dd032e00b80510606008c04980210c2e1c9c60a8f4f2132153c28f873b119a0cac47d82a11a4615cc0cf8073034e06649f280cb01de4da413590ee819715cc1898289021e4dbc09382bb0e3e03a47c8409180a21c9c009848d11f6005c01182a11a46024c07281e103ce07b40eb90990e7614842a990f7233209fc06582f70b4a4f4c17182e11f22055c04883a682af0bdc0f681e700ee185c285857307aa04c418e407780ee07aa065c05101ca42642a9801703da024c06580a081ff1094213838f205d032e049805101ca426487b80170342079c2a981630e76466413f810703da0a84065807513f2055473c82351cf903a6660892081cb03fc00b40e3949e356452640ab8a86086a00fc04114f5006603a83ef1841005e00c82a300a2005c1a7832b003e33a40e982950e4e0bdc17a8093015612442a986d3263e3874142831b06420b842968ad501a73afc1ed82391d5d02ae195801f0e4e02ac39f919904f2058c1cc40ab8ca609ec36d82b906350246083807514da45644e9405b9cbe08f4734401980a21c9c00b832b0026123417b82f51a46024c04886c319d2034c02d85610a9e226c0c4931f0032194c9e980ab092213dc6e688251892511c66c805309be05a40c082e301ca0c7c0d580e302a62bfc0c590fd0ef61b8c3c38951228e2d02071c92b13aa3a1471740ab865605f202dc0d3002e0cac1a8805119d20244393801305ee0bd404981f123c6443418f86bb0156193449d805b0aa6002436d80e9125a4bea055c01700a21c9c195831f05c20b9435d832104da024c17b82b702fe44342b3848d05ea348c07184910aa602ac1b340e3820e038c43e8b5102ae274a069c0170656014467487270026123417a8d230126034c2b0854f1136062498f801927a606d424884f71b9a20946248cd900a6137c1d68ac525ee07ae17882770dae37e20dac051002e0cac069854f263e194c04882f705ea05f60b186db05720c6c13f84b881a7005c195835100a233a4048848d05ee0bd4393809303e2478c2b3910d02fe0c8418f826d0d760b9417080d30922154c1b3893b0157247c0558ad50bc1034e35d8fd30db624b4329857313760a4a04bc9e513b1024600b82f705ea0cac02887271a46024c47d922906a242642a7855303e2041c04880e3184227e46028c1f0bce025a065c27712261e22050c07515f5005e02880170696007c393900104f60d3c00f87270e7e3dfc8cc92c30369007e84c93bf0e75005e02887270126005c834864d127648a402d800d201643dc196809300a2005c834864d2452016c008800d00122b4c1368727127614843ba8e250312007c18182530e221c4c3868183107e064435584df0832120200fc09300a2005c834864d2452016c90f801e80b74e7c08b401f80a21c9c00b893b20d219349148553003e43dc1a6809315a609ac02d818900ea028407c896c814314447bb8aaa80b728fc7249108803f402c7e9800d022d005e00f8051002e024c44d8d230121007e00f80510aba024c00b8d230032016a00fc093002e0144691830d26aa007a048c0e315f5016e02d834d2092034c57d405b802e024c18180510aba041c6748727091a0d440f885610a9e4d6c2809099263e1b0c36687110e1a19048ba805300b60c7c29984df02d245444e6405b99960852029c38b071e120a00fd33d1c31005e02887270126016c6b080170ace4d540d9832d061a0c8418f855d19960d440b181cb003e014c00682c12016161c2c786bd0e7609fc14085731ff60112029c09300b6005c9aa832d061a014439381b3063e0d440e5801f199633a47a7832106c23584061805300ae194c13f85730e221c5438790991f124a3202bc73b273e0a4a029cccb0ace35840488c2512320b0402b85870d7a086494b8e3a803f332c04c884f136e141485f800d0f39005e049805b06c235840288d23243e0b3c00c801701d64f8402b805319d2030c679826d003e1574181816302fa07c41a880a106261b040658ce91a46006484c88cd0e7643cc13f8f91075e3e242b9417d802e153c9ad909921ea032e388870d1cb5007e90f8d6127c2015c02980eb0ac6348c186933d003e0d340f5861702fa032a0f5c5070e66508c6ec88251d5a15ca065d3e1243e185c244857323da4e7c466401f861a4cf469180cb003d05f62cd8dd68197124427e829b09be32842b9405b80a21c9c691805b03660cb49d08f9906420c7c67482c1201624a4466873b140a0a04071896d180a22cc60f405b80b60c0c028817d069a15740f540a18b3637546748727040a09ac136902f213a173c2ec80a104fe086439d873f001200343898521254102862b98a3f14d5016e028817d19d20d3469188790e4e024c186805b1baa35c4494859b188a3fac05086db092213f42a9890b263e0fc47c885d909be06640ca88a30ae5028604980511a46166c7f58929188a35c46ea830d0e4e305439d8f4f1f22176412882ab01dd016e0288093061a4cf40be8ce9069a348c02d80cb003e13f42a9882511b2154c85294470142006c72e405ba67a395c1158e6b0452016c2c1858f001208646978319092235b218cc009020e1ccc5d186db1fe21e2c19a83248197) (ReplayFast.packedGroup 6 0x280a061c065002e006400e8b1d05fe287200ec06705aa005c03a80df0aa64fcc00e82ff03e20d24428401d80ce0a8c00e806500ea154c9f9864d0e76304c36182d5002e2c8413880c280cf005c07680ff05e6019c61d8333138a2a62033c0ff0f6e0c040768019002e216c0a98553194e260465484f5113e1dec372816d00ce43f464286c309f22a048438c8d06b630a207fc0ed00ca005c58e833301df27145314093802e0c340498075163903b600b809105fe27b2074cb0505ea273a072c303012502ae5908303139d02460328081802e2bc2032c019002e020404882f7060602ac049810702c60394824834d069e0794280935b0a9e01940748155046603b444c877b1f7a128436182b50e761cf432986570c821c8c15f8a69043200240068011030645fc84e8053223d03b649f93af1c1103a65018a1f126226f450d829706523a02032c23302b22ad46588989144a06b487d829700ca13a47d186c31b5e3b5406688cd01323ebc64e40e580320244181809300ea038e00b8bde8127124427d85530d9e2e1c859882526ea024a055c019012208cc00b82a30c9a1cec38887130e1a2b4c355862b0cfa4c8c0058c4c81271cf439d91c5140e01047c8852b0cae4a8c0a1819081230064119801701220a8c1a78093267a153c8b685d723f229f41db810702c60264055865d195a32240ac8b6081573bb404bc2330361024e04882a30102005c04b80910546020400b809305ea03a407680a181ca038a049c0950125024600c8233002e0244050933d061a0144607898514422ac40a988990ef21dec7ea8787275647bc8a38c9b019a2e5464840a1803202040488017012e007400b80970c9a1cec65a898511ce32a403a854301be154c3698ab1127645fc41f842d014228840b5856a8143037c558807505ea30f43da816f06523244419836b1111025e04b82f514422614654815300ca02aa04bccb5187a32b44c28ca908aa0ccc2a18d531561024600c8233002e024404b864d10721cec56987250e4602846358896814345c432684f70ff22f645df4097814200640488081002e08cc1868051012e1b8c119830d00a2153c979810709ee373407780ff155e287c03284f5094e3b546439411193103fe11985e7052e3d1c72b8c0d077609da077c931130624fc27a81532739025e55a8989144a06b40a9806509ea45640c38ed5020e1dec64e84f70f0e28d48a38c94812308cc050830d0102006400b80910ace0cc40bf809701db009c074c0e3194e28744c086e30bce019427a815322f21c1a048c23301420c340408019002e07c4074864d10a21cec173809081d3038c37180e5143a2ab465387c5130103963718543265a287c4e28aae81c732c465581c11449028604080190466005c99e80a10c9a389439d8f1715a6038c0ee817302f1038e00c801701024cf405080190c9a1cec361933d05ea020400b80c304e22ab461d80cb23822f12061ccab188213b445240a185ea024c0ee883a812b009c5ef40938466028406186e3012a2ab40498aae812b032c2f38095194d032e06586e309661c1c27681af1875032e40b8821241642145c240c3996232ac2a18e86814326044c4897716de24fa04bc64d0e763c5c56983ab03b1024e27685e722d62e92048c2331d9e3afc137823b1c923712040c019002e492c0408c17209201d45ef40838cd61cea040c019005a0d2c9258233002e01cc89f823321f249ac43187210aca2f7c03a84910aa613f4412890b1276231c9cc80ed07e2358c5c48e0f254e020c2478cf280ef151c6598cb7195e1b140ac86e32635007600e800f040208141f880c30c9e0a2a039c953061901461988de680332f9400bc09300e60bdc00b8df300a20a84195807f00ee006469183a701021b0c57d84ed0fd61fd43f492c12436025a03fc1ed06a101de0288d23002e008c040801900e637cc17b86c300ee27e4549807f1a4a34840a993b080ff05ac61092ad1042409465f40778126014469180170542008c040801900e637cc19582f701221b0c03f83510aa64c7c03b93eb273e1e9c01a827f222e0c6c30b82e10196351407181bb0c323a6a03bc05100e60cac24680170046348c150835103ae4f4c048872700260bdc6f9801901021b0c04980770142032c27787810fea1fa407180e515be4b0457140e5a55a2a52071c7810fea427c2a1845d05ba211c066805f027606ec1a940cb85b21fd43f480cb14a6295c27692c08197503c4fe40a182460a044f0857280ef123472b80770c2d01fe083807500fe038a048cce900a101ce00c80810d86005c0288073012207b482440918aba041c14c807513f201fe87d8a9280e700640df4057848a04846dc82471d55006604080170126079c00c93eb00e500661818051002e4cf4049805703ce0bd400c882507c5015e1818051002e008c049802103ce4cf417a80810542348c02b851100e71e9c1cc405799d2185c02b8203045639ac1148d610bba160c2c785911a5e00540ba813f0db613f4688405799d2185c3938d730ae6067c03f8073034e06649f2809100ae1b6c2a980c880af01fc2c186530df61cfc56980570a42148c087812701fe073a048c59d0d763f5c9b48bab0a79020602880170542024c048832b069a42642a78553020e032c04080a104de1e8c0b185ca8197014404890990aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc6e381fb03fe34e46c38003000a500c1cb806c801f365426982251b1e090c57e40018cae193400585530512007c39a800f1baa154c00586570512007c39a800f0ac2193400b84fd092205dc1ea818509320044242847f01e2022c1cb8d6f1a7a360469c8241000200bc3b68d870f32471c0148d8e803f195c0bb84fd0aa612442558edf003e00cea10852b0e79004627e849102ee0f5400585530e6a28cc00784d31b0236546c58d3d0d1a2484081801103763542008c4fd094a46544c8400f89fa12440bb83d510ce1be42c985912842137c29d914d072602b4882400b82ee13f42a9849102ba0dcc24790a525ee030c005800f07aa00cc8848a3312420042019c00f02ee124427e80330df2137c2ec800b0aa605745ac82f505f2030c859848f16f2032c159864d0d51032e27e800b0aa64bdc0ae80cb00233c541668e98801f003c0ae8b5909561b2c00880c30aa601ca005c0c302ba12ac3658b590aa600440078073092213f40bb8553214a4bdc0619187091e0dcc00583d501b611fc0f4848281b719342c68291263e09d2069c2091bd9032e27e8177001e00441b98553214a4bdc0ae8b5909561b2c0619187091e07a4a3e8553092224841ea807281870bd45ad403385ea154c247837316b6158c2b080a10c9a00ca050c52b0aa61cfa019c47f1242362a011c2f50046005c01389df138a29e2011c0d305e6008c19580df002e4cec98a8fa904264662011c01715d60bd406582f701be1c9c011832b0066102c2a980a10e7900ce75783d1058e00cc76b82e106fd028636180c301b61fd43f480a081bf005c5b540d38dee3e52065c32b002e15a403a80270922032c17a81f116d61c9c2a9873f06a2357c17986a7262a099c14a82a706360b8406940a189da4b0405040db804e279c4e28a8481970bd4195801705e60ac401385690741030e3c087eb13cd02ae0db826b0a7902862a1885d14ae503c4ec40978aa23b7a048c4450bd21742040d153107901fe2a993f080ef24b41264073a2fe47d2033c4fd0f464bdc9cf8ede80cb4bdc852829280a3139c36281590fc100b62d182748043056c0a6401d8a0a064200cc6411f2242746fe4017802e007400c802317c90066028801d00421edc9c082ff05e60c0400b8019012a01945568ca9143a13d479b8327005a4f12032c11300ce288450f8a1714060194276844902de04640164051803a0a8400b80bd00a211d4327886b00a2193c00e847500420a8413186b280a300843db8551003a02f49c082ff05e60c0415080170032195c43183f1150e333c12d85f900a2278c39d8e41231a01940a980671d36329c6d08ca880cf27140894065943a28844de84ed03350146010801d017a195c543825903c202f41508657051e005c09b862d13c5008600e801700ca4e040f6810700421bf4425934523e62104233805101562c7c58b8b15138e2c62028d1f3085a4d148248303020e286c0288c93191601ac54d835d097a473a028ca1f142e28540288a188043008404040518bd21f2a010c01d00ca4e0408381ed0542005c010830d02c6254c033854f004601fc8b685d714de014419383b7143639a404b86191c122882033ccb32702041c51181550db2058c0f68077112211f490986c5194a365c7494021802e008499e85811966025c1d2406581c600740328019004603c406d807501ca019c00b807301de273a039cb21030a150c27680e9164a4af45314067803a019400c802301e2036c00b806700e62ac44e28a2080e7007400c806500ce008c07880db002e0282033c02301e2036c00b82f50042019c65a8ab11912380c61e406789da025c0338a2f19624d2455740679882032c54c406580ca01d457d806500ea041c00c802d064e43e4443801700ce0c0c61d8aad10c22872033c06500ea041c00c802d064e43e4443801d0046019c4fc8e091525019e00b8021187632a404b924c80cb006487c926b2496218c39088870aca007401182a1002e12442a98825118e4e6460b8e0f00e6358c01084fd019210748d982890ae64dc40dc8c531102194c0528b88803b005c00e806501220c043db82f305fe13dc6e6806721be280c61e89771532054c27a81ad227a1de43bd8fd50f0e4eac8a38c3708b230d2033c09105e6019400b8c3e80cb007400b809106021edc17f920d09ee3734032802d21be0b5441282bf00ce05b40a980c301be2614558832922423cdc64884f308d6322206fc6e702da10b40c587790ef63f5494c893f148a1cec77f865706b6490455440c3931232d455a818b035a1de43bd8fd50f0e4eac8a38c9d08b23252033c931144a26f4194816f035a3d3463191210e32278c50b4065803a02443db8dcd241a0bfc180801700ca288c0b68153196e1b9c03381e51496484436190fd1965019e659815309ea2acc1948f5080cb13dc2a58fcb10ca12442b092e511421d5c3ac836f11c61d7c29d8627082a0fcc87383f5041e2a1a00ec065002e007403380c305e630ea061c0171639019e00e80c3030a019c151801709de2f9403a80df0c9a154c0f8873b12762144392832701da0bcc79b8a9881db005c049cad304ea2e3c44b401d8186019c00b816d003a2f94326873b0d86024c1808153271e32a2049c01700ca030c5f282d5030a024a00ec017003a2f92061c065002e030c07482f305fe) (ReplayFast.packedGroup 6 0x55c0bc40f781ee369a149c20d03f9040651984c7240a040421285350499040645b912481e703cc08042919b7636f411a8db885170a2c53f8dec851f315c806428b94fe24da144c2330565078600b89ee820b0c1c304830a81fb08cc2b9819f060d03ee2b381e081ef03f407b8d9c81e703ec0794101999a041408042858ae62bca0d0c2e1034106e62b282df05d2424455281b8806746e485080328507126c39b41cf8ac650d20a5c14b1d5d056e0ad8bfa81e729fc66680f31c5500462d58636801f14240e7400580220014348800e84ef06ac481426384c609da011c01717e50086010802280cb019401140938126008a03fc07f0045000e001802283b7076c0114117822e008a140c2d70045004e009802284ff29ec011427d880e008a13dc863004509e61e9802284ef33b401141d383a6008a0dfc1bf004506e60dc8022836f06dc011427591da008a138caf9004509b6569802284d717fc011426993c6008a133c7730045098e1da802284a73c34011425199d2008a126c839004505d60ba802282e705cc0114245a452008a121ce2500450906884802284570d94011410f821e008a113c643004508963208022841b0834011421f84fa008a10dc283004502fe05f8022842b09fc011421384f2008a107c26d004502e605c802284130a9401141ff853e008a0fec293004507ee329802283e3083c01141eb8512008a0f3c29d004502de05b8022817702ec01141e584d6008a020c657004500666e6854b09ee42cc3678b87104a04b483e873b00821c941fc92a30032209a0f0c17f284101ce0398022825b04b43698efe817b02f401141dd8a9e1d02060c79f0b9901fe060807e80e7030403940038182000a00cc0c10031076e0608b0c81af030406b41d781822b220e9c0c118c1073e06088ba838303042fd41bf81822ff20dcc0c10ca906de0608b88836b030412941b181822c420d7c0c117ad06ae060909c833703044844109818204220ccc0c122bd06460608c96831b0304959418b81824aea0c4c0c11cc9061e060850e830b03045a941838182089a0c0c0c1218505f6060818c82f303042af417581824f4a0b9c0c126dd05b60608ac482af03047eb41438182455209fc0c1254d0486060917e8233030482141138182439a087c0c11f21040e060859e81ff030426f87d703963eea077c5bb1a2d03b676c88cb1dad01c603880ed01de10d421f8d0e81df26a4038c07101de10f4220899c81df01c44cd84551a0d03b668a871d0896342200ec0c1003a410a074c0c101be458a072c64d0045038e4b2802281bf005c45540db8516008a00bc0170045032e2c192ec8193149468540c7a02a4f5435f87408187228460e40ab851e008a050c3fd1485022663b8c7106ba31ca03ac291004501b623d8c5c806705b486b4023818e2d6c0198075004615745b5402396b601d40198089004609a2019c03325a22d5c5ad4033804e031a002c295000a003a014c5530da616d41b885c68043154c9bc400b921a23e4332890480070814541400182ee13f42a984910002000ca10852b0a5a002c17a82f90042009413d931e804b01b419040218716164c2c8858f0b1a0abc2f882ad17660aba005c2f517a9000e00084fd0b1e002c2a9800305f20bd4010802500524f54161914d041646cc0fa8081056500be6e787e718f61a0c06140298052008417a855305f2019c00180010df2164c2c8800b02ee13f4248872708da00bc18982b30c9a389414884df1efa3fa2017c7270df216441b4839309be3894159402580521be42c8800b02ee13f4248856709be0e4c012872708da0cdc1b4402582ee124427e800300420f542c78025058500a600082f505f2000c156402585be3092010c2f90006000417a81770df2008415682b30c9a124427e83d50142237a010c2f505f2000c00082ad05ea0be400180010df2164c2c8800b02ee13f42a9849105664fcc71284df072600847eb9167068900860058177092213f437c800105ea0be400182b31c4a137c1c9855327e6164c2c88021004a02ac1a2912b003d000e17c82f509fa000400190b3005e002c2a9914d09521be40bb802925020322014c73f223e00a43a1402f8252049489840038aa605dc2c98591001613f4248815b0066000c01740338df22d9c2ec91ae800700cc00080030193195c15740c39e5e3c6411b8df0800700cc2a9888d02b6000427e849102ee0f5437c85930b22160c005837b122a387423f89211dbe362c39a84df00060e4c1b48fd700db0b7c29e403380020a945ad400382ee124427e86f909be0e4c818815b180e0d140648002805f1cfc78b852b0e4e18e48188345180d00a609981352259000e2c9859103b641cc69b4001818600042a980030a561cfa001c00b092213f40bb86f909be0e4c00085930b22163400182930516028c012846d112d000e2a98002803f009c5f8401180223cec7a186851e890046008868f0d123d22008c4b71e79003e7af868d0d263db2002c68b0d2a3d92000c5530002000e17c80668003195c005817709fa154c24880010502000c76f80332805000e00086570c9a1be42c98591001605dc27e81850aa6124439a80031efa508426f914d0726056c9b78f7680070a042e482d51ade36046bd8dd51b2a187c00785d51aee08d410f81fd0f421e946a087990f56)) (q (ReplayFast.packedGroup 6 0x112037c5011f8e04ac2bb405d8a02081c239801b0c4600e400a80df0e06017496b84670aee148c292852727f24984338816300de0cfc69a8749012202ac01d80b717f605b40a640919a6a3964686813b04b2024a037c05d0a02119c2bb852524c219cc00a852327f214848f992d7040e11cc00d862300721bac2b2902d04621c4418380910e920df4057869f0276108426f816900dd02460fe80db1c9a0992037c05d25ae1c0c193801b157e006c94a8a311056339202ec8a1040e006c00a804580de498200dc0390a0211cc00a86c301be081c37585650e42153c82492cb159e00648da926326b61b1c491903d0f1e4e6419381310256047c2338073208e176c2ec801b04ca083410a805d09be05a40228107144e0d544df4045a2a2011200dd1b5064e006c0748091008b060455d40398a0211cc10380390c46412409a935a80732b4400a82070a0200e46e691f30aee0474291852524c201148fd806e808b140401c85770a4a446419392610a4647cc0f1811d025e07b48b78dcd08e6005436180df040e1bac08580d3008a09546998307153a0ce4212838101d206346f68149033605ac0488aba8337041c4e88a290336289a0a4cc710292041c4e88a29033717a47cd4149a2a201ac59640d39b9a14042bb852524c219cc0a44045a3e604a403a8711064e14042bb85270a46078c08e812f03da45bc6e684731f8a4fe4212816309b601140f3928b060e0b7c0b1814d17f60794074818d01a62c4a0c6c18d012228a42228a26831b300c2228cbc807300541038467026a3f1c2929261153a47e401c4149802a081c037ca9d0073032c36e401b93f6041c4e88a29144e01bc515401581be081c28090e3112a00542398623003605242929261208e00e42bf92910c2500e60a48525007244641a583270a96005487181e903c627bc55f81819c122fba048ce0915722adc0488a64829300e400a85010e8e3f1a01cc0390fdd03a655e89fb1c12338a01cc0df112a0054280820721c611cc311801b044222542e780df002a140410390e308e6188c00d86eb007238fc2dc8181055a063201cc501040e438c00a84730c4607f401c85ed1c66446201cc89501be140410390e3002a11cc31181fd014600e430080170c56006c2e78751057e19e481692d7060d00e62e786eb031a36cc0cd401b8dd6096c13085f70c06228438181fd01b60a0c0eb4015912a438c06f82070dd614042b282af056200e412d85f70c060bec0c68db303ae0ad46fd81b9092a424415e8149002a006c1ca819b146a03a215ac62b0c42036a0dcc0df112a00e42fb860303ae063412d82b121c6081c2808dfb0cf2424451a831301d3188c06d403985620abc44a82070a0203a417e88a124c2411c7f68ff91c7e16142c381fd0cf228d401c811681d30ac41578895040e1bac28081b924c20afc7f6904f205a16142c380e883730ac41578895040e1cb439582b50a0214942bb8fc70e561cb429882b1055e225487180df040e15943a8834d03720adc15d41b9869a159431185b3037222f46c142bf840e49847f68ff91c7e161469a42bb9a6a0cfc2dc8c5e856f15940e68d351b0616e40eb42b58eb63fe471f8d34856322541038261056214945cc8fc68563401488c42af912a037c10386010c1a063480286eb040e225430085f501be06040c681d7055a183428090e31f56188c110c0db044202aa156cfc5033602a481a42838146066a110d3eb05a62252103c50101be0a6413540b1840e12e204fc62b0d550176299852f0162017204ec5310a42170c04f4047808e0882021c09d0086124492b85c50a621334261837d07fe0f143c983f92229076e12c87a2818b07bc95581f2813b0e1404e8d3b0376353a04ec6d50436005c01d84cd09860ac412c809c813f1cfc3c9409d899a130c8cf83bd024e076c0628d790402027c9f58283177a4fac156803b0432168429885210e82027401d8491099e130c6268a7485070a0c6a442ad9a9a0b446c6409d9b221a4404e8d3e85070b446bf409d8c3602743d787650c69076e1c2852f0a42076c20480410922125467082ad07ba12446aa8d5b0506350a156c2ad08de005c23581f50a5e14840ed84090082009c67541db8402125c26684c30076076c157807b056321241e142af802e0ab4235846f03f23572156c52f0a4210045de8402820f041c51642ab85c23a9a0a4c71509be0b8c0a442a788b21b7c7ec880c80bb1344266849700b901c60388d56854b2f7430384610a0a416401b8c1308b60e72090c58d0b2a0482151c66d0cd20462150c0e503fe300214fc5431aa5088611e8220804b1c9c012427d88ea09f201cc03b00710a768e981ea853710bc42940298ca200a20a1c0df0285081e10386bb02050a66390866b227109e606f85ee8333123413c41218332048439f40af8a4a02ba14bc54b00ca4f32040c08104d7005c5fb41cb825e02620c8c949126504060738101002e505c232829712364cac0ef8163032223941c48e99132a33442238cc48323039c08082971236077c23291f10a46148428080170ac2081421281cb09be1bbc0c8826b060d04062328100852f039c00b941708ca30e40b187530db229d45a18ea08517005c06740e7802e039c5fb40f7998a334422b8995166a391425d40f381e637b414580f6819f15dc067857c82f3) (ReplayFast.packedGroup 6 0x36a041c01701be00cc14c86eb002a061438b80c3038202f40418305012e42a410481f501d638d405c92c30e9238f41668e42817b40b45f240b981d638d472382c9058e38f43d38e42814b029416382cd047225749618e68814b3a8c16382cd1d664b0c72f4083802e07fc18340338a0a142427d84e1002a025c816872d183a020c00b8cc5002e28c46758ce519ba314429f80328107037c041409781be2f94041c0e5010502560df809f035501de00b8bc880d7005c583404382ee05c41604041802e2fc2017cf351bba0e6c7994029802e31fc19d81f280230294184400b80821cec128802900ea02f400b800b00d60042005c04104a200a403a80bd0016005c008c095018d002e02080290022155439f852b0a621cec071827b00ea02fc05c80bd01b6005c04083571f562fcc93980c9005e010c00581d9026a03b4032c01710ad002e00b81890b263f0c00580ec8087005c0f783d0805f005c040827b17e63eac0208029002201dc2aa873f0a5614c439d825101b60a5403a80bd0a063f8c3d8845305fa0be425f81a300ca185c021810f005d01de74782cd1e1d004612880170aaa09ec04b80111fc60d12008c04104f6025c04080750e7601ac7d5802906ae49cc00b8bf3017a0f7406d867b018a03b400882cd1d3a041c2d68077100e39f4060823704662d52008c0171e223c6c0088683100e3c6403b8f0105120302076cf1d059a3a7a063c1f507a103164ed8f02812f09ec1288017003e0d12032cb37164e2ccc21c8b2a8053010400b802900ea036c0a2801f017e401c0b280bf232e15540ef943d07ea4d3c368905d00822b440a4804115a2005c0408bf3052a2fd463a8c81087231c2014c0410e7600a40208075028a005c05e80c7017e036c0af816505661b2c00b80bd018a0be4125825103ea0cfc0764029808201d40a28017017a031c0fa855500523ff40328b7e8053010406d81ff01be005c03a8145017e15540b29007012e304c27e80290612048405240c784a2005c0208075017a056c0208555018e010403a8555028a05841fd815d0e4a02fc0a680df02ca401c052809682c33f64a1e879682bb010403a80b9017e02f413a4145828a005c0a3853d17a9056e0ce81ee829b010456880170299053e388873a829b0d0c2298ea9058e3b420a4d05d01020a9a0a1c01712cd012e43f804b123201d209ac6a312dd047e61c809882272e4c0b1410f8b0a160c0fa854f273219d40ce81a5032e162c0da8377039e0c2417284b8806710dc019410b89fa42940c14109833a07e204bc15f012e059201fc03f1091041e74e8e9f0d063a6a04fc09f015503a610486b2809338a4074804881ff403c09b93ed051d03a671c86911c6d034e229802718f1032e36586d3020503167bd82f9201102ee0ae815a816f3e640fa40af81760a4a024cdff009238da022c435008902b65fd80ad1f9d029636986cb0002040a023cecf1de23bb475f80471b89028631580030356306a048c3cb0cca10cc416916080e702d42a48bad175e0d7428c406f84d20104720406b9f56462c22c8dcd24e501967d480c680a7188408940458a9202d43c286e9029e1f345ae40438d72050c00086da807301ac497401d8936300a00dc47d0d65005600b801d1142498400d801501be1bac2a588d30d9204fa00dc01b0072081c15982fb003a14044509261002a44643758043008a332c35d82ef039d0116021801b0072081c1598305003a1404450926102c61bac12a805d039e014c55540438072006c10382b3002a0c1417d825523e607bc8549181174d007601c801b002a037c10385010aca0acc12f88a124c2032c54e80450a9e412400c935b15a209ec11280730086120c6fd85d9096a0c14062938900a642a400e816700bb01746a582cd1ac9017616482c71a8d0116103801b007222849308a9d0196446400a8065008a01bc02e854b0db901be15982fb067d01161038015003600e415988a124c2032c54e806521520112032d1f90db901762808015040e1bac2b2911924c207340e480cb0f2620a2029c703039a07ba022c30503dd00e601c8ad104d500e602280390a02081c02e85770036028424186230e42037c00a86c70dd62cf4039904700a600649d683c31f8e159493180a500ca058424b81a3177a005c0f7919d062a12e2032cf7d147d011628086eb167a005406f8207146a188c3638108807300e4280805d0aee081c2b2804503d601bc1f988a100ca1c0a037c6250aca188c39084c5236901960e19260808b011402ec2070a4a0c5c9304045802a085401c8501002e006c1038fc70aee011460b86c925ee188c4588fab07f20fcc182930f03de3f1c06f86eb0a02159407f88a111d622e492d40458a0215dc00a86eb167a006c06f82070086188c67082270b1e19e40eb404386fa1c4413d92630d8e043c92b84830bb20f0a01cc5010dd62cf400d801501be081c2908491092a1d542bb813f007234cc021827b090500e63aa8501002a037c249853122321bac59e85db0e5e124424b820703d60b1401c8623008a09945c684b8808b006c2908fc7002e01140d18284808b0c1c19e81ee807301043c9401b8036005c022401b8a02081c239801b0c4600e42b2854b1b9a223c446806f08ce228414b80ab24c201943158a66808b081c00d801500ba078c3a78fc70a4a))) (q (q (ReplayFast.packedGroup 6 0x11946e68017007201d42328081001e49d401e83890421003e00b803901b601d4232802901ae153c519884d098e140c0948423015e1a840074029a80a005c01c80db08ca020410481ff01ed005e00b854f04d5005e0408029002e01cc02382010072119439d824d0b8606ba023c01708ca00e402380e9015607fc2be94111872072c04940e9802e0402007c46523e203140ff80830afa504461c800f03961d8c05f404788ca0a2a00bc04708ca00e40744011802e0042081c017022503fe00b8d0281ef005c07b40fd802e041207ac017157d03ce00b845680f3005c03c40ef802e18ca075c01726ed038600b8dd281bb005c0fa40d3802e22b2067c017115102f600b82b2816f005c18340af802e07ba052c01703ed028600b830a813f005c669409d802e332204dc01719a1025600b8a308113005c5f5406f802e2a3a02cc01717f100a6023803908ca1acc00b805908ca47c410481ff019e005c5d8802880b3020403790e108ca00e410481ff02862f6405f8577098e140c21280d700b101be023846500721aca023c46523e20204870806f01120f640238143012a097412b827301e502562dc86151c4e174c2144047802e01bc04483d70a6e14d404090e10b7211948f882010aea1d3c04d86150552097409d869f0206074c0238c7e811311944ac842480df43842dc846523e2080401c808100de19a43508e27083e15f404480dd022202ac68680af02f10226232806f0aee140c2be80810d4219b433485b90072158400b841f040207bc07081c702fa343413980aa80df022403781008113022403790e10b7211948f880390156095c2be85770c2a140c5c181cb01ae024e00b8143017e1194040808322223342044c06f010201ce01d92fe80df119401c86af023a15f202ecc3901cd016600b8cd114263394025c44700e5011e00b832306420ae41a340438ae609940414039802e03945fb402f88ca373404086b3005e171c49e84650412039c0ff811e805f11946e6808123ee00dc418855b1f6100a6886830e8037005c5f6400f817e01a401c400d802e0034007801b005207e40754029802e006c00780e50e761b3c0068163010241249ad9171116e4f748d1819111ca02246d8401b802e003c072873b0d9e003436686c301be090c30482a103fe025404f86b3054607f40da85d91caa0df404e84df02d200a400d88b713de454463b4029a4fa495c25a401b89023f7c037400f81ca1cec10481fd06fa005c0728209015607f4077873b0d9e09f49ee80df017a03c4366802904861a0400786090542083404a801b013e33ec0da85d91caa0bec04e84df236e00bc98f81e521ee06241a3402f802e02ac05f8d0d01a60d04017400f8412005c07280ab03fa003439d86cd0d8e037c1218e55029e0c1c04e809f0d56024c98f80a105c60ba487b400d860a039439d86cd01be090c02180ef041202f40fe87a704323924004800d001e403409b873b013a1c340a78bb511721aaa021c017008622dc5ea4043802e259c18280830a12039439d86cd0d8e3c5c121804700ea012c05f8069014a03d4386814f05fa010c02e805901f9010e00b91810626010c1608ccb033206a426f838f051a02da07ec97d1b960b246d640f5802e0c1402380e5009602940418967017e01a439d86cf0d8e2e8c0a782fd02123dec114897d1b710296072873b0d9e082c40580e5002e1cec17e899f20162aaa025c0170106039439d80df1e2e181c15282fd01ea39ac025801f133e39ec0528e4281eb005c06f82a501060bf436780f525862e8c1fb822912fa065408481d11cf6390a07ac0170a12007c0fa81a9010b46dc5554047802e0c14072873b0d9a1e9c10c8e49029e011c3d18c67003e07d40424047802e039439d83050f4e39243668219001a0bf4805808312ce011c05f40ef81ca0a02045c08b017d03b614d87dd0d061f2a075c01701060c1c0758eaf058e0b3476b8e71028e0b845a4837e81d7005c1838311010603ac73882d105923bdc76b87111c920b847768dc5047e3afa075c017060e0c4437781630f4e229c70b40e3878202fa06bc5230a6a1cfa064c00100fd031e10486ae818b005c5fa40c3802e2f52060c6c303b902fe00b8be8817b11a410480e501ae1aba05cc01703f1025e00b831080e705540394083802e2bca036cecd1cc6398200fc017003d00c6018803503f901ae00b8eca80930b8408a822e808f01a46f282c91b6d00be01780491ea6394c07a8f288067005c3d44029802e1c0c3f780c3010600cc37580df00521c5c0c386090d360b7c1838279062609c2014c01701be00cc14c81c1017a1c4438187ef0186020c00a86fd18fe42a404b806b060e058c0148aab04b207c443489b5008e03ac71a8e47059238f2023c0290cce22842b282630aae13140368287008d01b60a0869d015501ae00b830501be00cc14c8015018631fc85480830e06070404b80b9017a15941b6871100d6065c0d182850fde030c06f803305321bac2b28c4d0f46170c004806d0f2622e426f406b802e005406f80330532030c63f90a901061c0c0e0809701721bac0358c4d27d60df407f406b802e037c0198299002a030c63f90a901061c0c0e080970172099c2b2836d064e2aac0cf80fd0c5201ac5978a6500da05bc3dc8e05106502e600b81f50171025e189874901de) (ReplayFast.packedGroup 6 0x26c21140118466021400e8057009e017c0618c6d138639ac1168e010bbe034421584e1034e006c03781e11daa05ac0c780bb0efe427c21680111f921fd48a4915b018e010200ec01d005600b4119821501ae169c06e402d80560074016803b043e021c06b403b805a00ac11980ab009e00d41008e6b00762fec0f280c28077013c01a82010186055c11680710b061e52016c02b003a0024119803b015601740548d61104600b42c6905f224900ee119803b273e01cc1238eeb05963b4a015c009005601341be802f8e7609aa015c04d006a08cc9de401d801208cc0d0804d06fa00d401593bd003900ae75e823d1dd500760048233005e068436182330f46013401a802b1dce384c76e83e704d6094c0248e69095e0072024c1470f8100ae11e8e0b1d6a3aec015849909360e1c02d402f8466002401d82190b0600bc024804d809a091c1ba40498b0e160c024404d9d7208ec6e0402f801208cc01782ab05a2016a017c19f20110026763800916c63ac411c8ea5006a08cc9de82391d4a08cc01780ab0a2209aa017c0a7042e3834061837d1d9209ac7d487610aa6495c76183e7180601b41c3802e801308cc0428ec100120b9c17580d701863e3c87b8055058e3a92002c1fd009a001202ac0a7042e0794016805d06fa3ea4135402d80aa33e46518cff0d0e001405c80228013021476082331cd608a402b8009273e00b2042c23305c20214735805681bb2ef402e80350539035e18d80c281a30bb417082e705d6447c04083ad0a660c7c061408181c2030a01bc0370101030601480c0819b3df46e440cb80a6038a064c1bb1c61031e2f585e9018a008c05291f2818301942bc407b80f61c0403a40bf81e2037205ec0f1017902be07880ae817704f40a140138026050a029c0530285022e0458142817311a40a140b788ce050a056c12b0285029623e81428137046c0a140998262050a04bc133028502560f18142811f08240a1408d888e2d12005c0270015021612481a08033304c00c4081872e0de203dc3c5017d01d61df80be80cf118405f401388c602fa008c3b9017d00361c580be8017019c06f807700de05bc0d689c503c213f400580c509da1fac3728b6f16761fc43fa8059019a09ac7ea87b30fd21cb42a9818b237646443838023064e1b0c16585e50bce004c3b08edf21160b6c05f8083002202ec10e800c801701bc03380770ad201d4135805900161b3c14f80230ec211240444075982e09aa033c06704d501c60bd835e80cf01bc06f87270042271406481e08073179c01c4065817e11e40a140478dc60e0c2f284f10faa48d43ec87e90e32011a01cc03901050016356800480670194011402f9d8200b61658ecc802300dc01680110b8a495c7f088dd011e019a008c02d006e00bc31485c123b223747f8808f2166037c0388033044a0042038d0b301be1c94008403381be42cc03d81a30066032407740338922135c0858171015a01d2017c02d0e761fb40cf84aa805b00dc0ed803300e23fc41bc85870b82058c016802f01022982017c163005e08ac534402d805a052c725812f03f900b651f8075005a02e40a5402da2fa15842a781dd1f5200b2038c03300e21cec367809680e300cc0ed803700e2154c01981db006e02340f3837b23b209fc2c38fa902462dfc9ea814a81030234038c25f022d00ce89483a9076200dc0fd88dd0fda076c44180330c52373411280df01961b3c27c849101ca025c050808d02ea03ec03880a5010a3ffa019c4f90102023401980968103037c04084f92116037c07281fb044a028405b808d00e237bc13b408182ea03940388fff1aea05b2038c5610a5214ac2968563215a01c203ec45f017d010e0f48142801b0e3403e93470141002e040800b01ca053c3558245001a037c3678095060a09b405180430cf9025605c816301fe39c2040c00b01ca053c359800d048a1b3c0ea80d1024e02fc9398080801700340728f17048a1b3c10482130436002c46b931309723f74012900a808741a4072873b0d8e1b34006820f03ca1a7c1098003036228fc02185db0d55024e28380be810f093c3a5408193d23712002c005004501e61e180be80e736fc1658dc280bb04dc07c814280a711ec05f402d8a6200b2025c389017d011e37f8631018100e62f185e50c7e02fa014c4ff017d005e56890e30b76436c02990b6801f00e400b800f0052050c10481fd0246246c426874f00f100be06d812500e900a6078846501ce30e401480bf01e2003c00b80390102011c5308a3f03fa00bc35085b0805f00e400b8081001e505c01480bf09fe0e2423283bd127a17040174047805202fc078800f002e00e40408087008d00a6078800f002e00e4232808100ba00a2023c1ff022d00a61cb80f1227602640ff81fc801f012c05f80290cda505c0078017007215d423280810126131c27085031c4601cc3a988b703fa02cc02381430e9e03d404d809501e606b440d4047808e1d4a049c073001e024c23285770a4e040401c84650d66003c014801703fa19a469a839109b608143a781730272040c1af80fc8127005c01c846500e607f404985770afe148c93440938202003a039c00f04120402025c029282e005c01c846501020e2427f94050f8e245c01e81fc8053003c0148100808f026c0258094805300e423280c6801f)) (q (ReplayFast.packedGroup 5 0x2ed40b1401f82b2139c5a38050803b001406188b704d5004e052804315cd002e0029049018a44fc005401180360f2c011800500b200cc1359049008e0312005c925013d00260f0918300ed0016020800b003e01047c287f31f7a1fc4002808900220784037800900b2482c03b82fd224e0312004c27b04d5001e128826a800b00440f0804107ba0014216844b0892110c218808b0046024c00d808f009601d4004807b24ae00f4120826a800b0104005801103c2001404183050082200c0624005800a004c02f82330082150c00f85710fe63ef43c3806f035a00440f080cf01a600243a984e3000e00740de9055093e1b0c1ad83e704d6009c01184e3035a127406282fd00ee4d243c68059064e1c0a013c0b3011e014c06580e50482229c74b401d801205643a9400789c6150c2b887f50f921fcc7de87cf00c60184937835d07ca06ec0a883ed1f660fac2d483cd079e001c40487710c6a03542f491eb097a1392002c013046601042a1801f0ae21fc43e98fd500de06b405f80d900d23b94002801b00ce02f2009c0410a86007c2b887fd0eee004c05f810d052a0012009c0131bda010400f801103c200243a98ee507ba022c035803724de0d7406440138082150c009802300a602e400d839f06ba002a009c0410a86007c2b887f30f0e00440f0806f0012004c3a981591a01004e2a185710fee203c3f98fbd0fe21f4c0d68559019e034c0dd801d013200243a9848b09c6415424f926f06c60d6c1ef83e70126004c28e801b0d6a009c34b924f0bc60e0403c40278c3a199433181c4803b001404b8dc480230104013806f02d60044970875280230024020400b8ea6002600580c2800b0014119801104e2002400e8005005600fc730823310ea06ec7064009800a0074015803f0466002411d8e5f005a3aec43a81bb1c1500b60028011046618c4138401d800a004400e80db233e00b200ec233005e21d400e402f800a00b4008919f03d500b61198009000a00b401f8dab005e21d40dd8d98805f00141198271002300446e280091d7e08ec767402d852200ae015823704763a92015c009253e3ac2008c011003b00241374011806a00141ff8ac3005d0026002802b001208cc002801100ba087c0d0801c80571754119822c803b224c06b401196120012004c233000a17541169430800b08cc004801d00ae00ac9528011010a00c4027820301b607f40518bfb092e020470080048023002400e802b254a004400e8057001200ac9528087003a002401592a5010a035a015c23d046a3aaa008c01d00ae08cc0278b73010a021c00880c319f202a46b088231386417c2ef8de319fe) (q (ReplayFast.packedGroup 4 0x26002800b01be09ac00c80c50046179427b84910ac202bc096807f1c6e360c0bf800880030014005826b09ee0004011800f22da00a400940018016001400a8001016e010c7ec4001889a02d400a80050016037c1358019018a00e42a584f7092215848b68a33025a209400f807d00fe1b0c2788001003603ac37f80c310321c9c98f87cf004e18c41f68e3706b6360c0c991aa8037037c0028ad1027e06da00ac00b000a005400d802983be0032013c0050016152c27b84910ac24294066401f84d6001484d80c28037002c8fc8004802b0014005854b004d0036002801b008a01ba005c26b0ea600340dd801d001602d4044400b800a008c00580c526b6019405b801b01da0222005c6c50016449c7de88190fca1dac3628fb503c1002e002854f0016008a006c0c30e4e0014006907c8017140c0218579018202dc9b3800b013900360618753000a153c006802b044a07ec5de8015004e058c00f87e30161007e9ad80ad20910056361802b0c62056400e802310fa0014044844d011a00a4519807d003e006c06283cb002a2f0402c84b1012100ae002854f263d00360068159000a153c01381631c0d009e02187b0801b022400e8023089a056436180050a9e037c2b0931f0c6208940fd808d005245b400f80c5023206ac0068d3b1c0e) (ReplayFast.packedGroup 3 0x6180070112001400580df04d6006406284f70002000c0048095001a005c519832700ca078403784f11e6d0036002800b01be09ac00c80c50a9613dc061872703c201bc02c815302d62d7c37190fd064e1b0c1f440098006007413580050016152c27b8fd92082030421680b70021000e1358003004e1c9c06140038002002405780050016037c135801909ee12442b080c30e4e06cc0108c5301420094111817f19ae000a004c0090002001400580df04d600647ec807d0186028482f800c8013007401180b50002001400580df04d6006406284f70012410402c83a303c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31412 : (runProg 6 (evenMask 217) (s31412,get4 s31412 0) p31412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h30 h64 h78 h87 h90 h92 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u30 (R u26 (R u14 Z1525 14) 26) 30)
  have u32 := (R u30 (R u26 (R u14 Z1531 14) 26) 30)
  have u22 := (R u30 (R u26 (R u14 Z1536 14) 26) 30)
  have u62 := (R u30 (R u26 (R u14 Z1538 14) 26) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4978 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1990,(R (R Z5558 u23 23) u87 87),Z1990,Z1990⟩,⟨Z2668,Z6902,Z2668,Z2668⟩⟩,⟨⟨Z179,(R Z4270 u29 29),Z179,Z179⟩,⟨Z1131,(R Z5217 u22 22),Z1131,Z1131⟩,⟨Z2097,(R (R Z5716 u29 29) u32 32),Z2097,Z2097⟩,⟨Z2840,Z7230,Z2840,Z2840⟩⟩,⟨⟨Z366,(R Z4570 u32 32),Z366,Z366⟩,⟨(R u92 Z1457 92),(R (R (R Z5338 u23 23) u62 62) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2274 107),Z5798,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4854 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1784,(R (R Z5455 u22 22) u29 29),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z959 u23 23),(R Z5009 u29 29),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2041,(R (R Z5578 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4368 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1241,Z5255,Z1241,Z1241⟩,⟨Z2178,(R Z5739 u29 29),Z2178,Z2178⟩,⟨Z2873,(R (R Z7292 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z389,Z4692,Z389,Z389⟩,⟨(R Z1516 u94 94),(R Z5370 u29 29),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),Z5863,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3134 109),Z7506,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u92 Z607 92),Z4884,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1861,(R Z5484 u22 22),Z1861,Z1861⟩,⟨Z2522,Z6726,Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4008 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z5040 u62 62),Z1001,Z1001⟩,⟨Z2059,(R Z5662 u29 29),Z2059,Z2059⟩,⟨Z2769,(R (R Z7052 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4416 u23 23) u62 62) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1304 u90 90),Z5279,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2225 43),(R Z5757 u32 32),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,(R Z7332 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z405,Z4781,Z405,Z405⟩,⟨(R Z1620 u87 87),Z5396,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2331 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u94 94),(R (R Z7677 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z746 u16 16),Z4928,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1886,(R (R Z5506 u22 22) u62 62),Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z6774 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨Z151,Z4110,Z151,Z151⟩,⟨(R u92 Z1033 92),Z5196,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2081,Z5695,Z2081,Z2081⟩,⟨Z2790,(R Z7176 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z341,(R Z4538 u29 29),Z341,Z341⟩,⟨(R u92 Z1388 92),(R Z5308 u62 62),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,(R Z5774 u32 32),Z2242,Z2242⟩,⟨Z2999,(R Z7383 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z507 u78 78),(R Z4812 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1744,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6296,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,Z7834,Z3322,Z3322⟩⟩,⟨⟨Z811,(R Z4958 u22 22),Z811,Z811⟩,⟨Z1955,(R (R (R Z5538 u23 23) u29 29) u87 87),Z1955,Z1955⟩,⟨Z2626,(R (R Z6828 u64 64) u128 128),Z2626,Z2626⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4996,Z883,Z883⟩,⟨Z1994,(R (R Z5563 u23 23) u87 87),Z1994,Z1994⟩,⟨Z2672,(R Z6917 u16 16),Z2672,Z2672⟩⟩,⟨⟨Z184,Z4286,Z184,Z184⟩,⟨(R Z1142 u94 94),(R Z5221 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2101,(R Z5722 u29 29),Z2101,Z2101⟩,⟨Z2846,Z7246,Z2846,Z2846⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4584 u32 32) u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5356,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2278 107),Z5819,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4858 u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5460 u22 22) u29 29),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z6662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),(R Z5013 u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2047,(R (R Z5583 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u113 Z2719 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4381 u23 23) u32 32) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1246,(R Z5260 u29 29),Z1246,Z1246⟩,⟨Z2203,(R Z5744 u29 29),Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R Z7299 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z393,(R Z4732 u62 62),Z393,Z393⟩,⟨Z1591,(R Z5374 u32 32),Z1591,Z1591⟩,⟨(R u109 Z2319 109),(R Z5868 u62 62),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),(R (R Z7545 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z613,Z4894,Z613,Z613⟩,⟨Z1867,(R Z5489 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2527 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1017 92),(R Z5045 u62 62),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2063,(R Z5666 u32 32),Z2063,Z2063⟩,⟨Z2773,(R Z7065 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R Z298 u78 78),(R Z4476 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 (R u26 Z1313 26) 30),Z5286,(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u107 Z2229 107),(R Z5761 u32 32),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,(R Z7339 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z446 65),(R Z4789 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1624 u87 87),Z5405,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6186,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3234 u64 64),Z7682,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z753,Z4934,Z753,Z753⟩,⟨Z1890,(R (R (R Z5522 u23 23) u32 32) u87 87),Z1890,Z1890⟩,⟨Z2575,Z6781,Z2575,Z2575⟩,Z3654⟩⟩,⟨⟨⟨Z160,(R (R Z4200 u23 23) u87 87),Z160,Z160⟩,⟨(R (R Z1068 u23 23) u29 29),Z5200,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2085,(R Z5700 u62 62),Z2085,Z2085⟩,⟨Z2816,(R Z7183 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4546 u29 29) u62 62),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1392 92),(R Z5312 u62 62),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2246 43),(R Z5779 u32 32),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),(R Z7389 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z512,(R (R Z4817 u23 23) u87 87),Z512,Z512⟩,⟨Z1756,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1756,Z1756⟩,⟨Z2435,Z6332,Z2435,Z2435⟩,⟨Z3337,(R (R Z7839 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z821,(R Z4965 u22 22),Z821,Z821⟩,⟨Z1964,(R (R (R Z5542 u23 23) u32 32) u87 87),Z1964,Z1964⟩,⟨Z2647,(R (R Z6868 u64 64) u128 128),Z2647,Z2647⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z5001,Z928,Z928⟩,⟨Z2020,(R (R (R Z5570 u23 23) u62 62) u87 87),Z2020,Z2020⟩,⟨Z2676,(R Z6926 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z188,(R (R (R Z4314 u22 22) u23 23) u87 87),Z188,Z188⟩,⟨(R Z1146 u94 94),(R (R Z5229 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5729 u29 29),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z7272,Z2853,Z2853⟩⟩,⟨⟨Z381,(R Z4588 u32 32),Z381,Z381⟩,⟨(R u92 (R Z1465 u90 90) 92),Z5362,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u45 Z2301 45),Z5829,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u92 Z3093 92),(R (R Z7473 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4864 u32 32),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1828 107),(R Z5474 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),Z6694,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R (R Z5019 u32 32) u62 62),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2051,(R (R Z5653 u29 29) u32 32),Z2051,Z2051⟩,⟨Z2734,Z7016,Z2734,Z2734⟩⟩,⟨⟨Z244,(R (R Z4388 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1250 u87 87),(R Z5265 u29 29),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2212 43),(R Z5749 u29 29),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u128 128),(R Z7308 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z397,(R Z4740 u29 29),Z397,Z397⟩,⟨Z1604,(R Z5378 u32 32),Z1604,Z1604⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),(R (R Z7566 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4901 u62 62),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,(R Z5494 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6757,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1024 92),(R Z5049 u62 62),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2067,(R (R Z5670 u32 32) u62 62),Z2067,Z2067⟩,⟨Z2777,(R (R Z7127 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z315,(R (R Z4514 u29 29) u32 32),Z315,Z315⟩,⟨(R u30 (R u26 Z1326 26) 30),Z5295,(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u107 Z2234 107),(R (R Z5766 u32 32) u62 62),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2986,(R Z7345 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u14 Z466 14),Z4798,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5411,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u109 Z2360 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3252,(R (R Z7732 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z772,(R Z4942 u32 32),Z772,Z772⟩,⟨(R u109 Z1918 109),(R (R Z5529 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3675⟩⟩,⟨⟨⟨Z167,Z4224,Z167,Z167⟩,⟨(R Z1090 u87 87),Z5205,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2089,(R (R Z5708 u29 29) u32 32),Z2089,Z2089⟩,⟨Z2827,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z353,(R Z4556 u32 32),Z353,Z353⟩,⟨Z1412,(R (R (R Z5329 u23 23) u29 29) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R (R Z5784 u32 32) u62 62),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4823 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1774,(R Z5445 u22 22),Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),Z6356,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3385,(R (R Z7848 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z4970 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1969,(R (R (R Z5546 u23 23) u32 32) u87 87),Z1969,Z1969⟩,⟨Z2660,(R (R Z6877 u64 64) u128 128),Z2660,Z2660⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u90 90),(R Z5005 u29 29),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2028,(R (R Z5574 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2680,Z6932,Z2680,Z2680⟩⟩,⟨⟨Z192,(R Z4338 u22 22),Z192,Z192⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5247 u29 29),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2155,(R Z5734 u29 29),Z2155,Z2155⟩,⟨(R Z2865 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z385,Z4628,Z385,Z385⟩,⟨Z1507,(R Z5366 u29 29),Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z5855 u62 62),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,(R (R Z7482 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u92 Z599 92),Z4873,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1850,(R (R Z5479 u22 22) u62 62),Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R Z6715 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5027 u62 62),Z993,Z993⟩,⟨Z2055,(R Z5657 u29 29),Z2055,Z2055⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R Z7033 u64 64) u128 128),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z283,(R (R Z4404 u23 23) u87 87),Z283,Z283⟩,⟨Z1293,(R Z5269 u32 32),Z1293,Z1293⟩,⟨(R u43 Z2218 43),(R Z5753 u32 32),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),(R Z7315 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z401,(R Z4749 u62 62),Z401,Z401⟩,⟨Z1611,Z5391,Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3205 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4923 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1881,(R Z5502 u22 22),Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R Z6764 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1029 92),(R Z5054 u62 62),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2077,Z5684,Z2077,Z2077⟩,⟨Z2781,(R (R Z7162 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z330,(R Z4524 u29 29),Z330,Z330⟩,⟨(R Z1383 u28 28),(R Z5301 u62 62),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5770 u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2995 u90 90),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R Z4808 u22 22),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R (R Z5420 u22 22) u23 23) u29 29) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z776,Z4951,Z776,Z776⟩,⟨(R u109 Z1931 109),(R (R (R Z5534 u23 23) u29 29) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6803,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3686⟩⟩,⟨⟨⟨Z175,(R Z4248 u62 62),Z175,Z175⟩,⟨Z1124,(R (R Z5211 u22 22) u29 29),Z1124,Z1124⟩,⟨Z2093,(R (R Z5712 u29 29) u32 32),Z2093,Z2093⟩,⟨(R Z2836 u87 87),(R (R Z7201 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z359,(R Z4562 u32 32),Z359,Z359⟩,⟨(R u92 Z1447 92),(R (R Z5334 u23 23) u87 87),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2270 107),Z5789,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z7399,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4839 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1779,(R Z5450 u22 22),Z1779,Z1779⟩,⟨Z2483,(R (R Z6446 u64 64) u128 128),Z2483,Z2483⟩,Z3432⟩,⟨⟨(R Z829 u78 78),(R (R Z4974 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1981,(R (R (R Z5550 u23 23) u32 32) u87 87),Z1981,Z1981⟩,⟨Z2664,(R Z6885 u16 16),Z2664,Z2664⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4991 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1991,(R (R Z5560 u23 23) u87 87),Z1991,Z1991⟩,⟨Z2669,Z6903,Z2669,Z2669⟩⟩,⟨⟨Z180,(R Z4272 u29 29),Z180,Z180⟩,⟨Z1133,(R Z5218 u22 22),Z1133,Z1133⟩,⟨Z2098,(R Z5718 u29 29),Z2098,Z2098⟩,⟨Z2841,(R (R Z7237 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z369,(R Z4572 u32 32),Z369,Z369⟩,⟨(R u92 Z1458 92),(R (R Z5339 u23 23) u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2275 107),Z5807,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7422 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z559,(R Z4855 u29 29),Z559,Z559⟩,⟨(R u43 Z1789 43),(R (R Z5456 u22 22) u29 29),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),Z6528,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5010 u29 29) u62 62),Z970,Z970⟩,⟨Z2043,(R (R (R Z5579 u23 23) u62 62) u87 87),Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z6947,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4376 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R Z5256 u62 62),Z1242,Z1242⟩,⟨Z2197,(R Z5740 u29 29),Z2197,Z2197⟩,⟨Z2876,(R Z7293 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z390,Z4696,Z390,Z390⟩,⟨(R Z1517 u94 94),(R (R Z5371 u29 29) u62 62),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),(R Z5864 u62 62),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3137 109),Z7507,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u92 Z608 92),Z4885,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1862,(R Z5485 u22 22),Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z5042,Z1002,Z1002⟩,⟨Z2060,(R Z5663 u32 32),Z2060,Z2060⟩,⟨Z2770,(R Z7053 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4420 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1305 u90 90),Z5281,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2226 107),(R Z5758 u32 32),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7336 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4782 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1621,Z5398,Z1621,Z1621⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6170 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7678,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1887,(R Z5507 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6777 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨Z157,Z4112,Z157,Z157⟩,⟨(R u92 Z1035 92),(R Z5197 u29 29),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2082,(R Z5696 u62 62),Z2082,Z2082⟩,⟨Z2793,(R Z7177 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z344,(R Z4540 u29 29),Z344,Z344⟩,⟨(R u92 Z1389 92),Z5309,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2243 43),(R Z5775 u32 32),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7385 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4814 u23 23) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1748,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6304,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,(R (R Z7836 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z812,(R Z4960 u22 22),Z812,Z812⟩,⟨Z1956,(R (R (R Z5539 u23 23) u29 29) u87 87),Z1956,Z1956⟩,⟨Z2628,Z6834,Z2628,Z2628⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u22 22),Z4997,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1995,(R (R (R Z5564 u23 23) u62 62) u87 87),Z1995,Z1995⟩,⟨Z2673,(R Z6918 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z185,Z4294,Z185,Z185⟩,⟨(R Z1143 u94 94),(R (R Z5223 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5723 u29 29) u62 62),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z7247 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z378 u16 16),(R Z4585 u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 (R Z1462 u90 90) 92),Z5358,(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨Z2294,Z5824,Z2294,Z2294⟩,⟨Z3080,Z7442,Z3080,Z3080⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4859 u32 32),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),(R (R Z5461 u22 22) u29 29),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u87 87),(R Z5014 u32 32),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2048,(R (R (R Z5584 u23 23) u62 62) u87 87),Z2048,Z2048⟩,⟨(R u113 Z2720 113),Z6976,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4382 u23 23) u32 32) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R Z5262 u29 29),Z1247,Z1247⟩,⟨Z2204,(R Z5746 u29 29),Z2204,Z2204⟩,⟨(R Z2888 u128 128),(R Z7302 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z394,Z4735,Z394,Z394⟩,⟨Z1599,(R Z5375 u32 32),Z1599,Z1599⟩,⟨(R u109 Z2320 109),(R Z5869 u62 62),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),Z7552,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,Z4898,Z618,Z618⟩,⟨Z1869,(R Z5491 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R Z6748 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4044 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1020 92),Z5046,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2064,(R Z5667 u32 32),Z2064,Z2064⟩,⟨Z2774,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z299 u78 78),Z4480,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 (R u26 Z1314 26) 30),Z5289,(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u107 Z2230 107),(R Z5762 u32 32),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2978,(R Z7340 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z4792,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1656 92),Z5408,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z755,(R Z4935 u62 62),Z755,Z755⟩,⟨(R u45 Z1892 45),(R (R Z5526 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z6782,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩⟩,⟨⟨⟨Z161,(R Z4212 u29 29),Z161,Z161⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z2086,Z5701,Z2086,Z2086⟩,⟨Z2818,(R Z7184 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4548 u29 29) u62 62),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1394 92),(R (R (R Z5313 u22 22) u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),(R (R Z5781 u32 32) u62 62),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R Z7390 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4820 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,(R (R (R (R Z5429 u22 22) u23 23) u62 62) u87 87),Z1768,Z1768⟩,⟨(R Z2456 u64 64),Z6344,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R (R Z7841 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z822,(R (R Z4967 u23 23) u87 87),Z822,Z822⟩,⟨Z1965,(R (R (R Z5543 u23 23) u32 32) u87 87),Z1965,Z1965⟩,⟨Z2648,Z6869,Z2648,Z2648⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u90 90),(R (R Z5002 u29 29) u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2021,(R (R Z5571 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2677,(R Z6927 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z189,(R (R (R Z4316 u22 22) u23 23) u87 87),Z189,Z189⟩,⟨(R Z1147 u94 94),(R (R Z5230 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5730 u29 29) u62 62),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,Z7276,Z2856,Z2856⟩⟩,⟨⟨Z382,Z4600,Z382,Z382⟩,⟨Z1503,(R (R Z5363 u29 29) u32 32),Z1503,Z1503⟩,⟨(R u45 Z2306 45),Z5836,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u92 Z3094 92),Z7474,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z592,(R Z4865 u32 32),Z592,Z592⟩,⟨(R u107 Z1830 107),(R Z5476 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5020 u32 32),Z989,Z989⟩,⟨Z2052,(R Z5654 u29 29),Z2052,Z2052⟩,⟨Z2746,(R (R Z7021 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z247,(R (R Z4392 u23 23) u87 87),Z247,Z247⟩,⟨(R Z1252 u87 87),(R (R Z5266 u29 29) u62 62),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2213 43),(R (R Z5750 u29 29) u62 62),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2892 u128 128),(R Z7309 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z398,(R Z4741 u32 32),Z398,Z398⟩,⟨Z1605,(R Z5379 u32 32),Z1605,Z1605⟩,⟨(R u109 Z2324 109),Z5984,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3153,Z7660,Z3153,Z3153⟩⟩,⟨⟨(R u109 Z660 109),Z4902,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1877,(R Z5499 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4080 u29 29),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z5051,Z1025,Z1025⟩,⟨Z2068,(R Z5671 u32 32),Z2068,Z2068⟩,⟨Z2778,(R (R Z7151 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z318,(R (R Z4516 u29 29) u32 32),Z318,Z318⟩,⟨(R u26 Z1327 26),Z5298,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2235 107),(R Z5767 u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,(R Z7348 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5413 u62 62),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6249 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3255,(R (R Z7811 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z773,Z4947,Z773,Z773⟩,⟨(R u109 Z1924 109),(R (R (R Z5530 u23 23) u62 62) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6794,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩,⟨⟨⟨Z172,Z4232,Z172,Z172⟩,⟨(R Z1091 u87 87),(R Z5206 u62 62),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2090,(R (R Z5709 u29 29) u32 32),Z2090,Z2090⟩,⟨Z2830,Z7191,Z2830,Z2830⟩⟩,⟨⟨Z354,(R Z4558 u32 32),Z354,Z354⟩,⟨(R u92 Z1444 92),(R (R (R Z5330 u23 23) u32 32) u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2251 43),(R Z5785 u32 32),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),(R Z7395 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4824 u23 23) u62 62) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1775,(R Z5446 u22 22),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),Z6384,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,(R (R Z7851 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4971 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1972,(R (R (R Z5547 u23 23) u32 32) u87 87),Z1972,Z1972⟩,⟨Z2661,(R (R Z6880 u64 64) u128 128),Z2661,Z2661⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z934 u90 90),(R Z5006 u29 29),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2032,(R (R (R Z5575 u23 23) u62 62) u87 87),Z2032,Z2032⟩,⟨(R u49 Z2688 49),Z6934,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z193,(R Z4340 u22 22),Z193,Z193⟩,⟨Z1238,(R Z5248 u32 32),Z1238,Z1238⟩,⟨Z2175,(R Z5735 u29 29),Z2175,Z2175⟩,⟨Z2867,(R (R Z7286 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z386,Z4676,Z386,Z386⟩,⟨(R Z1513 u94 94),(R Z5367 u29 29),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),(R Z5858 u62 62),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z602,Z4876,Z602,Z602⟩,⟨Z1853,(R Z5480 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6717,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,Z5030,Z995,Z995⟩,⟨Z2056,(R Z5658 u29 29),Z2056,Z2056⟩,⟨Z2762,(R (R Z7035 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z285,(R (R Z4408 u23 23) u87 87),Z285,Z285⟩,⟨Z1299,(R Z5271 u32 32),Z1299,Z1299⟩,⟨(R u43 Z2222 43),(R Z5754 u32 32),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R Z7316 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z402,Z4750,Z402,Z402⟩,⟨Z1614,Z5392,Z1614,Z1614⟩,⟨(R u109 Z2328 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7673,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4925,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1882,(R Z5503 u22 22),Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z6765 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1030 92),Z5055,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2078,Z5690,Z2078,Z2078⟩,⟨Z2783,(R (R Z7171 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z331,(R Z4532 u29 29),Z331,Z331⟩,⟨(R Z1384 u28 28),Z5304,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),(R Z5771 u32 32),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2996 u90 90),(R Z7377 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z489,(R Z4809 u22 22),Z489,Z489⟩,⟨Z1731,(R (R (R (R Z5421 u22 22) u23 23) u32 32) u87 87),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6286 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3262 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z808,(R (R (R Z4952 u22 22) u23 23) u87 87),Z808,Z808⟩,⟨Z1939,(R (R (R Z5535 u23 23) u29 29) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3688⟩⟩,⟨⟨⟨Z176,Z4252,Z176,Z176⟩,⟨Z1125,(R Z5213 u22 22),Z1125,Z1125⟩,⟨Z2094,(R (R Z5713 u29 29) u32 32),Z2094,Z2094⟩,⟨(R Z2837 u87 87),Z7210,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z360,(R Z4563 u32 32),Z360,Z360⟩,⟨(R u92 Z1448 92),(R (R Z5335 u23 23) u87 87),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2271 107),Z5791,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,Z7405,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z554 107),Z4843,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1780,(R Z5451 u22 22),Z1780,Z1780⟩,⟨(R Z2484 u128 128),(R (R Z6448 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4975 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1982,(R (R Z5551 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4993,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1992,(R (R Z5561 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2670,Z6910,Z2670,Z2670⟩⟩,⟨⟨Z182,(R Z4274 u32 32),Z182,Z182⟩,⟨Z1134,(R Z5219 u22 22),Z1134,Z1134⟩,⟨Z2099,(R Z5720 u29 29),Z2099,Z2099⟩,⟨Z2843,Z7240,Z2843,Z2843⟩⟩,⟨⟨Z372,(R Z4574 u32 32),Z372,Z372⟩,⟨(R u92 Z1459 92),(R Z5352 u29 29),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2276 107),Z5815,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3076 u28 28),Z7428,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z565,(R Z4856 u29 29),Z565,Z565⟩,⟨(R u43 Z1792 43),(R (R Z5458 u22 22) u29 29),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R Z5011 u29 29),Z971,Z971⟩,⟨Z2044,(R (R Z5580 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6948,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4378 u23 23) u29 29) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1243,Z5257,Z1243,Z1243⟩,⟨Z2201,(R (R Z5741 u29 29) u62 62),Z2201,Z2201⟩,⟨Z2878,(R Z7295 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z391,(R Z4704 u62 62),Z391,Z391⟩,⟨Z1518,(R Z5372 u29 29),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z5865,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u92 Z610 92),Z4886,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1863,(R (R Z5486 u22 22) u62 62),Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨Z87,(R Z4012 u32 32),Z87,Z87⟩,⟨Z1005,Z5043,Z1005,Z1005⟩,⟨Z2061,(R Z5664 u32 32),Z2061,Z2061⟩,⟨Z2771,(R Z7056 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z296,(R Z4470 u29 29),Z296,Z296⟩,⟨Z1306,Z5282,Z1306,Z1306⟩,⟨(R u107 Z2227 107),(R (R Z5759 u32 32) u62 62),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2962 26),(R Z7337 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4785 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1622 u87 87),Z5403,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2334 45),(R Z6172 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩,⟨⟨Z750,Z4932,Z750,Z750⟩,⟨Z1888,(R (R Z5508 u22 22) u62 62),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩,⟨⟨⟨Z158,(R Z4116 u62 62),Z158,Z158⟩,⟨Z1038,(R Z5198 u32 32),Z1038,Z1038⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨Z2795,(R Z7181 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z347 u87 87),(R Z4542 u29 29),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1390 92),(R Z5310 u62 62),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2244 43),(R (R Z5777 u32 32) u62 62),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4815 u23 23) u29 29) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1754,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6306,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3328,Z7837,Z3328,Z3328⟩⟩,⟨⟨Z813,(R Z4961 u22 22),Z813,Z813⟩,⟨Z1959,(R (R (R (R Z5540 u23 23) u29 29) u62 62) u87 87),Z1959,Z1959⟩,⟨Z2645,(R (R Z6838 u64 64) u128 128),Z2645,Z2645⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4999,Z921,Z921⟩,⟨Z2017,(R (R Z5565 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2674,(R Z6920 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z186,Z4298,Z186,Z186⟩,⟨Z1144,(R (R (R Z5224 u23 23) u29 29) u87 87),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5727 u29 29),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2850,Z7267,Z2850,Z2850⟩⟩,⟨⟨(R Z379 u16 16),(R Z4586 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5360,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u45 Z2299 45),Z5825,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3082 92),(R (R Z7443 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4860 u32 32),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1819 107),(R (R Z5463 u22 22) u29 29),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),Z6682,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),(R Z5015 u32 32),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2049,(R (R Z5585 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6977,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4383 u23 23) u32 32) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1248 u87 87),(R Z5263 u29 29),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2205,(R Z5747 u29 29),Z2205,Z2205⟩,⟨Z2889,(R Z7305 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z395,(R Z4736 u22 22),Z395,Z395⟩,⟨Z1601,(R Z5376 u32 32),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z5872 u62 62),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),Z7558,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4899 u62 62),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1870,(R (R Z5492 u22 22) u62 62),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6749,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,Z5047,Z1022,Z1022⟩,⟨Z2065,(R Z5668 u32 32),Z2065,Z2065⟩,⟨Z2775,Z7112,Z2775,Z2775⟩⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z5290 u62 62),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨(R u107 Z2232 107),(R Z5763 u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2983,(R Z7341 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨(R u92 Z1657 92),Z5409,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2357 109),Z6214,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3236 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4938 u23 23) u87 87),Z756,Z756⟩,⟨(R u45 Z1898 45),(R (R Z5527 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨Z165,(R Z4216 u32 32),Z165,Z165⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨Z2087,(R Z5705 u62 62),Z2087,Z2087⟩,⟨Z2819,(R Z7185 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z351 u87 87),(R Z4552 u29 29),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1395 92),(R Z5324 u22 22),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2248 43),(R Z5782 u32 32),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4821 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1771,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1771,Z1771⟩,⟨(R Z2457 u16 16),(R (R Z6346 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,Z7843,Z3352,Z3352⟩⟩,⟨⟨Z823,(R (R (R Z4968 u23 23) u29 29) u87 87),Z823,Z823⟩,⟨Z1966,(R (R (R Z5544 u23 23) u32 32) u87 87),Z1966,Z1966⟩,⟨Z2650,(R (R Z6873 u64 64) u128 128),Z2650,Z2650⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u90 90),(R Z5003 u29 29),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2025,(R (R Z5572 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2678,(R Z6930 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z190,(R (R Z4326 u22 22) u29 29),Z190,Z190⟩,⟨Z1201,(R (R Z5232 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5731 u29 29),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R (R Z7277 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z383,Z4608,Z383,Z383⟩,⟨Z1504,(R Z5364 u29 29),Z1504,Z1504⟩,⟨(R u45 Z2307 45),Z5843,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u92 Z3098 92),(R (R Z7478 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4866 u32 32) u62 62),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1833,(R Z5477 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z5023,Z990,Z990⟩,⟨Z2053,(R Z5655 u29 29),Z2053,Z2053⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z7026 u64 64) u128 128),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4396 u23 23) u87 87),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1254,(R Z5267 u29 29),Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z5751 u29 29),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),(R Z7313 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z399,Z4745,Z399,Z399⟩,⟨Z1608,(R (R Z5380 u32 32) u62 62),Z1608,Z1608⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3189,Z7662,Z3189,Z3189⟩⟩,⟨⟨(R u109 Z663 109),Z4921,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1879,(R Z5500 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6761,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4084 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1026 92),(R Z5052 u62 62),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2069,Z5677,Z2069,Z2069⟩,⟨Z2779,Z7152,Z2779,Z2779⟩⟩,⟨⟨(R Z323 u23 23),(R Z4520 u29 29),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1360,Z5299,Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z5768 u32 32),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2993,(R Z7351 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u14 Z472 14),(R Z4801 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5415 u62 62),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6266 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),Z7819,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z774,Z4948,Z774,Z774⟩,⟨(R u109 Z1925 109),(R (R (R (R Z5532 u23 23) u29 29) u32 32) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3683⟩⟩,⟨⟨⟨Z173,Z4240,Z173,Z173⟩,⟨(R Z1094 u87 87),(R (R (R Z5208 u22 22) u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2091,(R (R Z5710 u29 29) u32 32),Z2091,Z2091⟩,⟨Z2834,Z7194,Z2834,Z2834⟩⟩,⟨⟨Z356,(R Z4560 u32 32),Z356,Z356⟩,⟨(R u92 Z1445 92),(R (R Z5331 u23 23) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2252 43),(R (R Z5786 u32 32) u62 62),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4825 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1777,(R Z5447 u22 22),Z1777,Z1777⟩,⟨Z2479,(R (R Z6398 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3395,(R (R Z7852 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4972 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1973,(R (R (R Z5548 u23 23) u32 32) u87 87),Z1973,Z1973⟩,⟨Z2662,(R (R Z6882 u64 64) u128 128),Z2662,Z2662⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R Z5007 u29 29),Z936,Z936⟩,⟨Z2035,(R (R Z5576 u23 23) u87 87),Z2035,Z2035⟩,⟨(R u49 Z2692 49),Z6935,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4350 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1239,Z5252,Z1239,Z1239⟩,⟨Z2176,(R Z5737 u29 29),Z2176,Z2176⟩,⟨Z2869,(R (R Z7289 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z387,Z4680,Z387,Z387⟩,⟨(R Z1514 u94 94),(R Z5368 u29 29),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R Z5860 u62 62),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3119 45),(R (R Z7487 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 Z603 92),Z4878,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1858,(R Z5481 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z6719,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5033,Z996,Z996⟩,⟨Z2057,(R Z5660 u29 29),Z2057,Z2057⟩,⟨Z2764,(R Z7037 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z289,(R (R Z4412 u23 23) u87 87),Z289,Z289⟩,⟨(R Z1301 u90 90),(R Z5273 u32 32),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2223 43),(R Z5755 u32 32),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),(R Z7318 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z403,(R Z4769 u22 22),Z403,Z403⟩,⟨Z1617,Z5393,Z1617,Z1617⟩,⟨Z2329,(R (R Z6100 u64 64) u128 128),Z2329,Z2329⟩,⟨(R (R Z3207 u94 94) u128 128),Z7674,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4926 u29 29),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1884,(R (R Z5504 u22 22) u62 62),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z6767 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨Z1031,(R Z5056 u62 62),Z1031,Z1031⟩,⟨Z2079,Z5693,Z2079,Z2079⟩,⟨Z2785,(R Z7173 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z333,(R Z4534 u29 29),Z333,Z333⟩,⟨(R Z1385 u28 28),(R Z5305 u62 62),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),(R (R Z5772 u32 32) u62 62),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2997 u90 90),(R Z7378 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z500,(R Z4810 u22 22),Z500,Z500⟩,⟨Z1742,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3263,(R (R Z7832 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z809,(R Z4954 u22 22),Z809,Z809⟩,⟨Z1943,(R (R (R Z5536 u23 23) u29 29) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6821,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩,⟨⟨⟨Z177,(R (R Z4260 u23 23) u87 87),Z177,Z177⟩,⟨Z1127,(R Z5214 u22 22),Z1127,Z1127⟩,⟨Z2095,(R (R Z5714 u29 29) u32 32),Z2095,Z2095⟩,⟨(R Z2838 u87 87),(R (R Z7214 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z363,(R Z4566 u32 32),Z363,Z363⟩,⟨(R u92 Z1449 92),(R (R Z5336 u23 23) u87 87),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2272 107),Z5792,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z556 107),Z4846,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1781,(R (R Z5452 u22 22) u62 62),Z1781,Z1781⟩,⟨(R Z2485 u128 128),Z6476,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4976 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1985,(R (R Z5553 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2666,Z6895,Z2666,Z2666⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4994,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1993,(R (R Z5562 u23 23) u87 87),Z1993,Z1993⟩,⟨Z2671,(R (R Z6916 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z183,Z4282,Z183,Z183⟩,⟨Z1140,(R (R Z5220 u22 22) u62 62),Z1140,Z1140⟩,⟨Z2100,(R Z5721 u29 29),Z2100,Z2100⟩,⟨Z2844,Z7243,Z2844,Z2844⟩⟩,⟨⟨(R Z375 u16 16),(R Z4576 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 (R Z1460 u90 90) 92),(R Z5353 u32 32),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2277 107),Z5818,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7429,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4857 u29 29) u62 62),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1793 43),(R (R Z5459 u22 22) u29 29),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2508 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3869,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5012 u32 32),Z982,Z982⟩,⟨Z2046,(R (R (R Z5582 u23 23) u62 62) u87 87),Z2046,Z2046⟩,⟨(R u113 Z2718 113),Z6954,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4380 u23 23) u29 29) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1245,(R (R Z5258 u29 29) u32 32),Z1245,Z1245⟩,⟨Z2202,(R Z5743 u29 29),Z2202,Z2202⟩,⟨Z2879,(R Z7296 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z392,Z4708,Z392,Z392⟩,⟨Z1572,(R Z5373 u32 32),Z1572,Z1572⟩,⟨(R u109 Z2317 109),(R Z5866 u62 62),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3141 109),Z7517,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u92 Z611 92),Z4891,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1866,(R Z5487 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6736,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5044,Z1008,Z1008⟩,⟨Z2062,(R Z5665 u32 32),Z2062,Z2062⟩,⟨Z2772,(R Z7057 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R Z297 u78 78),(R Z4474 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z5283 u62 62),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u107 Z2228 107),(R Z5760 u32 32),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,(R Z7338 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z440 65),(R Z4788 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1623 u87 87),Z5404,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6174,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3232 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z752,Z4933,Z752,Z752⟩,⟨Z1889,(R (R (R Z5521 u23 23) u29 29) u87 87),Z1889,Z1889⟩,⟨Z2574,Z6779,Z2574,Z2574⟩,Z3653⟩⟩,⟨⟨⟨Z159,Z4120,Z159,Z159⟩,⟨(R (R Z1065 u22 22) u23 23),Z5199,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2084,Z5699,Z2084,Z2084⟩,⟨Z2815,(R Z7182 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z348,(R Z4544 u29 29),Z348,Z348⟩,⟨(R u92 Z1391 92),Z5311,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2245 43),(R Z5778 u32 32),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),(R Z7388 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z4816 u23 23) u32 32) u87 87),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1755,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6308,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3335,Z7838,Z3335,Z3335⟩⟩,⟨⟨Z820,(R Z4963 u22 22),Z820,Z820⟩,⟨Z1962,(R (R (R Z5541 u23 23) u29 29) u87 87),Z1962,Z1962⟩,⟨Z2646,Z6863,Z2646,Z2646⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5000 u62 62),Z922,Z922⟩,⟨Z2018,(R (R Z5566 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2675,(R Z6925 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z187,Z4302,Z187,Z187⟩,⟨(R Z1145 u94 94),(R (R (R Z5225 u23 23) u32 32) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5728 u29 29),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,(R (R Z7271 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z380,(R Z4587 u32 32),Z380,Z380⟩,⟨(R u92 Z1464 92),(R Z5361 u62 62),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u45 Z2300 45),Z5828,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u92 Z3087 92),(R (R Z7467 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4861 u32 32),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1827 107),(R Z5473 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5017 u32 32),Z986,Z986⟩,⟨Z2050,(R (R (R Z5586 u23 23) u62 62) u87 87),Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4384 u23 23) u32 32) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1249 u87 87),(R Z5264 u29 29),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2206,(R (R Z5748 u29 29) u62 62),Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z396,(R (R Z4737 u23 23) u87 87),Z396,Z396⟩,⟨Z1602,(R Z5377 u32 32),Z1602,Z1602⟩,⟨(R u109 Z2322 109),Z5972,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),(R (R Z7560 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4900,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1875,(R Z5493 u22 22),Z1875,Z1875⟩,⟨(R u49 Z2530 49),Z6752,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4068 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1023 92),Z5048,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2066,(R Z5669 u32 32),Z2066,Z2066⟩,⟨Z2776,(R (R Z7117 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z309,(R Z4508 u62 62),Z309,Z309⟩,⟨(R u30 (R u26 Z1325 26) 30),Z5292,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨(R u107 Z2233 107),(R Z5764 u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2984,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z4797 u62 62),Z459,Z459⟩,⟨(R u92 Z1668 92),(R Z5410 u62 62),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 Z2358 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3250,(R (R Z7726 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨Z762,(R Z4941 u29 29),Z762,Z762⟩,⟨(R u45 Z1899 45),(R (R Z5528 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z6790,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨Z166,Z4220,Z166,Z166⟩,⟨(R Z1089 u87 87),Z5204,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2088,(R Z5707 u62 62),Z2088,Z2088⟩,⟨Z2821,(R Z7186 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u87 87),(R Z4554 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1398,(R (R Z5328 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2249 43),(R Z5783 u32 32),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),(R Z7392 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4822 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1772,(R (R Z5443 u22 22) u29 29),Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3357,(R (R Z7845 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z824 u78 78),(R (R (R Z4969 u23 23) u32 32) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1967,(R (R (R Z5545 u23 23) u32 32) u87 87),Z1967,Z1967⟩,⟨Z2659,Z6875,Z2659,Z2659⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R Z5004 u29 29),Z932,Z932⟩,⟨Z2026,(R (R Z5573 u23 23) u87 87),Z2026,Z2026⟩,⟨Z2679,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z191,(R (R Z4328 u22 22) u29 29),Z191,Z191⟩,⟨Z1220,(R (R (R Z5233 u23 23) u62 62) u87 87),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5733 u29 29),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),Z7279,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z384,(R Z4616 u62 62),Z384,Z384⟩,⟨Z1506,(R Z5365 u29 29),Z1506,Z1506⟩,⟨(R u45 Z2309 45),Z5851,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3099 u128 128),Z7480,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u92 Z597 92),Z4872,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1837,(R Z5478 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6713,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5026,Z992,Z992⟩,⟨Z2054,(R Z5656 u29 29),Z2054,Z2054⟩,⟨(R (R Z2759 u22 22) u62 62),(R (R Z7030 u64 64) u128 128),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z276,(R (R Z4400 u23 23) u87 87),Z276,Z276⟩,⟨Z1292,(R Z5268 u32 32),Z1292,Z1292⟩,⟨(R u43 Z2216 43),(R (R Z5752 u29 29) u62 62),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2921 113),(R Z7314 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z400,Z4748,Z400,Z400⟩,⟨Z1610,(R Z5381 u32 32),Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,(R (R Z7666 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u109 Z664 109),(R Z4922 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1880,(R (R Z5501 u22 22) u62 62),Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z5053,Z1028,Z1028⟩,⟨Z2076,Z5681,Z2076,Z2076⟩,⟨Z2780,(R (R Z7157 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z328,(R Z4522 u29 29),Z328,Z328⟩,⟨Z1371,Z5300,Z1371,Z1371⟩,⟨(R u107 Z2237 107),(R Z5769 u32 32),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2994 u90 90),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4802 u22 22) u29 29),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5419 u22 22) u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2381 u78 78),(R Z6270 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3260 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z775,Z4949,Z775,Z775⟩,⟨(R u109 Z1930 109),(R (R (R Z5533 u23 23) u29 29) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩⟩,⟨⟨⟨Z174,(R Z4246 u62 62),Z174,Z174⟩,⟨Z1122,(R Z5210 u22 22),Z1122,Z1122⟩,⟨Z2092,(R (R Z5711 u29 29) u32 32),Z2092,Z2092⟩,⟨(R Z2835 u87 87),Z7200,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z357,(R Z4561 u32 32),Z357,Z357⟩,⟨(R u92 Z1446 92),(R (R Z5333 u23 23) u87 87),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2269 107),(R Z5787 u32 32),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4838 u29 29),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1778,(R Z5449 u22 22),Z1778,Z1778⟩,⟨(R Z2482 u128 128),(R (R Z6400 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3399⟩,⟨⟨Z828,(R (R Z4973 u23 23) u87 87),Z828,Z828⟩,⟨Z1979,(R (R (R (R Z5549 u23 23) u32 32) u62 62) u87 87),Z1979,Z1979⟩,⟨Z2663,(R (R Z6883 u64 64) u128 128),Z2663,Z2663⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z958 u23 23),(R Z5008 u29 29),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2038,(R (R Z5577 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u49 Z2694 49),Z6941,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4352 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1240,Z5253,Z1240,Z1240⟩,⟨Z2177,(R Z5738 u29 29),Z2177,Z2177⟩,⟨Z2870,(R (R Z7291 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z388,(R Z4688 u62 62),Z388,Z388⟩,⟨(R Z1515 u94 94),(R Z5369 u29 29),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),Z5861,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3127 u29 29) u62 62),(R (R Z7488 u64 64) u128 128),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R u92 Z605 92),Z4879,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1859,(R Z5483 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3996 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5035,Z999,Z999⟩,⟨Z2058,(R (R Z5661 u29 29) u62 62),Z2058,Z2058⟩,⟨Z2768,Z7050,Z2768,Z2768⟩⟩,⟨⟨Z292,(R (R (R Z4414 u23 23) u62 62) u87 87),Z292,Z292⟩,⟨(R Z1302 u90 90),(R (R Z5275 u32 32) u62 62),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2224 43),(R Z5756 u32 32),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z404,(R Z4773 u29 29),Z404,Z404⟩,⟨(R Z1619 u87 87),(R Z5395 u62 62),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2330 45),Z6162,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7675,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z724,(R Z4927 u32 32),Z724,Z724⟩,⟨Z1885,(R Z5505 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z6768 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨(R u92 Z1032 92),(R (R Z5194 u23 23) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2080,Z5694,Z2080,Z2080⟩,⟨Z2787,(R Z7174 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z335,(R Z4536 u29 29),Z335,Z335⟩,⟨(R u92 Z1387 92),Z5307,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2241 107),(R Z5773 u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2998 u90 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4811 u22 22) u62 62),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1743,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1743,Z1743⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,Z7833,Z3321,Z3321⟩⟩,⟨⟨Z810,(R (R Z4955 u22 22) u29 29),Z810,Z810⟩,⟨Z1950,(R (R (R Z5537 u23 23) u29 29) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6824,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨Z178,Z4266,Z178,Z178⟩,⟨Z1128,(R Z5215 u22 22),Z1128,Z1128⟩,⟨Z2096,(R (R (R Z5715 u29 29) u32 32) u62 62),Z2096,Z2096⟩,⟨(R Z2839 u87 87),(R (R Z7226 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z365,(R Z4568 u32 32),Z365,Z365⟩,⟨(R u92 Z1456 92),(R (R Z5337 u23 23) u87 87),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2273 107),Z5797,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3073 u64 64),Z7408,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4847 u62 62),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1782,(R Z5453 u22 22),Z1782,Z1782⟩,⟨(R Z2486 u128 128),Z6486,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4977 u23 23) u62 62) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1988,(R (R Z5554 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2667,(R (R Z6900 u64 64) u128 128),Z2667,Z2667⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31412 ok31412)
