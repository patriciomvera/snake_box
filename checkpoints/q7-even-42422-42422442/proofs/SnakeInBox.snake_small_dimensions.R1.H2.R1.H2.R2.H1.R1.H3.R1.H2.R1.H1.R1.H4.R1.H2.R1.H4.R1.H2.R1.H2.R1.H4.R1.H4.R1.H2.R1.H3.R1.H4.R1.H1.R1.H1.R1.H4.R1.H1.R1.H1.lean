import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 127004935774343) (lf 7822257240352062128152) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551866551) (lf 15033368672) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 134152364916786) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460059301) (lf 105563719991326) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 1098994320709419076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 1098979472739041336) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973577) (lf 1008913531800387648) (lf 1140973577) (lf 1140973577)) (node (lf 11363464596172407341076) (lf 7822347323339725979692) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 44535523155985) (lf 129750962896908) (lf 44535523155985) (lf 44535523155985)) (lf 111830139851395719213236274)) (node (node (lf 1302683) (lf 7527055287578597376016) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665770) (lf 9371954895824997842998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023647) (lf 134151425392676) (lf 2023647) (lf 2023647)) (lf 70927023808577))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 7822347312344609701912) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592313) (lf 1062965520469164052) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 130854501072956) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 103363220307976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091)) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 819750797746552878) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 6936714443421567451156) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 14765490324) (lf 105562780467216) (lf 14765490324) (lf 14765490324)) (node (lf 7010609527555859234970) (lf 7527172407557188288576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272277) (lf 9002866882067200196644) (lf 15101272277) (lf 15101272277)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 9371702681051725103134) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663171) (lf 14161362986) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 130857453863016) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 8265042157312772997160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 81372450553868) (lf 59928551661581) (lf 59928551661581)) (lf 15906676941)) (node (node (lf 1237015) (lf 6346364587667236257808) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 109962840309806) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 6789203541226405904404) (lf 1744981) (lf 1744981)) (lf 70926621024313)) (node (node (lf 6510092319) (lf 9664659472) (lf 6510092319) (lf 6510092319)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 6789203551122010554406) (lf 1007643) (lf 1007643)) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 8264961087021922041886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 1062965522482430002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 846774595070951474) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 918841538044854318) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094058533) (lf 8264961094718503436332) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929465358) (lf 12616957964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040714415)) (node (node (lf 1677893641) (lf 8264852992934283558928) (lf 1677893641) (lf 1677893641)) (node (lf 101717107875993) (lf 9371783759039157452854) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002017000365523092) (lf 91270471270436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 95119098552453) (lf 92369177608216) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705567) (lf 113263388508236) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 11409555498) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7527136356769936703512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015642808479) (lf 14966390792) (lf 105015642808479) (lf 105015642808479)) (node (lf 8657838161) (lf 107764488110136) (lf 8657838161) (lf 8657838161))) (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 103365704237220) (lf 8265042151815214858270) (lf 103365704237220) (lf 103365704237220)) (node (lf 128106595147973) (lf 134155384914036) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 936852085176664124) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957261) (lf 1144021520621748288) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 954857687056285740) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 101164599672846) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 10671579283) (lf 8264961079325340647440) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 105565599039546) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 7010564478907416199204) (lf 2023575) (lf 2023575)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 116558433779736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11806492703664705601592) (lf 14966620196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 129755123646526) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 1144021517400522768) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893214411) (lf 129751499767816) (lf 13893214411) (lf 13893214411)) (lf 16040943787)) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 8264979110216524578862) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 738671711339446292) (lf 123709085556881) (lf 123709085556881)) (lf 17114783987)) (node (node (lf 105014032031887) (lf 900799098364952592) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 109964048269376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 1098968477622763556) (lf 15101272217) (lf 15101272217)) (lf 3326221))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 7600833264370896437278) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 14966784056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 134156257230956) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750411) (lf 13087522846) (lf 25840603750411) (lf 25840603750411)) (node (lf 92487031319406406267060242) (lf 113260972589096) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 130305886871749) (lf 846766893925957644) (lf 130305886871749) (lf 130305886871749)) (lf 1067481769849749676)) (node (node (lf 10268893331) (lf 8264825971336519286800) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 8265069182209072152622) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 6936804515414115024916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955258445950812216)) (node (node (lf 6510092305) (lf 6715326495137909162008) (lf 6510092305) (lf 6510092305)) (node (lf 69823350956091) (lf 139650862661696) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 7674692302657953431590) (lf 1810635) (lf 1810635)) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 7527109338470707314718) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 9002947954557074407474) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198697607) (lf 1008913530592428078) (lf 113811198697607) (lf 113811198697607)) (node (lf 7852154917) (lf 8264979109117012951084) (lf 7852154917) (lf 7852154917)) (node (lf 114912858267791) (lf 15838576652) (lf 114912858267791) (lf 114912858267791)) (lf 9372022478413690945710)) (node (node (lf 101715094462613) (lf 8264898028930557345808) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897432) (lf 105565330604086) (lf 105565532897432) (lf 105565532897432)) (node (lf 729111) (lf 6936741473815424745508) (lf 729111) (lf 729111)) (lf 115457138711704186097745982)) (node (node (lf 8412490009117514285188) (lf 7600833261072361553944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216607263) (lf 9371954907919625748556) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 9002839863767970807850) (lf 6241820749) (lf 6241820749)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7084410014100092207262) (lf 1728524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709958095064) (lf 130854232637496) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 7600977379558972555294) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455598217) (lf 90169080578056) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 1044939575745380414) (lf 15638012073) (lf 15638012073))) (node (node (lf 114358941237384) (lf 13423370312) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 11543707692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 134149948997646) (lf 114912858317001) (lf 114912858317001)) (lf 8121131093)) (node (node (lf 12550627467) (lf 7822257235954015617040) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 8265060181606887161914) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 801730902215770148) (lf 5973385289) (lf 5973385289)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 10201530392) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 1004403882979688484) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 878301993096364056) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403384971407) (lf 100066832859176) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893197963) (lf 846751505326768136) (lf 13893197963) (lf 13893197963)) (lf 1941613)) (node (node (lf 10268876947) (lf 1144037463741677664) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 7822284274044454305838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027399313) (lf 93468420816916) (lf 14027399313) (lf 14027399313)) (lf 16577781943)) (node (node (lf 999903581552459918) (lf 112159850332176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094124077) (lf 112163071557696) (lf 4094124077) (lf 4094124077)) (node (lf 761931) (lf 101166210285606) (lf 761931) (lf 761931)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 6715398556030482104350) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 16376291444) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 16375611508) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 918841537910636588) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089973376620322978) (lf 11275272232) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990906280989769924) (lf 846767993437601804) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114718443)) (node (node (lf 10671546515) (lf 6346391609265000529936) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 123156980039726) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771093) (lf 828743703887020052) (lf 134704738771093) (lf 134704738771093)) (lf 2056315)) (node (node (lf 417827) (lf 7600770210677578252312) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 113263120072776) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 101166478721066) (lf 2056415) (lf 2056415)) (lf 3326247))) (node (node (node (lf 79791760605869320014209028) (lf 3482023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 102265185058846) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 936849883133509688) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9002857885863061717048) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 7527172396562072010796) (lf 7852236857) (lf 7852236857)) (node (lf 8781650092566125297862) (lf 846774590507466764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906709713)) (node (node (lf 119309428007049) (lf 6715389541134645952528) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 101166076067876) (lf 1777875) (lf 1777875)) (lf 140204578824383)) (node (node (lf 30239724216359) (lf 95667712540696) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117051) (lf 123159127523406) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 855777396279197738) (lf 14832804045) (lf 14832804045)) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 900803496411463704) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371810785588483047582) (lf 1004392886386851854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 107764756545596) (lf 876645) (lf 876645))) (node (node (lf 7379454317793767399558) (lf 878285499884830736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 8265096195010743402526) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 93467615510536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1098992666878574672) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 7084369475098456277038) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448521) (lf 6272631656766815633428) (lf 14027448521) (lf 14027448521)) (lf 16443654356)) (node (node (lf 14765211796) (lf 7527136352371890192400) (lf 14765211796) (lf 14765211796)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 828752499980042276) (lf 8120967257) (lf 8120967257)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 7379454321087469649950) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 116009483632676) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 130855843250256) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017446539126980612) (lf 10939990040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 8265006128515753967656) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921925) (lf 9529573388) (lf 44535388921925) (lf 44535388921925)) (lf 13429720636300764741676)) (node (node (lf 14295441557) (lf 17046986878) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 7600959373956556062766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 107762072190996) (lf 1745107) (lf 1745107)) (lf 70926621122665)) (node (node (lf 4362330137) (lf 116557896908816) (lf 4362330137) (lf 4362330137)) (node (lf 12953559227) (lf 113262583201856) (lf 12953559227) (lf 12953559227)) (node (lf 1007699) (lf 127554489745446) (lf 1007699) (lf 1007699)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 9371729702649489375262) (lf 96218878664843) (lf 96218878664843)) (node (lf 8412634141899923931268) (lf 1004403883919212594) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8707691962986127622194) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 837765199141748782) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094107699) (lf 7379517379178834346028) (lf 4094107699) (lf 4094107699)) (node (lf 1062970472298815684) (lf 1062942977795899404) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16040911055)) (node (node (lf 12282159239) (lf 7084261372214724771856) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 7084387493895012302902) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 9002893894868871446548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816699)) (node (node (lf 1466531) (lf 9371657641756916432920) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 9371954905720602493000) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 114360618450986) (lf 1728667) (lf 1728667)) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 7600923336363444011038) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874309) (lf 122607895576632) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 936849886153408568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 102265521111098) (lf 1187857) (lf 1187857)) (node (lf 4093943829) (lf 7600977387255553949740) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092016033906830) (lf 101163660148748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15973810384)) (node (node (lf 972878684850667656) (lf 94567664025616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 33539064487963) (lf 113261912113206) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777815) (lf 114360215797796) (lf 1777815) (lf 1777815)) (lf 1148555359906676926)) (node (node (lf 96218610196615) (lf 819738703118647320) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691307167) (lf 123159530176596) (lf 106115691307167) (lf 106115691307167)) (node (lf 778319) (lf 114361155321906) (lf 778319) (lf 778319)) (lf 3326269))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 8264979098121896673304) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911243935) (lf 1144037459111116896) (lf 105015911243935) (lf 105015911243935)) (node (lf 2089183) (lf 11946426418) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 1099008065611399276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 855787291883847740) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361898505) (lf 107215269593152) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966112276) (lf 8265069181109560524844) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53331750412361) (lf 90169483231246) (lf 53331750412361) (lf 53331750412361)) (lf 16577896691)) (node (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 12214796342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 11006902308) (lf 1826967) (lf 1826967)) (lf 70927023611969))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575929) (lf 1098959680724262932) (lf 4362575929) (lf 4362575929)) (node (lf 1876163) (lf 134153036005436) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 107212048367632) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 10604183582) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 104462731952136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059)) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 100067235512366) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 7010501419716539875348) (lf 14027432137) (lf 14027432137)) (lf 8523817079)) (node (node (lf 1302559) (lf 9371810759746200797200) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 7600959383852160712768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 855774097744314404) (lf 14564368585) (lf 14564368585)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 6715389548831227346974) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 14966669354) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 134155988795496) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 109962437656616) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 765702099425329164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906676909)) (node (node (lf 2080579607) (lf 7084234350616960499728) (lf 2080579607) (lf 2080579607)) (node (lf 8120639543) (lf 7600977388355065577518) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 7010564470111323176980) (lf 64327135043605) (lf 64327135043605)) (lf 70926620893241)) (node (node (lf 4362280977) (lf 139647641436176) (lf 4362280977) (lf 4362280977)) (node (lf 35738356244535) (lf 1008911877701107776) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 801732001727397926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 100066161770526) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893181639) (lf 1062972119552196658) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 9002866889763781591090) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 927837191689322542) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094058517) (lf 819749698234925100) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644900102929432590) (lf 12751192076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485231)) (node (node (lf 3825410057) (lf 711647914015047696) (lf 3825410057) (lf 3825410057)) (node (lf 106115288604825) (lf 7822284278442500816950) (lf 106115288604825) (lf 106115288604825)) (node (lf 778329) (lf 6789149506826970382372) (lf 778329) (lf 778329)) (lf 70927023726655)) (node (node (lf 125905692598437) (lf 6715389545532692463640) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 116561923440716) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 6936777505910978658346) (lf 1810525) (lf 1810525)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 7600923333064909127704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551833775) (lf 882780299325898760) (lf 140200551833775) (lf 140200551833775)) (node (lf 106390194929471084095537232) (lf 114361557975096) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 900806794946347038) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 9126903816) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257833) (lf 9003056046445689634876) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 116559775957036) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535388905489) (lf 103363622961166) (lf 44535388905489) (lf 44535388905489)) (lf 16846315699)) (node (node (lf 10671579275) (lf 100065222246416) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 9371810782835944980538) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002143725928598) (lf 7231925407792333471780) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 1008889887468552216) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691421881) (lf 950357388916310052) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892547) (lf 134153170223166) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 878288798956634136) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 7084369471799921393704) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 134149546344456) (lf 15772262603) (lf 15772262603)) (lf 16846250155)) (node (node (lf 5704425491) (lf 15033720928) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 102266258800686) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432081) (lf 91269397528596) (lf 14027432081) (lf 14027432081)) (lf 16577880247)) (node (node (lf 105014031999119) (lf 109960827043856) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 7600977398250670227520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 93469628776486) (lf 14564270233) (lf 14564270233)) (lf 3391763))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 32438747504683) (lf 8264916051025648255006) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747322053) (lf 14161510460) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 15838740588) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794827) (lf 783718705078321192) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 116559507521576) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323589) (lf 1062939679260966924) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 10671562903) (lf 684626316250775568) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136297) (lf 113261375242286) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974708232082422267924) (lf 7010591491709087449108) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 113643491687329514818043960)) (node (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 918844283200045128) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056413) (lf 855775197255942182) (lf 2056413) (lf 2056413)) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 116010423156786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 9003056040948131495986) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198828687) (lf 11678277678) (lf 113811198828687) (lf 113811198828687)) (node (lf 7852154901) (lf 837764096744439852) (lf 7852154901) (lf 7852154901)) (node (lf 131405666967695) (lf 15972810764) (lf 131405666967695) (lf 131405666967695)) (lf 16040960233)) (node (node (lf 101715094446217) (lf 92368640737296) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040758936) (lf 9371810780636921724982) (lf 101717040758936) (lf 101717040758936)) (node (lf 974919) (lf 8707628904894762926116) (lf 974919) (lf 974919)) (lf 115457138711701987074490430)) (node (node (lf 1026913085091496068) (lf 7822194189957278826520) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691405495) (lf 13691191372) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 828755798514925610) (lf 15101305045) (lf 15101305045)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 7527172385566955733016) (lf 1384489) (lf 1384489)) (node (lf 9371810785588751548590) (lf 1826828) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709958095056) (lf 134152767569976) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754989961380) (lf 8265060166213724373022) (lf 129754989961380) (lf 129754989961380)) (node (lf 128106595131529) (lf 6936714436824497684488) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1062953974254895166) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13959831694) (lf 1144024267454660680) (lf 13959831694) (lf 13959831694)) (node (lf 93696104730989123407757334) (lf 1144008871808794668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 9530507278) (lf 123709085573325) (lf 123709085573325)) (lf 7852564565)) (node (node (lf 12684845205) (lf 102264245534736) (lf 12684845205) (lf 12684845205)) (node (lf 138001394393267) (lf 112162668904506) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 6936804524210208047140) (lf 8120901717) (lf 8120901717)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953567420) (lf 1004407181514620964) (lf 12953567420) (lf 12953567420)) (node (lf 1925283) (lf 134153572876356) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 918841536568459288) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 7084387486198430908456) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 9002893888271801679880) (lf 15772246155) (lf 15772246155)) (lf 1639370194860933164)) (node (node (lf 117108257235091) (lf 1335416) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101206673) (lf 8707628896098669903892) (lf 15101206673) (lf 15101206673)) (lf 1144050111280365750)) (node (node (lf 999903581552427150) (lf 927820696129224720) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575917) (lf 7822347334334842257472) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 103365233573926) (lf 1007709) (lf 1007709)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 6862972508620426952734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747289221) (lf 1728640) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 6936804531906789441586) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431691) (lf 11544059948) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089971177395601554) (lf 139649252048936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1062963875027697860) (lf 11408850956) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040943823)) (node (node (lf 12282159251) (lf 6420178585559972954128) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 9371954891426951331886) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206597) (lf 9002857866071852417044) (lf 134705007206597) (lf 134705007206597)) (lf 8523833403)) (node (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 8265096218100487585864) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 103365502009386) (lf 1826971) (lf 1826971)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3391859) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898317) (lf 9371783745845017919518) (lf 33538124898317) (lf 33538124898317)) (node (lf 40136939708425) (lf 1098994319904112696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 9002866893062316474424) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174410) (lf 13087719478) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825508373) (lf 7600959372857044434988) (lf 3825508373) (lf 3825508373)) (node (lf 8191291231262545068174) (lf 1062947375842476044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15973843176)) (node (node (lf 828746454143238280) (lf 7600833256674315042832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638710399027) (lf 8265060179407863906358) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 103365099356196) (lf 1827033) (lf 1827033)) (lf 140204310388927)) (node (node (lf 88859811084653856798556166) (lf 7084369463003828371480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372719) (lf 13825409102) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 882798994043469866) (lf 1810645) (lf 1810645)) (lf 3506487)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 109961363914776) (lf 31338833174537) (lf 31338833174537)) (node (lf 9371806279240076607646) (lf 14161133582) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106994141370981130044981282) (lf 114361826410556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 878288798419763216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 116558836432926) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 6936741458422261956616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1099005861018108008) (lf 7449960491) (lf 7449960491))) (node (node (lf 82814444134824463330082835) (lf 13691543628) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 7379517380278345973806) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206735) (lf 90169885884436) (lf 15101206735) (lf 15101206735)) (lf 134706416615636)) (node (node (lf 120958896783508) (lf 7600923328666862616592) (lf 120958896783508) (lf 120958896783508)) (node (lf 105015911211163) (lf 9371954898024021098554) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8707709969688055742500) (lf 6510288921) (lf 6510288921)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 122606553399332) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 134154378182736) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270329483274) (lf 13087473688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176664260774) (lf 864783495485456424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 828740400519954444) (lf 59928820162629) (lf 59928820162629)) (lf 1639370194458083372)) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 7822320302841473335342) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 129752305074196) (lf 1728707) (lf 1728707)) (lf 70926621122649)) (node (node (lf 6509813785) (lf 1008885489422041104) (lf 6509813785) (lf 6509813785)) (node (lf 12685107373) (lf 8265096213702441074752) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 129753513033766) (lf 679963) (lf 679963)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 129204361732267) (lf 6863008537417445982238) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412670170696942895236) (lf 950367285460631602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9002839868166017318962) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938927759) (lf 878304193596047406) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825623077) (lf 7527091331768779194412) (lf 3825623077) (lf 3825623077)) (node (lf 61028197523471) (lf 93467078639628) (lf 61028197523471) (lf 61028197523471)) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 7379409277394614468624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 7822257256844736544822) (lf 66524816023577) (lf 66524816023577)) (node (lf 8117540287063797563540) (lf 9002947938064399990804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707)) (node (node (lf 1351717) (lf 7084306412609045069848) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 13422755912) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 127554758180906) (lf 2056395) (lf 2056395)) (lf 3326251))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 7822284265248361283614) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 1044957721847988286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9003056044246666379320) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 12483584058) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236837) (lf 918828890037256236) (lf 7852236837) (lf 7852236837)) (node (lf 1712209) (lf 1062952873400696844) (lf 1712209) (lf 1712209)) (lf 15839592656)) (node (node (lf 972878684850651272) (lf 6715398548333900709904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 67624059232307) (lf 116560447045686) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728711) (lf 127554355527716) (lf 1728711) (lf 1728711)) (lf 1148553160883421374)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117039) (lf 9371954912317672259668) (lf 140200686117039) (lf 140200686117039)) (node (lf 1040479) (lf 127555295051826) (lf 1040479) (lf 1040479)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 837753101628162072) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866543) (lf 139653010145376) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826975) (lf 103366441533496) (lf 1826975) (lf 1826975))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884139) (lf 7527172388865490616350) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485877768) (lf 130856850030702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757367775272) (lf 9002893916859104002108) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1140957193) (lf 12886237248) (lf 1140957193) (lf 1140957193)) (node (lf 11363716797751540088852) (lf 927836089292013612) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 44535523123217) (lf 91268994875406) (lf 44535523123217) (lf 44535523123217)) (lf 16846332147)) (node (node (lf 1269899) (lf 9371729694952907980816) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550600218) (lf 139650191573046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 6789203550022498926628) (lf 2023623) (lf 2023623)) (lf 70926620958785))) (node (node (node (lf 1089541) (lf 3490127) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 8657575997) (lf 122605479657492) (lf 8657575997) (lf 8657575997)) (node (lf 1876131) (lf 12617515068) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 139648580960286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 114358336749576) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 9371765740242601426990) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 8560027921910960783380) (lf 114912724066449) (lf 114912724066449)) (lf 8121147447)) (node (node (lf 4228112399) (lf 7527172381168909221904) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029082) (lf 8265042170506912530496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 936838891037130788) (lf 14564368537) (lf 14564368537)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 7379472335485979164702) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734412161093) (lf 14966734898) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 15570305128) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 107212987891742) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959873587) (lf 8265060171711282511912) (lf 3959873587) (lf 3959873587)) (node (lf 100344237589254090412032012) (lf 11006148620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906480301)) (node (node (lf 3691192343) (lf 7379382255796850196496) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 8265060175009817395246) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 9002812830075578630164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 113643749955258445950943320)) (node (node (lf 6509764625) (lf 6198817661073102192664) (lf 6509764625) (lf 6509764625)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827037) (lf 7010591501604692099110) (lf 1827037) (lf 1827037)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 9371765731446508404766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 1098994319501459506) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 855781794325708850) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 927848737299611694) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852236851) (lf 100067101294636) (lf 7852236851) (lf 7852236851)) (node (lf 100949364644899552838074382) (lf 13153894412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203773452463)) (node (node (lf 84628054252196339615170568) (lf 86871082516496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864792845495894168) (lf 8265006136212335362102) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729159) (lf 93469494558756) (lf 729159) (lf 729159)) (lf 115457138711704186634747998)) (node (node (lf 774711505958748292) (lf 6862963498122637312024) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672815) (lf 1008918474770874444) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 7010564482205951082538) (lf 6510321749) (lf 6510321749)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8265006119719660945432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833759) (lf 116008409006092) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 127555697705016) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (node (lf 129753983303844) (lf 109961766567966) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912455614601) (lf 846751500762972168) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1044938476233752636) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731948680) (lf 927851487487967304) (lf 9731948680) (lf 9731948680)) (node (lf 93694038668630720082395158) (lf 1008900882584829996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 104463134605326) (lf 53331750395921) (lf 53331750395921)) (lf 9224480056519836713138)) (node (node (lf 12550660251) (lf 9371765723749927010320) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 8265042167208377647162) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777753) (lf 8707664933691781955620) (lf 1777753) (lf 1777753)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 123155503644696) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304824) (lf 1004400584444756004) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 12751732798) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 783709901133471768) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904783) (lf 8264961092519480180776) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980235) (lf 9127854088) (lf 13758980235) (lf 13758980235)) (lf 15772246187)) (node (node (lf 5704458261) (lf 15033172035) (lf 5704458261) (lf 5704458261)) (node (lf 105015642742935) (lf 9371783754641110941742) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 9002758786880050085908) (lf 15101206729) (lf 15101206729)) (lf 17114783975)) (node (node (lf 999886538786652302) (lf 9371846788543219826704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 8265060184905422045248) (lf 1548349) (lf 1548349)) (node (lf 1008925627771322520) (lf 6567806593440074252326) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 25841543503883) (lf 774706005379743774) (lf 25841543503883) (lf 25841543503883)) (node (lf 125907840344261) (lf 14966833214) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 134156391448686) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 878297596123529256) (lf 43433863667727) (lf 43433863667727)) (node (lf 133602945163411) (lf 123156577386536) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960662733) (lf 90168543707148) (lf 130306960662733) (lf 130306960662733)) (lf 69826438094895)) (node (node (lf 10268893319) (lf 83572547584016) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 116559910174766) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704738771141) (lf 8707691946493453205524) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445145505848)) (node (node (lf 319523) (lf 7379409281792660979736) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 112163608428616) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1098969577134391334) (lf 1810587) (lf 1810587)) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 3211631) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 8264979101420431556638) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 122607492923442) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1062947377185128498) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 13087653934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094107685) (lf 102266124582956) (lf 4094107685) (lf 4094107685)) (node (lf 113813078204559) (lf 16375513100) (lf 113813078204559) (lf 113813078204559)) (lf 16040960209)) (node (node (lf 119307280490633) (lf 9371702673355143708688) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495894168) (lf 8265042165009354391606) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 765702105196740644) (lf 974871) (lf 974871)) (lf 115457101795695841518534718)) (node (node (lf 1026915284114751620) (lf 774702706844860440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405487) (lf 139651667968076) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 8707709972986590625834) (lf 15101305037) (lf 15101305037)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 7822320290746845429784) (lf 31338833174565) (lf 31338833174565)) (node (lf 9371810785588751548574) (lf 116010422517772) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709958062288) (lf 12349079608) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 91268592222216) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 1098982771273924670) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 927853686511222860) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015777091763) (lf 139649520484396) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027448525) (lf 7674674275065304383502) (lf 14027448525) (lf 14027448525)) (lf 134706416615636)) (node (node (lf 14832607381) (lf 9371783738148436525072) (lf 14832607381) (lf 14832607381)) (node (lf 103916399583387) (lf 8265096210403906191418) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385241) (lf 8707691955289546227748) (lf 5973385241) (lf 5973385241)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 6862945487022662680606) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953567416) (lf 1098994318561935396) (lf 12953567416) (lf 12953567416)) (node (lf 1990851) (lf 13154385988) (lf 1990851) (lf 1990851))) (node (node (lf 9887652990688889487364) (lf 1008913529116033048) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458746023) (lf 8264979106917989695528) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634004080183119200394) (lf 1044909888931430408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429720636300764741676)) (node (node (lf 14295408787) (lf 1597560) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9371810776238875213870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265082710607389065360) (lf 97866467393556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 70926621139061)) (node (node (lf 8191210140077751713934) (lf 113259361976336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 8265069192104676802624) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761883) (lf 107763280150566) (lf 761883) (lf 761883)) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 7084333437505344225310) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172896167502018) (lf 1826944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 7674674294856513683506) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 13087637548) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 7600842279266732589100) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1062970472298815690) (lf 801734195516096524) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040943791)) (node (node (lf 10671546503) (lf 6715326490739862650896) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 11677925422) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206549) (lf 9002866873271107174420) (lf 134705007206549) (lf 134705007206549)) (lf 17114816755)) (node (node (lf 1368227) (lf 711652312061558808) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 104465013653546) (lf 1728715) (lf 1728715)) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723179) (lf 7379562407478526738462) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874311) (lf 1099000916973879352) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 855785092860592184) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581174406) (lf 878307492936286266) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7852204069) (lf 900814491527741484) (lf 7852204069) (lf 7852204069)) (node (lf 8781650092566125297806) (lf 97865125216268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 130857723298000)) (node (node (lf 972861642219094152) (lf 8264916043329066860560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 112162400469046) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 104464611000356) (lf 1777863) (lf 1777863)) (lf 1148555360443678942)) (node (node (lf 88859811120682653817520134) (lf 7527091320773662916632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 139651802185806) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1062942979138617386) (lf 1810637) (lf 1810637)) (lf 3522871)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 9371846792941266337816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 14161182740) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 127555966140476) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 61027123585067) (lf 1008893186003435550) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560226109437932765320) (lf 765686712033951752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235)) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 7600878309163263246382) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573265) (lf 6567779561946705330196) (lf 123709085573265) (lf 123709085573265)) (lf 134706416615636)) (node (node (lf 14765490330) (lf 8265006115321614434320) (lf 14765490330) (lf 14765490330)) (node (lf 138001528610987) (lf 12483231802) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 9002857874867945439268) (lf 8120901705) (lf 8120901705)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 8264898036627138740254) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 14966636582) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 13959692368) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 1144021517937393688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071952929991475342) (lf 105564391079976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 9932275724) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093)) (node (node (lf 14295408773) (lf 5829855753602429288464) (lf 14295408773) (lf 14295408773)) (node (lf 4362543159) (lf 8265042160611307880494) (lf 4362543159) (lf 4362543159)) (node (lf 1990867) (lf 134150351650836) (lf 1990867) (lf 1990867)) (lf 70926621122617)) (node (node (lf 4362330129) (lf 123154966773776) (lf 4362330129) (lf 4362330129)) (node (lf 12953559213) (lf 954868682172563520) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 134151559610406) (lf 1007691) (lf 1007691)) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 7084369466302363254814) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172895966150788) (lf 1044951123972915250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 828760196561436722) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 900815593925050414) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825623061) (lf 7600878308063751618604) (lf 3825623061) (lf 3825623061)) (node (lf 100949364644900102929465414) (lf 11945787404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718415)) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 8264979114614571089974) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002018649834406036) (lf 1062930884510711828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171)) (node (node (lf 3020234789) (lf 8264898033328603856920) (lf 3020234789) (lf 3020234789)) (node (lf 34638576082975) (lf 1144024264971583560) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 129753781469226) (lf 1663131) (lf 1663131)) (lf 3457327))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 8265006123018195828766) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1099000917376532542) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 9003074058645175894072) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140973581) (lf 13087752250) (lf 1140973581) (lf 1140973581)) (node (lf 7852236821) (lf 112161729380396) (lf 7852236821) (lf 7852236821)) (node (lf 44535523156041) (lf 104462195081228) (lf 44535523156041) (lf 44535523156041)) (lf 1990771)) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 1008906380142968886) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 129753378816036) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054)) (node (node (lf 100616656707719) (lf 9371765728147973521432) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117023) (lf 14228062292) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 129754318340146) (lf 778271) (lf 778271)) (lf 3375425))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 102264782405656) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200551866527) (lf 17046683768) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 104465953177656) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 7600959365160463040542) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 134154579607668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757233557544) (lf 882808889648119868) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 44531361882121) (lf 13087801408) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950965997588) (lf 113261241024556) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 53331750412305) (lf 747675612059320334) (lf 53331750412305) (lf 53331750412305)) (lf 16443662515)) (node (node (lf 1532059) (lf 6863008529720864587792) (lf 1532059) (lf 1532059)) (node (lf 94905178124557991190806554) (lf 7527136375461634375738) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 6936777502612443775012) (lf 1630359) (lf 1630359)) (lf 1729453183866765376))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 954846691940007960) (lf 57728185999369) (lf 57728185999369)) (node (lf 8657575993) (lf 14161313828) (lf 8657575993) (lf 8657575993)) (node (lf 1925351) (lf 127556100358206) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 13087408144) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904807) (lf 94569274638376) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302231115) (lf 127552476479496) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 7748434236364146507923) (lf 123158389522528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 7084387489496965791790) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101206733) (lf 9002749779680795328532) (lf 15101206733) (lf 15101206733)) (lf 8523800631)) (node (node (lf 86441664369572064459407374) (lf 7600959357463881646096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150619963546) (lf 900825486644019264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 1062939680603734052) (lf 15101272265) (lf 15101272265)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 7527046288075924013086) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 97926681079912863791333380) (lf 14161477688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 130857722298476) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (node (lf 7717969971) (lf 112161460944936) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323595) (lf 801730896981164044) (lf 130306155323595) (lf 130306155323595)) (lf 130307497500845)) (node (node (lf 3691241495) (lf 7526956208386795044880) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023607) (lf 112161863598126) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 801722106122747924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 113643749955258445950943288)) (node (node (lf 6510092313) (lf 6346391613663047041048) (lf 6510092313) (lf 6510092313)) (node (lf 35738356244511) (lf 12885884992) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 9002839861568947552294) (lf 1810643) (lf 1810643)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 7084387480700872769566) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 1098976173398679602) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 9002893911361545863218) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 1008901984982138926) (lf 113810124955783) (lf 113810124955783)) (node (lf 3422855189) (lf 7527109346167288709164) (lf 3422855189) (lf 3422855189)) (node (lf 114912858300559) (lf 15570108428) (lf 114912858300559) (lf 114912858300559)) (lf 140203773255855)) (node (node (lf 84122774184073) (lf 9371657637358869921808) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897448) (lf 864791192066850870) (lf 105565532897448) (lf 105565532897448)) (node (lf 974937) (lf 6567806592340562624548) (lf 974937) (lf 974937)) (lf 115457138711704186634616894)) (node (node (lf 1026915284316102818) (lf 7379472332187444281368) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 123158993305676) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 801734200750653482) (lf 6510321741) (lf 6510321741)) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 864774699392434200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551768223) (lf 122606552645644) (lf 140200551768223) (lf 140200551768223)) (node (lf 1013431976714764496) (lf 129754720993336) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 129754989961386) (lf 9371846796239801221150) (lf 129754989961386) (lf 129754989961386)) (node (lf 128107132035269) (lf 78074452492296) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 1098981671762296892) (lf 15638241449) (lf 15638241449))) (node (node (lf 114358941237384) (lf 13423108168) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855654) (lf 123156845821996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 129751902421006) (lf 53331750363153) (lf 53331750363153)) (lf 2007157)) (node (node (lf 12550627475) (lf 7084387473004291375120) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 109963645616186) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 9002812838871671652388) (lf 6510288981) (lf 6510288981)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 9371954879332323426328) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 950360687451242532) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891))) (node (node (lf 909820593553129611) (lf 878297595049787416) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131404458746027) (lf 819747499211669544) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772278987) (lf 9002812823478508863496) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610)) (node (node (lf 5704425477) (lf 15033983072) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 7600923345159537033262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 747678910594203668) (lf 123709085524113) (lf 123709085524113)) (lf 17114783927)) (node (node (lf 999903581552459926) (lf 7600977371862391160848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575931) (lf 918839885153534016) (lf 4362575931) (lf 4362575931)) (node (lf 778333) (lf 97867675353126) (lf 778333) (lf 778333)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 58827026571307) (lf 94568603549726) (lf 58827026571307) (lf 58827026571307)) (node (lf 125908377215173) (lf 15571083368) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 15972958318) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 13087604776) (lf 87420906365067) (lf 87420906365067)) (node (lf 837769598262853778) (lf 9371954888128416448552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 130306960629957) (lf 11140382732) (lf 130306960629957) (lf 130306960629957)) (lf 13503584176538450182190)) (node (node (lf 12282175639) (lf 6198817656675055681552) (lf 12282175639) (lf 12282175639)) (node (lf 4362543145) (lf 1008901982096457774) (lf 4362543145) (lf 4362543145)) (node (lf 119311307415701) (lf 9002839851673342902292) (lf 119311307415701) (lf 119311307415701)) (lf 113643749955257345633878072)) (node (node (lf 352291) (lf 7526983234382605828120) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 8265069196502723313736) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 97867943788586) (lf 1827019) (lf 1827019)) (lf 3309863))) (node (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 837756400163045406) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 1004407182856798264) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1098976174204158002) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 1008913531129298998) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094107669) (lf 105564659515436) (lf 4094107669) (lf 4094107669)) (node (lf 131405532717199) (lf 1048588) (lf 131405532717199) (lf 131405532717199)) (lf 16040927441)) (node (node (lf 119309428007061) (lf 6420241635954756255760) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 900819989085880374) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 97867541135396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204578889919)) (node (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 1008919574282502222) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 846770197024440362) (lf 1843421) (lf 1843421)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371810785588751483038) (lf 134154579509260) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 843877) (lf 104466221613116) (lf 843877) (lf 843877))) (node (node (lf 7379454317793297612932) (lf 3342721) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 113260301500446) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035209) (lf 6936723444023752441864) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1098986069808808004) (lf 7449976939) (lf 7449976939))) (node (node (lf 13959831688) (lf 954875284275494988) (lf 13959831688) (lf 13959831688)) (node (lf 101717107957927) (lf 6863008546213539004462) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858316945) (lf 8707691943194918322190) (lf 114912858316945) (lf 114912858316945)) (lf 16443654372)) (node (node (lf 12617728148) (lf 7379562399781945344016) (lf 12617728148) (lf 12617728148)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 9002839860469435924516) (lf 6510288969) (lf 6510288969)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 7084306415907579953182) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953551032) (lf 1099000915631702052) (lf 12953551032) (lf 12953551032)) (node (lf 1990819) (lf 127557308317776) (lf 1990819) (lf 1990819))) (node (node (lf 9887797105876965343236) (lf 107212585238552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 102265856147496) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1098953084459974664) (lf 1679437) (lf 1679437)) (lf 1639370194860736556)) (node (node (lf 10268876933) (lf 139651063988344) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 7527172397661583638574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 101165002326036) (lf 696403) (lf 696403)) (lf 70926621139001)) (node (node (lf 2080579601) (lf 8265096187314162008080) (lf 2080579601) (lf 2080579601)) (node (lf 106115557187757) (lf 927847084408291392) (lf 106115557187757) (lf 106115557187757)) (node (lf 680011) (lf 114360350015526) (lf 680011) (lf 680011)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 95668115193886) (lf 102816082665643) (lf 102816082665643)) (node (lf 7822338331541218279556) (lf 950360688390766642) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 8560118010396182773810) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 878301994572759086) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929061901273685835922) (lf 95669054717996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1062970472097464516) (lf 846770192460890124) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114718439)) (node (node (lf 12282224791) (lf 6862900443329807499280) (lf 12282224791) (lf 12282224791)) (node (lf 8120639529) (lf 139649654702126) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 855765301651292180) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 1400995) (lf 86871619387416) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 123158724870216) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 107763548586026) (lf 2056403) (lf 2056403)) (lf 3244331))) (node (node (node (lf 110510650499207) (lf 3375481) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 7527136360068471586846) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 116010825809976) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 9002893914660080746552) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574514024582) (lf 1008913531397734458) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7852204053) (lf 109962706092076) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125265038) (lf 1098979471933243404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15973843152)) (node (node (lf 972878684850667668) (lf 774698308798349328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487979) (lf 8265069186607118663734) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 107763145932836) (lf 2023641) (lf 2023641)) (lf 1148555360443547838)) (node (node (lf 100617059377319) (lf 8264961083723387158552) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117047) (lf 1008922872817385556) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 101167015591986) (lf 794719) (lf 794719)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 112160387203096) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 950367283447365652) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 129754989428796) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 123155906297886) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 101164197019656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603)) (node (node (lf 10403094675) (lf 13825761358) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8264961095818015064110) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448465) (lf 6789140490831622602772) (lf 14027448465) (lf 14027448465)) (lf 16443539668)) (node (node (lf 120958896783508) (lf 864770301345923088) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001260109995) (lf 139650460008506) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 846766898489557028) (lf 8120901657) (lf 8120901657)) (lf 3293449))) (node (node (node (lf 882795696851320965) (lf 3318163) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 828755251310133384) (lf 92369580261406) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630403) (lf 122606687617062) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 129757942218856) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270329483268) (lf 878307491057238046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176664260750) (lf 9371810772940340330536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 828743699054886924) (lf 59928820162573) (lf 59928820162573)) (lf 15906726061)) (node (node (lf 954846693886673028) (lf 6198790635077291409424) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655849) (lf 900815591039369262) (lf 3825655849) (lf 3825655849)) (node (lf 1728659) (lf 9933160468) (lf 1728659) (lf 1728659)) (lf 66528306077753)) (node (node (lf 6509813777) (lf 9371954874934276915216) (lf 6509813777) (lf 6509813777)) (node (lf 105565801365676) (lf 116561118134336) (lf 105565801365676) (lf 105565801365676)) (node (lf 614427) (lf 11141120038) (lf 614427) (lf 614427)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 7822239229252087496734) (lf 129204361715851) (lf 129204361715851)) (node (lf 5302198343) (lf 1044957721042681906) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 9002857882564526833714) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198713999) (lf 900827139535339566) (lf 113811198713999) (lf 113811198713999)) (node (lf 7852204083) (lf 7822239236948668891180) (lf 7852204083) (lf 7852204083)) (node (lf 100948774286038799349235726) (lf 12348489740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718383)) (node (node (lf 1677910037) (lf 7822131135164449013776) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719513) (lf 102266795671606) (lf 106115288719513) (lf 106115288719513)) (node (lf 9002984002601856041108) (lf 1098959681529741332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144052310303654074)) (node (node (lf 88255274378863047984037892) (lf 756688308335345688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 139651399532616) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 134151828045866) (lf 2056347) (lf 2056347)) (lf 3522863))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723149) (lf 864777997927317534) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874249) (lf 122608298229822) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004648) (lf 1062950675720011832) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898509) (lf 1008911880586788928) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852040213) (lf 9371864818334892130348) (lf 7852040213) (lf 7852040213)) (node (lf 53331750412365) (lf 1099008059235991564) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 3959676955) (lf 7084333429808762830864) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 123157516910646) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 130852890460196) (lf 1728663) (lf 1728663)) (lf 70927023808609)) (node (node (lf 127005875314855) (lf 7600896311467144855576) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 139652204838996) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 130853829984306) (lf 1843423) (lf 1843423)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p30302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d2198c4a90bc10cbe197858906613fde09c814f0b4a05da7fac5cb0b9a0e927c1c6051f053db62008f6c9fe713ac0794ff1818204327ccc5cd0b8a3e627f7c08b1d993f2e2ff8fca9fdb1a1443c4feb9d9e06627f4c07f00e6008a7f3c35308513f961a98fe38e221d227f0c17f1fc13c1e29c8f069fc30c447efc3830fda1fde44387f69fbb14dc22285449d433a8418847eb91161faa7edc5ef0c0a16a430846e38dc63f527ecc7491d433a843f54fd79f1e21da419c88b106615ba7eac7290e5a18ea7e9c6031f5a0ff42c487769e0b14e47824fd18bfe14b42d3860c900b201c4024fcf8b5217fc2f785330c1d3f36448882390e2208a759c72506863aca7e5c5330c253f2630284071d6d3f1e1f583b908593e6e0c08f9a9f8b14f42f04fc381c2008a7e0c51f09ed3ef63028fbc9f7f16042c48fbd87de3ada3dfc8070f7d3eee2f685290c1d3ee608581789f6f0bec6c84fb586221fbe43e87ee8f6321f43d84fb391161fac1884f799ef222227d8c6dd09e13ebe30183fd0eee177c0d74fad8c060ff47544fab8eae1d5431d4fa98a7a1d543864fa7853e38827d2c6030eb2101c3be455d8a7215727d1c5f50a2e12a426845598a721562424c84b1091026e301840f0dbe1dea04cc0990012026a7d0c6e30dca18ea7cfc6d10dae18ea7cec34106213e6e30283f51f33055c0d74f978302067276fc1551dbd3e560c580cf03591fd640387f49f271a8c1324f9190823e3e44588889f1b17ec39383cf0ecd3e2e2fd872707ce1d9a7c4c1370262008a7c3c2c506053e16243882b9056204e44388129f070ffc0ab8eb68f5f20ac44387ae9f03052c0bb4f7f8cd61dd23dec84b0f793df63a48f7b9092212c43f4f7991161ff27bbc14f0e5e0cca7bac14b1d6d1ede2ff87b69ee7062c0d741df8062077a7b8c5a30be6156a3e4c5f10896156a3ccc06b0f92220c3cc4f6f8cee19d42c54f6d8eb23dae39787768c83190439c867e9e73075433b8f389eaf07541b383250b1619dc7ab4f698c5e18cc09282d48f67212c3d945578cb6155a7b3c6290e2d3d9631787169ec70a141df4f5d8ce23d727b0c6550d913d7e05585e09e2319cc3548f1104213d7602b821090d3076443440a38d360a7c05182529eb701542c54f5982420b3e0ec82ce9eaf01741064f55827e3d4e2f9819c9ea33c9c3e04f4f83b218841694f4d8c423d2e31786c89e93195438b4f478c9e1c5a3b1c7630d9d3d16336863a9e87119c0114f41814202f279fc1d9002a0b4a79ec64f1e393cee2d1858a8aaf155c38f4f3980ba083a769c03b1da5217643a885c831f06440c780229d43222c43b47898f12001a3f0c2a900ae099431382108f171e2c00347b58d561782267c1d31d41132626784c90bc11e5e3cb87b48faf1f8443a87d683d7074c32981ea9e6f196479ac1d303d53cce02c858a88bb10f422e4f3180ba162a77cc699039e02842608ef89e5f015c1064f2d8412082c009862704d13cae32e81e783a6079a77ccef904a53ca601780a10d73130435c4ef583a63bd2434c1211e051e4e3c988689e4f220c3e447cd83a600f432f81ea8f1f1e3c3e648578c361e4c42b4f258d3e1a842f04f2381520294790c1950bc13c7e00d825d05a93c76383871683db074c00581ec9e37074c0f64f198faa1e8a77bc1d31ded3c5e21e803d0cbe116278ac43d007a197c22d4f1383a6194c0f347d591061f52788c01304c913662bc833689a713642e484d29e1f10f422e80230bea3c3625684d49e170054233813f0b56128235cc6b9017a3c2643387a7907e1e9a783c5a31e0b17cc2ae480b8f4a21d44054f038e0e0b52780c0a104ee02f20f2c1d303c93bfe0e9803d0cbe07a23e1c8750f853bf635680ad04cd3bee35186c890a71f5c34d878f10a6186a77cc6b50faa220c4314ef787123bd616782d1001a18840f647b78bd6168430740f591161eda079c0f3002603d2779c7070e353bc60ec8183030e0b52777c0450cce07ca776c1d91d9e008c09081989dd715cc2b88ee9830a3b9e05685e09dcb15cc2b880a51dc702a42f04ee1814e1a8c134480190f621f4400481790e2205a297c5ff0b4e14bc3074edf81aa3b6a76ec13f03313b6e0c081ac9db318047644ed78eba1d6c31d4ed59d7606d4251c18b00451276251857509393b4e21e85570cb61172353c1d30cbe07b2352c6a70d4a1782768c7030e2d3b3e0c1818500453b362d581788d0f210c342c8871055185e34386170d093b2e0c580ae898b129c2624825896213e23b7c6030b161dbc2f047958f2a2092764c46309ed3b1e3ac87789d8b1d6438582d49d87325464f821d194d3b0635482689d7f1cbc20b4ebd84c209940c386ab02f71ab42f0417382f615e40b943a3872a02ac13343a18746177c1d046b38d321aca75dc151031206d275cc2b704213ade0c681ae9d6b0cf41e18eb3858a0c42758c145025a0592757c5850aee023c24f4ead858a0ebc1814eab8b3e0d343a44ea782ea05dc044836694ff29fc7538a9d037a26ea753c1c10392258a53fca7f178606fc4cf45af8b5e29fc5e181bb141d16be7538a9d037228aa2b1c5370ac616bc2a44ea9830206ba4fcc9f906a20d045b349f9941e0cf44fc4ea7838e07044ea4ea58bce17dc286859b0c153a8e319861f1d4300e40f64e9f82420b4a74ec1cb03bd) (ReplayFast.packedGroup 6 0x117c78748438bca163c2848445108542a606c80229f4717d47d184a9214f116c32b84d4a14b03840728022a147015c40350138cfa404a850c5f520ad427e0448172a13b052c7ca8edf1f11426e165870ca133197c22e509782963b6a84ac5c70335424e2c48178908f208c4235091829605e2824c14d2091423e0288240a11b161427c508b881a06ba7c2c4450bd23e142a350899ff61522843c14506820592842c6df0ef9420e0738edaa10317bc0ce507f8d0a152283ec589035d41ee0ab872f081a0cca83cc5db09ad41de20390758eb21dda839c8230f7541c62cd812d202141be2de8764890b15bc40b84848da712bc36984f09faf3e2c7eb8eaaa0db00cc049482b90561512835c7890f81206640c8544a0d33f543ba50678ea61c8c3bf87668d4b1a9427784b4a0cb12b4268506388be137a830c03708ad14be2f7852e9d5b056475646878d0e151282fc5f51fd541767e684dc898711142a384c320b7206c41650118bca1c44808505989c63f343b448438a8e1a14421860a8c1f17a4222860f0a8d415e0c08198a0ab05440115021835a0634209501f8cb6116280acfed0a891c7e25484f08e331c7c3108718a023182c3438548a00306047e0c5f303313ec60a881268b8719cc108437b86f6170a796c791106d3c7e3a987669e231cbc3bb46a7807a1a9a787c4a709b93c2e01d84589df307dc19744c7898e1782777c65108a9001e00387a49dab025c75ec033006e156a75cc1591d63014c2c5455f8072157a756c1530045225e01d8f0e82671694099488ba0224052443c0091e1522163028ed49107075c75e487d8b56407a43dc72720011d8e331876290eb09dc77c4873867a3ab2438c5951d6121be17e902090d714647d848618c023f020efc64b03bd21560eb8f2c8fc3075c3f0485183ae3c42427c01d1e3d212e10f8eee900f075475c42c983a20b220f9c1cd03e5094e0e7825284ab073c12a4251839e0942223c439088d112621c84488a9714dc2a544df8bf2137a2a4c5370a91151629b85448c1717dc30547678bf61d9a0d3c5fd034d1da62fd87688ecb17ec3b2476d8bf61db2272c5f909c9138e2fc84e289bb17e426e44e18bf213823f4c8070fd11e36425878c800f21d4003479d90ea1e7241ac88510691e2e442878a90132214404481b90e2206a3e9c8710fa51eae43e87aa907f21f443d4701910e1c02407c887101d046e443811a8fcb221c3f245c39116170a3fdc7fb112d20f63fd886e90771fec430480d8ff620323cfc83f0f3d186e441861a88c3220c230478991061e2241cc88310d51c0643987008c37213c30d483790aa186a41ac8510c35170e41d85c2901f20f42e1456f906e15ba3d5c8350add1e3641c856e88c3203c230411b8f56046a003c78d000d414e33381f5839a07d2828c39904c618bc130904f80360b52826c1812097052c0d7476b8bf61daa755c7251d553dfe3018f7e9f7717fc7dd501b8b56406a80cc51920313dce3028f729ee314e47b84f5d83aa3d72051c1cf01453cbe0ea8f2e9dbf181476f4edb8c0a3b6a770c1d71dc13c0e0ec8f029d8f180c76348258c022092762c1d91d893b060eb8ec088ab10f422a445b887a116a386c53d0e190e8e0eb83a2824f14fc09341e983a607a2107c1d5041d08460ea821084c3075c13046138bfe184a306c5ff0c1908360ea820c84170754105420983aa08222b0c5390ac1156e29c855a8abf14e42af44b5888212d222bc43d08ad116621e845889e7180427946158bfe1852235c43f08d509a60eb826884c7075c131426783ae099a132c1d704c913d630084f489e3180427844f78c0213da27cc60109f11df6301877c8eeb180c3ba47798c061de216ac1d905a90b5e0ec82d685a7076416942d183b20b4274fc1d91d3d06ce30281b2835b18140d641af8c0a06ba3bbc6030eed1dee301877a8a43169c2904ff987fe3fe27d4c7291f513bf60eb8efc9d77181475d504980463e240a48174a08f17bc7e550458bde3f42821c03709a141060948198a07f060481ec157081206d630281b49d531814754503b8b96066a81cc129206f17d40cc50358066025c819c015027d40c68078482a05f036c0c68403036318140d8502d9fae1d22814c603205140ae2068f98a053055c2068ea89eff1cb47bf50278be604f40cc50258b1205da811c60108c6162a810c2f705fe364a099c17702f204cc7f44f958c0a3e5240cc443093514862ff85209027117c262848310262062307c82b0901035606780d5004514862f685210c1d407e298808b02ea161c2504801900210a280ec8050851205643e8814a037052c0458174a0331b847644889911617ec4448766a02f1d4c2fd83db0e4e1d9a80ac6030dba1dd43bc85850e5e104406f8fc0a0270d2c392874c9ed718142068f6aa023181436e80dd0eea16147e0500f903a2042764c60501d63b222a3c5370a8d18462ff86108f23001c41f8790a01b022c2988114a01714c437c4f6d8c063db2804c173200f05d40a783669f63118c7d850058b0e05d2417c84b105d400e02c80f0903b222c40e4f9383ae3e4a800c3e506251f2629c87c89fff19f42ce806508be14142424f75880e180c7ba4eb78c0a3ada761cdb9044e3b0a3efc8070fbd0c4e0f883129ffb146476c47dd90e21f727fdcfed0e913fe63028157031a)) (q (ReplayFast.packedGroup 6 0x4a419d8fb50b26214c2908b5f173e281c0a287110bf6422423b85e9222a2e3a290c52110a71c943918b848a43441c388859321121d242d9887710f21fac7c786850a96110c290818110a62e1455282c5028a0f6418848538ece405c1f08a6281471c641ae90ff1eb20d8c094833b0426215c051856310a61c947da8b9f22ba2e62051c21306ba0d8c09490ff1eb21c6442b833b014606042b18fb522823014388875321dd45062f2914090af1c042b1833b228a2dfc5168c0517f205143a991130e221fb442b86850bc615228a2c5630bee1dfc5ff8a33170a1c440a28725058a11dc30481c517be39a429889c28e032e7c3bf8b9881471c040518a0394e2281c0dd8b988147028c4fd8b8514062dfa051c563228a028c5fc51458efe28cc899c1bb1549028e38885370e4a28b46028a9f028a0f6c0514701a2921c0439291328e031c048a28b96a26745248998fb5228a2a7a8a4cfb516fe45162f29144a267051c1ec91490b66457c44787672265457e3f78eb2a2af377c6f087391bb540ce81991571ba609e4669515784da09bc67050339ae633141398d649faf388c67682731bbd2e56004903296b700e452fc65d1e352896005801b027d280e2cc87230376297a429cb610e462d6a380d13f144a2d745018b9514da2e6c38891571fad158e2cc8a2488ef14dc2b1882910621a14419879710f2059423b874a814705fc3a985fb1d660b143f687f30fd61fbc38087e50fee1ef43c68877111e289c1828387034e10ec3a5876d0146072c322866510a5297e5308a5f22ba29925adcb5d16b62d848aec7112235456e8aa8f86a1c700ec22e47ad81be04522b1c5370ac6152c8ad81650f5a1e5c419888121c5456e239847d106621dc3a54a258b26167c5124f878bd21522336c66f0cda162a513c3b11f0d166e513859b17ed456632e871aa2af16cc844511b8efe2a727dbd11b22ae3edc730515785ca0ba46cf511b9b52446c74748899112182a4c4c9f714c206dc4c451558fea20c28a9c6050c06106a54ec5e5211126ee54e89baa2a3048409f514f8b26453638885e92111452e2228546a24f26e48938a28a25b06dc4e150ff86760d741b18129225a43fc0c383b9033a178c2f7843307de447c8a4d14517f2451e51481bb153545162c99141a28a1c948a051458b262e1438887232111450e3a48f7b9ef6182a4fec7230e4a27f28a0c711211144fe3918725170144f651681bf13ad43fe1dc835d07e21d6487f8e9f22771c243bb4a9d953a27540df8a2a953b07140db8a9c9377252c4b181bb137544e63848e9ea26f1c1c74f513597fa1794600513397fe1794602512da25a44c61dc8432a25f002c132512d86c604a41ae83ef07e244942f185ef223e44b45198aa503763012896c5fb0e461dfc5fc8a2d16fe2a7c29b85930e2205142a481b7105220c434289bd10661e5c43c90872196017c23b81170a622f5a895ca2d036e2a7a894c51b0c25449e0db8a9aa24b061c891c3b9033944865188aa3036e270288fcc01146244760dd8aa2a2370b847374e678bea0672633c7f51129148629b859321de2e145198b9f0e4a051475582c5211221dc43f8c671cce17942f488330f6630145f690870a4211cc5ef50ef8b261c8c84487490bca17a443b887910fe3e3c34287b30ece152c7c785fb0a6e441c8779017210e051488a883308e62e3a877c3c10bf62d7c5bf8b7507c214845318b71035e05048778164a23320bc3f34871945228cc50389fb0efe0b145168e670c263f442938a1b088a287a42bc1450a6e167c19d877f10e215242a585b50bd2215c5cc8b93222f149c3094857887217ec392833b058a0f6c8898e630fda1fcc3f587ef08561f943fb87010f1a21dc4478e5f060a0e1c3a5876d0762072c325869b0cca077c42b87c6a22b2e642908b9290e317ec39281450a6e167c41488310d0a1fac419879710f221c43a5847722262e647e88b8ea2270f6c759500b8d22402a888c063038a2f6c7e88c008e77443439d910f8e222dea886c71114511cee886873b0e222ffc1ed8b96a21b1c445ff89b90efe3f2c5fc473b828a1cec3888bff172e1dfc7598bf90fe63f443d98bd500c6421a81dc5df2075442e308842b0af206ba883c9fb146228cc50387250b261c448834fb594522dec5ff8bfd172e0514392901707b60b147da888ea213177c2e58198a20f40b480b51058856355a881c4630a321282880c08f06c2053c76650ff830e0e92228c451027a3dc287ec6df0ef543ee36f8778911322244204a43869a290a87cc84709c543de2958110a1eb002c04944c38b22130a879c0a700451f8605387e0a1e30fac217461b8cc6186a877c473106543b635482ab04c941ce83984e2a1d71d4c1ef8766a1d30b741c150e788821782872c6df1d8d438e238874aa1c3110c26850df8dba13c286ec3fb0dce1dea86dcfab0ee943663918748a1af07dc12043a58eb20e9286ac3f71f561dda869c80d0f8d434671a85431a7d433e2d490c6a19b195c22c50cb8e4a0d0c3a5418b8316038c0d650c988d6162a863c5ef0c2143160629062a0b717a4262905b0a893fb62a28fed0e89430e25684d6a1831c1438b50bf86861d2285ec7590ef942ee23184f0a173053c0bc50b7829a05d285ac08b02e542ce29584d4a16315dc857c58902e942b62ee84d4a157) (ReplayFast.packedGroup 6 0x27c44eb8ea90b12026a230c35d06c6445c08d85630a42444438c804b008e118439089fd08e344243bb44618e220d8c1ae833b0e9221dc3f589fb210e2804737911d059d012e8908521222e1c441b1811b0ac60cec02583ef07e2118409681bb1f6a2a92230c04b07e2445c290871106c6448421d87191ca1012e8908521222e0d8c08d856306ba0cec88d804b220e10ee3bf8a3280970cec1ae811b2242445c1b185630a42446c1fe83fb009627ea095c62f0e35012e2f2871113ae012c2a488290fd62802025c2130096281a065c08d0e75012e0a3812b025e1c942f287110a6e17dc4c891150fda1fcc3f586850f1a21dc2a2843b0096432c32184710cca1a0442c8461019a032c4568788a2370f0488d83fd0376298c38885e5025a152441487eb028a3acc538511b8e2204b47da85e50a921a1443c88290fd62e140a28eab1d661c027dac723223514861b1911722420d742908fb507fa451a7dacbff06761dfc7da83ef228d45260a38c67a02e319c8894521a242011c1b1835d145206ec0e28a9b1372060488e81b101b6033c0cb83bd07722c2c13082cf0a41445e88b8bfca23b06240a881aea22f011c8859121008e0d8c1ae8a31170604b488e8181173a0b1488b842b035e06c40a882cf1a8607141eb89c101b62d52890c11b22423002494c9290331448608d912117f145162988116a2830fc4219513587de10ca890d121025a1c4402387191a793ec60c48fb0a2430d8c08d8a2ca2333aa47318151059d44561ec9114a22f06040cb5115828e26440bf87f30f7a069a888c0472217061c1dc8196833706040cd50ffa2aa2642877c27d1a75421e4fd82c5140d41ce3cf885e9f7f1d647df8776a0d7015c1085055894e13824ecc77f13b1402e0f18fd49fbf176c3bc4caf82aa4152611c3ef173f0edc21945ed81b606c2188c5ed062128065008a06944f0b141ec8fdf132128562c9859d142928861fc80db0365284e49486110aee15e47d7492d85263b8414449298b9a172c1fe907d0a530ff43bb45138dbe1bca242c5ed222d11ce2fc845f0909110e40b856e862314a4309430381d606c208dc35d06c6011c08d8443062224a42c9872508e617bc182833b0e220b14289812d028a1c64611830308ee1f8c3f58eb307b23f4454645138e2224a42c984730a2617a449684450a8a20a43f58a0193ae26460a3900a8a2717bc30985930a6e11cc4c8872513ae287c2fe814707b2144c7598a230fe6117c3c649919fa2445c509492d8bde3f4450d492988e617bc182904714e2281c0db8992862317bc7e583108f67060c1674311808e11cc54d85ef008e0c141b1831113222802188c5ef0236051c221872506c60cec162817f07b20c443f987bd034e26e40db80c5225228822a5c3ad08560e0c3a8877688870d8c02384428a8f41cc0d3444388e617bc22143039a8a0c0c16783ad0306066a08dc047023611ce2f781812216066a182c1870772066a08dc5ef06c60d7453189fb036e3f2c4c54047973e151c1ae804714c60d741b1804701462dfa064c3bd0525028e0dd89fa808f0d8c23985630a8e028c38c835d21fe3d64094833b195e011c5fc81bb1451011e1b1833b042614dc0a385fd0e4a43bc4948a2d125a2e6438882c502fe0f647598e630fda1fcc1fd87e50d0a046c3d987bd0f1a2d4451383050a96421c0d380c903be00ac023906aa1df17940a387110a9220a43f581bb140e402e1ec8eb2995f158c54d8caf1fa72a7c4eb8e69838a2592657c725153e29c44eb87110bee0b140a28477153a2a3430485311cd126460db8990973f0d8c2f786110b1a3f442a384730e322e541ae90ff1eb204a419d904720da2e7c6578a0713f644348774caf995e06dc4c54caf995e37960db89b8995f1c940a185fd0e2211dc0db89aa973f298c5388a8d13ae259454d82c500c61c446574b979fa6172c7cb454786c643fc05183fd030206c47d6858902a204fc01c85470af211cc38c8a2506ba3d64094833b1fa6172c3ab8f970c22099c1d68563172e37945cf87110bca2dfc8778b989bcb2c2c2f28b0e972f2e5c5728b0b15da0b143888cab8a9244641814b97972e2e7e04d8520972f1c442a488310fd20c1c438cced04de377a290cb9716f62d3416285208f871f0c3d24547877a0a24149819d1dc2172c158877c88e7028c1b18a2506ba43fc7ac8b9d170628c41628473180206ec55183fd030206c47e985cb0eae3e5c1de8b1104ce14845aa80db038a2702290c3d704963792239c363014617bc30885770af23ebc221cfcb2241028e87f812906c60d7419d80a3173a301c5fe8b8314620b141ed85fb0a6e1654393814506221fb43f986850f661e340b28521222227047e5805f17fa44d42a3844308e62f6c39dc6910a621272290c0a306ba0d8c87f8c0717061c9c5ce875307b628c40a2833b058a0c443f7888f0eda1b2c5fe859502521fcc3d981650a6e17ec3c687ed0d0a178c2f78547180211cc0e28bdb20162702051c363014617bc29086110b4e0d7487f81290e761c645ca8871173e2dc4823898b20da018c6554b9f86ba0d8c87f8719014614842f781290e760cec308858d0b4e2e7c7ac90ef858a3802438c5ef0c22169c7ac88710076445c22b4b9f90a62d7c5cf8a07171e2e5c0a285fb08ed148605186070e320d7487f8f5906c6))) (q (q (ReplayFast.packedGroup 6 0x353c16d8d26a40f14c449b520583b6332413d8ccaa4070e6c2f0520184e2383a8fcc3f3086524566cd828a921b1cbc8fc490b921613fc284890c92172454281890a9ad316946b44937887a10fc04585ab0935242628f91fe9207240c3c28783126d240e481877f121147fe220843f21bd47f62988090992b32546538d7b042e36e28fdc5f30ab547e60a7858aa3ef06ec45b489d837e22728fac157066d47ce1c482d49a830b146a051f181a612c42794ad58b1e182a4b9c6cb0cf61bca1c0c5eb0ab50dfe1c085c106fd25be4b78ad5018625ca4b7c0cd018a25ba8c2c0a70d5246128f7c50b174947b60df8942a3d71b6c36a863aa3d326541ec898ca3cf002400580f6a3cb23ac476863aa3c72f1454081bb1421478658a86cd160d46c68d88ad2a3bf0ad412251dd8e1a18ea8edc6af0c75212e0e6884aa3b3014404851d78b0615cc0ba51d58c4e09928e9c1d704ce18c401151d1838227da8e7c31d08314726338820a90b308d48e4483990722162627c3f3085930266148c09044a313a8e6c051009a0af28d1d1a31505472e1f08b58987b31246148215187921d63248874a39319c48e3c051041d471634c8252971718148cf8b8b07d20f7c5334b8b8c06181454183dd1715470e5a88a57037627c28e0cb3317921b345dc51bf8ce6082a8ddc0570411467e8cf91baa37b0fa45c54b2f987a302410b8c2892ff2cbc062897ea377180c30291bb165a0f5452951bb8c0618141e383c914b146e6028820ca36f014410451b58ce208328d9cc29189e086461e51b195a21dfc566437b81f6010c034437986f20dea8d7c3d5079e0f2452d51ad8f8602d28d5c7a7016946a61f08abe94830f2452051a787ce0f6c53351a58c0618145938a5507c22cd28d1c3d917154686339820ca33f180c30283d307a20f14539519d808a07d28cdc785180946561559194a33318043029197809a03da8cac6010c061aa433986e8a327029c76051918d0225a641d87d0929f0134077493f927e28f44e281c5129d24fe4b481bb037e24fa4b4c9dd036e25a28c7c6731e5d15b602b80f6861f0bbc1798d9c861b0c3c2b6830ca31b089464f518b814e0aa413240b7805e111c40580b6a31300b474e518789223c5a8c2c2b104c9460e40687a0a3030fe42f64fbb8b523eea8bfc6cd0ed1396622f850309bd0cb62c487750eee19cc15a832d0421365617982dd1add36366ca82f305ba36326cacd9505ce39620b3c04f02ce335236cc6d908d213c2249c4930ca200dc22d411f8b2e140c30540a5823e029401145658e4a19f43a544dd9122224c411884909ba159430551698b4a01fc09d81749bdb04e47e04de399c235cc13e8e1e9b370a4c1314d6b806e194424984589ad304e42ad4c959ad2089410c8c949ad345a46484cfb9b0609e46774cf19b0209e4676426d9c3a35ec1368dda99b3387467382791af5335e36e85350df533560198096998f331c66b8de304f2335266bc26d04de33c2663cd671b0e09cc6634cc999b233ec66b8271199133ee13b8d6899b333ec6cd826f1bd9332e665827304f235aa665ccd904da332a8bec2191ae545ee155820a9ad309f46b45179808e0daa502c2c5068228128bbce031c2a0b7c16e82db1ca234fc5ad8d828fd320c43f48306a2eb092c6b2517385d2357a8b8c6a904c5358e0f88d62a2df021403c8022a2d3087c6b04d4582fe26441ec91689a830cfc6c24d1d9a8235146c782f71a39351617a82f31a89350672d8d4105fe36128b6ccdd04de35ba8b5c65903cd45a63f687f706fd428e33990a2a2cf17ac2d08610a2cb1de43bd872d1f55458e0c090271dbe035421588569e3f1c8c78f51618bce182a8afc6250c6e1c5a8aec3fd01a945562f385090c1516de2db87aaa28f039c0718022a2771bec27586f2a26300e42b05121807200f42ad511b8be6156288cc6dd0a3e1be288bc5f3060944463dd88230f7217f4062845f0f5616dc26f5107830e0672865c7071e913f0e168870b2275055688e90011d5206040d8813d02aa3f0a82ec7170cb6156a6adc5cb0b9a0e9a696c6df0ef61de42bb872d0b96156c2ae865b1f551fd63fa882689ef13dc27a85870bba06d23e4c5a30f91280635084b488eb11d441949fd84ca1aa435186f692530f9449441a18be604f40d049298d9a117c253905d0ed922b62f98f9681ab447406a41619932058469848579d9e3d4a06ac0d5094744740d981b102aa128a403cfd50ef51e3606880d700451e260c281830e77020403a8022832f065c2e681a08dc71ddc37187788e37146436e86f88ccb0fc4898454b811a4512290c62105a111fe28f80dd022511de41d87c688c30844121411b8ea62222025c18d0361011e88891170a421c44230812d067644840dd83630236158c2f285490d0a21e402585f7008e0d741098719038a152c23f87251d5611dc3048d5b0cca25942988a8c8ccb35547548181223a16240aa81b1059e351442b830b0ef634b436b880688ff158c38885e5025a15244188797067606ec342854b02ca017c43c8a631d5244742bc8587059e1994838874f09f619ec23f84a116e119960c0892910ad152e0a081451d52298a230d1110096448429091170e220d8c1ae871908c21dfc51989fb140e421c21986652232398c50089d705a21fb40bf87090fee152a332c3d707b2) (ReplayFast.packedGroup 6 0x1584755870f1e0e2a6a2b0c5310b3212dc43b887f1f1e21248b084ff0b821d3a26dc34d0e4a1584783870f1d5621fc42484da8ac329944af40f5889e16640dd80f50ac245842848a1a8ac30d0c3928841108a1fac41f89911056281c88b8a2881eb166425b92a30a621c6c85f887710fe1fac424916109fe26442b08a0714660c142e480f48ac33dec29885608e371c3c783910c8ac3158433289fe895f21ac38d85db095e1a348344ea587e23b1a3a7ca71202e2a922e0ca970ac31b7443592990e35136e752896481eb0f9c0a3872501ea3e3c91c8f8b0ed6170436581a72176136c511444f8e9e275c3a7844f0b32179c25b8a6306b22a3428485f70c162104422881d1f1e20fc847910b15362a9453885f30e4643ac3a4874d14ae1c3c33d867d0ac228fc78b835d21ad442e88b8a9aa11f0fdc397877b0d961b748558a96a0e3092c6f0474f889e16642f381bb13f61d3c2f983051436142430588411f1e281c83892ad146541c650388b911760fdc6969023a55e27c27bed08f048d3dee1de81968e9f286c51485f78b32179c947444f8bee275c2fb8a63204614e422885a31e0e3dc421e844f20e23df429883590e1e16642f38717154a1d3c3918a970e9213fc7bd4f7da0463c1c7b8843d089e41c438783590b3225945528ea50e463df2838d2a90e2d408e8118a9b06b229943918aa4a0470fdc397877b15361b7483884ff152d17de9538531014606ec2fb853908a2168c7838f71222e10f422790230b32179c503871714660f843a9874f0e46222427f8a22a0470fdc397877b255222e47cf474f8e5618dc81145f7a2164a9451984b98e4616642f385f7140e28a4886817f07c21d4c94e8889111a1a1425c874ea54b1d8488692a4a55f0f7471652ad87c24a72955c12d0e223e1a954c72b0c6e18a486a52a783764a8a952c7191466281c1fb872f1d2a43f41ee89f0a54706fc4a644b989721512950c6bf0c7513662bb84d8a11f423c0494cd799ae1bca4afc1c512bd4a7e3b3875314e14a763b381bb0ea6281a94dc3e11e3d10c61fb8430a5331a3437b84af0d914a5e1f89074a52b0fc421752938a1a2222948d09d20354a3e3888686a51b037476d50e38cae438a85fc725217d4a2e02880948d0f142422286870c1547c62f991aea047118c81191f11d594a2632e8716890f19f424352878272065a942c725229e04a40cb52839e2e1582940c5a5248549fe3888548a4fb01dc250527b86ba3f1a93cc13924be49de75e8174a35f061c1dd819c96c30f341e38b6093a746bc4e98a7290db002400580ec906b20d44365275826a04f401152738d161a3c7d552718dbe102c160526f8e222efa936ca81142206dc4d0526b830a0672934c2670c3e3c6a933c43f0a76162a80ac5932029499672286f11c95498e54d926183822fe292fcd690b4a407c92150498af24122753c5770b121cbc753525d9b0239241388dde8fd31fa47c3525b99da150c65e52599c6209dc6eb50258c3e189c34941278292049a803c577204940162d5808b200e42d23d6c51f0f592b065608acf0e463fea70bc1d903aa0cd2211c5752009108670a84231c49107e20f84230842385a20fce07083e38124e9c3c713a5495e20286df217949562d5817502ee023c1b34fe39fc6494e0e081c912c93f8e54f8a99837a26f24dbc9b7037a072454c49b792be07044db482b8b263f8a40cc5ab1ad204e42488174901f22343fb83828e9f14dc2f4880e890320ac24040718b261c448a68749025221e40ba86850b0e2062037c06f000201c23a3c7470ace1d3a928c72306a6164c3888ffb0e922e3c927c877249b3e3c91950558ed63f3482a5015a02a1d3a8b4cd69248645a480f524b86c205e2924c8c71192008a923c14d00f605d2922c13903313fee2ce85e9088a1c447fd524382723c12920c4031d6d48fe5cc8c6716fd04ae30f812aa47b1cbc39482d294cb167c096914c932b275c0de894c879f29944ca83cf130d48ee0ab84091d5125064a081bd138d48e62fd8f8f106616e43b352378a3a18342ba857909e617740d6514b8bd2452a532c3c3079226324e9c3c3079229924a4c9d3037a07044a449d393a6072449e51a781ae01d4086456586961592502c34314093ed62cc8fb49a8b0b146a24a2782fe289a352c5c90d4940462cc90109f0b16447c2460f8b22183a8d2c3cf234d2e2e5c591a4a31b088c8c6415182a206b2187c2f7061d3efe2038fbe8b37158c2cd50b38bea42ca919c78124652b562f28ad497170a545c5517b8ce645ea196c05b065928562cf8a14a0cb17d4832508b82ae422a435c60310d5077e0e581de90a30aac428523582963ef21c0c5a1070148ce3a983c90ecf1c8c3b352318e5a1ca47d58f9f0ef13cee29c8f3a9ff73fec2a2522f8a7217cc916c5e10d4b02a4352522b831a06b2907c43d0c6a188c2f9920ea453129c72c5227920e1e1449a45ed830217b2912c1812301488e2e5819ca4430ef421b521f8e22249290ec623087a35a431a871d087a35a44928935087a1c449038911243624742228e32a43710f422085f50a56134290cc16b086d485e31a86230e3935a62f98d688bd716842f58558a42b10f431a86230b4217ac907521387f610d2908c43d0c6a188c2d2920f8e2e1562906c75f0bc1046e391811aa417149426852099a3a)) (q (ReplayFast.packedGroup 6 0x2d727c5c6dd1f154ae62bc920ea50b187c36182690519499e77881989ecf18747b3520d9d5a49f28a6ce7105f2365a06cca2d03722f12069c0d3219e03627d9c21108d219cc27c4f859ede083a399c62b0c6a1ccc9334f5d8c6a18c4220920c9d4311042588f889d0b08fc7ae82468863030c88a42e380ca142c33e8f8481b3036438c92b901a60b8c5fc871108620cec1af928516fd10c6740843106862dfa6acc59321110b8e95c80d917f2301439182e30252453c19d843685c74ae406c871917f21c44747872301a6357c6ac82ef05c60d7c4158b7f10ee051c1f38fb29ab31c8c06c871917f24ae40698d590b561c8c388859302e6023c0bb8acd0282053c1ab8b7f1056453473883e71d4135665fc87110e3212dc9578bd7088a3fec74282ef1ab14af60a783369d430b8c75052bb809a03b295cc0d901a60ee438c92b906be10ac5fc8b9916fe1c441ec8e94a573036438c80d3096e2fe43888e8106ae0d0c5668b7f22022f5c2228e9708ae04dc0428172a28b0cdc197872b05a93bfe0459144903f114492385f3103d036625b80d301b22b346b481391ef62c3c77f81dd1b053fae61d8c2505ce31b240fc7170c6e3faa06cc1391ad20d8c0b9808f006e497a069c0d3103e036284cc03d21314abe22b803b032d44b635182689bcb1c8c38d4a6588ae115478b80370ca2091a40fca65208e207a65ac6ed0ee9207e2f78a29129a411489485930bd2184c50d8a2309f6111425380c508be137c40f86850e221512532d04725720cec65a912d0e4629946f24cb5a08e4ae42f786110aee011c7e88613255e32d43a79178996b011c04c833b0b3e0eb41de842b0ef61bbc6f28cb515ee0774388812d0fd132d633e806719694ae682383590e323a040db92b78e2226e295ac0391e694ace1568ee0a56300e425c52af836e25aa956c61f0c421d7a954c12105a94a967b68b98a5470824105805b1edd4a7e0db89e0a53b124475e8458a53306dc4bc528f8b3e050c0b25283815a09a293ec4671e7549ee77e85e0a47f1a8c133523980ea07f411f51e983a6075c1445125a24a0f841ec8b80a24b2e6c1f38b5ca217257c51651058bbe0672101c203067143ae2f7912489cf139c2f050a9807204fa70bc5770af20cca26dc5790aee0cd470b84daa11f1c143af4f658c3e3d92069c1a322ce034a843c5ef20e30ef48835069818a137a82ec7050ebe187c8604bd3a3d20f841f3898693bb0d641ab89dc82a70cbc19b815305a91eb6397877a8e9b15cc2f041158e0e4a2206cc1a301b103d62c9859d17a5034e07a80d9153e275c06981150e4a1d323b2c4a709fe1b3426e876a822b0c247ac811514e1034e0698665154a1c8c3a6c765030e0ee47a940d39cd21d3439180d30ecb1c6c54d40d38e9a298c2cc85e701a6182c4208f8f103a1c8c46388c914e24a7c3a990eb07821d9452b86cb20ba045c3d6810d0a622a5c06092291519417681182c1022607dc101853119a9408e02680d124e9034e27d850909fe231c4648a8d152e045c089807701a51d36531874d0e9e2a923a6c3bd14e22a94527872f07ee1dec87e917120e2295a1c1c6a304c5036607a80d907061d341dc81290376061c3928343229e3d4c514474d81ea03643a683829f8f13fc8b0474d861206ec7ac8309210e380a1c1ca2d01ea03641c1818707720d343928129229e41721c1c0d901ea0c247ac83828973196478d4383973204561628e0281b30e0c0dd89fb01ea0e0c0dd8115025212e439183b91f8e0cec1ae914f254616642f388bb11722784514813d10ae03643058845107e1d3433d867d143614c42d1846724f9036627d850909fe036225ccf6d146504560dd84b881b3286c51180d900ee045225cca0709720fdc39790fd204512e645c88bb140e16642f38a3325461c8c25c83e10ea6222427d84ff022e044c511804d01a7034c93a4d4b81a642a2627c0df02250e0e51680f507060ee48a080f50706061c1dc8c050e46352c627833b14ca41767a98bf89a972dfc39183eb24f63f1c19d8b51159a29941f48bf90be604f48d78b0f03ca07746ba4d2d830e3d4a1c1c38316fe0fdc39790fd17322dfc5a883f7255d0e0e1c1895e9653197479a438387062ca45cc4c4f989e2dfa594cb7f180a0fcc1f08e2c87072e641c1812902fe050c2cf8c0516a20d6439190eb111e224c3d887bd02ca069c02f80c1019a045428f8bf087070e0c1f083e916510e0e5cd83dd16a503d607a8a9f070603d46a58d2c9f17147c27a4f058be63c1c9414eab8caa1c526a5ca2d069a1c94532911717f112be36e84ae9a5b2e647bd8d2d07622c3a696c147061234b491f8b99161e30146a283fb04962d42696c14706122e641ec82c51a5a48fc6024d2d9f8639921c1c0f507062a7a4ffc5f30bc10e0e07a8a2d01ea0e0c5bf495f836e26f21c1c38307ee1cbc7b690fd17324abc5a843839ef6065c2cf83ad07722c3c6028b9906b21c8c3a9817f07c21d9c446888f0fee20fc1c183850e92092c1758b51220a0fcc6a5486b8dc2037c27a474f87ee10ca38dc35914c917062f98561a0ba3c1226dc1fd0045113e05382c081eb113c07a89d70e4a16642f3834d028a136c532910b0ac2182c42087eb1f1e231c4648a7115361d3c75983c107ae34b452b45618a122a3226dc34d0e4a136c7bd8a652216) (ReplayFast.packedGroup 6 0x3b3c2f04ccd9ada369c13b8ccca6330ec45c4530b8e2242fa93fc5e524fd3a9e0c38ea6a60b12a428a84d48ab7081415d44998d221262198c6010661114e229855aa5d303344da52c59012216a363c5f50d8e0a4c93cc65f09ad1446254851121750a8e1ee82a29f8b18ec76b8fc4a4871cbc1fb877a8547092c15150df8952145486f52318a3e437a2a2c4630a89440e3c6810c870b0e1444650938bba06623b2c5e70ec91d162538744a10b04e40b9507f9f523e7a816c5772125407e38790d89fdb48c43bb4fa383ee08fa1c2c7f70709276e1ac835713b5220e44180ab04c92c5e1e68b1696c307f407b4ac58cbe116a443c83d0fa122062ad901f0ab921fe0388ac490fb1f3414948798072079228bc5171f451d1e388907e82831c940a089908e8b043408b80c109f6137a23ac3d516c111be391902d2465113601c8b28821f22049628a11021e3fb45e2410f9102043c5b48725028e1d145df85930a6e17f42f2844d175249bc84290bf08de450c23a88768a8b037c3708860889b22040878b690e4a1d145df8593258a2844937908510fa04a454e410f91024b145088fcf258a22045088745178a2efc2f28593021e2ea493785f7176214ac2fa9309157a4ba443f88490a8a047c2548bb8821f2efc2f2814f0b262414483808b0b5614c47f78175067649bc0948137026215248088fb50d0a2f2443c86030e8e19ec250849d2206221c2bd84651e862ee476784ff021e2ec405485f5089a4c2a3a2d2c5110228443a286071fdb3eec0388bb08e8b4b144408a11178a169448289070be642dc921881f24f22ec43878ba92396053c2f3850906764c145b4446f8b2614dc3a28fed10ee21fc419884908de182a98bc6c505254c5622f84fd09054c4e15d82bf00ae083a189c14707c60c4a988c6570caa1562962c88103762f140ae92c4a61f1ddc3ba86df08212cd61ee8b34a61b06ec504530b9f561782981c08925ed43860c39302905f07746cb4545909220bc305854509f64382984c089022d4ba61ab92e8a60f1a8c1d153058e4a450a981c3b91ccd410e2fa85dd20863b3a980c3f708694bfe2ee819ca5fb1f3426b52fb99be09dc6e84f5b80b23d6a97cc113022e03440268022a027167480952f78a56045a97ac143028e27ea979c25705114bc64dc89ab088a26c2853d0a709a12d2e5a580c513054bbe3118022962f0f4458b52df8a564b7a976c52b02254bae12e92baa5bf40dc3c48116a5bb015c0765015888a405481c5263a2521b74908c51b0b92172c27890ab8b0a1dd281cc4fd21553f8e0fb872f08160cda440c8812422068c1a992dd25be07047f18c05125624bc5f390b70e460f5493192d70b2620ac43b8f8f24661d9c81c8b98a5d319f43a352dfa5ba0704844c1b9145940e62d9818720724222440c1b9038248440d1835325ba3f8c495892f17ce28b485b92d717f2164c96f8b7f0e4a0f340a3874910ee22043f588051d6a2e640c38e67075a10a296fc1c125ba068c7f1892b125e48445f381b9145a42dc96b871906a610747b692df25cf0ebc5cc50b79bda169409c8d69030a060c22980231fd242da972c52b09a54b8e2bd85e080ef112c2d18f4300ee126a970d0cf06d14b7e2fa852b25be4b0c97192cd09524b82971c52b1ce2065c0b58116a5c314ac2fa92cd022612b48cb8116a5bf14ac2fa85db0bbe4b3473352dd890a06e40de9211208e433c4a352458be24912906c451241a49d2966c3bf25971b1426a51438b32450a961c6df2595498629886faa4a3095c1465211838201c28e5cd6924be04e401b8172a27f0f9c8e55015a57e4052842c34316d1036625392d080e301c486780d880e301c40de92c2a02b164c2f48544a00b33bc65680fb1a253a9e1dd819e80e301c44de4b5d830e0662560c65708a9207e2d5813908a2491c6b4843d103d05063f592cc81a70d5c55c407180e24b0c0698eff01b1034e25b80d901a604dc09c84570e324b5c5fc8bd7088a3a5a069c0d901a621f406980d9096e050496b8bf906a62d745bf8ac117ae17a4222901515992d763928ffb17ad050675383531ad217cc2d2924322d2497c6f68f170e1e3d9c0a0814f029a3af40be85df030e05cc5ae8367021a03040d387b9107e1d1c33d824304220acc842487da00a1a4443e4ac186c2427a40fcecf1bd901c606c81a315824b0c1a98bd7137a022c298881f0b56498c2f480710e46301240fcd690be6169409c92432422196c40f4ac181b24b0c1a99251158244fc7fd8bf91732061c6f64ac186a611b40a792610e324b5c740836117f211b42f484451582405633e9014a4c312dc96a525188da034c06c81a3096e0dc41e3925124c235a42d2813924864b5478b865b0e2e053c38392db882a4b667328d5705ce368a928c37108da494460252d78e222fe296ac5f30b4a49e2966c87710553fb62c98fec81b3034c96680d8a5a707dc12152cda59a068c9629047132912d635684b4898b140426252d18a02137a862c50b094e4312967c3190b15439620290e49e8710fc7a152cd83724b12965c72f08161df2964c72f081643f2938c1f724e14b1e3978774a58b068c823926c9dcf14cc3db48839dce220a3a4c725068e1d223ccc84b008a1e625aec3c716b94b0e0698bc4a5833b0494181850bc14afe411882c81b3034c06c4b5d879a)))) (q (q (q (ReplayFast.packedGroup 6 0x207441188411122182c2d987668b63166439185bd0b6222220cdc5f3027216940cd53b98e1e4a0495b52d19db6181400c801f0e6648ec07852bf894e4afc96853b78302181429d935b071a3d72846c829103a40e27efcfdf21194ed601a8172a7671e0c1e9876489bb179c27f84dca46f17d491b53b1a09205e29d7c5f5030242740cc53ada16e207c92f53ab87be1b343a9876ca75317d48d753a78bea4bfc26b53a583b2075419753358c864cd21d3c18d0eb2101c1d34969820a02d2002c6690d360a6c00245b783e625a433f44e58f76208c3dc85fd08be03342db84e4a7474294156911ca743015c1548208a1070534841539f8e220d646ac4f199dfa1a8c7af8266817b1a6405080bd1e32094a9cec53d05a94e6e2568f88a733052c0d64fe99fd2440a9cbc40f2099487e90f8934962f02a40784a5b95461c4454d4a51962e4e5c52d83c514a14e5e1e183cb14a5202e40580bca72b040407e8c8aa72711f405b490d8c0624329c8c14d1d612c5e1e38b16a71f130405b538d84ee359295bd2b713814e2e9378bc6a7131234029846a991f323c0828cb8a4571c445a64b19964e29541ec8b18a29b053c0a5841089cf06a42734e8b9eda4d1c8b887749ca701c45a24d9387de0fd416b4d499a921d0439e8e8a9a933a3c39f8e8c90df3524437914c9b0b0bec6c242e585ca0b626c3cd9305be0bd46c34d939b260ba4729519d82423a7c1f582d49eef0fdc3978f771d8a1dda7a8c029233a3d4474e4f57a5460c8c7ab502b871e0b527d7c14b245502961fe814b209606cc7d785770149203e162880f202d400e2158e1489bb1b3425384dd22fd3dce2b584e48f7f13ec30945bb8bfa208441387ab0f7e16ea695c5a902ae17fc397840d211640ac6958f730bb218342c584e920054e1e02e820ca70b0ae437c44e189c221021ffc3ff20994e0e0ab8ea880f7053403d8ecca70328945ca80f09a8b0ec46a2537f8d8218ea9bec759077d4dee13283ed04cd4de615486711e5d476e29d853d0baa175c8ed46158b52185279cc57906463ce212ac0a10d3209529bbc6c509a53ce679c820f00b6162a9bad227125d4dce5aa8b510f0a2cca810d021083147be8f7899ca6e3004c0058094a6df05ac0cb49d993b244ae4de877f1385276689581bf038a2762665c01300160242661ccc9199609fc13a8cc2800b07cc0028252a6db177c0da44f7881e1b9c07584f69e871b747ea90da8a4b16ac7a1802300f6126a03bc52508a21f242259065026a01dc93a5237877a3e5a181c3f90605147628e9236a2d3169440f90b722d14dae09c9000a22f04e488b536988560da24a8c315059d25064a081c3037225428f6d1ed05e60b9c72e51ed9aa20b6c6a34a0d842e36fa4e5c949139647b45065367996211f4743536588ca127a9b1c015003603c29b0c723229d3026951820b0ce230229afc0a704d1460e123824100a20842037c64308fa01bc8c18446a6bb007c00e801310ad4d3e79b828f03c94bbe0a58fac814b05e40bb804d00660292965c1d325de3cd293bc03503d5489605382609d97169409d92769ce31c1c1684e5f82fe051c1ec81a69cb717d425485152595367687085f30a7218140c08edf1f2e489481b9275077a033c2568ecb268e17826c7cd8f05264acc1444d8f80723cdc79a828f0c3e029c156826884f309e49a7444f84c6113c13342e18d56099a16cc2d91b1e397c1768e5a85b30b646ce82db1ce10b6616c82e11b2d4c6e0b98179026e15fc2c1814d26354d6e302818121cd370619f81f1058a37026a0c1dd1a814d661d882c503ba361a9abc137032d138640e8f8f09c14d561af8ff6a6a717bc891419ba09a066c2158f80a6a3004c10640b9813e02e26f1c051045a025a68fcd1f05d6365a13dc181036109e613d8ce904f2378a13dc27b04fa33829a7cd7d198a09fc6f1534d9ede43229a5c019002e005400480e90f1a14d29a4c41d06a627e29a3c6ab04c54d166af8e8105e636a29a1c5390a7a1c729a0c41d0f02043a99fc72506960c4a891c181224541be397877c89c3138c270856b20dd4cf67b6872f04d21aac3ba523781ba48dc2e485cd09e6161e2c381aca677193434945bb8b76069a7e6c76b1f9a1392695c14b03651f3e3ac87748f97193c7b386928f170be417d82e11a5636f489b8dae816310e43e587cf10121e2c3cf8447016201aa99cc00d00160e3c14082670c5e0b5299bc1871ea94cd623e8446a6670e647605247850612e28cfc05500b2162c0b783689a9f0b3c16880150c5208426a4cd491a9e0bec68f51798d5a099254ec34315390a8e06182a293a745e41b4447588ea274a2b2c59d0ac91a962ee86a4a1f70fec87d509b8e56426a07ac59901e9452e2c8914a971716ac9234189a33e2e2a0a8c18902a14a0e3569282a223141488849298e4e24a242bc1a110ad2a762c98a9ca1ab1cbc86a481389fa204a846d08d0ef54cc637c84cb0de512ae25586aea65f1b1429184d4a65b2ea43c18bde980f2f1c3c18c06a17b101485e532b851e3cdc14453298042004409f50a9824242a2993c653099d4b8e3c681108e3f1804254851525c61c7a93fc59924fd4c961ac834313e51a36346932496b315e419c43dd87ba2d62992c6890c754c8e29592cca64312b405750e78a76439a98fc2731bc14c762818b06a637) (ReplayFast.packedGroup 6 0x2bdc58385b1162113968678b0f11aa234c2728743162a1d14527814b205e4ebc1ff928d15ae2bf45728b070e4e4eca3a2d0cf03822c3a3a1c4e5219e2c3c7ba897089cb10747e78b0f077e234c46a81c1149e42740cb44e381b6104a241c14b24810c4620785ec814b0c44052834da08a2bda188c311014a17bc8948b0686230294867834d062227ba1a6c0a50bde1efa188c4e5036e018c22f834d0b3a0c444108815090602948b384e3088a2c2a271c0a5090a2bf2188c45f149e02942f786110af23b6c06084df09c6129c1a68311014a1d2c2428aff0f021b3457792e115ad1cde98a805f0e890d3618893dd014a411457a8941014a1d2c39b8aef25c22b5c2428afb06222c4c285834d0af23ef457587530bde3e6c8948ae312522c1239bc0a5149a1cdc8b38b088e6f4f644bb80a5219e17bc86389ed208a44a4309858d090a2bd458284fb15f6018c22f90c5088a40c2188c0a5062214168238978862302941888aef219e14122a3c40d0f5914160e189ee86230c44272d3d912f10c4607c93db09ca1d0c36f80a514260c4439b85470b3a2b5c0798505036e27ba282c6cb014a1d2c52489c708be1414063806309c6345441085270dda20545238d171976130498a4743814a284c52792431d4a151c9ed84e50e6e16740528a130e8603140db89e313ca422c39291111cbd1d0e0db89e88e6f029450993db208a29140db89e68a8f029486793d912ee02945098a4d036e27b2272c6dd14c90d3686380a486230c44272924315c64f8405243118e964f7c27293db0e861cdc9218ea5014a284c8228a430bfa29941888547028e0d3406689e713ca397c22f87b90f5614dc4f54311814a411439e874113c62b6456e896f06223f2c8b38adb0bc6120456f4a65814a4844894454795ba0d344f444e58d961b7405286df15ae151c3a1873d0e6e1d04509874b22ce10d4822848507820fc41fb84e515e62be45808add088a0d341a589e9154e185453286ef1c5d139680a8af1148e2b6c57380cd028e139472f5015a02a293c066814715ee117c2dd9038a02b2b6480a8ade8a8f0294509874b149a2c140668435208a12141e083f107ee2bd457d8aeb15c6117c27e817f028e151a9f0c341219e27b29efd21315ad4f6e86780a493d7459c4f5496f92de290a9ecd04701494f5e8908a5e9487293452189c6865b0cb49a6cf3126994f462138e048903164422284fd08be12029e7c67d045105ee0bd83aaa66b4e4404a40a5814a4f5a970c3f908691f963f287eca1571fac75a500d8c521cc416a83329f1742747c040a5961e4f4405289ef0e9610d41fe93d8814b403457288d311aa1d2c0528a4f162206fc4bc843524260fc456b8aed222a03040668f8b160d40363a59300961b06fc5274b03837e25e2574c02b26691abe36886ae95c30fdc3d686d721a9292e6d98d0b0532374a4bac5df035d204e222881292e3070452747af863a46fa22bc033027d00ee01d845682ab0fe40aa474b95d24f3c3a5897125c22a9c58687af15c22ba456b900d14964cfc3f987bd12ea2c0a806d2e10f5e2ba49ed8b0392e24f5a3a5c97127ae4b8457487af0e964f6c527474b96222ba43328aed0e964f3c56b474b8e964b84553867d15ee1ebc572933f0fe606fc0dd87bd12f227bc72f80c120192ba63d792e106cd1d2e3d792e106ce4f3c4b887af25c22a9c19d93d715ca2b5c5878b110b321c949ed8a4f267e1fac43b874b0e1e06ec4f792810e222c2a4bac9751cbe199457449758182030c066897516063e2e36e8f8b10c2176c85553db83020ff4825836aa7ab05bc0b4858aa79f25c43d793d715ca0fec58890fb21fa439421987510bbe162457683ad035e289c52752998a3242ea845c9e3028e271a695c6290d2525c63d792e1219e0daa4b7c1b712e1250682389768f5f2504577835f13de25bc69541658f5e05924b7d04712dd34ae4a08aef1f364a64527496f92822bbc1af93d70e5e0fdc3bb85df161e27bc84593d892834f3c9ee896f081a411c867894092df4b849ee92c915ae1cbc3d687770dba172c6958a4f07a23f2c079896f1a1934ae39787770b964b2420e8fcb1a560dba970d2e127aa4f6c9c18a4ea7bb2c543c08b10a7b74f541ae836115de06e44f753d5a7b6433c9ea4fe1858a3f829edd3d522ce274a9eacb0f279e2bbc1b189ef27aa4f660dd8a4ea7ab0d8c4f7804711a623548b181c512f14b86970836320e64f549ebcb11161e1dfc58a53d587fa2c3c52781bb13dd4b869e892e115de0d84588878113de2bbc0dc8b15081a293a9e9c5ef0c254f4657793cf961e1e145885073a2ce011a021c04308fa01ac8398616a79b0e2416853cb89e61ba22dbc667043a012414c85b6a57b40b495e53c98b4a156292fc21f2323199c23e86492322212a0fac0450cce087c0fa480d8be244c23d0c49124be024a036c80d0f4201b29e3c6670b6d4f160b5836ea4cf4aa493350cd806e43329e1c62f0caa0efc38e85f3030e3c924d2c4bd020e26929e0cf650d914efe9588f04a77b0e4c38582d4a4bf497c22b50d38c96112486981dea0db41b40cc508da11a452a898c03d22614eee657858aa73701cc03f85f50a56417c9cd90a6a0b33dfc349474588be1d127b9c0890219396622f850509c51d9e36690588b7b16f47b945b18efe166428185b11cb2)) (q (ReplayFast.packedGroup 6 0x12624b8c157036525be2068f6b02ae4db2343c58f0d0d250645d8063122124de0e288ba91b3236468e82df05d2347a494c43d088217d490544e39d52138c76d490ba40a330a465c8cb1ae923560a588d491d70b644758d851b0d23ae16c82f11b0d23a60c98f2091ab007c00c88d491cf086c6df48e58ea624ea471c157003e006491d80f11db523860e188a0902f205c98a45ff8bfe17bc0c390e691bf061c20a48db8c0a063487348d99a3a482416e82e71b2d235e11d927691ab413476d83f901e1234e27d8937121523462eb85d10b15233604181169197338c1378dd4915f1a8c8c548919122301c6014891a3362f22419d12103d5204640887390e7a3832408ce430e82384a3f2c6c325411efe140838f24d11ede11b8b288ecb164c98541658b2205948a547458bde44a2099c301219e0c048b3813307f206042f790c7225215e476d938103311cde01d819889bf117c22284a7262a403c26f444388be110c98a430186020fe41f78b2a86030c0439b819b07ea0fe41fe83c109ca2d5491587451e3e2d5a3a2c599111e20fc85f8b2286030fe4180873787f22d4230ac5f90a0904ce09983f9208e2d422b7c857008d141622f8537088a20cc2b7881110461cda099c13307f20c064f883fd07f22d5c1fc83ef060218541e08505165518561fc83fd09cb2d543bf8b5686030fd41fc8b2282670fe41f78b2b0e8a052c1fa83f907fa0f040998b251642235c76d928d25223f6c0608b1d163616c458f413387f22d541fc83fd16ae1d4c0a583ef1db604cc21583630602363c7bd41338e4a18542c983c1026613942f2877f11111d161fc88ea8c2b0fe40cd8b4c89cb052c1fc8edb243a1394473909d213e3dec18044e58b523ee430a413382963fbc1fc874509ca04cc47388e9167a2d2427e93af168904ce0a583f91fde1d1427d83f50266045c04487650a060c0458e476587f20fd41808b1a8e8b052c94644e589f61852099c4fb02963fbc7ca83ef07f2044c06e813309ca1d943a288e911be3eec27e88e08ecb0fe430a88e68e8b13ec08b8f8b02da3dea3a1c6c50ded139606e83f90c2a2d22099c4fb022e01fc7f784e50e86238c59c81330a122d0c362874509a51d0e27d811700fe3fbc3a1850311ba04cc3a2cac5250a116a3a1c4fb09fe140c9bb8b368a43148479a44e591be140c47243498302399a180c3ef07f205041a4830103b2074c46588d926b2074c0ec842b1a810d261fc83ef07fa0504311801f004218d43188011119a07a41308d93243a22bc1a484e508564edc97d921b0d9206546c68d4c89cb0fe41f788db004218d46c9935886030c241fc8edf03020fbc1fe830102964ebc84e92911f2a4a342728023024e0b4431086290c5e1b2437486930de513969ab807f085605ca180c18107de0fe41e081410e861c9c3a29027165627c45548b4d07620b141a084e503ba04b43f283008e8b0fe41f78b2b07f205040f28745085627c4554834103ba35c23a2c1e503020fe40a08f530e8a27c45548b4d076207740968d208e8b06047a981e506120fe41f78141144a3d6413082c5198d1d0e1fc83fd16ad16e61dc91348b3b1fbc162830c8a3b047c22f90f88a2f0f6c282c7270a2d12961f28764890f0854706434d80e223420a0c48715ca05044f78505149e0d3458781c71f362bba1a6cb11069a11b42438ae50a0a293c7c18aed02ae05044f780a503023e6c91d90290bde3aa476d8aef15ae2c541e080c103861c8c919897911224a344118b0723c2117c81c8fcd0a662bf425287b7206e429c01981168a0b050428289ee890f05044f78487149e14160dd81b70a0a2c3a243c487161e2c44392834d0b3a05044f7814511aa234c052874315de070c4bc81810a3a2c1c2fc845f0e8a21dc3f58f8f10663ad429b85b915da2c2c7c69027162a101c06a474596221674052930b1dce2c2a3a1c487161e2c440a089ef028a02945098b1518ce4d4c5764487828227bc46a88d3014a071c0e28aef030225e42438b1522ba409c585812d0f7d121e0c0918115ae05044f780a50e4e0f942438aed0a2f405c44787ef09cb05141628f9c890f06048c08ad7014a43841f7804b15fa03743b28b06828302948678b0f090e163c2728a4f0296145c572814115de48d45768fad162a405c447883f26162c420a0c14112f2433c0e48b0e8a2f433c587814112f2145c0e48aee8a2f13947cd8a4e89cb433c58781411605121e0a08979219e2c3c586936b161505062728aef02822b9424393551615121e2728aef02822b941af90cf161e1d1457b8597014a145c57e8509088a210c56a8129162221140b9909f102a017c2438aa68a2f15042728aef02822b941af874515ee433c58780a516221d0c0b98129026e404428b931c8e8715043a288d511a64e6a0a0cb1106121d1457b8743149e139457790cf161e235446980a502822c2c88b93ad250242dc57693571ce2472c1ec82c5085639920a0c343014a17dc0a08afd21c22bb23a2c7450252139457785ab01161d2c57290cf161e234c052881f16161efe58887ab8e221c9454e474b86be42e23a2c08b0e86293c2728aef11a602940b9833b06be2c44572881f032e2c2c1dc814115d91d0e0a584e515de1d0c7d68b148e871394577923515da052c5108ad707be433c58788d511a63b6c948928d0182) (ReplayFast.packedGroup 6 0x9bc6e843a5831a0e9248bcb4b01864ba2484c1332099112623e84489207162479c48fd94a22c62037c02b00dd0dee013837a91ef0a0431544818bd21202357c7570d5d00c601890d291eb1cbc7454077925201da343c5e70d0d1efe99c87be8f5f0ad43d748f3862a4f32477c0351bc523b63818f4691cb0abc99946a58baa1a923dbc0350f6d238e1429306896b02b425a48e1815a45e246dd1ff01252356484809291a71aa496044c38bd2130a464c35313b522fe2ee9244917b0f5489f48b591ae045a459d1530422016c79848b18eb6426a455cd3104de32f2454c5f50be61172450c2b7231d227e1c881251e05227617382eb1b51114e2f884529137434472848999b6e35e410c8e36890f036c912421d843a3b0c6d8821d843a327c10f8e0c843b087410d8ca68447088c2438d71043a35ea111cd611b62088c6dc44878432121a444c6050bc215fc0d7484d8d463d823a8c1d70016007c05384a28c57079c0f2861f0016099a2ffc3bd0bfe18ac3a8922503ae03ac0498155008e10d23a8c3bd0c56029c13386a30c4e187c2ff911d244a03948e9918503ae03ac04984350de61d447cd815513a51d460a58693010f16ac04381748c5709ec2ffc3bd02660fe41fa842b0706098c912826122e2187c317800b00360b5c2ff8f1b0bd917fe2ff862b04fa333c67582a1197118ae6dd8e470542343a2ffc0a523d917b66b08d7f0542340a2d4c2b1232514160ab914489bb103c37380eb1fbd1266497877f1275024e24c80930bda0ee40088021266e065a049d21d09ba024c28288a68a5f01c448c4505837e24ba26ed0eb0bd912664838499125e17b404989350bfe1d64282810f037a229a24cc935244e024c08781c11139024e04988fd093224bc26e88c9242a063400880210bde3b72282c78112751376464860502961414297862b0b521372315c499125d14be4648f750a0b126404990cf11ed126646484990a5e024c47e83ef1f06004431a80210c4618ac90b82d313a64ca421683b70a0918ae95c8fbc8bdb024c47e44998126232447e8499120d13767c187328933126421e8d69128112662fc84dd126a166430389210c6218d431586230bda236c3a8884d0e46241c49285e5093247941e98889113e141c90d88a6909b17e449d45ed8bf224ec49a89210e4617b448393b3093223b22f6c5f51239126620185ed209a1262423c6cd07a61daa29dc53b1f49137649a80930f0a137447a89030bf341dc29dc5891f91137604988fd126a1dfc7df893a86030c0445f434d89fe179c2b3856b0c16211c7874301838e22aa049c093126903d61af930081970ff4825409381260dc418080cb01ea137490a8485002200841a6813f032d0d3631a86230e2a0044318801f077a099c364921f1e364974052834c8a0b3c6c46c44dd925e03d60658301037622ea065c3010126248401080cb09ba03d490e853b115103d607a88a70b3210f46b4921b240e23cc2fc8725028e24744928505122113760658093219e0c044908021018a1374498853b222a23ba29dc35f1eed13760df830081970c0406588a7037e03d6867892e8197433c21e8d690602486c90380f5125e1dfc469929b1f22032a180c8c901262484426889b1f36060430283710a760c0426e8f5d0be6274c44c44dd9f363eb41fe8579086a483c4e94301972e3e6c0c0860506e214ec7ae85f509ba0c0421944dd91ca23cc497891d12760f6c3bf84dc913f24bc48e84dd1275226e04981810c0a0dc429d85ef14263d7244cc6350c461c541b8802105ae00441de8f1b26522362426c0930a5f487446a4499838e2132065d16115aa245a049c8b30126241c49080cb093214bc471889a909b072444c452fa40e16643c281c70382227c4558fc72052210492688bc8933024c29784988bd7238445a452f8196024c4839045240e22840de88e31185032e0498907019612642d59045240e22844bc801f003218140a5904d1db617ac3994499925e14bc24c40cb9166024c483892113c6032c0e388b086f3168c88d40cb87860d1c2cc878506e2008431a82d70bf210f40e381c91132032c298889f06da129c2f384ff1f8e39546388841109a0de480e49e38126241c00f80190b56481c44d8181029641340d692d10bd7103c0784499887a004421f80190b4e126429685ea916f16ac48648b3920e22cc493809313c6249c90388a38392228a459c8b3219e22da459c907012614bc45948c19b4e34041378df48127241c0499047219e22ec0e188a69167070c451489fa43622ca049c911125e227c49093750b2e3f1c420881d245203044838093118225dc84b89e3838e22da460c5971f8e210440e92290182230484b8941838e22ea460c5971f8e210440e92290182071c0e088ab0bee10f46b49097021e2302049c92f113e24849ba84b7120e14d42cb8fc7108220749148f8f094e140c22f80110032229c49a9069018e48cc46488ed12764e5c04989411949227e497890713c6279c0e4889e93cf24bc4f189e7003e0064078890706e2071c0e4889b04f622640c0914d0359279e483892f13c6279c0e381c911364e5c44c49e786e218c42fa86350ebe4d6c44dc1c10392226a4f2c0db212d278e90d891c938f14ac9bb4979837a230a4bbc1c1118917ae048849a87030e045ad85ea893310f421f85a70a5a))) (q (q (ReplayFast.packedGroup 6 0x107408745bb8e0e2b8a0c8c191095a3f121e5c5bb08a50f0e1e183cb12f90e0635383809ef31ca49874f77881e1b8a786c52b1e1921be36e851f0f9e21bc37b4453894e114a57bcfd5196913e621f844109f11b8e57b86e29ebb112c2694f53a2ce26e2245d00d2371025624580949ea305640fe83349e8f1bc408b4f458126147c550445389fa418a09dc13b08a53aee15586e89b8b4d8c75d40d9903a03621a6c6cd069a4eca5a3cb4716ea07c45634d9b9b360a2a2afc6a70abd137e2c884fd09bd1e36049878c908f07c46e245bd87a61b3442385bd22fd3ce606e8fae9e4310a47bc88469e1f004c1084ee7829a01cc0bc4edd8b163dbc9c34ec38dba3ff275fc61d0d1e460a307c45f09fa183a75ac265001607a257dc04d15f53a7675d82d299571cbc20691f4994b0a141c147e38aee15e43f149f79a163e9c6e949e7880e06341d549879d8216a46524975867a27da439c44113cd1f8e4ba87768ad3261c1e2897a8acf0b144398cab0fc615a42b390aa9d1734fc7ac8e0281cf062c073802290d7147c4354af1808e10ba252c72709491bd65788fec892714ac37a811702d61b1429589c72036124a37ac6c5029614ac4e38fef09273a2c08b8113092616a437a4e8b9e2a0a32730c52b0d8a271c72ec4930df539562068af11ed5391e35e937e9bdf271c3e6931685df0bbc17e90d889f313e40494de397fa1e145df4dcd8dbe103c3bc4da7896a2502282cf830a09365619283232699363601a934e9a13088c10e8acf806a3cda4efcad1159e363214ccdd11a120a646d8486185d637da2c3c8c906a20d3c4ef44f581ba147c27a88610bba161a6c9c8c913f1363655d8ab90efe2afa567c7850f022b3a678ccf11c452bfe57f8e5d1b220bd47374d8785fe3802695c6211a5536161b1909e95ff2bfc6cc82e91d0135f68b68dce99ff46ec8db810c99e7319c6be8cf31916333c6728ce71a424642679ccff05d633ca6bec2771bfa0bac7244d5398ce34c2021c02b008533ae2208cea9aa3349c15d42219b0632b41108e14954310fc22084f1012529b68928a6114da0f6c5504d41846e10da279c4f1230a1b8447084f29a6f029c08949e38bd2278a675c43f19d6024a67dccfb1c49349e370809323d534866458ccf043e339a68fc6530cb244ea68ec6370e56008c166870c9a2f079468ac0350219343e0ee917499d7147c2794cc9806a12e2663d0a509452c965928d709987053c77c81f71977451419b8121200d32e61309225194b02ac0d64c719a6a34f416f8d3698cf32f413b8d3a98c7133c31092a883db098c130861f03d9311625c89ee98572cf499c8f1a981f4f5c2ac4c079b0637841378cee96132c24603827d2719301e662827119a52e5e5cb8c07181d2bb68f68aed1a51301e62482db18892e5e6248c2905b609f4631466d8cda1a4a5a6cb4d172e34dc1738df6972f0bcc16d8d34969b35c46ca8d1a96970b7c6154b49a68a2d0e5a182f505ee34a25a1cd5105fe366259ec61f0c42413c1334b39806a079259bc2d1059e18bc00d8266964b48046e846e58dca1cb485e4a3980c628e2591d167219e04fa590c5dd0b9a4bf258ec0392552188479a4505a23a055c0d98505201a3cba58cc5cb22092c5603f8172962738341108d7a8ecf031c3b34b1181aa2c3e0c09026961b0d8c8b781729617052c0ba41338266412a584cd7d1bba09bc6744aff85b60b7c6d449cb93962bfc58481c5036e29f2584c9cb03862bfa528c38b11fb0e8c93d43dd94a223f41ee83d707c6299a1eec3dd14b92c0e5818b07960e380416d8d80960f0bd416f8d6e960b337416f8cec9607384c6b882e91bed2c0638388f295ff272c57f81c70372258257fc99d037625621d2c40707492bf6158804d09d6042c57dc0a701e12be632282251d39094e34d829b04a528ae10f829b0f33009c3cc48e583ae23948ee459b8cb20a1c26745638b36158c2c7859514550a2e1458cc901492bde3aa87571f42201a57ac2e525520b62577ce8315de3982579c1d503ae0aea578c7550eae3e7c4034aef86fa37ba576cd9905ba36424f3c43f012623544f386dd09f12bae1ae8fe28ca34c4437986510c9e1562573c5990b1e2ff2572c5850ef520e641c86ce956b0a2481980a4955b2ab41628ab495c716942b04adf807207aa56ecca1043e387256dc53f27392b66156922495af124483047af84561eba562c0131d812a9e18e82b323752a7633982b50421299611691b8907b20f436747d98fb21e9c4b44a4fa3561f62526c53d0a724562037c4c100dd1a069628680949308e40f54a4784624762522c6670d01290e2ec9094912314e429f845782d6115a178c89105e2301c5e14a218bb2171c0ce49ff8a7a14fc8f9474d8ae21d32139c27313fe334c13a8ce093ff09fc13b8dd284e733a46ee82731c3d27be97d8e0e93db19549a149eb8a7227fa4f4cdcd1d36087c65b49e78032007c076489191220bc43bf8bc493c716447ee49a58bea429a475c5850ee613c2437c72d0e521f92276c47b13490c3e300857b09da1782178c8910f061e0460042ed88224b1c20b42e590de0bb41878d2105ea354a16cc2e51b0e0b62172c2e511d50bb6437830f05da0bc469349db8cd23d424bccebf082125061ce920292631cac7a24929864e0acc6a74921a4b6339248cccdf1ae2) (ReplayFast.packedGroup 6 0x12ee15782b1085e342c11b8ca101f63382213c4bb0609040e0818d0a860b1b7c1784179817e38942138305218a366c0bc91d9227d366e80d913e82f305e4862830519ae44fc36891210cbe19740f1837904c6011c94a4179860a1b7404986d105161a3c7ea929702f2366a182c28b09761bec862901d086610dc28f804706ba024c2f991630609407625d900ba2561bec89f915d23d513ae07e8ce0897705e486244279896389414580bf203a12ec37d90c5084e388c32e900b24c244fc29586d70dba416427585cd0be6022401a93890b5a43e40cb500ba1d6431489f86dd0da2402c8f5cce123c303f468544279c3a1ce46008bc723c21bec70e92610a562f6c78b8e19084e11f47028237194147860e490ea8977387c37786911c36431411d8ca10976239489f44bb9e2e386425d847b179940761788e248517074c0eb828a9b370a2c3548d9a9b4f12d46d3901ca3bf097465751dd9eda16a28ecc437046e043421991ad87e216a28d5c26b04c5467e35393a692832504469519b8c0a4eea8c9ccaf1db5464638582d0a31f2ae40df8a36a0371b4436f85f508660fc480d48e583a617d437d84d309aa194c2ed85dd095a067c2ab88e4a2ff1a5c1454981930225728aecff30b7216a2890c6dd01261b5c36886df03a63f5486a9059252e17cc760801b0e320b3c83f48e58dba024c36b86d11faa239437a50f98dba024c368860303a63f542c5811d1ea913ae36886dd0dbe43e437d810d0126180c0e985a9230a029c27581971eda441c2fc81e3048a171c07b8fd5233d43e63778116a0b31b7404986d70dbe180c82c50eba1f2268282ccfa51f561bd429e9058a1cf23d4428432d8dba024c36b86d10c063e947ea8fab0a7a0cb282ccda711a5402e04981d3230a402c7b8c0f320ee16a2746c43322b21bec28f913f22a61aa41578e8c9d771a5c89f430588360c148d784cf1d463a3630e86e893b3477c217476f8cd63a3238ac5a90d524a0c9e546ad93d61c6234bc2af0865149e4ec89ba889b0904339918285af0e7c38582d686b71aa43398eba843700d48ec41f3a2ba2ec205fc0bf21ce1bcc8ac8179847210da05fc6f30dee387c71086971c4a439c0bc85270a2a14ac8bf80930bea194c7108c4b03a6084c11d822f194236cc17880450ec21bd493980bf0d9e1dd414a82a11ba615dc2c485851faa342c35680f303021dba0bcd0e70de638940bc823903e6433c1b741f38ca608e495a8e2505e24dd40f986530472074c3448fab258e0d9a0f9d03b20b105e637b81790a5a3c5c70c90cf1c0a387c67084c117622fac1ad8a1e82f338140bc86f30ca61bdc178937503e61a4c3388db311ae328410d8345a1d62af20f9c65303a61a242478fab0eea4b1c39481f31c4611347b8871483e71cf45e38ad1068a2e0a0bcc6f31c3e08ec65086911e2e386470281d305e24dd493987750aee16240bc8ce102c6109c2608a08817f19a40f940bb807a135a001c0bb000602fa799c0a701de4484799518b8afa175c3ba51818eb21d5c7d5880703fe07ec208517f8f9a4e9a82cd05905e145e63bf8aa49f43051c7d0406b804e01aa8b7c22b086d45b620587aca2c315d42bb90db8cf2436a868c0a721a145765f3878317d9456656f8196a2a74ad40cb513f851e09cc052512ba2562702892d0cf208a0262890c05501dd13962728b50a2231ca43ba50eba1d62b42002c7d5000944168608774a1f327043c289bca1d71e1456650e7a18a389286cc2a70865434e118843688b311b422c50d185524b72862c279052602927a0cf410f8646227a0c02d1e8142ae13581e495f305ac66a44eb8ce61aa427585a921463db43744029805246b457c50a7864a162a84dc26b0d4d202e32c86a305061b22223c02f1016111a522c21f1489425601c8196a11709ac25c50698b924bfa82ac479097a190c05b4fe78c7e13049c94e8d8ca61a4a5cdc46d0a6925d696b8c0086a30d444ba46158b2218525c0c53102252d4e30f92b4958b48cc44a88051fcd2a765628a9c939b17342e5840f139928e69b38e8c939b41f43bb49c58d564d7a4d7c0db0225266e5cd8b8107ae2d4a030c061139a01944e2406180c228e24bfc9af12fe030c066899a935f256453c80c714a921fe43f8ad09303260406689aea0732a7c81c8c00a0972a7c81cc07117cd251e4a58071128d40c63519283203b3d7c134501ba4d609a280acf690bc1403e5468445153540360388bc2a00f28240db89989fdb0f244ab47b5a5061ed27f1c6ab0ebd3f863a8923e9fbb2f1c0878a809fb700cc97b4fcd9d7a090a7e5cb3903ca00e40b9455f9e56157c0f24fc58b4a1a9c9eb93c88b774434518455d8b4a16ec2ae4fbf8d9a140406390549f7b09f47254fbba37204427dcc41d254a0bc27d7c2f121ca2e627d3cca11c3611ec70c48879c060b9c6c145698126037467543c3878615a2367c69b008a19a414d81f383e6221c36742298cfa0194114480180163e9a186c1f106191d260fd8d50868f0d1c40087489f4f12b4853480f8ea6203a2c3c41d0b0d11263218448920715fc48149e78eb2279a57cc02915f12136142884c8277169409d46a58b9e1a927d2c6d70da21b74049863a8163009c0584fa187b23f82273c60109cd203e1ed880e9f3f486c96f4f9d8caa4f027c8c1d727453e2e096939e92fb)) (q (ReplayFast.packedGroup 6 0x124053856f0d861232024c2a10426027c095818d0d46075c27c86a10df2119429580490d862c62024c0a50d92012466c4465813e04ac0eb86a3031a13e435082430df21f0c36186c51faa1dd42328faa8f87075c35184f90d42084c052848d015633643e180498caa012439c8cf08f87399c36446a18c9a3aea150c09f05421b0c0c6812b0ade13e40eb86a3163115be9ba84e98d46075c7ea91650f9e4aca150c09f0256063424680a705420d1485686f1022512367c990e5247d0a8604f834521d642b467086f101ff342c07f8e1a8093336431e8db31c42342c02482a0831b027c09584e9091a063437c852b1015063627486f90256027c24682830cb21a8c3648515099a0a0c32c9247099e00240058f93247e15bc077818d033d15be160839b033d144600990f4891b13a409581d7091a090c12085111e8a01d42b782f08a2313a42468511048519e600682ce8a2344ac178812b013e10cc67091e1014e0ab477083ef257512362748469a15a46c2232c679091a11a205ccd7308ca342c70c802d03be1f0c05c44bb88ca12ec70d44e9813e1bc427485110d8a35ac6708e1b1c3212f43048be68a230bc42748f71013e1bc4178812b0a2234dc350483987d60fcc13146a18d463c3a288c09f0d420bc4274812b0bea3e5c2889219032d14463518ccb01324dec7c98511129e0b02350c09f0c9a3bec09544e9813e1bc408381172255119670c84bd1c3504ae04f8ab50cb204ac2328437046e454a232c4e90ec21a8410984648d4320e455a44e9956a13a407c8ba50d421be408585310a563c5c6708db31ba638846508e1d203628aa41cc09f0d9f19648a946a189d2027c55a86591e8e08ec8a944e982562ad42748d411c3e44aa274cab509d246c46c6869595ba36ca274c09f156a1bc489588d7020f328467081071c3504ae55a82f10ec2448410990ed025613a437c810b08c913a61098761047611963678db2825743b489082f10ec2027c55a937521d6325c37c812b0cb2074c36286bf1faa436c3ba84e91f56119429a412b813e2ad41788761224243b48758c9726ea084c301865903a63abc01a804d1d9e399c05290c50d921a54350869f13d604ac7eb8db31c42387433488390c813abe04f8ab505e24484862937326ea19640e9876121d6325c8b082451d5e1af47ea8775256240ea757d16d014a027c32c86c90c5e1a7c35384cf1eca17044e987751fae3abc9c589812036328264bc21304761bc43678c96a2430bc404f8ab50cb2074c9ba90f9224144be30484fca2432ad48b5809ea1f31afc58ccfd516321dd25d2ca4b057a139227ecba509fa2ed2876ca4b057a4dca86dcfd521b51b3e6e98e210d9e328275dcfd51d7543166d98dd305363882856cdb322fa387283cc31d08652a761538a9c9a931c0c944476f9a921dba82cc2bf0b6d2d5e5ab8ea5248621525abc2ab16ad089e70e8e05044e3282112cd731942089470e501d846610da021cca11a16381470c8e1d0e82010a80dce1908fa3872081c1031941402e75890ea9feb4de427c867103aa3eac37a92c7054e472235dd1dd21451ade339935121d9186635b86190d753dc611e84369e1f4dec2194ebba4e61dd2758ceb11941387e70f8ca089571dd42558fd49d6b0bc436f93728207040c70d4eb18202342a150c2a1278d013e0278eb09d1b00d45944e1f820a3382035c04500d537260f381e50c3e44ba6cdc5cb20f133462e690ac992f334464b81071b912cce8838b329a9319d4787826096af19cc8bd820d00263db47604b479fea441a599d26b1d812bf637182f093b335244fc498197b61e145eb48e58142111a1b6c16b06d922d618a841286ab23242c38355141d1ebe10582090c3a00240f444778cce191433f847723111eb6104820b002647523b7c7750f9e4d1a294cec7268e1de216bc5290ef2006c16b4715a1620da2335cb3316a21e0c5ab45b7a316180c3d6877b0aee4a8a234c4690a6914a687282e10ef113ae14d9372897744ac5e6850f17cd118e99a8098885f0abc3714427934227043c089c2851721743d240bf8982111a05bd32d17ad027e71280bf013e3aec05b41799c0a10bc3a082b50b6e36ca04fc0b702f2387c05f8e25218a027c219843722b249843d786fb1b6614ac78b8e1905160fdc67084c1168d0a2e74690c4813f389489f80bf1c4a02dc213900b0df643148ae8ce11a16027c275901b1c3e387431f8e25051602fc66b846d271e386432f90990be64162213ce25017e02dc86286530dde19ac14584270da2236c7ea8fab0a5244fc36e80f31a16386c70f8ce111ca12fc07f8980884f02fc3778e2502f202dc862876f0ca619ac895913f1c361aa475a86e919c2118c08380ff0e2a328468585b925d502de71280bf060a05e470f80bf1c4a431421380f9116a387437d92610a563c5c70c913f068a18fc25d8ce11a16130404f80b70cfa2faa45ad0c50dde22d4213d0c5084e387437d82f10dba43ac89f834526e6338425d8d0b018e03ec5f98ca10e821ce470287b71c4512ee4508afd1b66087c6504427a27e1bbc70d90c50ca60a2c3548ce105e24dd487586dd1faa03fc7b88d0a82f3387c05f8e2502f20a5418284271c3a1bec8bf89d91b6612ec21b92610a5608dc78b8ca124be386225dd13f060a45fc36f84bb22552766116822b13b1) (q (ReplayFast.packedGroup 6 0x10c0bc8081009202e48dc91b70ce619dc0ad937305e227dc8c5933d199622dc9b8415b8092010c0bc80b9237219cc8db8081248647ac89540b9810202e48f590ea8173010c869804880873ac4040817901721234021804921d6260c5ab89f68207187434a40b9808605e4040804903aa027c33991bf041a006437580b90dda040c4b590eb044a196457040b9a2561bb4081404382f2020402481d5013e3ac402184f921d644ac4c192431d4a180c4fb82a725061a8c3b782690df21b0c36282830026006c37a8fd5048e3ecc10883fd06c6011c29a867702b63cea021ceb1010243ac75881790102012404f912b0086029487380b880871b7404986eb0ce61a74758821303aa1b0c3f286f51faa2b8429e83f111662a746a78ab520fe08ac38c854d00850a9e338822f04222ad4009912c84373aa44e5417980920754040817921d6112414a8eb100a24dd41788eb50c064b248c5820f0c3a19d437a8775054e176c2ef8ab5015e086c01a8023251605242d58f8482f301240bc844909f9154e19190a682f311240bc80810092075404f8eb1225625ac36f83fb044a13e432c86f489fb233c27e44978d861afc24b4449809205e40fb8449052a3ad41788553046208b437c93750102075404f8ab50d460a9c4038fdf0caa1b0429a808f13b238122a9c0812015125e0ea918115ed112602490d3009202040ea8449091b3ac489544498dbe43ec1fd84f90ef645942e58af1046b15dc32840ff81fe09b423e8e1882f30204024809f0dd61bc40bc90eb020621648b682f082f3027c37581790c9a012433880810d2608d424b912a846b3fd41fd905882f30204024809f046a05e4378810321d505e680e8048810305e40408049013e12342a986f90a5611242dc86cf156a23d43d646cf8cb21ebc364869f258d12360bc84f9010201240ea809f08924b242dc848d0dea0a9c55a81e9001200d410790f70d2b189c364448d8c3a19641078ab5002612322dcc1790092027c36184f903aa43e4224c2f100920204224843720f233fa2a9c6710de23eea224c4490102012404f916b09f911260408049013e112427ed0d9156911261418ab51a2a4d3a16bc6cf156905e60408049013e19cc376811123720aac5678ab481ff05e4646408181fe0204024418d89fa142427f8ba281ff063405280ff0092027c21b8449045a08d481986f90d4614ac364865505e20b5c47a8ebe85af07dc15382d705b1112604f821301f2044487b86f10a62091c78b8042831b03fc675804903aa027c36186bf086e2c6417841078056112207fc4ef013d03b68b78048817345bc819408184620432024c08101da012436e86df020e063455a8afb013e01240c68ab5010203b437686df0d3a03fc05c8263228243aa05cc049013e1bac0c690ad156a1bb407f85b903ae020407688db0dae1b7436f86030d3a09ac36186c518963eac7ea86f51b4e43ac55a81d711b61bd412080ff215a1b7c94b804701723b042a9801b12a241fa0c6c08101da027c02486ed11b61b7436f81d30cb21bd40c680f307fa43ac67081091c351196280850d1769063604f80490dda03fc0c680ec820f027c02486ed0dd6041c34a8465048616e6040896a88cb027c02486ed01da0204232810703a61bb446d86590dea1b7c36e80f307fa43aa232c0ed0092027c3768107031b020436f818d13061194525418d8506292c4c140818f8603b402486dd0dbe16e40268081031a2ad2040c7c30102233e567809e810303b402486dd0dbe027c37585b90102090c55a8075031b16a405385f901ed02060c6809f0f86023404082370972027c02493d101da1b7437686c5176244bc70d47c3813e012434bc6ed022d0636076809f00921bb40c645b9813e0124277c6ed0225125e07f84971d6113a629e875508d21dda217c6e70126075c217418d831a2ad421991ad022511a6301877112810e760eb84a32042477c209439b82460b3a05cc0b919c105e664d826f192503b6234809f05e2012437680ed02f2063621b8237022d05e604f804905e2063423481790d8a1bac121828904820ac42d480a7008e10cc8cc839b073a48ba076c09f00920bc423486ed2256041c6a08179013e012437682f1031a44ac083804d05120ac42d480a701d905e62348213013e0634362826b05e2012437686eb01fe44ac6708111011a433405c8283046e292c2728d0b1c3a374c70c864302f103fe07f8ce081db16e407644bb806a3cd2234c09f031a1b0c02486eb2362454c856418d813e063466480a5013e01243769033230a044c1788469013e01243758241008e0d8c0529033031a1bb434e84bb0be213a4470826509a2112c28844e98092029434b903289771b2432b865519c20de425d4469813e01243758468831b0bc404f80490dda1bac34e818d0cb2041c36484e9048a44ac02390f71e361a9c2f8913109a23d9c27786e9052a3e9c34a8db319c238743cc8ca089d3027c024869d031a196436486ed0dd6041c34a92f712d50636024809f0dd6090c34a91b08257060446f40498256027c351818d00923a943e182830d86253c2748ee101262a841fd90dd0de215dc85688cf241e2bc24a7c09f02561a8c0c680491d4a1f0c36181d709f22c623e1c44f07f6098a024c12b013e0124141818d08cb1234150c00b248d01260c6812b013e) (ReplayFast.packedGroup 6 0x1f860e489ac8fbf141c5d5479784d6301c1c1876f9b063ef4677456f879215ba3a1ccdb04fa35b2373c53111990b5e76d82d704f517fe2ff81c70dcd17fe2ff8a108a87260c07589b489bf34ec71885431c9112a60eb90f3110906be25481ae8817102c26f80928e6f1034826408782963ec404380e68dcf07144d046cf8a561d0a34ecaa920262d0234acb7116f2114c5ba4613838e275a2ffc1c91299168651681c31379167e5e28a81037e26822cac50f0a1a2e82151c06313950a0e207907d013506be36e81af11d61f3a10ac24b22ea374410a8daa846b1b7c1fd8af30dbe43ec1fd90fd0dc6172c11a41af8dba2b9486f409f8fc217fa031c283077a050404f9263208e4f4c27d9167208a433c24283ad00c64adc0d789c080c7027c9318283218e15e41de83b9208a433c151809f24c6411c1418a1322ce41148678485036e018a294c3690b722c9228dc36926922c9226fc6e722d90a0e8b39047050502e686780b885070a0c076d0cf24da433c0764283813e498c2f790cf218e0a0c2bc8edb2702415a052ccef014a392a031c9d712ca2a3455180630edd11d68b88528856f019426f42b38dda45c45844283881e27343f1861083533fe474e40a5898238d204fd047035227040d48485075a027c86785ef208a0ef4309916709f60a0c0529047256e44a40d7c9b9142a26c44a692f1135606bc4da4283a2ce433c0d48485208e26e44e1872313621c6c4a641af894e416c0968359098609f43f4409f835206bc14190cf0352121430390470102027c4d04283a08e431c0c085a7090a17bc2d0873703521c6421392b725e23a5a0d7d047084d06a68b381af050606a2153c24b19a50a0e867848517d628c45fe85ef208a0ef42ca861317b6050403180b3054e146c5f941afa19e0a0c5ff81a905660a0c51985ef208a0d6409682b717be20c403181af0f2e4a3c5524283835203e42428475050628a42f79045077a44a45ea80a500c606bc0db876e850711d415981a90b2617bc82283bd0c26029427d80b3050606dc50d910d2252111482d8a22850706a42cf828313ad167e15981a9077a029405990450bde164c0d78a8d2252018c1538a96835f03e47cd8511035d11d60d4859f218e15e407c8475224d167e159860700e20acc39181a9218e15e423a871b13ad11d67cd8ea90d2a400a159c2b3090a06dc50f42b3890a06a454a828381f23e6c36781af93a61a5411241a9a19e459c0d48485035e2ef48228ba7141e165403185ef056644a45db41af835228440d781a922ce12145d885ef1fa2167c4508063050603f4894885885072efc2f782a722522ee20d7d16703522f240d48bbf0e4603e423a81a90e3612143038bed170e1c8c14190c7030215e42d081af17c60f0478f888f107e1a744154475835228442f781a922ce4e2c38c8187090a411439b81b701f22ec45df8ba91502018c2228511196506a60e18a3108ea12148b3904506a628cc39181a88547284c50d89d7144628c40a08a07018a44544fd92430d9639644108827102a1f7c7ff82a313c22bac4f8447594661e04518440b88161b8a224c475089122865d48bdf0f022f6a42ccbbf17522ee426f8bb08507057414148138b520a32403d037100e177400489a48d9f17bc367409780a2025a403d0370bba410c00789a48f8709f46ba47af982209bc613476f92ca2a6c5468a95152e164c05982a68d9f411428846bb988a2462288c1810a2200648364511830241b42888009002e01348c9469f8066454234ac3590d291a761ac8bae8d2f275c0388a1e8d2b0d0c4fd45b9a64a27e22dbd395191d15be1f083df14a90a0e5d7828314ed15b605382a90ad9059603381648a9b28dc8d48ab289fb338c0828ca2870b1d4c1c244498892468c5b5426d84da2562224c8bd089113e60db8a3e892f06dc518404ba30a012a246d11d198d11268d28a5c87fb0f547f642d782ae104a15bc59f25550ace5d78ba7177a0a9c07e84de854f17a4409428380e2401a136c3e1131d089e71984c119d9089664f810519bd06a650d8a291ff6287a0bcc14f249503b607b80ec81ff14cc08b40f783862652076c9650372253205cc0b9038606f44ea40b9929606e44b1409f83722592040c947127900a6050802880933894021c0490086027c04080ed01722b3c07b40ed8092010c04088a100ae03fc8da91bb01da05e42db831d044e0d120bcc0ed05e103fe02480430102027c15482d681db01240218081017310dc553843281030124021809f010208b4118843701ed02060248043013e02e407b80ed017202040248043013e2ad4770913521a103b605c80810086012404f80ed01ef2ad445786c305e21aec2b740ed956a015c4578ee1014e308c07b851f01da08cc1ae90a30df103b68788e84817302e40768e1f21d502e6024822f013e1964040804300ae03b4178937501721be429580ff0d92189c34f92c7042103fe0ea86590dea1afc24b8fd50352488c65a40b98d2e027a040c04300920aa405c804900860acc15b82a903aa027c0408179046608ac17893750ef61b8c2bb85850cae1954361849f014a09b407f8e2313021ce45d341798086012415b82b30102075404f8179048e19343788aa115f905e602481d5013e19640adc2f126ea1bd2040c0490102010a05cc22d1569020615984328087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc1fd8603008e17cc29c8e670d8a17742ef8293274e0a3c4a08239266101861de833b042601848238f7b025203143a780c91bde030c5518a9f154a2a6c54a872311d6453a061c33b00c2411c7bd81290426030c06283bd0e9e03246f7810104ae050c0dd8bf917ce05942198bd71b1e2e02080ca31145a0ff450f8a2926c228ca064c3bd14423dec12b85f303424d740ce932b0ba6177c10180c923f240c2062c06104260dac061c3bd1ef6084c12b816b119e10ca030c0611546270424b90cf037e3002030c0c3042603144b28aa50bf61c8c08088eb153e17bc8949045219e12143089167152e2a3403089d7152a163454d82e3201e14dc0af844282031c8c4b28213077a04044eb887d152a1c6c54d831322ce2a7a080c72304ae29c43a983bd06be25ec43e8a630b322a541ed80c78bce4a4a062c0c3077a095c063822908660a7c0db810107fa28b42f79129208a12148b38a231436287c51480c5056d04060bf83c106760d7c867841b037e2dfc60282c5132244543a987ed0fe2030408080c50fee1f4c5f883870dc209247fe82bd17ae07bc9e7429f8e02433c0db8a068453031c10983bd053e0d7c43e8228853f031c109898e845306fc0db8696818f17f40618213077a270c39180c7225617bc8949045219e1214308912522ce26d44d5894d1362163497892af00ce050c6058442818f095c4c98213077a45244c5835f10fa25344d881bb00e1030e1de825706761d3c21983c107f6031c5518b9d13822e0c5aa81f10186397c2ce87b8818f0ef421983fb07821d3c1098257053e29c41b5896514ae298c0f888c710e6180c10982c5061a1fc43e98229151a16ac2578a9701e6031c60d92a31a090a7e14f83bd08660fec439874f0ec2084c12b826b083a159442083b5037e0dac8678b5108622dfa1dac3b50ff206fc3fd87868acb1e544c588a513261fcc3f587bd10ee397c48b9263095e26f44d581bb0aca4ee44a6429f877a10cc1fd874f0426095c4b9895f17060a7c5aa49738426295c14f8a6292bf095c1de874f08660fec4af821312e6263e0df836b12f70ef4867887d209525ce3ca898b0fe61fac3de88771cbe404c06089171d8626aa4afc21316be2cac14fc1f1053d210602185ef225244940798eb088a304e4228884090fb1b1443e93a692b3145c552495596ea2e4c28b8bec929739446df81f1221d251e51f8acd03762782101c13506ba1f3459492b525962c7488d861f02b215dc13483f3040521fe6ca8c948d3b21fc189869c90ff44f44a6487b940e22ec42ad1150e763fc2420cb8b1d9d204e0df92b68f1706fc53846798f1636bc290c6790a411f763a987271f410dde73283771be11e564c1898b267e2702390c7111b790a7e6df8855237e46ec6f08e4f053e344a1dbc1f11b79095e8438256869732b45068d82854b3f5483a42578696204c1db8257173e0fac1f890710bea0a9440983b70e42065a3c5c78b1ac11c863908733a36216fa390ca9f180a1c84094833b06d6445c5bf8be718022fe40a3887b25ae164c8ad4721969e139472946cd841608243148f3e8d3b257c54f45bf90fe28f2152c3b710260a9412bc25707da356c753932b00720a22152c2a506973e6c91a834a854b061c1db833b054a16fc5518f6d154a23ac3918e671ef646bc54a81290be6453c54d45bf83760a941af833b14624ea450f8f6d14660ff43918f7b235e04a42f9914f14510a96152815d0697204c1b54313837639a2152c33b054a27ec88b8b8316f6443c4a38b851f6a04a47bd42a5867619944a58f7b235e04a42f982a5154a2a6c52d8fb515450a960a391af0b8e17141db91e91ef6204c19d869d23620ff427293571dfe05a40b5816f02620f8c0f8932b022e0434399824904ba13ec28f80c100460d2c02c858b0e420c4c3f987f10f7a1e543ee81a7054a16fc366906317bd1a768d785f31ef604a4409869d15a21eac565469d90260dac8d785f315ce178c2e385c5076e47a47bd881306764d5c77f816902d605bc9958117021a1ccc12e84fb1f12182c02c8841108a162c3f5883f0e420c4c34e8b54929719944aa88eb12aa19944a549558cca0cec4aa896513ae2a9488b872715464ea454d8a5b152a1794286914292ab204c4ac833b06d6445c5738955037e270495b88531fb24cfa4acc1bf12d525560df8982929f06ec47543e992f60fa44aa494b837e44aa4a3c3b7228124568db8c08920717cc8914813a3e2011a3d0c2d305b11b3e362852b138e1b3c97693090f9a204a1a5c7a117e908a61a581f1045123ae8bc8aa291bf088c1a2460fa11a25cc30748db8e022e72246c3f90919233e6c7810c919b15dc3948560917b2e143bf8b828f431dfc5f9443b8676407a1fec43b1461012e203804a874f1b0c48a404b8a76012c1d340f781f203da136c3fd04d911de10c847688d30abc234435584260d5201bc0370f4122de94e8ad68b734d242dc48b38556439a457d16d26791ade15586b69143160c481488580c6065a0c8c26b22ed007600e81908acf0ebc2b3475d86c2330a0bdc75d02f521664f693c2906318d468e4827842634223ccc21f0f31085e10b89da904303ac04990a4902b40cc91f8278861b0d2c18647e38b1245343bb476d8a12265a27ac3df0ea61db49d586cb09ea2fc238fc5f50e3d1b9e29886e725f1) (ReplayFast.packedGroup 6 0x47ec779862305ea0bfc2fe827d197d188e676827d1c9117f617a82ff1a9917ee03083f320a117ae2e285d3033115a661488e8824b018459e8b37024a04841668fc10e3a360417b8d1a8a5f14bc13e8e4905d237f2297cced05d2337225cc59b276a12e224cc8591ec1124e6f58e7f04ee33e222ec8711b01110677e8ad905c2222221fc0111dbe3e5493a437f851a0502007c00f06030c04482400f8bd622e42fd800f11f60eb424c837f0c6e18cc31686250382072446388a5087e41347c1848308fe0f0447891e5123e0cf43938f20801f0dfc22085fb06020dc41df849906fe14bc463800f025204e4491845d1236210c4878eff0ad111760eb81d30d8a0a32007c5fb06020efc24c837f0c6e074c007862503b217f449181c9114a124c77f891b08ba243c3438843088a0bac17f8d8a8bfb17cc57145fb8932074c0ec915f1f6d17ae0e3837e8ad307244524565829e0ce2297c1c106fd13ce0a58139117e495496a449986fe1e144994441838e22e221fc1d703b2279c49c41d58e5e07540ec840d02ae0ce221ec781075e2b121bfc37f12550eee44e91731a510dfe03181d703a647a41bf430180c2050431b81d703a6075431281d906020eec4658d7d087a0c2c17487171b790eee18083bb0856074c1dd80610282075c00781d9077235f435d82c5068623e221ec1d703a607540ec88cb1afa0c2c6b0430187760c04215863703a618940ec871716050c0647883bb00c64e941af8f9b060224aa1ddc1d703a601841bfd03302810c0645c81bb118d092e00882110026015c8c942298e4e08a211fc01103ae43ca0bed16b04e504ce0218e8281bb0eec0a040938022018424a810280430914993823e803f00446c28089026204dc8814019a02e22343fb83db00c205041d882c500320dfc0be824b026500661d8880e8023007c00c80dd087a35a490a80110bd6240200fc5fb003210fc06e8093087a35a490792150af24a341804019802210fc06e9215088217ec297401181ba483c21e8d69117615e404980110042007c00c81c5114e4a340dd92488883037490785790be618c431a89031f5a1d7c9ad443f926a13cc06e8093087a110421f8499125e48c44538d69126d0376049874501b913ce3a2809281bb13cc48384f326ea24bc2b2856901ba33aa2b4c1c9114d037604980110042007c00c80dd021e49222b2c92f1146024c67580dd12ed13ce4978569124a24d403080930c62188c2fd86c9123a13cc28c85f7122113ce0308093088210fc27985648bf7024c21e84410a2a17d4268456980c218d431180110c62008431c801f003224bc49a84990efe15a47d286c91d4a474c2b24301860214ba2f3cde11c9e0a7471643018bce043c18045e7a3ee23122a9c5531c4917961e08f1107b914be493852f11851676052889b17c5165e2cb91548ad3024c21f90df1275159603081410022188c78d8b088aa74c7c677427384e60a3e14781408a5335bc6c082eb1a350f567128de104ea392a1e9c42500850a46148890b02810f461e88a53165a0f5459343d187a60f448de43d394e60f4c5334347875e1c441a3451b82ca0432181c1a1275905560c083030126055208dc5990235125e3918fe485df1c8c2c7875302fe0f8494d888d111e1fdc342883f24fe20ac17790e8892b17d429592f7100201cc7c488068917018c840438587c20e1478f44439dbe215a218c5ef00c63e5a20dc51b0a5106be28a81ae87d301742a943e79f060b521f2c7310c520cdc19a838925510e1e0a7848b070d0f7e13f8e4a877b059415f42f385e636021dbc6a725c90ed613b8de0874f1a9c6074387829e32ec19740838ad2020a189c71115a10c3601a821c85c717c49e44083a13a3b7c42b8a25119e33546c7808323250ade5168c0516fe145c5cc429f922a088a0b2c0df0f190326064816484af17947c5422987ca3efa101c81314b50186030922083e3018c21b41ef8f6a09a20cdc2d91eb20b92064c0c912a60f941f44165931a259c1f1898482bf148c7ae410193360f6c1ef8b1e81930f9c1f440c7892a16b2061c5e72285028e2f385e517c501861de80611f36028c080856923d2458c4e940a3877a018405188ad008d028e1de8061246e3e6c12b836b03023e6c826819b219e242484b80cb07820fe438c91bb0146031c0618acd16fe4b5c1db40c797062b4416281f10cf20122061cae70146214c061896b23622b4c5638753018d030e38c80c3117a252a061c2c503e20c343f7888f20ce1c845ff40a38e322e7455b87011295018606481011ef60ef48f4904704ae030c030804706ba4d7409a8a0302ca0d7450180a3180224bc42a8b7e81470d74051911f037621ea030c0c90202411c030894682030ef41b181010865030e0648f7b077a47a4823825711aa1d3c21983c102be011c1b180c30be606849ae8135033a1cec0be810d022e03046a58531140607bc55189d714c62a5454b8a8d028a3acc3fa845283df4bd40d387b90f761fbc41186951322447a0afc3bd08661d3c1b581019ef60ef412b816b119d03260308257019204041ae836320e6057c538816593ae2a7c53188eb12b1057e953910a820325ac51f81bf159a433c94f40c981920d8c8398fd320e60d8c8858363254d032603083bd12d628fc0df8acd219e1d3c1b540c58c3e078c1d340c3877a)) (q (ReplayFast.packedGroup 6 0x23ac6ce8f9b090e274c35d409397da411c5f380f50126411c5f3877f01ea1c8c7cd825712aa240c5f140f5803e287a049c1bb15290086298851f0a562f5c5f8861517cd007e0108363003d0086010800f002242dc0b940219f9e024c0108eff01ea46c45668ac715862b2c2fb8ad081eb00840498acb25de199400f8eff06be024c5638ac315a22ac451f8ab7062643fc4f14021802216940308141001e157c18192811bda3e747b283a31611007e21b8011003e01cc03d8013024a003c09b813902620794049806102823fa4086826100ae008443c8b09092a03d200fc011024a003c09881e500c205047c48215003e3bf425980a91ee6345c58486c91ec2188416a8b02803f0044092800f042a3bfc7c4819300c604dc09c813103ca024c030801f097218e407a921302ca02bc12f884d0d922cf48d88afe81eb018425c81410f2e1c6456882b31021007e0088125001e3e2409b81e500c2050400f82631ee6029c58480f5099d098e092813902620794030814110f22c24131861f0c5e0b5438e8b02803f049400782151dfe04e4094809310d6007c5638ac31592183c565421580220494007813902e73bfc24a41258022065c58a800f275a05cc039905f00c236147e590b503ca024c38c88d915a2085459e812520563d2c46c84d91a3635c417b8d80824b018400d8261247e09f40928d70842b01840a086bb1612117417a82b305ee1cfc69241e5877210da07ac0110c421874044909f02624aa40f280f52172136c9568f7304e6065477241e58022427c098808900c200847b9910320d5024e049835f042601847e582150869049e3118d808127079403081410126049c81943d9917a2dfa159c1032675024e0f28093042601841dc817c83cb084c030812705664d5c0f242b3824e024c7e782b308650b068878b828567084c03083ed07e21eb4030814104f233ec7c984e5014e077408986ed0bd9049e1dc8093801e3f3c10980610282024c1f5842b209a11c41598b37089e0f643cb801100c210ac109814108ea0d2c0b5807300fe3b3c093876f047e13bc160447585521adc97684750ce21eea23ad1c70219113e00886f508ea187430f86df089e099c009820e87b3236c0ee83d916fe29b41628d8887b323ac45e82c507b23622159c47101260fac2158061209a003c7e781410c56232c15988db14da1a1447542b3802201840a08b090856084c37a861d0c9a195c32a8d6908ba1c6c30482b30dbe4c4a159c21300c2050467f8c95113205ac15991090ef11e6646d8d0f09c91a161ec88bc8c5711c40308c07028111c604983eb085601848268fcf0426050435381e50c5645ac79581e71e26148443c8d17167235a400492e50c3a347c8588471041e479c69082950b3a496446d8cf31bbe377438d8a5b098222f46a28bea87d7084c03083eb0c5605f21f5cfcf00c2050421983f70cda0fec1f5466d80860ec446d43f780c233ec0a043eb82920e0c819414980c21e62049c093042633fc007814902e6043409b813102c90526109806101263f2c8e386291ece1a12049c01100c2084c7e58223012616ac81285a5001e05040a48b090c9a1254364414984263f2c11185ab204a169438c8b3704ce029c086816d11b1024e03082131f96088c61e800f02823bfc04981490a561bc48e58b090e322cdc58141498022409403081410226045c068807f1fd2099c29f814916121934336409380c2084c7e5800f204a098c1f5864d0d263d9c940809287d701845848140842b3f3c030814107d60fcc9aa87970e320fcc1fb83eb00c2050427281dd1ae22c0c1ab9051064e08545ce47bb82061bca19fc33f06ae2d9a0a6c19b05ca0b64090814d266d1ed6317862100c21b220a6c2e505b23a7c090819b0f6a0044007814d004618bc31486210b06007431786210f761b2200ec0110bea00723ddc25d05111ed6008800f03360b9416c8121029a008c148825d0f3309e40a0457f8022160c2bf8055031e3b8c01147958ade2cd4541429f84260a7a2c3c8c90b0e2aea3a7c74f18f11e3638c8fa88f0f360c70a82db1c051d7e3af8c2f18e60ba462b475f8ebe2d2c61a475f85b60bd4632475d98f230ec16d8c6c8e9f30ec17a8c888e63369417a8e988e43360c70a82f51ca11a5e34b8c708e37018c4ba47019232117458182f705ea3a7c68d40fd81fa344234bc2f710c11a5656d90148cf305041df903287eb01840a08c0708562464584863907ea0044215806102822c2400783f707e219e493986eb0eea1ca4476868585a22c0a33cd183089a040c29586f887eb018c1fa8a2d06b230021fac3fd068206ec45e83f511d518e604493090de2091a31bc9ef1b9e09dc58246358c6a373c16e8d308c6b319c13b82dd19b918ce92c8e291b7632a471f8297020a11f43cc46258c4a27ba318c9ef1bfa0b7422046259bfa0b7c72445fb8afa23a2220cc671a65027e1dc8061030209ec7cd87510882065404f427d80c22cdc2fd8b3d04fa3c7426cc061166e3e6c0a081dd167a3bf4031862305ea0bfc2fe92a90326065426c862f0e161d3409c855904ce24fc053810d116e044a2fed0ef197913660308b371dfa2b6c9548193032a18bc38585e104ce28941af8c4884fb0044030800f02820d740fb90d71f4613646b5827d10d20484019875d223645145128eac84fb) (ReplayFast.packedGroup 6 0xc4c39d80590e7d124e3879281040510fe387928114b5106e31f8a4482f705ec441427580c209d421b43f5a126135a1dbcddf1c9209dc676439d9b9e37f413b8cdc84d734fc70182eb1ca1050603185b905e2124a008c00f002206046f685f301263b7c23f8605033210fc18985790b12055c0d583b7028227ac1c6839d04d605541df439d801e00442f98181033210fc0d58edf062611fc0498b0f1bda15e42c48157076e0504057860513d614c40308259073a0a14086877119aa0d6437941418a62003c18985f30bb612d425983f5083601840868cd50e7a05041bf918711de16e414c8dd119be383c43a8e088f330bc428993728e7b018403186ed196a104c15e82310b72157e1788e1488370e9c1468b0887eb17cc1dc80dd051a0e9c20d43b7801e00442f98181033210fc0d58112851b4c44361426b93d602bc1c688408127060476f800f0c0a14ac2fa903704d6024c18980cf095a02bc4f58397259909ae295811704d63974269426b830240dc007855f0a56045c01980d522a24bb406d8a2500c61b1484588ad051a0fd41df89e705e209aa146c181206e003c2af852b022e1b1497680db144a018c135828d077e17e4178428d801e060481b852b022e00cc06a86c52116157c51292ed01b622b4146852500c63eb41dc879915a10a3638c845d0e361cf43c2891908564e2a135c52b11461fcc60387f9076d0506146814082fb09ac0be48c784d630aa227c26b089d012e135804a918b09ac7a6412584d6049233cc26b0cf10ace13582b2893309ac24c40838106050240ac26b10290ede13583b6874f09ac1d348c3a65e0502062c0c50281230649681408d9f1b3c0a048bf84d63f2a030c0610281040e1358102917b49440a046bb84d61aea41cc26b10710e761ce8140916709ac45948bb84d63f1245cc26b1fc10e0613583808deb1bd40a048ad84d63e4a453c26b1671228e7308140913b09ac59e489b84d64c9a446c26b18c507b613581ec910709ac441488984d632e243ec26b166d21ee13588fc90f309ac528487384d63c62438c26b15b121be135923e8c5718ac0a0486b84d621e2430c26b1e25216613593be90af09ac7ce485584d63d82429c26b1e55214613588f4909f09ac9bd484384d64df2170c26b05c1210613593469057396c0a048239b1e0502409c26b11c1204698b8140900f09ac52f48019d4e05023fdd2f302811b1e36381408ff309ac958438384d60e0a3fbd1af02811fd6135916a8fe709ac4fe47f184d62d6a3f7c26b20a1133e13584ce8fdb09ac42847eb909e05023f2c26b1df91f4e1358ef68f8709ac77a47bd84d63a8a143c287028107860f081408d9309ac78d43a384d60e8a142c28502810a06140814084b7096c0a0425984b205020f3c26b03cd07a613581e88d7f1afc0a046c58d8a0502361c26b0d91099e135826684cb09ac1324293852605020f1c1e302811996361814085130a240a043bf84d60efa12ec25d02810fee1fd8664851b0d94086823705191eee67187c31c511ee62c983468ecf003c12f43d58a023efc2b5876684eb08e4023826b070201243dd819704d62d6c95880390be609d493480ab033909d63dc83d522ae1ce413a8e488f770ec45ce47b99c7e09d46ed47b180c23f841fc8ca4800b3c9c002417d9b9205f21c2c17f07090ff61fe8a2c895f01840a085fd1a3505ce3a98b988127003c257405f812605cc02f401180222c42181c0110605110e008844288a3004422847ad8022451a246c01109190a9600882a48dcf004437344a9802212a2043c011010d08d600882348d43004435047978022436a1cec011073912ae00884aa8f1300448c047438022458239fc01123351cee00891928e4700447bb471d80223fa237ac01110dd039e00880e68dc7004483f46b78022391a353c0111ca91a360088b0c8d0b004437a466580221b8a31dc011126118ae00887e48c47004439d461580222b822f6c0112761157e00893ae8a4b004465744f580223e42277c01127591396008931a89b7004429244d980223d0a25cc0110d1912be0088d9c894700448b4449580224b8a243c0110f1111d6008920c88e3004481143f1802212ba1f5c01120910d6600892728627004493a42b780223ab20c7c011031d09f6008885681ab004406a42718022128a131c0112139098600890d484bf00447c441e580223f520d3c0111f5505160088eec825b004476740f580223b5a03bc0110c75008e008802280bf438402f830901ea1c8c823801f00c2050451682b7173205143a991130762289c97687ef153e036c44784f509c9017e07a904721c22dfc5cc8f9b153e0f848708b991f362a7c0bf801f145a050c1ac92ed25ee01dc060805f17f2069c09687b90f624a3a0b9c09301ea1dfc030814103ca05cc603425791823334138874282e705cc03086a725ca0856030800f0b363e7c8b541e580c2438477e81e5247e42ca0f2c5f521c205cc0f280d125d907960308261194a3c320b9d0e100c205047338185102a04960cb92b1233d01de008800f00ee007c03081410a564bb497b804d208640dc813813519aa08fc1ae86ba81eb411c00f8c05146644cc00880f5003e28cc49c9047180a36747cd8bff10a6095a07ac01121c2007c5198939208e301403081410a564bb497b804d208640dc7ed83590376))) (q (q (ReplayFast.packedGroup 6 0x18485880dd221232d406883bb078e053c38c881925a90f1e22492da81a305cc01480372162442465a88c8806f05cc014828711c22bb403083c707761bb414291cd01a200dc6b4871881a3042c04480d106cd0f1e37686650d7e00fc142800f00c601844e580dd02160f1c068836491c300a40b986ed0cca1afc00788c903ca1cf2464c06300c20bc245fc00f03ca441239ed1090ee9034639e82be805305cc37886ed0cca1afc01f8285050e003c03080dd01a204e4098813711de146c47088bf04864b4c3c48028917f22fc46448ef82d6238638c8b0281a303740b986ed0cca1afc01f8285001e018c03080d1239a23544e583c782160afc15e83c70f12105246ac03323fa3352068c173007e018c03080d11395233e969836e8053018420a84491aea328c6718dd51c4e13f4014450980c604e438c82f10a112326031871904060bc472848bfa5920d9a068c00f00c614c4086934b01a2097c2ca488380662be40b591fc8f1307943c48774860b03d41d5417382e602dc71e417382e6220c0318061060a1be2451c16b1395220e35f80b700c2220c71e88958dd6003c03188950d420bc244ac0630689220e37586bf016e01841098e3d100b15143e5476d82720dba370c113139505ce14380b71af205cc71d45958b2a2a044eb81c70dc11da651f802115791b860318a9e8b2b018c0108a1103762f12285c72f067113de06e850887770eec6c884f71cdd142622484151d2a368c1748e648a0f141c6d082eb1b11141e17f82e71cc514066a18d2305d23552271ce951b460bfc6ab403f807e0a1c007806300c2199428386f10e46037491d8e71059e3d641cd911d02a2138c49480eb0a6a4954031850906ca1402284c3690481141e33280b7001e01843918063010b0bc471e403f8a0e03ac0708a01050e003c03085090d7e1994391803f010a0374302923b06d216e463b850a810b0384072800f029648ec12f8fb102ee05d40428820807f03ac0708a0101ca181400785710af2490491d850b06d205c412f85a50b563ec4560803f1041142e5768aff211e23a2284c00f00c60184332872305e1141e030903f212e0da4030827b081e018c17882870f0d14061788b4889ef0bfc6a343519af238ec17a8e0a810b02141b3417385d237e205bc063016e05cc3628be6831b208439d41738a0e072405b8507004213ec3628350816f141c010818d02e613ec00780b709ee14342808ed921763b2407485c90bba071c49e8ea10331140627b84ff0a1a06344da44f7831a1f74031850117e202dc283802100c6406454f40b78a0e00840c6817309f60a1403180610a121654285850115122f3c06e84f701d62e3405b8bd9057e425c2048a170a2e2db22cac18d0a0e018c4de85098042143427f8509134e256c0759097038e2512283c18d00c60184283859523de14343b645958a0e01840318173031a1afc27d85450b2a26742808bb52032403453e459580c214344d0450780c2018c0c686c5175a26642ca8507175640640df8a76831b1b84010818d09f6018c44146e1831a018c0308bc48a8b003c03186f909720bc43aa9110831b1b8428484ff09f626bc03180610ed21514627818d03763bfc505454594f2151453a4769935e00840e38113022e037c543808b13a11b8627d89af00c21b143708a77038e273c77f8113150a037c2818a908dc31b140308021176107ce0f290bc82e71b8403086c502e607cc3b484ff17711da65d881f389f600840f984ff0a0e0d464d889af152907ce5f0802109f614344da89af152d05ce06e86df0d8a1b2c03180610dd605cc4518bf082e713ec03183ad10ea07cc5f48b91175a05cc1e487691c5a22549c28409100a425c1a884289147018c27d80610a022f1403180210fba220e4d78a9e90fb018c51e8021157121d60318a9300422eb23f9c9b7137229ec0df8bba8407080c38d473f871e21f2372cf67042116269868bac89af29840e389c8883b1fc40cc4021838200821e3c1f70579008639f84d7078e16241a981bd0fba0dc4010841d001e018c5bf81b9021e28b40a786e51dfe1b3c251898117ce2fe438c84451c56384c7198361063a41843e68eef192a0d123eec06313791cfe26b8371083a0efa39ec31d0579135e0e0806309ae3002372c70f25021c6a26bc0630382135c7dc897d1531135e010806303822dfa202c13915c5068e79286570d8500860e0802100c64222010c063004203745cc84d7083a018c0d18acd180244540de80c11ee643aa0d1c4050042037418481a3083a1b9494085f3027235a432d88cd21824c3a372c41d04260cf4184871b06ce183e38c8e1289af107403181bd137a043c60044058042037419e8063075a10143ee81c11731101603181c1180900860e08020879b35f422e82eb05d2346a010c41d077e0dc4010860f00c630143728405079a068c0078c011f5e495c82587290d6e135c54c402180c6183c0de89bd083a0efc0c38c05067a051c6008725037228b46f68bf90e7e00840318b5106122b341b391bf0e791cfe03183bf030e37b45fc8c010e4a180c5a8830923161f3c2bb8021159a0d9c951873d917e07746b1402180424c22307c1bd00c626f49a0858980c630022adc00f050a156c31544d7a5ca426c3dd44c3a136135a25acf6504cd129e25384c30d62183a259c13d0a72) (ReplayFast.packedGroup 6 0x1da4178805b0c8a1b14332845103be14c478581590f8e20ec3e287a7050e00c43b480f90cf61afc142800f03ca1dd40d386610cfe19048ab8ced014200b405a41df80b619ec37c41cb80620a1c5814111868a2bfa028c6030e3215447b389ed0cd24da410881691e6100c60ef811106a211443628ed300b619140e58665050a018c03081590f823d2486086fd00621dd41788de11c6a393c34d84390c3500c632286c51da605643e3883b0e3215442a08f6713da19ec33286bf00520a1c007806300c21b2c376820b00a2094c01886171c6a1d041788e09065a08c424e4253801e018c236832d05e238d423c8e3c8417180c30082f10dd23212028c20d041619ac1f4805083bf0a1c02d867b03be0904031806102220d143c341df86a21144143805b0cf6192c121816b0cca43040ef87191ece19ac4f6806102d60da475c867b0cca003c03180dd11d20c4c05484b104a61a9c65a86e084a701841b486bf0052018c17886e90df24e242c58157063e0f1471641df80c20da401486050b06180c19c80dd082d06266e5847719f905660ef918919c904461a884510d8a3b4c4f6805b0cf600a4142828700c2084c10c81111b6a088c64a91b31b56333c335816b006602841b28eb91106024444c80f920a904461098061022219ac7ab89150ba2174c18e83ab03123132088c21309d6463202dc45100520a14143806104a6056402d8213022227b426d84eb1626329a275cf672371136e26d866b1ead044610981111c860ba472b8c5f18ba15d202dc25302b2016c27582e91c8513ae12981591bf5044616d82f51cd5016e12981590222383416d8dfa80a3003c02d8051048e19ac7b78edd0e0618aa088c9ed04a605642288029050a003c030811109b613ac02e805b040218ac381858b0cd7154438c44eb84a6199401484eb0dca19a6007831d0d0913b681486e489d70184014825309da13ac18e80dd082513b635f80dd211d13ae03082850052094c0ac84db13da114400784eb1d5209ec47481570152084418986291d5513ae030802904a6056471380dd0789136e30286030ba2174c8e783ab031231ea088c9ed0052018426d81111ece083226dc5770b023d5a088c6650e2e014402b86c51da61ac403180610e0a044465a89df24c904463628111093a38dc6738e2f09da329a0acc4510cca1b1435f8029050e003c03086f10dd619c43158159112a31543c38769046622843e588ed0e3249f410641598ce2003c031821304160834797863b0012004c00a805d02b213ac769870509b61dd4178878689b7003c3e584db06dd13ae7d488b10e1a234476d841709d60cca2bacf5709d705bc1b7425384a615d4275464b8e3201843b684508aeb15d42a2c2130dd613ec22886bf050e01843258b030ed2151403182f126760d9c1b7918b0cde05bc486464b842613ec40282130f0e4f141a545758dd6114436286bf050a0a1c03088951bc236fc7278769000a3b4c3e081df1c6913ae12984510d8a0a146fd8ce71bb60ba416d8e431c1a3b4c717864b097a3d04143806104264f1464a425389d6094c67344eb80520a1403086f10dd6018c6db8dd91c7213ac71e425380520a14358806300c238dc6dc8ddb0dda49940508e41053619a434d82530cd61f6c3b0883c8a0f33146b280a11aee35ec662810920a913c61218c9513bd1146228850720021c62228c5070e320184143802908a21bc40318f490e0619948608cb505e22bb427885a50d8a03742f98d69078e22dc1b0900889e3003c031836f06d2272c7e084870486147c0c28b6102191146030828700c61144178888688a3141c38c86652182018406e86c50052003c7e084f108a21f8c96a44f180c2141c38c8fc1030a17742f98029001e018c4e581170226121c8cb804d0dba4a6427885751da915be031860305e23faa294c6eb0d41141e0078061050e0f4433286bf03ca1b8c39e450188220f7428043d180c60bc41dd43c587a21e542b783c500422962173c52905ce34d41748d3c85cf0b9c6c345018a0e14023d9c18918fd0f9e479911d07ce0b4a3b4cd831ca20ba47014731a7161c6c0e492b68ab70414656432395b6156a10dc31d0646086a2adcc6b18720ba464342a380c20a8a266c189082e31fa263cadb0ebd0e4609b825f272217b21a8c7031e910afe38492a8857b38446e8829b1b6100a63628028816f31b461d82e91911021626684c6807f0e443d9403780c60bc2014c0290dda1b7c05b806300c20212014c03700520a140fd803f01ba3d620fdc317062a0aea01fc02903f61c24385803f00c20afc3ba82bc857f018401481fb0e121c1c385803f050e018c3be82f109c6037422442bd871210520fdc03700521994142800f00c218ac4798d510ab607ec1b340378052199478e80370052199435f80b7050a0a1c007806300c205cc1788b490e9e1cc409080330dda473401180dd25521c2c29e8f5911d202a415f8327057905ce0078172806f00a405b8287006e1bc40f983508e631cc473c41f38cca3c7201bc0290cca1afc007803702e71b7c0f281f3259246443ba4037850e091c031806105e20884030803f0ed100a633286bf050e018c03081730dda00a401b88d915da034645f82f0806f034401b81730de20a1c03088cf1031221e4438d3e903301841b480d1806e00a40b9803f050e)) (q (ReplayFast.packedGroup 6 0x212c1278836841715dc5ac40bb90a6080405d87f11f82011a100c201019227bc104c80700160ee425a4201819227bc32e81d304020efc1c58f650549080601b8e14839747ec38c4191817605866f687188193197406485f51eca1b0a064c41d0177201c01a800b0012426c42985cd0bba177c44f80bb11c64a2438188c509a232d4376852b0a2a072c0318161086a08ac1ae804705760e9c07885790b6e06cc89580c91c590586031842b044a44ac0c840bb900e003400588530fe2074c0e5868d0396201c2e685dd0176227c2ef80352136214c03187f107723d946a483a313de08ac1ae823908561ddc1008189073a49640b082078c6637720b0c2771b5613040b0830b13e9080671681f387b2236c162839c83bf214c1098807006a426c0c48ca91c6236ec71f804520a6190c23e80b08397061c1df4189900e00d464587f1197a009400588532136339421c8ce90c924a2431786fd0e0e33740e882dd0232337c11c822b19ce333c0c480450cce0a541328cd30d32093479641ad846e229a0c4c7b72136322c92f8ce481a3064c0ab923b035a4a0c4e288e8811b4a04101405186aa161a01fc03f05ea0b6c634403f986e0b7c616402998ea0ba46184005800a432c01f80050cca00a4143800f00c203440c480dd00a24a041008f5906c218e43428063078a0bc41018e9480a303740c480d1007e023400286650d8a00a4143800f00c207cc03182bf25521c2c028820703bd0146954870b1eb2065415f8adb00c60904123832b00661a7c02883790ab23df42b981cb040f32d41e282f11c59077e954870b1eb20afc56d806306320c5c121869f03be446c028c0511e15077e031857303bd080600781f38d0a018c1e282f109c5062601f800501ba0622068c0dd01a10626754811182ae0e6a068c061007e00143328029050e003c342811101a105666d181891d21044603182f102b2081c1b740d180c63d641788367169100fe002806101a20c5401f8366815339346ef829b1b7900fe0148005071202a400786650d7e079406888f30e1632d4030831508220e6c01f862912a213640d6936326120da2068c029000a0e24073808d050e090406840e7864e353a068c005219601840468029050e018c0688223068a1c82068c3270d9902a60468287000a0184014838908260c54193824100c6088c4ef8417030218141948adb0d8a07cc0738b490e16065447481ad015248b450084e70df10236002802900c2023410080d1071222d2068c201001e0444315808d000a00a403080371c5a08241b480610052023401b8e2d01ba0342104c31905963aa41e2420781a238b2100c005001e04443158707011a0a1c031806105e21c820acc505078a368c73a82f51d29044604680050cca00a414380610c521a2c38b80dd01cf018c17892a905a22d241b7831509c6034682683c4811b1bac00286650d7e003c0f2805d0eea172c385926680a302344e54005800a0a1c0288d8280b705a40b78f6e80a300141438cc5050a359405084510d8a034437586ed1af635e40288b031da635dc3218479097a111a028c0d100c60184178805b08a2199435f8029001e079434280510dc503460028287198a0a146b280a100b6114433286bf0052003c0308d7f01a2039c1098233046235ec6488663004e23240f287750f12069c10084ed020a360405a828b0c81039e6148c270ae903461438b030cca1afc031806101a1016e00286bf050e018402d80e7112a360a073c05b0de2001414385451af1016e002805b050e35ea02ec1e50f9d016e02d867b000a1144143806300c20174073816b06c232541a28d8281cf0374030805b000a0a1c03180e720520bc46c140e780c2044402e828700b6001401480e70642056420b41df9396072e47481950326003c031808d00ea044c0548313232e16b4187858a82b31144088805d050e01840028d830c0619ec1b782431122018c2d789cb0e72023403a91191b023d9c33590c881cf018c28580e682230a1c030805d00b600143328029001e018c0ab831f01ba1a14073c3c505e2368a02ec05b0cf60014143806300c2088c12083451b3201740a7858680bb1144007833507ca1cac315405b8cf60014228828700c60184016803104820d1402d87191b3204e46c9405b80c6018414384510cf600b40188241022100c61b3836902d6090a016c21304460db464a4005800a072c018845100520a1c0318061041605a40b7802d00b608248d0820d064a0c7433b88d120de056202dc02d03961144105816f02d200c4007805d00b60c9410388d10e1a18aa02dc06106cd00b60e58451041605a40ef802d006200a4143800f00c601841b0805b0012015c10085b70c5643ac7d4902104e213da02dc1cb08a2082c1b08029042219d40b786770ce6077c016805b0cf61b14143800f00c2037409c825f21c64d9409b813102d205bc4688361001e018c37c87750a6a14240738824841700b40e5806300c2086c1b441df805a072c228803302d6291c002c03100b6191414281df04160ba46ef8ced1c9a00146de420b8c8a36bc6ff8cdd1b9e001610c80050f824622016c1df005a072c018805b0cf6114414380610ed21be428f85311192180c8c5821306de0d9c0b5816f10fd077e0188665050e003c03180610dc605661788768805b00c4143806300c2) (q (ReplayFast.packedGroup 6 0x660cf898b12ca264c03280e10032264c03285171299006600c83be81c301944c98517129a01844c98065202e224c42483ad101e16d41ed819f0fba003c3b0814b209a425c209829501d60394070825f24aa073c4d9811f1351073e06087dd0a8616c44d5419f9326067c4d087dd039e26e42c7820f9382493c16541cf833e073c9b589a10fba07460e3894c839f067c13689650fba0194010899f0b323c7c0dd888f128620fc940843b1fed067e3ee8f9b132625944e082ef037626e49aa894c80cb01943b08426817f1aa437940658ec244ac03289c0813b027429c9099213617542e388c2813b027405f8035033e201c0d6820e833f0274236853d0a7e171c1378a4d000a0a04620880105aa067c0e881cf0c921304472426f813a290a05fc5710af6127c05f869110c1083e6238c1d05ee31420e8cc0d182e0bac60a41cf9842320c1758c60833f320460f82eb18b502fe0e985710af6127c24d86530b8e176404e819f000a0a04377868923b502760e985d70baa14e429f857b0b8e15c401c813f013a127c52484e4813b14fc29c8039027e11b40e985d90b8e023c0b5808b10d63a3479b8f35033a01b4030863d013a073c6408c17017e320a0e7c5390e61040e0e786a300c207441dc884d02062314361838310de19643268657113a09bc21582791fc60b9c00580a70036004c03181951dd6446c023813f08ae007c3a585b7041e44ac4b592b713d109e60eb8061046a4b24023844e84df073c0e883b900c21a8c361889d0cb2213458141d183a2073c3518061118a1b0c32c8655054210b20e8c1cf0d4601840e880470be61ed41468573220e14e4030838310e608d47f141d1886601840e7826f10de061400d800b00260e0c35186c30c9a065c0e881d7073a0abc2458cfb0df2010c441851b06e109be03081d1039e1a8c361865519e2193466c8197030e09bc00980a708660e742458cfb0e7209e400f810d11aa044a13cc69d09263002137c1cf04f210ca0e8c1cf0d460d3403041cf84de018410a829c839b07340e781d11b590a760cb826f80c20ee4462826f0cb2166c05887f50d922164006804705aa0a1e34b8c711c020b74709426f80c22314143845d04de0a7416182ff1a610b0e1dc80611a320bac17b83c91acd0a76143826f00c2117446283b9255235f41748d6484df018413788c50772117414e8d7d25523bc416a82d11a3600347cd82f707521aea14ec06108ba09bc61381cf07460b0c37f83cd160606540c9842b1e4a068c4658c070d8635dc31e864d087235ec2838d790dda35fc34d8663053a20d43b143c992323bc416883e707530d7c7e0827e84df018446283b904de0ea414388ab05fe33b21d4cc11074606540c992a91e4a35f414282e919d90e8e6218c2904de304a172cc391876178216cc2e502420b621cfc0431d1d0e7603083ef07f20e0a1b8c37100c10e064e98f9b04fd0a8615082e486e30ec41b6c9930f162e62150d19d05b109fe52d871b037616ea03dc2030e321172036c07b04bd00ae23e8ae9005601b2100c8130542130a0a1ceb70ea21492038c5f504a5019e32c803903d10196031843722ce011c03190470862433c9e9912500ce01c4030814300ca19f46508ca70de232a413f8c8a8287011c100407180ce433c2189045143606dc5464067890a41148b38047208e10c43a290cf142a4f4c27d89b912d626ac30389b10cfa14dc4a689b512ca019c240814300e21cd423943518d460d3632c86c2865b0e0403042798d4609e2169c8c505a5079e85581e7001a3d3a07ec0fd19d90a8615088ac865701241ef8cee864b1bc4123431f95b6162a18ccd270de50c3e3c1834c8617029c45642ef8efe0bba08dc77f02350b362a0897485971e0424b410186e20402163d34f04e1086e316821a854b1264002429b879210f20eac1d50d4d077e38581de852720e4030428b918e0a02144cb0906fd0a1e42b8004850b21540024279909e0182138d0330511099618d913880ff01fc0398253825a0672127c1d90e0e01da126c00f112d03ee39484e881ef0cf42b340b9905a205c416881b1052207422285e9098a03ec229408181021e0405c4081810210c486780f68103411c7a98081037212140409047086225746f289628103411c21890cf090a181c04040b9a08e10c405c424784f20a4a118c00f03024e64512873a843718a430e8748842b09cc3fc903284131b14269420189f227820efc39f1fc5072e67681091c750646026823e83132bd40cd82cd05b1041e0c783a88163041c058833b21361fc408a871903220624104863110ae08546b4806320021a720c8d09b0fe21c648fd85730be635a432e90c11eca04549a1810701620cec70b88790c62215c0c883bf030e3f020c8c33b0c62018c7cd82150d39041e083880700161efc058833b2136214c38c8f6504ce09941c58ef9041206266b485b8820f1ac405887f1022a18d2058c10725121c1c058410781760efc429820104560644403800b21361fc43df838b0396082c1b440c99012041a058c853040208e411580c90426201c01a909b03120e7492c80b104ee36ac32484c11bb632643338ae908fa1a02058c0c92136062492c843903a2214c10082390456084c4038035004a1fc42208ddd195236ec71f8119014211f402286670c86077c3c880b1058e) (ReplayFast.packedGroup 6 0xe3c01483da863f0c7c19c43db872e0e3c40988d90ebe23a21e6c29110ea00840e389ce877b11945d641a38992068a1d5d2ed25ee17c47869196873b0efc00243918bea40dc2ee818726450a367ee859e82eb1c3c9408384812b053c29c81390be635a47fb85a509462434765836102ea014c04a428b830213cc4f5421f9ed209a2001c0030c3102a667b8de9015239da0dac2f7076d05fe184909b035a0c540da828b051a09dc92c8dab1bb6326410f817e851b333c6908ce719ca322c0bfc04502fe414a145d09b040d07ee0fd8d53051a09dc145428d9bbe0bac6e740c981921892103c20719d10a2e66e8ced05d632f2064c63713de0b7c1db406ba13609dc92c8ddb042606b41158c991b56041403540b3871e0a2a035c47d016601ac38880c90f3508862a68021148228d20c6c38f0fca0a32056cd3b1a7232f469880a98d320e72036c0a9000a018403180dd032602b4178860306fe01b43278ed1218206c494186ac80db01b458140ad80da02a4002875d15fe193c2ab934321821c646b488e906fe04d409e80dd00c2003c94180ad031a1652036c0a9032a064c06e800500c2003c0318f5910d20afc9548adb0e1608843a7806d25020dfc15b80d1062611d44e592391a550886002806100c60bc430192c30bc24a0c1bf406d81ba02a4954870b0c422b6c15f812110d23d640ca819300c2003c03183ad0e9e17841ab824925060344056840b072208847d1887d1a5609bc0e386e700da25221c8c00f0d3e05b41c84357800a0dfa19bc121071248f43bb41239bc62eea054c35707562d2403083bd0c06236400280dd02e6131c96480a902464b1c1bf82051bc61c6a091c3bd075623640b992c901ba00143ab83cd1d8902a61d58b4900c601841de88d902e64b249b9872f01ba003c1ef875706b23b1400a801b024646d413483370ee202a21abc3ab1692018403183bd11b2003c1ed871102e60f7c1ac834506ae384a1efc06100c64b2406e8005258e1bbc368837f26be044c1e4c1cb21d505ce06e800505a20b3c310862f003605cc1e443db80c22f1c06e83ab1692018c1de88d90042093c1ed800f0eaa0d6476282d1002a4b242a391a119550f6e1d58b4900c6008412780dd077a23640028dcd1ed60b44167862f079b006c1e4c26906fd0ef61d588c916910eae79e8aed0c9e0014030806301ba4d0c860871911da15bc17885f30eea1b7c469837e875317cc27785a51d7a42121cec64909821ad4001cf0900050e6e2fa83f4870b10fc010938a870704b40cc43658c4e18a4827826686530bfc2fe42178c8e085a182c26521610aee2be817a856f3ba41bf42b5882e0f146198c6f05ea31f2034c329073500fe0138068805f00bc32486b8805300fc0148c58849f2a8c3c28a9e802f469c823806106de01442af85f30fee14e40048017002a146c30186df25924734167825b049e013c3ba85df221206742a882811605093e2bb865103c9086e0308594840b17cc469411f801e0e2c83a86850aee047c38c41fb9c9234ec1758dfc83cf08e443041b5862e08ac0f340b388fa199c0598682836310bc3ba40f5984e15a200cc10d0b6e006401081f080b70cb402d836900c648ec07a89ca82ab0adc19c40f58e3204d409e832d00b60dbc1b48f6500c6003c8d3851b02ca0c4c11b92ed24e20a1417882890ede096202dc32d0e32155429c85571eca018c007833b00c210ac11a80bb07720554847805b0f760a243b7887b04ce0ff407a80a7129e29b454f835d034a1ccc0ee8c1880b73d942ab87190a72155419d806101760ee411a908f001e055409a813d08560cb4031828501ea21ec603805b077a149a07ac5cf18aa1344295852680b7003c32a8d270e0a1b6c36a824f050a166c37686eb13da001436f8295074635f4603805b0772064c26480f50362045c08984710e3106c60c9842b00c6003c293848d1f3605540d88033008e428c64a81b513c2071455640f5803e24246b4807a80b7166c0028c0707461bb4375865513da018c36a86df077e061c02d840305720ad408988a309e1016e007805b0db6093c182405b801e0aec0fd83ab01ea086c102805b06c907ee0fd913686e31ebc62042918b1229da0bdc38b071e0e540bd41d783a6075c148434f83be17821a6cfa50de50cfe1c5868480e34d5c038411d867e04747e4433f8eb2101c7e4857f04f50cf630f8266865b04e438c402b93d232dc74b802b1d350b6616c87a085df17242e58f7f05950b562ed86d9034d0b2e0d386af03ca1dd2161c3b326310a860de81c914790a7614e834f06a60cf4557429d867e2aec1a18aaa851b1a5443d426f93be2aec55f8a37070a2aca00cc019134509b61b3856506dd07c600c8966839f018c00c89be836b00644b641a990861de20cfc1b5035204420bfc7d1107611f420d40b388fa216c42f88090f3e2ba4059806a823f18842e040e183e20184070832d008e21ac44240e181c2018c12340e1890a040a043c3af140d01962ec804f0259006600c83b913421f740e880190fba003c1d68065030e038408f896507fe052c8269097131649041e08389071a0304393833d130610a43fe8803103a3e3c42485bd0ed626d436590830316097c04389ab0b2e1c7c4d8411f80320ee44d040e180320ee401089a080330eb4032819f132600640bf880f1315))))) (q (q (q (ReplayFast.packedGroup 6 0x74140806106d2425c98785fb0a0102de3019283003a00140308ec104d21bcc457918b0d560d9c1b488e90eea08f4858405b80c6007403082f10c06005c1408adb01ca03ac2e5805b016e006c76088af02e502de91e89510eed016e00e801715b6018c03082f10c06039407585cb0502001403686f31d82006c167923d0eee0c9c12088de80531c6400b801d050202dc014819500b62d22014c0e5003a0a0419180290e9e03aa072c0ab043d016e2e5819500b618bc384826900360b3c4a887771f3200b202dc01d0502018416888f307ce0c6c3bb805a8053007414083232506018407280eb0ba200a2075d283069e07bc2f087550fd503967ac92a9062a1c2c07240b7803a0a0438c8323002e01841dd80b7032606540f7800b014e289411883851ca103963d985e080b70f14271402d803a0a040308417078a138c78192d88033035c0268b2f1e65005e02d80e5250200b400e8281000a0184031836f06d207dc18492c905e2394407582af0b5225c400e806125020da4964836f024e007412c8061001e006400b848706263f02093c01d054503ae379823d1c96360c6568dbf042e393a072c05b005a0074030806301ca03ac96482f11ca2047e9c5802114b503ae01680e500b6007412d800500c2003c1b38369070a03ac28983590dbe1dd434781e481d7018c178841508923a52072c01d00c20604072903d212e0da2072c605003a096c0028061001e018c15685a901ca0aa4075904d0de60dbc1b4868f0d221a2c31d81570b5a11ac18f40f58dde0184370405b8e32007400280f50a261bcc15582af005a016c12c828100c217cc01b811f079a003c10585610e0609b47e68154823f007414080611ce20fe41b440f5805a016c00e828100c2018c32788ed21821c640d88f1d05e215bc07a836905160f1a07ac01d00c200b402d82810c9e3c742b7809f047a08cc86088ed03620d8407a833902ae007410d40f5803a018415684090031027e38c88ed06de1f2c1b38d69029e122479d402d803a0a04036802d003a0a0400280610492018c1d686f30a2616a415582230482277c13d822104de39d41a98158805b00741408005055e01b4379402b8c021604301801d05020014030806305e201b43a7875d0de60d6c0a9402999120b9417f8c24803b00a41df802d005603d4014800f00c60e2c1ca8397032a027c3518655050a27b417887191ece3b4462a81390aa204f409a817b010a00740da8023009e12544e5409f828600b607a802b016200a40078063024e1dbc04f838b1eda41d476387ed0e5a1ca435480770c9e00b40188241068903d601483bf0056047c07a4127801e195419f8f6281eb00ac05880f5024e221a0a1c02b01621dbc093c029006d03d6014838f077d00ae014802b077d027e1df8029813e040c4718063077217d4652886f0036029c014842b0f62066402d80f5024e289422b835f003e16dc95b81f122562f4c74a4127813e0ee4652802911c6040c2fa819900b61ec443780a700c64a04976869c81eb027c1dc8029194a10ac13c4029813e0ee46528103001e1b041fd8029013e0ee4437800b248e1a8c0ef908f160500a604f8103077221bc00d87e5194a17d447186a30e9a43ec01489ed08363c0c2c1858118aa312407a80630e320f641a083fd027205da07ac293066500a604f83b910de002c92381030bea1a8c263887b00521cfc1498434813f0ee407a809f0856049c1f982af0e7e2c0c143889b0de5049e3f781ed160503d61dc87191eca14e42f982672356006c78180f5046a106a07ac0b1172e016c2f5409f8772049c0ca8435013e23dc0f687bd099e011c13383a704f24ab4775409f824e10d404f83b90fca018c3dd876f028614bc07a82e11082029c68181a504f206364758a9e82870ee43f2800f00c61cfc9548365113a0d74130870b2362077407a4127886a0ee4093909b11ee0e6c7828046824f17ac8848127095e0ca41758c271ade1cfc0c6835f0be60e02015c38b001e018c0d48281213609fc25b82bb113621ac2cd8039028617d410090c3052a0f6c0ae82e3070a097c020807903f21e6401543db83520aec007838b0072050c2ca42bb84fe0e5481b427f83520a041a8827f016606a41c5800f0072050c2ca800f071606a401c814302ea06540d4828111360d441cb838b00c60aea13fc1a905020d4484d83970716003c03181e707b600e40ca814304fe05d415dce5105e2180c83a8513057509fe03183691eda0bc4052827e87b706a414081ad071e0e2c1ed803704d50f6e7b6871520e906a621781a91eda00da0d4c1a901ba018c17890e507b5056e007806302b506a606e842d071e0e2c03182f1035222cc01882e6885b10b4217c38f0ed110b61c5800f00c60d9c178868f0d090f0e1e189a0869b003c1a644278c0a133220ec0391491106e133908f0fca3d7a205c3b3177d02fe05f82728807105c19781538e0e054c738435580c60d544ef43f9800a016c45e837f0de6144c2d49097078d0fd6360868487df34b402341b5828622e2059c0b1050e02cc05889ef036a354a179c2f305ee0bd468d42f385e634f21f4c613153d0f9608b919702250f3644f8fc0869f2b6c1a7427f80c60f32054c00500c6272c07c836f00a209fc05443df94ca3cbc086420d96524a240048629041902a60548e7c87b7) (ReplayFast.packedGroup 6 0x36002805a800f005c1448025000e0efc32a8103001a24648658d7d05b60cb40c983a306e2000400780630e3243042ab8ed1140a154409e8135010a41940118d790966013c30492f7137626247a889dc804b005c0038679002e246422e82f516060e8c1b88289000e000400781030bea1b0400681931eb24aa421a8f9b0c2a0fcc38583310bc202142568d7907ca18240e781091989001e003800100c60ee417886031eda005c14488c5054a1c02003c0070002005c007806307720a2417886bd0d821adc36b805c800f001c00b853d0eb60ee40c3828907461324310800100c6056c1788d6907121e32003c0170512246400383b9004a005c48c82890002018c32a8b0705e20e4c19b4025802e0a241b8818707460654792891907720094000806305e2003c7b690e50a52113402e402580020d547b68d92801b005c48c8289000f2d3486582f2800700dc000c0b700020184003833b0176000a003c00100c202c4000806100521fe4728802b1a7d000e014809f01a21fd2000ccef024e001c0008003002e39442ab8de1006238d2003ce4b001a0e72000c127000a392c677803f000600bc09380b71ca2001401387cd16524a2400080250e0e005c0e68de11a7e029471a8dbf1c0602847808439008a04640034001800232b2013c001195a394411c8017004e37846df80a112d2005c6f080050f4a1e8c3c787d501d6053c12a82c51602380a01fc003005e049c05b8e51000a005c1158367041a4a241848317063a0a5437e803f19b634046608cfd19ea1a641be811905921f5c128403f800600bc09380b71ca208ac1068295165200943e68005002e378472580a5017900be05b80031c2a394408a8d3f05ba380a001c00d077e005c6f08001195a000c017815519de02840138105016a1e943ce8e15020a003456d80b705ee239c0b1803f06f601040228d07187e34bc01c8195024205149de8f2282ab055467c82df19e905560508027020a02d43d2879d1c2a041447382df02c6370c022803e805f00140aa8157005e33ba0abc003001a39fc17b82df1aba39b47ac8121163a0afc19393bd03ee4e0c749877707890556001870f001a2d0c57f8f59064e0552017c027014202dc01787d9238900be34c80a10006003400b800f052a31546298e1505ee0b7c0178d3f1c063a2c01e87cd02424aa415f80e703fa07fc9de80230c5e179c474877709621ba20aad38301f5053e6778e4b1c5a028414b91c481d707d47224003816e053c2cd8029016e053c20e859b00061f341158cef0002156c094800d0002005c6f08cad1c9639146df80a101d6009c05a87a50f1e07d418482c51d15054e05080b50f521e4c359400399de38d4000855b029e02dc2cd841d000602840008cad1c963f9c72240038002005c6fa8c9d19b637cc26081050005053e05b870f024e001407d9001214242642ce41439d5241340ab8368824f00341df40fb82ea1652006c0dd016e00342cd8028801b34fc093871901f6050c09480dd002e301c135809f001a061c0cc8f830bea0b4a07dc12901f60ee42ca4143825203ec1dc859501ba04a407d83b90283005c2fc8f8306d20502093c5f302522d7207dc0dd030e005c07d87190a7217cc6b48405117615743828feb0346095a07dc3b901f605d472840fb8772181482683ff07120e34145871904d503ae0508027149e0952068c103101a011a000c00119dd02de00b8c0706ad01b60268b1680b7005c1bf40018002005c1ab8001002e301a000c035013e0014725805b014200043e68035013e1a64017c02f1c69016e00b8de08003005c6f082371c2a08b41098035013e001446b8e451b7e392c333869900b618fc03686b510c621944338f2710ba1e9c33f834320a60004780409fa11600a2036c4b7097e461c71e405b9c6a09dc018c6990c923ca2016c237097500ae17b8e148053005c72583b519dd00762d481b3055e261a00bc01d01ba0074140800500c2003c00b80290a7217cc015802d0c0602dc15b80310ee21bcc1ac836f013e4a02018c02b0052005c01680b7015617cc0cc8139005a0074030802b002e00a429c85f30c06016c2ca402d805600a42f98539002e0074030806305e2109c018805b00da060c0c9802c80db0074140803100c601841788017005214e42f9802b084e016c1e28da3250627ac075905d1cca0ba474a405b830241340f783690026002c00d8157095100c600e8061002e018c1788427005600a429c92830502104c20b8315030203444f5905d07a100ae0148539002e0074140800500c201b43798031040a18143018581056a00ac8ca8403083100c600b801d000a0a0403686f31d8202ac01485f30a72018403185d101d600c4178905d15fd00c600e8005050201b437985a9005217cc00b92830a7211a413d80fb069a00c432d8d69043500c600e8005050201b437985a900520184940827b0b2900a600e82810e3200a402d8b030052016c031801d00c20bc438c80170502001400780b70026029c093814306ce0da41ac90970de614042e180308287005c031801d00c200a417880b7014e006c02d896f023e1c6400e828100c2018c173845701fa04348754127802e018c00e806100520bc405b80a700b61c64941812712de047c628871900c6007403082f10c060a0447482e6824f02dc05386032506)) (q (ReplayFast.packedGroup 6 0x1c4c26f8921025e054a018ce331c9200c4676402f80c60004006806105e200840c082832052010476f85c30056001c08b86ef0c42078c017821d068901060318001001a018417886dd0042009c015803f2052060414180dd000e003c87585b726c60b3c7d486e3005e078c14e8224807f0604031800100c20bc430180070cba43046a4871913d61dd400886a50b6e43aa015c027001a0184031800105e200840c0828326e640a430180dd000e005c007803511ae1bec37986d70dba092c01f802b0cba430438c87b7245e0a2c2dc8298807f04441678edb02164d8a015c007001a008401388d70df6461c01f800f00c6000403082f1205200d40c082830de61b5c125937301ba3ea4371802f03c60d1414e8e131c1a1ce4015403f8be64004008813906f21442015c2c11b822e72013c0630002003403082f1004240a40c0828301ba001c2fa882b2142024c01c8f59004e1c641188fa90056235c0369279069900ae0318001001a0184178800701ba008481490a11eb2009c38c8fa9005e00e40c08283012620ac1189363027e052c8758ecd00563c546cd402f80c60004006806105e20084814800706ce08e40f1834c8057001c030800f205a08943ba829d03c61b8a013c001001a018c0308021012643ac85085f505e240a40af813906d216e428882248043018c000800d00c20bc4010802b139600842f9800d004e4c14030800f25ee0e449768471075500ae2f980dd00c2003c09c8095221223349874027804217cc0318001001a018417880dd000e009c46b8653006e3dfc0158693047208bc01f85770af21dd498783350dde3c7407d802e807f008400385f300563c5c6b4800d00c6000403082f1006e3dfc329869303c2180c88d88811a92064c3ba922f01e900ae00385a30d2220ca013c02100c60004006806105e21bec3798513004e43ac7f98cd70b6e12446b489ca804f00340308021000e498478b8d690b290086006802100c6000403082f101ba001c38c811f004e078c32f86530df61bcc289802b007e43ac3678bb1044e392201fc0f91fe603f2015c71900c2005c0544027801a01840108027023e1c64031800105e2001c0ed8017001e0eb401588d7005e1bbc1778037095600a47bf92c71762158c16585b90bba41043f44037800e003c1ac8adf221100be030800100c6045c1e4402b80020034030815b023e1c6403182f10c060374003800f0df61bcc289834d0dae1b7437187730ee2104429e8069062a039c709802b005e0d141868f34805f018c000800d00c20bc428986f30df6001c00b800f03c24404122808900f23fcc66b812d264220c2015c06300a209149c480c70b1500a600388d70eea4b1c816823906cd008600080630042093a013c00100c6048a006c029004e00340a083be8053005c003800d016203ec1db4027800e02c400b83b7001a03ec0068007004e079c379800f030241349cc913b057200a401c84cf0f7a065430e86e9023a0efa014c00703ce02c400b81fb02fe1f4a006c00d004e001c267862110d60d7474f822b06c6011c31e842b035a079c058909b002e018c1dc911b0af23aa40148513076e081c03591c3054e280a014c001002e018c0f9400d804e001c0f380b1002e07ec0bf800c804f001c0598027000e02c42678621002e03248ce8434804f018c00082f1000e009c0598843000e02c400b80c9000e0cdc4464027800e02c400b8027099e1884064888d1eda3a7a013c00701620a1c9808007001b0ee43e14007800e00dc00b800d030e0a24002867925ee040a006c02b0052000400b8063206e00fa003c0290002018c1788041005e00340158029000e0004031804721421c648d881dd004d00be01780418052000400b8063007f00fc178402f801e00dc015802f20020102017c5f3008a04ec0174045830a0662020c0290002018c293402f8a7242c421191d70b4a0fac2c5402b805600bc081803725ee001c01780170056001421588cb0772010401580050052000400b806311b6063403d912b07c206fc0db8139145d01060038041085600ba020c02b000a00a4000801700c64e0c88e804107720b3c6be88db058a0f62020c143000d00de0178007001e00dc019804108560354030816b0052000400b80630512232c08184b70772017c0c683fd11b60f844a78c028083001c017842b00c200dc019816b0052000400b800f00c60ee446583fd2256236c0e281b7031a3e6c2468100806f00a4000806305e2005c01b803f82060a2201bc017051212dc003842b00c200dc014801713da3d2438c87030f920e8c465803f06c6007c0b8813b08c500fe000806307fa0ee480088db031a253c0db83e10082073a01bc02f077200bc01b801f000e10ac03080290002005c031803f11b60ff40c682891196040c4a783e1096e010602f8c02807f001c017842b1d5204441734037800e00bc2158037007e4134046403f80c600a4000912b000e00bc01b83fd007e0dac04c8f9b1e0e080a01fc007005200040318047200206dc0c64037802e00bc22e8060805f000c014c029001900ae00b8288805300a400383bf030e3db41b4816100520efc0038f6d06d2005c0178407005500be0038029077e3db41b48017209a00ae0ba845c8053005c14480070856040c00783f4804f080c6c040259cf608646e34007800e) (ReplayFast.packedGroup 6 0x1e140e3894d03ea0f3c0fb80d1025637b495b8719009107de1d7899283eb071c4a68607090604f20f9c607027a4e5c0e841ed83da255a0f8c96502f607040f7c02f137907b64b089670b3211ba00fc01f0785011600f804483cf007c20541e3803e0b0a0f0c01f0519077e00f829c83bb007c8c741d7803e0a420e7c01f0b3d014600f8050839b007c3cc41b5803e1fca0d9c01f0bc9034e00f80d28363007c16b41ad803e11220d5c01f0b7104ae00f812a8353007c1a241a7803e25fa0d2c01f1bc5068e00f83dc8343007c176419d803e25e20cdc01f05e1066600f9372832f007c9c54195803e4c3a0c9c01f24dd063e00f888a831b007c47f4189803e2da20bfc01f175d05f600f8bac82f7007c4d04175803e2eca0b9c01f176905c600f8bc082d7007c5b14163803e2eea0b0c01f1779057e00f8bb882b7007c5e24159803e2ec20abc01f1579055600f8a0882a7007c508414f803e0dba0a6c01f1791052600f8b30828b007c5404143803e10420a0c01f178504fe00f8b88825f007c1b441278bea049c2ee804e824f02bc36284d4815f013c2e685d90ba6177c057909b00b6061c43940afa136004204ec539013a3c52006c01f0019008e011818f04ba02ba045c08b00d9043e24e806c8197007c53f408f811e01b2043c5030a3901b6097808708622f5c036810e810f032c546406d81962a340438b8f209a0f04036873726d604bc867800717ae2b9c5ed8bd5068e2dc2065c12f0102032a043c12f010e0206823802e80db0204097806d024e2f5a036c081025e1f840408913025e04fc547800304c601b2093d0cf143a06e42188a8e810304bc0408126827f0704097c01f1751049e5eb81c913562f5c0e08127151a2794014814b251a2f445a0830f1799043e0e38a1a810f043c0438bd7039226aa087c10f080e4134093ca1b038e2f5a087ca8d019707045eb4087803e001c04380cb08fe043a065cbd7010e001c5e8812717be00a47c1902f179a16641878fc71636237442280cb107e1d9459d4127800e007c087c10f1519021e5eb808703822a2a043cbdd17ae07240e38f83135228645b7802913ca3ce43938bcb167e4ecc5e8406d838e287202fc6f100bd01ae097806a80c3049c043405f80da017c23d8060827b494c4de413b8162001402d4133800a07aa00bc01f002d04be17d82f91abd01ae6d4806b05fa34a2093c1c725cd02d600f8f6d0586214402180b48247007c1de850d0fbd039e00f8bbe80031afc0004025803e411c0738025024e29740918b64824f0094073904709ae009482381b923a1049600f8d9281cf007c5b4802513f6071c2188b7e818b044408b4095803e0d9a012c01f000604e409b8ab10e320d9c160829d024a33dc01287cd1e6e39dc0528e7d09822dd2012c01f053a0d9c6cb8b03018a039c04a8e9f1fde1b346958024824b21ac4174123837627ca081c01f2381038600f8bc6817f172c2ef80688043478c00fc0e1003e061c0108011009e040a010c0e10041000600080be823f00040d0411d80020e7a08cc00105b10456000825282230004192410980024dba083c00103110416000821480ff000403f410180022d1a07ec001020d03ee000812481eb000451c40ed800205f2075c0011021039e000814c81bb000418140d1800204ca041c0010105032e00084428193000483440c780022052062c001033502f600080c48177000446040438002010a05bc001166502d600085528167000488340b180020b1a056c00115dd02a600083a4814b00049d340a180024cda04fc0011045025600087fa81270004363408d80020a3a042c001084101ee000841e80e3000413e406f80023d52036c0011d0d01ae0008d9e80d300040ce406380020e82030c0011d11017e0008cb08093000474740218042000400f8433000201841f683ef02f9007e0008061003e0124021806300020fda024c3b11731007e02f8049140e007c1b6800100be0124503806112120604065814b052a2224336855280bf06ec000806100be018e84a82752155017e02f80010291017e000810300920d245384049800201841d8804880bb0004024405b800209c2027c0011ccd012e0008070808f000467d40458eaa3de2020c001032e06742e393d4807f000419540378002075c37b86f3097214d2018c001250d00be070843101d900ae0008272805300041a440278002012a010c001086d005e00083d323c500460008246801b17fc2d08bc4800f00041e9400580024252001c1970003001c0068005211600d405887f50ff20004031801100060efc0688103050e1f0c7cd92f72256001c00287f5211602c40688035086a16dc1f9886c80070ee40018011800e0034002908b006a02c43fa86590ff2003c3428011077e3db41c482870dc6079c11587cf0e8642bc1b44011800e003432c800f0d0a001405887f9085618543e98286801b001c00680610002005c007806305e200840c0828320524dcc00886f30ca600dc7bf82ef005206641b485b90072092c15e4011801a0084013802b007e0184031800105e240a430180dd000e005c00786d70da21b7402080f90022045c2988edf021a4264377846b0d4a00bc0ad81a703ca1b8c4ff81ab11d214842c582130b5a05740188ddb1bba3264669806f1bad00c600b80ad00c20004018871b1bc6))) (q (q (ReplayFast.packedGroup 6 0x78c35f40198002001c0cd90e50086002c0f180828017066c003800121ca4b2400481e5017e0652000c19b000e43949648009008a0a54000800b0232195432781cc8017001c14a86530cb20732004c00703361b7c87280430622103c04d8dcd09ba2bcc39485db0eae1c8c0f18018800f00240038027028a01fc000819b001e000c094800b006a00dc0af854b00a613fc03684a7037606941d481528017001c00580278002066c013907b0bf2001c000813f01c2062416283431bed009e0cd8001004e06042fc804d081a00a400382cf1eb239c40708189020e3c141a18124809b0764342861d0c4202f47e1819f1e5e32aa013c19b009a009c0f18042809b010c003809f03c601fc0cd8f6d012d00de0488f6d00cd002e0a2800b00fd00660498036800301fc0038000801706fc0064001801600340df819b0002439400581450a7602a420390770dba371491e4001800e00640cd804303c60264000812f259202f40ea40018086078c0cd801901320c040058737272e425c02680bd015602fc00180bb0eea107400081e481571b743719363059d026604a8737029d01f62d5806c8033027c005c0070336002c814815b028a06ec00c836102a5002e003819b001e0264048800b012a04bc08b930301ba3bfc00184fb00a6039c036812900f902660038098806b14ac01a409982b6025e070819b0bf2003c033815f21ca06640c38599031205140278725028e0f8c0668053012e01b477f8020812f117c1e54067a1ca1bd436e91190a3e0fc40d780670dee0acc2c286d30a51024636e9119031e147c37b864d05a9014e0ac8be70f0a2faa00dc095011204ba005c19b00164b24084812e8017066c084814f025e08f411b8f6d016a016c00082690016006c055806f000500d601a805300b6004407590651159020e31786bf063101fe003815a80cf1f3c0a1877a80a702bc075400583a617d40028114806b14ac08b81d3006a013c2438f3703a6013c2438b208093038c02440518a4601b2026c0310e310096012800302721c640048019010a065c7284025801200640288e14802f1c640cb8e80801302fc0648017030218144f5809900060024019800f027608c40c8804d09ea04c4090911d0162024404180a90335005e04c8003001200cc012813b032204c400b4025800600240658099022614c40b3851f00ce006401980bf001e032409d805303d63cdc79a86f3039a18740cd81a90dbe02dc1ef93890c06171c2f9903500e604c40b680230b1624340d9819d03be211c01240538276032c04c81130a62019c00c8003001200cc05f800f0192004408886a30dda1994029807300fe04c40b6825f0046171c12c81a103520e1c14f40538dda00cc46a809700a6209c3cb91b08197026404fc043084a073a033c09900ce010c1d981ce80cf019c03485f3009e026402180030252044c28f84fb0a6201b40f383b302b201f6253815e80330024084814e8013002400c8094806f199401b401982760064077800327063e0c04f4019801200640778099001e000c09d80a700fa037c074825f0d3901f603e814e80830044959805a8033002407780bf0132003c00180e5026204dc09c816f02d204ec053856d047e016403e82ad05621c7400681b509fa0344020801901da15f404a890d0e32032c0cd871113d204cc1a540ed8efa0ce40d640198ada099456d8b1d0031010600180b3030e04042e28265008101f60778003026204dc09d823f00b202c407680b3030e1714020830500fa0402076c0bb16a64d7a072c14f0011004e077800f104203fa004c00901de000c09d8013013d02c6076830b0021027e438809e802704ec00480b3073217cc38c801302662c0a009c0b30bea17cc004813b073203bc04c80030252003c009807b015210049d0821d035216fc5588ad103821eac51d407b83360212009c719014e065c0ab821d00ae4e8412f840100a2066c7404009801203bc009805703be4af4028401381de04ec0538009001e000c12f80508013002403d800f00e2065c3074009844a003407780030012005476f810d01ae004c05080b101ca01ba009c013001201ec0078003210a17b43358125832e384a086c0ef00ae0cbc086800d03be0892086c0ef00ae0cbc080807b002a0024007800302ca068c08680dd1dce19ac0cb81df1ce5043619781251c0d03fe28d869c81df043409e4099891603bc2f790cf001e000c019812d009a03fc86790450a66026207fc1130c1a169c04c40ef89160614218812b01fe00342db874501dd04f62db800c8257122c0c180091646000a07ac0f9033a01ec19781a703463432033c187030a000c063800500ce07a419e802a80fb0c8404a402180fa0082071c607038e075a068c2a103b9017e02f80f480fb01f40dc83e880fb28b40e083e88093273c0e08154805f14c4036401f80fa01b2006c1f1001a229401780491306007c4e1817b219e26f401489b1061e26d4841909701c6097c001404989060036218800c805f00bc4a690cf137a05ec09e936b1372163c4c9801f041e270a017c15d005e003200fc17b138200bc095802f01a207dc02189bd03a200c4024801f0b3226e44c98347131504ae814813c81a303444a681c703dd03468678f75027901260f987850c0e071c0e081f5009225341a9923b087e07b2024c60703e6) (ReplayFast.packedGroup 6 0xf049b5814b010200040028be517ee2fbc5a7801b16fa40a400e80891805006e009808117ca17a400080050452300c00d82cd01ed008e848833b00224dac040802302f22fe40099097026e003c09888210f5a04a4060808100021c440128b73168a1c943b2806d1ab221dc02a85b31f1e3e345f440258e22164c0408001000a453c7c3856b0e4a20a406c8b768047004c19d8129002241341e0936b0102000404a8099003a0ebc14d842917d22fec3ff85e90b261d1a010c08f0049004604081410042008c03e90911f02023c06980108047004c9b5808102c606340be9097000a11140018129026e04c48a587ad00ce05ca010c33b00060046009936b0102058c2c9817d0bd2063484b80c100020014094813702621eb4388914f02e615242b592be8017002c00281c900260204000903880170204030400983920012000c0090002433c21889d7001600360e180048017002400084310289002600281b7000200248678152801306f4002c00500e60002002c0730012009c0028aa303823002002c0050012002c010400580120094002802300410016009800302520024013800d09f6001400883af011a40e42f981c120222a6a008c013004e003401784fb000604a4007800900be00440ed805300260d4c00481c1202200ac18387e71092165c0148048805710fc010402780e6009a005c013219e000c0058104805300cc5f140278012018200ac1970d0d004e00a8013024e082200fc483009500761ff804a80373f240254019875e0382009c01500261b140524015809e06142fa80b301f6031a009c013004e00160098043002600fc00c801b0082001400e805b014e021402b8014803b0004802401b8026010401f8005003600741548014803b004c00c8001007e401200dc00500b50066009802e802b090c01240138026195c2658459023e0132009c011000b197c01e800508b21f3401c8029000a074c01e865f1152426400a845900321f3400d80710006007c01580770086004a00dc01d0052001440590990cbe00f422c803711521f3404e81d300e202cc034801f0ba6060400d80ee805700d400f81f900fd00a600290990cbe00f422c80371152184200ec7cd005200ac00e81d3007a197c45480052132005422c802d047e00d402b8039005e01fa016c01d01dd005600a8135070500a600e80052132197c01e8459006e00643e68029002a00d401c8045004e010c001801380de03bc0c080128053001484c81d300e1007600290990cbe00f422c87cd03a6007c038401b8002015c0258f5b033a006c0314005800a00640018b950076197c01e8047000a005400c801d0d8a00ac0c8882b090a01bc0148cd100f6004e0098082803b153c36287cd005620ac2428005002a006401e865f03a6028403780ef0052012c032823b00ea08b401682bf01ea4cc4157805c803300f432f81d3115200743628019025a0e0c6f68131008e0144126401983a61f3400e80190cbe00f402c80790062011a03cc051007201e2046c0b300950176000805d1c060dcc7164063815a018c1bb837506e6379a02cc07d0b4a011a02acf750095006e56d801500b20154167801b228901fe022810f048600dc84c4079806a0112031c0630097012c09f407380f24f4a025c04b0386012c00481b914e1012e503804b219e2e62025ca070096072409f404ba19e2e640008009001e00cc0468a6b009629bc0018129202213ec006404b811a0024867800f006629ac5cc800100e601fc0258a690bee29ba046d0cf1732070409f407780ee03ba045d0830ecd02263a983d4810f03e45cd408581f203c2041c0f901e5003608b800c805f00bc006407f8116003203dc52b001901e6299800c80eb01d4006407781ae0032039c07300190026004800c80db0f5c3dc40678b2202e2032c5d300c9018600081e080a70004825404d88da1152023c46d08b50116250806c808714640364041891e01b201fc49100d900ee225806c80731a4403640378b4601b201ac46700d900ce06e800c804f14b403640238112003200ed0991e2e074c40f401b86364b3a00cc0790095002e000801880130604245800100d217cc00490290006003c13181ab025e021400b40098016002200cc04706a200fa004c18100d217cc38c8003003200e4012854b00da11fc004818100d217cc2f1848b000208c4060810302be021c0ad4019801e060424580010006032476f8047003205440d880ef0066008a00cc1810916000402d8011001e00940018edf019e3b847c1876902423a7c3118629018a1182004c0090017036c089800b01dd002600780030012045c01980d5022600640208f830302122c000801b0109006601281170302122c11b807a801300bc00181810916003c131800b001200647c1812f00f500660148edf017e060424580690be6000c236803b001e098c01c90a9003200ac5128525000200740428a490de50066000924700be03f40304009801603bc012818100d217cc001802908da00ec24580011dbe004402d81111dc23e0c004400b830201a42f980030066042c11840099b06090c02f821105f618a47558e50800f2f8c0b8816302d605d425281488003003c000800b000e066c872804303c6096c04640018002066c00390e5259200240228019004e01dc05f8f7e804f001c0cd90e50086)) (q (ReplayFast.packedGroup 3 0x6e009800b000a000c007936b014641341e080230032007c00e90970182052c19d8177000f006c003402380164dac38c80810006001408e81c9032d00660098019075e046c2868158800f004c00787610006020400080050246001c56a810309c2057a010c1c902a5006e0a5818b0115003e00780118012054a007c009029a004c005936b00060004002873702b206240cb80e10a1a1c941a180c280130024001c081145a002c008800f000605bc0b6801b06a60894002400f8016000c009936b212e020400281370262003c3d6801b00460084043871925ae072a00dc013212e04dc007813110421eb40948011209a) (q (ReplayFast.packedGroup 2 0x74422883f032642fc0c440098026000c005801126d60004003807d0012058400a817e800f000c0028021000600140e4801300160014001800f26d6028c82683c10046006400e87190002006c00b8095000e01ac11b8b0a800f004c00580050006003c9b580a3209a0f040118019003e007484b80c1000d) (ReplayFast.packedGroup 1 0x30102056c00281c50001000e0068001800a000c0e480130016000c008936b01460004003858d000a01f4287860b001e41341e080090236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30302 : (runProg 6 (evenMask 217) (s30302,get4 s30302 0) p30302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h62 h70 h78 h88 h90 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,Z5006,Z972,Z972⟩,⟨Z1611,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7641 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3864,Z179,Z179⟩,⟨Z1126,(R (R Z5275 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1858,Z6646,Z1858,Z1858⟩,⟨(R Z2651 u56 56),(R Z7768 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),Z4572,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1328 26),Z5488,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2053,(R (R Z7033 u70 70) u128 128),Z2053,Z2053⟩,Z2916⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4818,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1488,Z5701,Z1488,Z1488⟩,⟨(R u107 Z2236 107),(R (R Z7432 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z5036,Z1003,Z1003⟩,⟨(R u16 Z1631 16),Z6218,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨Z1888,(R (R Z6820 u24 24) u88 88),Z1888,Z1888⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4668 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5529 u124 124),Z1393,Z1393⟩,⟨Z2086,Z7193,Z2086,Z2086⟩,Z2999⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4866 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1513,Z5753,Z1513,Z1513⟩,⟨(R u107 Z2269 107),Z7466,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z1037 u88 88),Z5207,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6402 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7679 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨(R Z1199 u88 88),Z5385,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R (R Z6916 u70 70) u128 128),Z1962,Z1962⟩,(R u120 Z2772 120)⟩,⟨⟨Z512,Z4736,Z512,Z512⟩,⟨(R u26 Z1416 26),(R (R Z5557 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2155,Z7238,Z2155,Z2155⟩,Z3070⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1572,Z5778,Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z7512,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3488⟩⟩,⟨⟨⟨Z158,Z3800,Z158,Z158⟩,⟨Z1089,Z5253,Z1089,Z1089⟩,⟨Z1807,Z6518,Z1807,Z1807⟩,⟨Z2575,(R Z7704 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z340,Z4392,Z340,Z340⟩,⟨(R u26 Z1312 26),Z5449,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2020,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2020,Z2020⟩,(R u120 Z2823 120)⟩,⟨⟨(R u16 Z576 16),Z4779,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨Z2206,(R (R Z7399 u24 24) u88 88),Z2206,Z2206⟩,Z3211⟩,⟨⟨Z921,(R (R Z4950 u62 62) u126 126),Z921,Z921⟩,⟨Z1588,(R (R Z5821 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R (R (R Z7577 u24 24) u88 88) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z5013,Z983,Z983⟩,⟨Z1615,(R (R Z5984 u24 24) u88 88),Z1615,Z1615⟩,⟨(R u16 Z2455 16),(R (R Z7645 u24 24) u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z184,Z3880,Z184,Z184⟩,⟨(R (R Z1142 u70 70) u88 88),Z5280,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1866,(R Z6712 u128 128),Z1866,Z1866⟩,⟨(R u120 Z2660 120),(R Z7786 u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4588,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1360,(R Z5496 u124 124),Z1360,Z1360⟩,⟨Z2060,(R (R Z7108 u24 24) u88 88),Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z657 109),Z4844,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1493,(R (R Z5715 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u107 Z2240 107),Z7436,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),(R (R Z5045 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1647 u24 24),(R (R Z6304 u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z5338 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1918 109),(R (R Z6825 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z459,(R (R Z4701 u62 62) u126 126),Z459,Z459⟩,⟨Z1398,Z5537,Z1398,Z1398⟩,⟨Z2090,(R Z7201 u128 128),Z2090,Z2090⟩,(R u107 Z3037 107)⟩,⟨⟨Z764,(R Z4873 u124 124),Z764,Z764⟩,⟨Z1517,(R (R Z5759 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2275 107),(R Z7488 u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z5215,Z1042,Z1042⟩,⟨Z1755,(R (R Z6456 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7683 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z314,(R (R Z4248 u62 62) u126 126),Z314,Z314⟩,⟨Z1280,(R (R Z5401 u62 62) u126 126),Z1280,Z1280⟩,⟨Z1975,(R Z6937 u70 70),Z1975,Z1975⟩,(R Z2785 u126 126)⟩,⟨⟨(R u107 Z542 107),Z4746,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5567,Z1421,Z1421⟩,⟨Z2178,Z7248,Z2178,Z2178⟩,Z3075⟩,⟨⟨(R u16 Z797 16),Z4925,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1576,(R (R Z5788 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z7533,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩⟩,⟨⟨⟨Z162,Z3817,Z162,Z162⟩,⟨Z1094,Z5260,Z1094,Z1094⟩,⟨(R u107 Z1827 107),Z6528,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z7721,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z345,Z4404,Z345,Z345⟩,⟨(R u26 Z1316 26),Z5459,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2029,(R (R (R Z6978 u24 24) u70 70) u88 88),Z2029,Z2029⟩,Z2839⟩,⟨⟨Z594,Z4794,Z594,Z594⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5670 u62 62) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2214 43),Z7414,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3235⟩,⟨⟨Z932,Z4959,Z932,Z932⟩,⟨Z1592,Z5831,Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z7595,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z5019 u62 62) u126 126),Z988,Z988⟩,⟨Z1619,(R (R (R Z6054 u24 24) u70 70) u88 88),Z1619,Z1619⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7649 u24 24) u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z188,Z3884,Z188,Z188⟩,⟨(R Z1146 u70 70),Z5285,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1876,(R (R Z6781 u24 24) u88 88),Z1876,Z1876⟩,⟨(R u120 Z2673 120),(R Z7811 u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4616 u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1383,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1383,Z1383⟩,⟨Z2076,(R (R Z7116 u24 24) u88 88),Z2076,Z2076⟩,(R u26 Z2962 26)⟩,⟨⟨(R u109 Z664 109),Z4853,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1498,Z5727,Z1498,Z1498⟩,⟨(R u43 Z2244 43),(R Z7443 u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1023,Z1023⟩,⟨(R (R Z1674 u80 80) u128 128),Z6312,(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z4076,Z251,Z251⟩,⟨Z1190,(R (R Z5361 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u109 Z1931 109),(R Z6855 u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734⟩,⟨⟨(R u78 Z486 78),Z4708,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,Z5545,Z1408,Z1408⟩,⟨(R u120 Z2094 120),(R (R Z7215 u24 24) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z774 u80 80),(R (R Z4881 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),(R (R Z5766 u62 62) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2299 45),(R (R Z7502 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,Z5223,Z1064,Z1064⟩,⟨Z1772,(R (R Z6486 u24 24) u88 88),Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R (R Z7687 u24 24) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z4340,Z329,Z329⟩,⟨(R Z1302 u90 90),(R (R (R Z5415 u62 62) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1991 u70 70),(R Z6950 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u107 Z551 107),Z4769,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1425 26),(R (R Z5579 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2197,(R Z7256 u128 128),Z2197,Z2197⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4930,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,(R (R Z5800 u62 62) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2320 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩⟩,⟨⟨⟨Z167,Z3830,Z167,Z167⟩,⟨Z1102,(R (R Z5266 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1840,Z6545,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z7739,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z349,(R (R Z4506 u62 62) u126 126),Z349,Z349⟩,⟨(R u26 Z1320 26),Z5473,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2043,(R Z6983 u70 70),Z2043,Z2043⟩,(R u120 Z2878 120)⟩,⟨⟨Z611,Z4801,Z611,Z611⟩,⟨Z1466,(R (R Z5678 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z7424 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3252⟩,⟨⟨Z941,(R (R Z4977 u62 62) u126 126),Z941,Z941⟩,⟨Z1602,(R (R Z5845 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u109 Z2360 109),(R Z7611 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R Z5026 u124 124),Z993,Z993⟩,⟨Z1623,Z6112,Z1623,Z1623⟩,⟨(R u49 Z2491 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z192,Z3976,Z192,Z192⟩,⟨Z1160,Z5298,Z1160,Z1160⟩,⟨Z1884,(R (R Z6806 u24 24) u88 88),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z7842 u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R u120 Z2081 120),Z7189,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4860,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1503,(R (R Z5745 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2248 43),(R Z7452 u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5199,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6346 u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z270,(R (R Z4114 u62 62) u126 126),Z270,Z270⟩,⟨Z1194,Z5377,Z1194,Z1194⟩,⟨Z1944,(R (R (R Z6889 u24 24) u70 70) u88 88),Z1944,Z1944⟩,(R Z2759 u62 62)⟩,⟨⟨(R u78 Z498 78),(R (R Z4730 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1412,Z5552,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7231 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3063⟩,⟨⟨(R u16 Z783 16),(R (R Z4892 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u78 Z1548 78),(R (R Z5772 u62 62) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2307 45),(R (R Z7507 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,Z5234,Z1071,Z1071⟩,⟨Z1780,Z6496,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7693,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,Z4378,Z333,Z333⟩,⟨(R u26 Z1308 26),Z5445,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z1995 u70 70),(R Z6967 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 Z2819 120)⟩,⟨⟨(R u107 Z558 107),Z4774,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1429 26),Z5653,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2202,Z7276,Z2202,Z2202⟩,(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4936,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5810,Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3524⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨Z1849,(R Z6568 u128 128),Z1849,Z1849⟩,⟨Z2626,(R Z7758 u128 128),Z2626,Z2626⟩⟩,⟨⟨Z353,(R Z4542 u124 124),Z353,Z353⟩,⟨(R u26 Z1324 26),Z5481,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2048,(R (R Z7000 u70 70) u128 128),Z2048,Z2048⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨(R Z616 u80 80),(R (R Z4811 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1472,(R (R Z5691 u62 62) u126 126),Z1472,Z1472⟩,⟨(R u107 Z2230 107),(R (R Z7428 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z968,(R Z4999 u124 124),Z968,Z968⟩,⟨Z1606,(R (R Z5855 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7637 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,Z5007,Z979,Z979⟩,⟨Z1612,(R Z5867 u124 124),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7642 u24 24) u88 88) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨Z1859,Z6694,Z1859,Z1859⟩,⟨Z2652,(R Z7775 u128 128),Z2652,Z2652⟩⟩,⟨⟨Z360,(R Z4580 u124 124),Z360,Z360⟩,⟨(R u26 Z1330 26),Z5489,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2054,(R (R Z7070 u24 24) u88 88),Z2054,Z2054⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4824 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1489,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R (R (R Z7433 u24 24) u88 88) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R (R Z5040 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u16 Z1637 16),Z6227,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2509 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4040 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z5310 u62 62) u124 124) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1889,(R (R Z6821 u24 24) u88 88),Z1889,Z1889⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4686 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5530 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u120 Z2087 120),Z7194,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u43 Z3005 43)⟩,⟨⟨Z724,Z4867,Z724,Z724⟩,⟨Z1514,Z5754,Z1514,Z1514⟩,⟨(R u107 Z2270 107),(R Z7467 u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z5210,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,(R (R Z6404 u24 24) u88 88),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7680 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨Z1254,(R (R Z5388 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1964,(R Z6933 u70 70),Z1964,Z1964⟩,(R u120 Z2773 120)⟩,⟨⟨(R u43 Z519 43),Z4741,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1417 26),Z5559,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2175,Z7240,Z2175,Z2175⟩,Z3071⟩,⟨⟨(R u16 Z794 16),(R (R Z4903 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1573,(R Z5780 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z7521 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨Z1090,(R (R Z5256 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u107 Z1815 107),Z6520,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z7710,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,Z4394,Z341,Z341⟩,⟨(R u26 Z1313 26),(R Z5451 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2021,(R (R (R Z6974 u24 24) u70 70) u88 88),Z2021,Z2021⟩,Z2828⟩,⟨⟨(R u16 Z582 16),(R Z4781 u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1456,Z5666,Z1456,Z1456⟩,⟨(R u43 Z2211 43),Z7401,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3220⟩,⟨⟨Z922,Z4954,Z922,Z922⟩,⟨Z1589,(R (R Z5826 u62 62) u126 126),Z1589,Z1589⟩,⟨Z2329,Z7579,Z2329,Z2329⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z5014,Z984,Z984⟩,⟨Z1616,Z6001,Z1616,Z1616⟩,⟨Z2456,(R (R Z7646 u24 24) u88 88),Z2456,Z2456⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R Z1143 u88 88),(R Z5282 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,(R (R (R Z6719 u24 24) u70 70) u88 88),Z1867,Z1867⟩,⟨(R u120 Z2661 120),Z7789,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨Z1371,(R (R Z5497 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2062,(R (R Z7109 u24 24) u88 88),Z2062,Z2062⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z659 109),(R (R Z4847 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1494,Z5716,Z1494,Z1494⟩,⟨(R u107 Z2241 107),Z7437,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,(R Z5048 u124 124),Z1017,Z1017⟩,⟨Z1652,Z6306,Z1652,Z1652⟩,⟨(R u113 Z2513 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,Z5353,Z1187,Z1187⟩,⟨(R u109 Z1924 109),(R (R Z6827 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u26 Z469 26),(R (R Z4702 u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1400,(R (R Z5540 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u120 Z2091 120),(R (R Z7203 u24 24) u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u107 Z3041 107)⟩,⟨⟨Z767,(R (R Z4874 u62 62) u126 126),Z767,Z767⟩,⟨Z1518,Z5761,Z1518,Z1518⟩,⟨(R u107 Z2277 107),(R (R Z7489 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1044,Z5217,Z1044,Z1044⟩,⟨Z1768,(R (R Z6458 u24 24) u88 88),Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R (R Z7684 u24 24) u88 88) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z315,Z4258,Z315,Z315⟩,⟨Z1293,(R (R Z5406 u62 62) u126 126),Z1293,Z1293⟩,⟨Z1981,(R Z6942 u70 70),Z1981,Z1981⟩,Z2787⟩,⟨⟨(R u107 Z545 107),(R Z4748 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1422,(R (R Z5570 u62 62) u126 126),Z1422,Z1422⟩,⟨Z2179,Z7249,Z2179,Z2179⟩,Z3076⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4927,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1577,(R Z5793 u124 124),Z1577,Z1577⟩,⟨(R u109 Z2316 109),(R Z7545 u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩⟩,⟨⟨⟨Z164,Z3818,Z164,Z164⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1833,(R Z6530 u128 128),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7725,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z346,(R (R Z4414 u62 62) u126 126),Z346,Z346⟩,⟨(R u26 Z1317 26),(R Z5461 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2032,(R (R (R Z6979 u24 24) u70 70) u88 88),Z2032,Z2032⟩,(R u120 Z2867 120)⟩,⟨⟨Z605,(R (R Z4797 u62 62) u126 126),Z605,Z605⟩,⟨(R (R Z1463 u90 90) u124 124),Z5671,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z7419,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3236⟩,⟨⟨(R Z933 u90 90),Z4960,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1599,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1599,Z1599⟩,⟨(R u109 Z2356 109),(R Z7596 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5021,Z989,Z989⟩,⟨Z1620,(R (R (R Z6056 u24 24) u70 70) u88 88),Z1620,Z1620⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7650 u24 24) u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨(R (R Z1147 u70 70) u88 88),Z5287,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1879,Z6784,Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R Z7814 u128 128),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4618,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1385,(R Z5507 u124 124),Z1385,Z1385⟩,⟨Z2077,(R (R (R Z7117 u24 24) u88 88) u128 128),Z2077,Z2077⟩,(R u26 Z2966 26)⟩,⟨⟨(R u78 Z703 78),(R (R Z4857 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,(R (R Z5730 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u43 Z2245 43),Z7444,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,(R (R Z5056 u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z6320,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z4092,Z263,Z263⟩,⟨Z1191,Z5363,Z1191,Z1191⟩,⟨(R u109 Z1936 109),Z6867,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z489,(R (R (R Z4722 u62 62) u124 124) u126 126),Z489,Z489⟩,⟨Z1409,(R (R Z5549 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u120 Z2095 120),Z7223,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z775 u80 80),(R Z4886 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1530 26),Z5768,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2300 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,Z5224,Z1065,Z1065⟩,⟨Z1775,(R (R (R Z6490 u24 24) u88 88) u128 128),Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7688,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z330,(R (R Z4362 u62 62) u126 126),Z330,Z330⟩,⟨(R Z1304 u90 90),(R (R Z5417 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1992 u70 70),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 Z2816 120)⟩,⟨⟨(R u107 Z554 107),Z4770,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1426 26),Z5580,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2198,Z7263,Z2198,Z2198⟩,(R u45 Z3121 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4932,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,Z5802,Z1581,Z1581⟩,⟨(R u109 Z2321 109),(R (R Z7569 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3835,Z172,Z172⟩,⟨Z1103,Z5267,Z1103,Z1103⟩,⟨Z1841,Z6562,Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z7746,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z350,(R (R Z4508 u62 62) u126 126),Z350,Z350⟩,⟨(R u26 Z1321 26),Z5474,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2044,(R Z6988 u70 70),Z2044,Z2044⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R Z612 u80 80),Z4806,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,Z5682,Z1467,Z1467⟩,⟨(R u107 Z2227 107),(R (R Z7425 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3255⟩,⟨⟨Z959,Z4992,Z959,Z959⟩,⟨Z1603,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1603,Z1603⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7617 u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z5027 u62 62) u126 126),Z997,Z997⟩,⟨Z1624,(R (R Z6122 u24 24) u88 88),Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3984,Z193,Z193⟩,⟨Z1161,(R (R Z5301 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1885,Z6809,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z7848 u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z429,(R (R Z4642 u62 62) u126 126),Z429,Z429⟩,⟨Z1390,Z5523,Z1390,Z1390⟩,⟨(R u120 Z2083 120),(R (R Z7190 u24 24) u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4861,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1506,Z5746,Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z7457,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6348 u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4116 u62 62) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1196 u88 88),(R Z5379 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1955,(R Z6891 u70 70),Z1955,Z1955⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z500,(R (R Z4732 u62 62) u126 126),Z500,Z500⟩,⟨Z1413,Z5553,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7234 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3064⟩,⟨⟨(R u16 Z784 16),(R Z4895 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1553 78),Z5774,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2308 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,Z5247,Z1072,Z1072⟩,⟨Z1781,Z6506,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7695,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨(R u26 Z1309 26),Z5446,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2015,(R (R Z6970 u70 70) u128 128),Z2015,Z2015⟩,(R u120 Z2820 120)⟩,⟨⟨Z559,Z4775,Z559,Z559⟩,⟨Z1432,Z5657,Z1432,Z1432⟩,⟨Z2203,Z7281,Z2203,Z2203⟩,(R u109 Z3150 109)⟩,⟨⟨Z883,Z4942,Z883,Z883⟩,⟨Z1585,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R (R Z7573 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3525⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨Z1850,Z6612,Z1850,Z1850⟩,⟨Z2628,Z7761,Z2628,Z2628⟩⟩,⟨⟨Z354,(R (R Z4546 u62 62) u126 126),Z354,Z354⟩,⟨(R u26 Z1325 26),(R Z5485 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2049,(R Z7005 u70 70),Z2049,Z2049⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨(R Z617 u80 80),Z4814,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1473,(R (R Z5696 u62 62) u126 126),Z1473,Z1473⟩,⟨(R u107 Z2232 107),(R (R Z7429 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z969,(R (R Z5000 u62 62) u126 126),Z969,Z969⟩,⟨Z1607,Z5856,Z1607,Z1607⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7638 u24 24) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5009 u124 124),Z980,Z980⟩,⟨Z1613,(R (R Z5868 u62 62) u126 126),Z1613,Z1613⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7643 u24 24) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1130,Z5277,Z1130,Z1130⟩,⟨Z1862,(R Z6708 u128 128),Z1862,Z1862⟩,⟨(R Z2653 u56 56),Z7780,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4582 u62 62) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1331 26),(R Z5491 u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2056,(R (R Z7083 u24 24) u88 88),Z2056,Z2056⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4825,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1490,(R (R Z5707 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z7434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3283⟩⟩,⟨⟨⟨Z35,Z3686,Z35,Z35⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨(R u16 Z1641 16),(R Z6232 u128 128),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2510 113),(R (R (R Z7659 u24 24) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4042 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1174,(R (R Z5312 u62 62) u126 126),Z1174,Z1174⟩,⟨Z1890,(R (R Z6823 u24 24) u88 88),Z1890,Z1890⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z449 65),(R (R Z4688 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z5531,Z1395,Z1395⟩,⟨Z2088,Z7197,Z2088,Z2088⟩,(R u43 Z3009 43)⟩,⟨⟨(R u16 Z732 16),Z4868,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1515,Z5756,Z1515,Z1515⟩,⟨(R u107 Z2272 107),(R Z7478 u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z5213,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1742,(R (R Z6452 u24 24) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R (R (R Z7681 u24 24) u88 88) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,(R Z4244 u124 124),Z309,Z309⟩,⟨(R u26 Z1255 26),Z5392,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1965,(R (R (R Z6934 u24 24) u70 70) u88 88),Z1965,Z1965⟩,(R u120 Z2776 120)⟩,⟨⟨(R u43 Z522 43),Z4742,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,Z5561,Z1418,Z1418⟩,⟨Z2176,Z7246,Z2176,Z2176⟩,Z3073⟩,⟨⟨(R u16 Z795 16),Z4921,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1574,(R (R Z5781 u62 62) u126 126),Z1574,Z1574⟩,⟨(R u109 Z2313 109),Z7523,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,⟨Z1091,Z5257,Z1091,Z1091⟩,⟨(R u107 Z1818 107),Z6526,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R Z7711 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z4396,Z343,Z343⟩,⟨(R u26 Z1314 26),(R (R Z5452 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2022,(R (R (R Z6975 u24 24) u70 70) u88 88),Z2022,Z2022⟩,Z2831⟩,⟨⟨Z589,(R (R Z4782 u62 62) u126 126),Z589,Z589⟩,⟨(R Z1460 u90 90),Z5667,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z7411 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3232⟩,⟨⟨(R Z930 u90 90),Z4955,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R Z5829 u124 124),Z1590,Z1590⟩,⟨(R u45 Z2330 45),Z7580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5016,Z985,Z985⟩,⟨Z1617,(R Z6034 u70 70),Z1617,Z1617⟩,⟨(R Z2482 u128 128),(R (R Z7647 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z186,Z3882,Z186,Z186⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5283 u62 62) u126 126),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1870,(R Z6722 u70 70),Z1870,Z1870⟩,⟨(R u120 Z2666 120),(R Z7790 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4596,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1381,(R Z5500 u124 124),Z1381,Z1381⟩,⟨Z2064,(R (R Z7110 u24 24) u88 88),Z2064,Z2064⟩,Z2942⟩,⟨⟨(R u109 Z660 109),Z4848,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1496,Z5720,Z1496,Z1496⟩,⟨Z2242,Z7440,Z2242,Z2242⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z5049 u62 62) u126 126),Z1018,Z1018⟩,⟨(R (R Z1672 u80 80) u88 88),Z6308,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R (R Z7666 u24 24) u88 88) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z5358,Z1188,Z1188⟩,⟨(R u109 Z1925 109),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u26 Z475 26),(R (R Z4703 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨(R u120 Z2092 120),Z7213,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z772 u80 80),Z4875,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1519,Z5763,Z1519,Z1519⟩,⟨(R Z2294 u124 124),Z7490,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1045,(R Z5219 u124 124),Z1045,Z1045⟩,⟨Z1769,(R (R Z6464 u24 24) u88 88),Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z4260,Z320,Z320⟩,⟨Z1296,(R (R Z5410 u62 62) u126 126),Z1296,Z1296⟩,⟨Z1983,(R (R Z6945 u70 70) u128 128),Z1983,Z1983⟩,Z2807⟩,⟨⟨(R u107 Z547 107),(R (R Z4749 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,(R (R Z5575 u62 62) u126 126),Z1423,Z1423⟩,⟨Z2195,Z7253,Z2195,Z2195⟩,Z3077⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4928,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,(R (R Z5794 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z7566 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3501⟩⟩,⟨⟨⟨Z165,Z3820,Z165,Z165⟩,⟨Z1100,Z5263,Z1100,Z1100⟩,⟨Z1837,(R Z6532 u128 128),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7729 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,(R (R Z4416 u62 62) u126 126),Z347,Z347⟩,⟨(R u26 Z1318 26),(R (R Z5462 u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2035,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2035,Z2035⟩,(R u120 Z2869 120)⟩,⟨⟨Z606,Z4798,Z606,Z606⟩,⟨(R Z1464 u124 124),Z5675,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),(R Z7422 u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3237⟩,⟨⟨(R Z934 u90 90),(R Z4963 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1600,(R (R Z5837 u62 62) u126 126),Z1600,Z1600⟩,⟨(R u109 Z2357 109),Z7601,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z5023,Z991,Z991⟩,⟨Z1621,(R Z6058 u70 70),Z1621,Z1621⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z7651 u24 24) u88 88) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z190,Z3886,Z190,Z190⟩,⟨Z1148,(R (R Z5290 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1881,(R (R Z6794 u24 24) u88 88),Z1881,Z1881⟩,⟨Z2681,(R Z7817 u128 128),Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4624,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1387,(R (R Z5508 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u120 Z2078 120),Z7131,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u78 Z716 78),Z4858,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1500,Z5738,Z1500,Z1500⟩,⟨(R u43 Z2246 43),Z7449,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨(R (R (R Z1676 u80 80) u88 88) u128 128),Z6342,(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R (R Z1676 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2518 113),(R (R (R Z7672 u24 24) u88 88) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4104,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1192,Z5368,Z1192,Z1192⟩,⟨Z1939,(R Z6877 u128 128),Z1939,Z1939⟩,(R Z2757 u56 56)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,Z5550,Z1410,Z1410⟩,⟨Z2097,(R (R Z7227 u24 24) u88 88),Z2097,Z2097⟩,Z3053⟩,⟨⟨Z776,(R (R Z4887 u62 62) u126 126),Z776,Z776⟩,⟨(R (R Z1543 u14 14) u62 62),Z5769,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2301 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,Z5225,Z1067,Z1067⟩,⟨Z1778,(R (R (R Z6492 u24 24) u88 88) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7691,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,(R (R Z4364 u62 62) u126 126),Z331,Z331⟩,⟨(R Z1305 u90 90),Z5424,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1993 u70 70),(R Z6960 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u107 Z556 107),Z4772,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1427 26),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2200,Z7270,Z2200,Z2200⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4934 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R (R Z5805 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R (R Z7570 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3517⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z1104,Z5268,Z1104,Z1104⟩,⟨Z1843,Z6564,Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z7747 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z351,Z4516,Z351,Z351⟩,⟨(R u26 Z1322 26),(R Z5478 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2046,(R (R Z6991 u70 70) u128 128),Z2046,Z2046⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z613 u80 80),Z4808,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,(R (R Z5685 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R (R Z7426 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z960,Z4994,Z960,Z960⟩,⟨Z1604,(R (R Z5852 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7629 u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,Z5028,Z998,Z998⟩,⟨Z1625,(R (R Z6186 u24 24) u88 88),Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z4012,Z194,Z194⟩,⟨Z1163,(R Z5304 u124 124),Z1163,Z1163⟩,⟨Z1886,(R Z6817 u128 128),Z1886,Z1886⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4644 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨Z2084,Z7191,Z2084,Z2084⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4863,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1507,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z7459,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,Z5203,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6356 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R (R (R Z7677 u24 24) u88 88) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),Z4120,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1197 u88 88),(R (R Z5380 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1956,(R (R (R Z6905 u24 24) u70 70) u88 88),Z1956,Z1956⟩,(R u120 Z2763 120)⟩,⟨⟨(R u78 Z503 78),Z4734,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1414 26),Z5554,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7236 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3065⟩,⟨⟨(R u16 Z785 16),(R (R Z4896 u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u78 Z1559 78),(R Z5776 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2309 45),(R (R Z7510 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z5248,Z1076,Z1076⟩,⟨Z1782,Z6514,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z7696 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z4386,Z335,Z335⟩,⟨(R u26 Z1310 26),Z5447,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2017,(R (R (R Z6971 u24 24) u70 70) u88 88),Z2017,Z2017⟩,(R u120 Z2821 120)⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨Z1444,Z5658,Z1444,Z1444⟩,⟨Z2204,(R Z7289 u128 128),Z2204,Z2204⟩,(R u109 Z3151 109)⟩,⟨⟨(R u26 Z894 26),Z4947,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1586,(R Z5815 u124 124),Z1586,Z1586⟩,⟨(R u109 Z2326 109),(R (R Z7574 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3540⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z1853,Z6624,Z1853,Z1853⟩,⟨Z2648,Z7764,Z2648,Z2648⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4548 u62 62) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1326 26),(R (R Z5486 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2050,(R (R Z7015 u70 70) u128 128),Z2050,Z2050⟩,Z2893⟩,⟨⟨Z618,Z4815,Z618,Z618⟩,⟨Z1477,(R Z5699 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2233 107),(R (R Z7430 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263⟩,⟨⟨Z970,Z5001,Z970,Z970⟩,⟨Z1608,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7639 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5010 u62 62) u126 126),Z982,Z982⟩,⟨Z1614,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1614,Z1614⟩,⟨Z2435,(R (R Z7644 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1139,Z5278,Z1139,Z1139⟩,⟨Z1863,(R Z6710 u128 128),Z1863,Z1863⟩,⟨(R Z2654 u56 56),(R Z7781 u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z366,(R (R Z4584 u62 62) u126 126),Z366,Z366⟩,⟨(R u26 Z1333 26),(R (R Z5492 u62 62) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2058,(R Z7094 u128 128),Z2058,Z2058⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4838,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1492,Z5709,Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z7435,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3288 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R Z5044 u124 124),Z1009,Z1009⟩,⟨(R u16 Z1644 16),(R (R Z6302 u24 24) u88 88),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2511 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4044 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,(R (R Z5325 u62 62) u126 126),Z1185,Z1185⟩,⟨(R u45 Z1892 45),(R (R Z6824 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z455,(R Z4700 u124 124),Z455,Z455⟩,⟨Z1397,Z5532,Z1397,Z1397⟩,⟨(R u120 Z2089 120),Z7200,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u43 Z3018 43)⟩,⟨⟨Z750,Z4869,Z750,Z750⟩,⟨Z1516,(R Z5758 u124 124),Z1516,Z1516⟩,⟨(R u107 Z2273 107),(R Z7485 u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),Z5214,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1754,(R (R Z6454 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z7682 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z310,(R (R Z4246 u62 62) u126 126),Z310,Z310⟩,⟨(R u26 Z1258 26),(R (R Z5395 u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1972,(R Z6935 u70 70),Z1972,Z1972⟩,Z2779⟩,⟨⟨(R u43 Z531 43),Z4743,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1420,(R (R Z5564 u62 62) u126 126),Z1420,Z1420⟩,⟨Z2177,(R Z7247 u128 128),Z2177,Z2177⟩,Z3074⟩,⟨⟨(R u16 Z796 16),Z4922,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1575,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z7529,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨Z1093,Z5258,Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z6527,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7716,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z4402,Z344,Z344⟩,⟨(R u26 Z1315 26),Z5456,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2026,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2026,Z2026⟩,Z2833⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5669 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2213 43),Z7412,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3234⟩,⟨⟨(R Z931 u90 90),Z4957,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(R (R Z5830 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R Z7587 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z5018 u124 124),Z986,Z986⟩,⟨Z1618,(R Z6044 u70 70),Z1618,Z1618⟩,⟨(R Z2483 u80 80),(R (R Z7648 u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z187,Z3883,Z187,Z187⟩,⟨(R (R Z1145 u70 70) u88 88),Z5284,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1875,(R (R Z6736 u24 24) u88 88),Z1875,Z1875⟩,⟨(R u120 Z2667 120),(R Z7796 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4614 u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1382,(R (R Z5501 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2067,(R (R Z7114 u24 24) u88 88),Z2067,Z2067⟩,Z2946⟩,⟨⟨(R u109 Z663 109),Z4849,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,(R (R Z5723 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u43 Z2243 43),Z7442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z5050,Z1019,Z1019⟩,⟨(R (R Z1673 u88 88) u128 128),Z6310,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4068,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1189,(R Z5360 u124 124),Z1189,Z1189⟩,⟨(R u109 Z1930 109),Z6837,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731⟩,⟨⟨(R u26 Z479 26),(R (R Z4704 u62 62) u126 126),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1407,Z5544,Z1407,Z1407⟩,⟨Z2093,(R Z7214 u128 128),Z2093,Z2093⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z773 u80 80),Z4876,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1520 26),(R Z5765 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2297 45),(R (R Z7501 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R (R Z5220 u62 62) u126 126),Z1046,Z1046⟩,⟨Z1771,(R (R Z6476 u24 24) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R (R Z7686 u24 24) u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,(R (R Z4308 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1301 u90 90),Z5411,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1986,(R (R (R Z6947 u24 24) u70 70) u88 88),Z1986,Z1986⟩,(R Z2809 u56 56)⟩,⟨⟨(R u107 Z548 107),Z4768,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1424 26),(R Z5578 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2196,Z7255,Z2196,Z2196⟩,Z3078⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4929,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,Z5797,Z1579,Z1579⟩,⟨(R u109 Z2319 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩⟩,⟨⟨⟨Z166,Z3825,Z166,Z166⟩,⟨Z1101,(R Z5265 u124 124),Z1101,Z1101⟩,⟨Z1838,Z6540,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z7732 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,Z4496,Z348,Z348⟩,⟨(R u26 Z1319 26),(R (R Z5471 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2038,(R (R (R (R Z6981 u24 24) u70 70) u88 88) u128 128),Z2038,Z2038⟩,(R u120 Z2872 120)⟩,⟨⟨Z607,Z4799,Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5677 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R (R Z7423 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3250⟩,⟨⟨Z936,(R (R Z4964 u62 62) u126 126),Z936,Z936⟩,⟨Z1601,(R Z5844 u124 124),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7604 u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1622,(R Z6094 u70 70),Z1622,Z1622⟩,⟨(R u49 Z2490 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z191,Z3892,Z191,Z191⟩,⟨Z1159,(R (R Z5296 u62 62) u126 126),Z1159,Z1159⟩,⟨Z1882,Z6797,Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z7832 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4628,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2079,Z7133,Z2079,Z2079⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4859,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1501,(R (R Z5741 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2247 43),Z7451,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z5198,Z1029,Z1029⟩,⟨(R (R (R Z1677 u80 80) u88 88) u128 128),Z6344,(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z1677 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4112 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1193,(R (R Z5371 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1943,(R Z6883 u128 128),Z1943,Z1943⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨(R u78 Z496 78),(R Z4728 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,Z5551,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7228 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3059⟩,⟨⟨(R u16 Z782 16),Z4889,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1547,(R Z5771 u124 124),Z1547,Z1547⟩,⟨(R u45 Z2306 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z5233 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1779,Z6494,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7692,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,Z4376,Z332,Z332⟩,⟨Z1306,(R (R Z5429 u62 62) u126 126),Z1306,Z1306⟩,⟨(R Z1994 u70 70),(R Z6962 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 Z2818 120)⟩,⟨⟨(R u107 Z557 107),Z4773,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1428 26),(R (R Z5586 u62 62) u126 126),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2201,(R Z7271 u128 128),Z2201,Z2201⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,(R (R Z5809 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u109 Z2323 109),(R (R Z7571 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩⟩,⟨⟨⟨Z174,Z3858,Z174,Z174⟩,⟨Z1105,Z5269,Z1105,Z1105⟩,⟨Z1847,(R Z6566 u128 128),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7752,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z352,Z4536,Z352,Z352⟩,⟨(R u26 Z1323 26),(R (R Z5479 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2047,(R Z6999 u70 70),Z2047,Z2047⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R Z614 u80 80),(R Z4810 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1471,Z5688,Z1471,Z1471⟩,⟨(R u107 Z2229 107),(R (R Z7427 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3260 u128 128)⟩,⟨⟨Z967,Z4997,Z967,Z967⟩,⟨Z1605,(R Z5854 u124 124),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7633 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R (R Z5034 u62 62) u126 126),Z999,Z999⟩,⟨(R u16 Z1628 16),Z6206,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,(R (R Z5305 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1887,(R (R Z6819 u24 24) u88 88),Z1887,Z1887⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z437 65),(R (R Z4666 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨(R u120 Z2085 120),Z7192,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4865 u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1510,(R (R Z5752 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u43 Z2252 43),(R Z7460 u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3357⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3756,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1036 u88 88),(R (R Z5206 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6400 u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7678 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4216,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1198 u88 88),Z5381,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1959,(R Z6907 u70 70),Z1959,Z1959⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z509 u90 90),Z4735,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1415 26),(R Z5556 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7237 u24 24) u88 88) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3067⟩,⟨⟨(R u16 Z786 16),Z4897,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5777 u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2310 45),(R (R (R Z7511 u24 24) u88 88) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1084,Z5252,Z1084,Z1084⟩,⟨(R u43 Z1789 43),Z6516,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z7703,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z336,Z4388,Z336,Z336⟩,⟨(R u26 Z1311 26),Z5448,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2018,(R (R (R Z6972 u24 24) u70 70) u88 88),Z2018,Z2018⟩,(R u120 Z2822 120)⟩,⟨⟨(R u16 Z566 16),Z4778,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1445,(R (R Z5661 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2205,(R Z7292 u128 128),Z2205,Z2205⟩,(R Z3153 u126 126)⟩,⟨⟨Z906,(R Z4949 u124 124),Z906,Z906⟩,⟨Z1587,(R (R Z5816 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2327 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3543⟩⟩,⟨⟨⟨Z178,Z3863,Z178,Z178⟩,⟨Z1115,(R Z5274 u124 124),Z1115,Z1115⟩,⟨Z1856,(R Z6628 u128 128),Z1856,Z1856⟩,⟨(R Z2650 u56 56),(R Z7765 u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z357,Z4570,Z357,Z357⟩,⟨(R u26 Z1327 26),Z5487,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2051,(R Z7032 u70 70),Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨(R u45 Z634 45),Z4816,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,(R (R Z5700 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2234 107),(R (R Z7431 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3270⟩,⟨⟨Z971,Z5005,Z971,Z971⟩,⟨Z1610,(R (R Z5862 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30302 ok30302)
