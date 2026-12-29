import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s32356 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33355323) (lf 13494536666172) (lf 3589)) (node (lf 13078081645710) (lf 99868) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048293930) (lf 27690310686) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 8600134121530516) (lf 17623895038035) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 9293625259201028) (lf 199555) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 87595) (lf 6133919832889360) (lf 87595) (lf 87595)) (node (lf 5730834862954798110) (lf 7261198164197422) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 66435797) (lf 8174475453420556) (lf 66435797) (lf 66435797))) (node (node (lf 21378702987) (lf 207155) (lf 21378702987) (lf 21378702987)) (node (lf 6319525391) (lf 6767377047903256) (lf 6319525391) (lf 6319525391)) (node (lf 8036632797480068) (lf 27432884296) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197991) (lf 12251946837012) (lf 61197991) (lf 61197991))) (node (node (lf 11422415381) (lf 220075) (lf 11422415381) (lf 11422415381)) (node (lf 25146254995) (lf 17341499861020) (lf 25146254995) (lf 25146254995)) (node (lf 29715958413) (lf 17620549042212) (lf 29715958413) (lf 29715958413)) (node (lf 16455422287022) (lf 12254362756134) (lf 16455422287022) (lf 16455422287022)))) (node (node (node (lf 75399) (lf 16807942717) (lf 16386402865212) (lf 75399)) (node (lf 85667) (lf 14044992935988) (lf 85667) (lf 85667)) (node (lf 17205014647962) (lf 6556823253969964) (lf 17205014647962) (lf 17205014647962)) (node (lf 108231) (lf 7329775102217224) (lf 108231) (lf 108231))) (node (node (lf 3938827) (lf 206093) (lf 3938827) (lf 3938827)) (node (lf 8245948021818506) (lf 6767788291024912) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 34275686063) (lf 34136980526) (lf 34275686063) (lf 34275686063)) (node (lf 58983) (lf 16236615333900) (lf 58983) (lf 58983))) (node (node (lf 7259957204161670) (lf 198973) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128197295) (lf 8879676339552280) (lf 32128197295) (lf 32128197295)) (node (lf 5912387943877872708) (lf 14523736024072) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28628555) (lf 9020688169994260) (lf 28628555) (lf 28628555))) (node (node (lf 14592727393412) (lf 218023) (lf 14592727393412) (lf 14592727393412)) (node (lf 15717393941) (lf 50364444) (lf 15717393941) (lf 15717393941)) (node (lf 28105873039) (lf 16383600024618) (lf 28105873039) (lf 28105873039)) (node (lf 33870385) (lf 16378081343530) (lf 33870385) (lf 33870385)))) (node (node (node (lf 18106885) (lf 17626208786652) (lf 8389851421921360) (lf 18106885)) (node (lf 13838868007) (lf 17344202864712) (lf 13838868007) (lf 13838868007)) (node (lf 16794286637) (lf 8880503657633836) (lf 16794286637) (lf 16794286637)) (node (lf 56988313) (lf 7331836686534664) (lf 56988313) (lf 56988313))) (node (node (lf 72205) (lf 220445) (lf 72205) (lf 72205)) (node (lf 8200149517) (lf 7190825392963600) (lf 8200149517) (lf 8200149517)) (node (lf 17071665) (lf 34138553396) (lf 17071665) (lf 17071665)) (node (lf 124611) (lf 6204150870201358) (lf 124611) (lf 124611))) (node (node (lf 10884489741) (lf 206149) (lf 10884489741) (lf 10884489741)) (node (lf 8386960790473870) (lf 13765120637980) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 104011) (lf 14525348215822) (lf 104011) (lf 104011)) (node (lf 32823909) (lf 8315216164049956) (lf 32823909) (lf 32823909))) (node (node (lf 78361) (lf 210303) (lf 78361) (lf 78361)) (node (lf 32930876053) (lf 23126890526) (lf 32930876053) (lf 32930876053)) (node (lf 21274129) (lf 17620552712242) (lf 21274129) (lf 21274129)) (node (lf 16807930421) (lf 15966568216624) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 37556871) (lf 34291441343) (lf 37556871) (lf 37556871)) (node (lf 90791) (lf 10877012555792) (lf 90791) (lf 90791)) (node (lf 8740695599) (lf 6556823522405422) (lf 8740695599) (lf 8740695599)) (node (lf 108187) (lf 6203738284902412) (lf 108187) (lf 108187))) (node (node (lf 27560057477) (lf 197931) (lf 27560057477) (lf 27560057477)) (node (lf 16241464267940) (lf 11977602119704) (lf 16241464267940) (lf 16241464267940)) (node (lf 100933) (lf 7472855764734010) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 11289874155540) (lf 61196997) (lf 61196997))) (node (node (lf 7330463521249416) (lf 211285) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25950510737) (lf 17340426115100) (lf 25950510737) (lf 25950510737)) (node (lf 5984022775292528652) (lf 16375128565268) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17349179185324) (lf 15964957603876) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 12803069781130) (lf 26212317208) (lf 12803069781130) (lf 12803069781130)) (node (lf 93877) (lf 24469072926) (lf 93877) (lf 93877)) (node (lf 43603) (lf 34415116348) (lf 43603) (lf 43603)) (node (lf 8883330578753716) (lf 8599304093605936) (lf 8883330578753716) (lf 8883330578753716))))) (node (node (node (node (lf 9735) (lf 66451179) (lf 16793084132412) (lf 9735)) (node (lf 8139281) (lf 42810398) (lf 8139281) (lf 8139281)) (node (lf 5660817893911712794) (lf 6345167264046124) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 45639) (lf 17624968783955) (lf 45639) (lf 45639))) (node (node (lf 40178311) (lf 205711) (lf 40178311) (lf 40178311)) (node (lf 5372023466279846922) (lf 7189451003418640) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954186927) (lf 8880229048160302) (lf 25954186927) (lf 25954186927)) (node (lf 48671) (lf 12113434140684) (lf 48671) (lf 48671))) (node (node (lf 23526186631) (lf 219445) (lf 23526186631) (lf 23526186631)) (node (lf 8468057615) (lf 24199063576) (lf 8468057615) (lf 8468057615)) (node (lf 54366919) (lf 27702369356) (lf 54366919) (lf 54366919)) (node (lf 64868007) (lf 13488899520532) (lf 64868007) (lf 64868007))) (node (node (lf 4974933053048890372) (lf 204131) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32664020627) (lf 47737884) (lf 32664020627) (lf 32664020627)) (node (lf 7754883078391948) (lf 14525354507302) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 29153873) (lf 12117460672554) (lf 29153873) (lf 29153873)))) (node (node (node (lf 99979) (lf 6849983639568037948) (lf 17624163474492) (lf 99979)) (node (lf 10277415978025988) (lf 51211318) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740173341) (lf 8949360573836332) (lf 8740173341) (lf 8740173341)) (node (lf 102039) (lf 8315212405953544) (lf 102039) (lf 102039))) (node (node (lf 19668491) (lf 202005) (lf 19668491) (lf 19668491)) (node (lf 8200149547) (lf 8878850632083472) (lf 8200149547) (lf 8200149547)) (node (lf 34275683999) (lf 6768205439726644) (lf 34275683999) (lf 34275683999)) (node (lf 118501) (lf 8386956077071372) (lf 118501) (lf 118501))) (node (node (lf 2285640201) (lf 197951) (lf 2285640201) (lf 2285640201)) (node (lf 32123999911) (lf 27420301336) (lf 32123999911) (lf 32123999911)) (node (lf 28104298121) (lf 16383591111688) (lf 28104298121) (lf 28104298121)) (node (lf 62773995) (lf 8600949602963476) (lf 62773995) (lf 62773995))) (node (node (lf 14429715) (lf 207221) (lf 14429715) (lf 14429715)) (node (lf 15717386773) (lf 52465692) (lf 15717386773) (lf 15717386773)) (node (lf 32132404879) (lf 28366108720) (lf 32132404879) (lf 32132404879)) (node (lf 12956659812966448) (lf 9020278805920810) (lf 12956659812966448) (lf 12956659812966448)))) (node (node (node (lf 51712645) (lf 17347436095) (lf 9023586199198828) (lf 51712645)) (node (lf 10351222038742022) (lf 55674452) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 16793233949) (lf 28499290156) (lf 16793233949) (lf 16793233949)) (node (lf 42571) (lf 8388192490790920) (lf 42571) (lf 42571))) (node (node (lf 6047406597) (lf 198949) (lf 6047406597) (lf 6047406597)) (node (lf 14645746213) (lf 8950044010512400) (lf 14645746213) (lf 14645746213)) (node (lf 33849905) (lf 25817546806) (lf 33849905) (lf 33849905)) (node (lf 117349) (lf 9019312975142926) (lf 117349) (lf 117349))) (node (node (lf 21258769) (lf 206155) (lf 21258769) (lf 21258769)) (node (lf 8737021457) (lf 41434140) (lf 8737021457) (lf 8737021457)) (node (lf 61709003) (lf 16383592684558) (lf 61709003) (lf 61709003)) (node (lf 16805829165) (lf 6697147352768548) (lf 16805829165) (lf 16805829165))) (node (node (lf 40184457) (lf 217471) (lf 40184457) (lf 40184457)) (node (lf 10911423350197270) (lf 6415534129699870) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 21271057) (lf 27939086396) (lf 21271057) (lf 21271057)) (node (lf 13096641922902068) (lf 17615841949744) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 39657095) (lf 17626476174526) (lf 39657095) (lf 39657095)) (node (lf 61165193) (lf 12801165244432) (lf 61165193) (lf 61165193)) (node (lf 17062723119) (lf 7471617203530798) (lf 17062723119) (lf 17062723119)) (node (lf 17209452237978) (lf 7329638200133644) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 14041896524426) (lf 207147) (lf 14041896524426) (lf 14041896524426)) (node (lf 16241464264844) (lf 14588952197144) (lf 16241464264844) (lf 16241464264844)) (node (lf 5840189336398889988) (lf 28502960186) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245541) (lf 8596276678510612) (lf 62245541) (lf 62245541))) (node (node (lf 13380115) (lf 218453) (lf 13380115) (lf 13380115)) (node (lf 50684561) (lf 12805191785500) (lf 50684561) (lf 50684561)) (node (lf 5984586550283110412) (lf 14522132745252) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 33349199) (lf 17614231336996) (lf 33349199) (lf 33349199))) (node (node (lf 16005653) (lf 39880216) (lf 16005653) (lf 16005653)) (node (lf 93849) (lf 8879264827995166) (lf 93849) (lf 93849)) (node (lf 108179) (lf 14527778299972) (lf 108179) (lf 108179)) (node (lf 33353271) (lf 8390122004863024) (lf 33353271) (lf 33353271))))) (node (node (node (node (lf 34323) (lf 66975419) (lf 16244131530812) (lf 34323)) (node (lf 17054233) (lf 14041901471788) (lf 17054233) (lf 17054233)) (node (lf 25684694683) (lf 23398997036) (lf 25684694683) (lf 25684694683)) (node (lf 61011) (lf 7328125834763272) (lf 61011) (lf 61011))) (node (node (lf 40178309) (lf 220075) (lf 40178309) (lf 40178309)) (node (lf 23533541003) (lf 8948669620967440) (lf 23533541003) (lf 23533541003)) (node (lf 25954184863) (lf 8950872670771246) (lf 25954184863) (lf 25954184863)) (node (lf 34417520848) (lf 8385994004389900) (lf 34417520848) (lf 34417520848))) (node (node (lf 27829019279) (lf 219447) (lf 27829019279) (lf 27829019279)) (node (lf 23802500775) (lf 8878989144779800) (lf 23802500775) (lf 23802500775)) (node (lf 8106588688450694) (lf 28508203086) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577929) (lf 16375128553492) (lf 27577929) (lf 27577929))) (node (node (lf 24333593221) (lf 209257) (lf 24333593221) (lf 24333593221)) (node (lf 8527424074368146) (lf 14593515615260) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8318658068973708) (lf 14523476500522) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 29151793) (lf 8315629286219818) (lf 29151793) (lf 29151793)))) (node (node (node (lf 68101) (lf 34560407277) (lf 8389849006002238) (lf 68101)) (node (lf 5263726381305709572) (lf 51213370) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16793237045) (lf 25009615916) (lf 16793237045) (lf 16793237045)) (node (lf 23374409) (lf 7330599735944200) (lf 23374409) (lf 23374409))) (node (node (lf 44898955) (lf 213273) (lf 44898955) (lf 44898955)) (node (lf 6051088909) (lf 8878988071037968) (lf 6051088909) (lf 6051088909)) (node (lf 8950050334534814) (lf 7472305203609652) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 117411) (lf 8319473550413836) (lf 117411) (lf 117411))) (node (node (lf 6581132809) (lf 211265) (lf 6581132809) (lf 6581132809)) (node (lf 25681546895) (lf 28494047256) (lf 25681546895) (lf 25681546895)) (node (lf 31325522569) (lf 14523468636172) (lf 31325522569) (lf 31325522569)) (node (lf 65920747) (lf 9023986704902164) (lf 65920747) (lf 65920747))) (node (node (lf 41759383) (lf 201607) (lf 41759383) (lf 41759383)) (node (lf 47539877) (lf 17482429013020) (lf 47539877) (lf 47539877)) (node (lf 16383207117966) (lf 23915690034) (lf 16383207117966) (lf 16383207117966)) (node (lf 64875251) (lf 8390121199556650) (lf 64875251) (lf 64875251)))) (node (node (node (lf 43330181) (lf 6886012573489609790) (lf 43330181) (lf 43330181)) (node (lf 60645031) (lf 66668158) (lf 60645031) (lf 60645031)) (node (lf 5696917197384341532) (lf 8954170937243692) (lf 5696917197384341532) (lf 5696917197384341532)) (node (lf 63003) (lf 5991120222297100) (lf 63003) (lf 63003))) (node (node (lf 4830535840238408708) (lf 207141) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31856089771) (lf 27686640656) (lf 31856089771) (lf 31856089771)) (node (lf 34544647857) (lf 27696602166) (lf 34544647857) (lf 34544647857)) (node (lf 27576869) (lf 16786641680398) (lf 27576869) (lf 27576869))) (node (node (lf 23794622089) (lf 216397) (lf 23794622089) (lf 23794622089)) (node (lf 12868113) (lf 12530044393500) (lf 12868113) (lf 12868113)) (node (lf 105037) (lf 14522128550932) (lf 105037) (lf 105037)) (node (lf 31871310509) (lf 8597103459721252) (lf 31871310509) (lf 31871310509))) (node (node (lf 8141339) (lf 26210220048) (lf 8141339) (lf 8141339)) (node (lf 50163379) (lf 6415946446563358) (lf 50163379) (lf 50163379)) (node (lf 54894281) (lf 31703737916) (lf 54894281) (lf 54894281)) (node (lf 34021427925) (lf 8386960908909616) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 52252295) (lf 17347443265) (lf 52252295) (lf 52252295)) (node (lf 84617) (lf 37763088) (lf 84617) (lf 84617)) (node (lf 17062196791) (lf 7049679613228078) (lf 17062196791) (lf 17062196791)) (node (lf 24422941) (lf 8596275604768780) (lf 24422941) (lf 24422941))) (node (node (lf 6316368399) (lf 198961) (lf 6316368399) (lf 6316368399)) (node (lf 6589011471) (lf 21246262296) (lf 6589011471) (lf 6589011471)) (node (lf 30791799493) (lf 7261750335934528) (lf 30791799493) (lf 30791799493)) (node (lf 8601235784829092) (lf 9018626585676820) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 47001235) (lf 214359) (lf 47001235) (lf 47001235)) (node (lf 15449483827) (lf 14591904996380) (lf 15449483827) (lf 15449483827)) (node (lf 27567950477) (lf 28362962980) (lf 27567950477) (lf 27567950477)) (node (lf 17074789935) (lf 8317827504185380) (lf 17074789935) (lf 17074789935))) (node (node (lf 81439) (lf 23128201244) (lf 81439) (lf 81439)) (node (lf 98969) (lf 7261196016713758) (lf 98969) (lf 98969)) (node (lf 6128138514200037396) (lf 16246171031632) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973415) (lf 13080607619122) (lf 66973415) (lf 66973415))))) (node (node (node (node (lf 75397) (lf 129661) (lf 16383181627452) (lf 75397)) (node (lf 20003) (lf 12392877287470) (lf 20003) (lf 20003)) (node (lf 13081846043802) (lf 6767792049121324) (lf 13081846043802) (lf 13081846043802)) (node (lf 111315) (lf 6203737748031496) (lf 111315) (lf 111315))) (node (node (lf 52765321) (lf 208137) (lf 52765321) (lf 52765321)) (node (lf 31590276779) (lf 6767375974161424) (lf 31590276779) (lf 31590276779)) (node (lf 25684700847) (lf 28499814446) (lf 25684700847) (lf 25684700847)) (node (lf 67219664) (lf 13075507345420) (lf 67219664) (lf 67219664))) (node (node (lf 27824823943) (lf 215355) (lf 27824823943) (lf 27824823943)) (node (lf 25682075303) (lf 7190826466705432) (lf 25682075303) (lf 25682075303)) (node (lf 14114132549) (lf 33878505556) (lf 14114132549) (lf 14114132549)) (node (lf 61197001) (lf 9020275853130772) (lf 61197001) (lf 61197001))) (node (node (lf 12389946041476) (lf 205711) (lf 12389946041476) (lf 12389946041476)) (node (lf 8201201173) (lf 13769684058140) (lf 8201201173) (lf 8201201173)) (node (lf 6020121941324106766) (lf 14526160865322) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 28627537) (lf 13079533877290) (lf 28627537) (lf 28627537)))) (node (node (node (lf 5511685) (lf 34021432029) (lf 8319481066606660) (lf 5511685)) (node (lf 47532677) (lf 51216448) (lf 47532677) (lf 47532677)) (node (lf 8740170285) (lf 25814925356) (lf 8740170285) (lf 8740170285)) (node (lf 56994505) (lf 16236078462984) (lf 56994505) (lf 56994505))) (node (node (lf 53288587) (lf 211229) (lf 53288587) (lf 53288587)) (node (lf 14641550861) (lf 25002275856) (lf 14641550861) (lf 14641550861)) (node (lf 98881) (lf 27427641396) (lf 98881) (lf 98881)) (node (lf 118435) (lf 8384070127462414) (lf 118435) (lf 118435))) (node (node (lf 6581131785) (lf 222127) (lf 6581131785) (lf 6581131785)) (node (lf 6697148857535630) (lf 8954168252889112) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 8177095005538440) (lf 14522126978062) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61707947) (lf 11704338502692) (lf 61707947) (lf 61707947))) (node (node (lf 48049811) (lf 215421) (lf 48049811) (lf 48049811)) (node (lf 32930883237) (lf 6133921711937566) (lf 32930883237) (lf 32930883237)) (node (lf 10892384841) (lf 15971285258290) (lf 10892384841) (lf 10892384841)) (node (lf 65922739) (lf 12255704933424) (lf 65922739) (lf 65922739)))) (node (node (node (lf 69127) (lf 34560931519) (lf 69127) (lf 69127)) (node (lf 8104935922943110) (lf 6765864145661968) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740697655) (lf 7260373530470446) (lf 8740697655) (lf 8740697655)) (node (lf 128733) (lf 6695219986180108) (lf 128733) (lf 128733))) (node (node (lf 27560057483) (lf 202023) (lf 27560057483) (lf 27560057483)) (node (lf 23801973389) (lf 34129116176) (lf 23801973389) (lf 23801973389)) (node (lf 38467) (lf 7472306008916026) (lf 38467) (lf 38467)) (node (lf 30722597) (lf 9023436143777806) (lf 30722597) (lf 30722597))) (node (node (lf 28089588361) (lf 215375) (lf 28089588361) (lf 28089588361)) (node (lf 25950510765) (lf 14041878648860) (lf 25950510765) (lf 25950510765)) (node (lf 10891856397) (lf 14525349788692) (lf 10891856397) (lf 10891856397)) (node (lf 34019318445) (lf 8597240898675748) (lf 34019318445) (lf 34019318445))) (node (node (lf 41760395) (lf 42803216) (lf 41760395) (lf 41760395)) (node (lf 64847543) (lf 7260371382986782) (lf 64847543) (lf 64847543)) (node (lf 28105347729) (lf 32779576892) (lf 28105347729) (lf 28105347729)) (node (lf 17350255036628) (lf 9020691928090672) (lf 17350255036628) (lf 17350255036628)))) (node (node (node (lf 9290325648739332) (lf 34560932545) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 119473) (lf 6766276462525456) (lf 119473) (lf 119473)) (node (lf 8470158879) (lf 25010140206) (lf 8470158879) (lf 8470158879)) (node (lf 113365) (lf 6274519346467852) (lf 113365) (lf 113365))) (node (node (lf 4865508142411944966) (lf 197939) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14911036967) (lf 23125317656) (lf 14911036967) (lf 14911036967)) (node (lf 8036632798268098) (lf 27699223616) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29150759) (lf 9018901463585812) (lf 29150759) (lf 29150759))) (node (node (lf 11422411283) (lf 210267) (lf 11422411283) (lf 11422411283)) (node (lf 5516420680164066322) (lf 12805997094940) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31867642573) (lf 15971281588260) (lf 31867642573) (lf 31867642573)) (node (lf 34288291503) (lf 8601226628356132) (lf 34288291503) (lf 34288291503))) (node (node (lf 21381065870) (lf 26894700572) (lf 21381065870) (lf 21381065870)) (node (lf 8471737899) (lf 8950045889560606) (lf 8471737899) (lf 8471737899)) (node (lf 29718055573) (lf 16386429344872) (lf 29718055573) (lf 29718055573)) (node (lf 33356411) (lf 16791473518642) (lf 33356411) (lf 33356411)))))) (node (node (node (node (node (lf 5637) (lf 32298555) (lf 14319173532732) (lf 5637)) (node (lf 8141337) (lf 33874049052) (lf 8141337) (lf 8141337)) (node (lf 5660817894048293914) (lf 28495620126) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8599858840176788) (lf 17623916806252) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 20573393543) (lf 199939) (lf 20573393543) (lf 20573393543)) (node (lf 7931189803) (lf 6345026066995216) (lf 7931189803) (lf 7931189803)) (node (lf 5733016363415923758) (lf 25815449646) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 66435789) (lf 8315212942824460) (lf 66435789) (lf 66435789))) (node (node (lf 23526186635) (lf 211253) (lf 23526186635) (lf 23526186635)) (node (lf 14910510631) (lf 23393754136) (lf 14910510631) (lf 14910510631)) (node (lf 101959) (lf 28506630216) (lf 101959) (lf 101959)) (node (lf 64872167) (lf 7330601346556948) (lf 64872167) (lf 64872167))) (node (node (lf 11422411269) (lf 197987) (lf 11422411269) (lf 11422411269)) (node (lf 32664021683) (lf 17478939338780) (lf 32664021683) (lf 32664021683)) (node (lf 31863442061) (lf 14522670142502) (lf 31863442061) (lf 31863442061)) (node (lf 17486886575278) (lf 16240104994854) (lf 17486886575278) (lf 17486886575278)))) (node (node (node (lf 99975) (lf 6849983639570143324) (lf 16386939738172) (lf 99975)) (node (lf 87715) (lf 47269428) (lf 87715) (lf 87715)) (node (lf 8809174868251802) (lf 7190141956287532) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 126675) (lf 6204150064894984) (lf 126675) (lf 126675))) (node (node (lf 11278859) (lf 197903) (lf 11278859) (lf 11278859)) (node (lf 8245948290253962) (lf 7190000759236624) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34275686047) (lf 8954171205679150) (lf 34275686047) (lf 34275686047)) (node (lf 58987) (lf 16374054811660) (lf 58987) (lf 58987))) (node (node (lf 7259959083474570) (lf 203069) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32124526223) (lf 8950045084254232) (lf 32124526223) (lf 32124526223)) (node (lf 5911824443228325896) (lf 28355622920) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28628523) (lf 8177087867297812) (lf 28628523) (lf 28628523))) (node (node (lf 14592728181380) (lf 219505) (lf 14592728181380) (lf 14592728181380)) (node (lf 8201194005) (lf 17343110479900) (lf 8201194005) (lf 8201194005)) (node (lf 28105870991) (lf 16795916888106) (lf 28105870991) (lf 28105870991)) (node (lf 27566641) (lf 16790399776810) (lf 27566641) (lf 27566641)))) (node (node (node (lf 37032581) (lf 17419646130396) (lf 8390126299830352) (lf 37032581)) (node (lf 10347922430116870) (lf 53577292) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 16794286621) (lf 8950872402335788) (lf 16794286621) (lf 16794286621)) (node (lf 48733) (lf 8598474091169800) (lf 48733) (lf 48733))) (node (node (lf 6047408653) (lf 213279) (lf 6047408653) (lf 6047408653)) (node (lf 14645748269) (lf 7261194137665552) (lf 14645748269) (lf 14645748269)) (node (lf 17070641) (lf 6768205708162102) (lf 17070641) (lf 17070641)) (node (lf 124579) (lf 11701385712654) (lf 124579) (lf 124579))) (node (node (lf 12853769) (lf 209221) (lf 12853769) (lf 12853769)) (node (lf 90673) (lf 14039999593500) (lf 90673) (lf 90673)) (node (lf 20748875) (lf 14526153525262) (lf 20748875) (lf 20748875)) (node (lf 32823885) (lf 8385584908751908) (lf 32823885) (lf 32823885))) (node (node (lf 6564361) (lf 211867) (lf 6564361) (lf 6564361)) (node (lf 16791892478100) (lf 8878302755313694) (lf 16791892478100) (lf 16791892478100)) (node (lf 21273161) (lf 25523158076) (lf 21273161) (lf 21273161)) (node (lf 15729994293) (lf 16241447172144) (lf 15729994293) (lf 15729994293)))) (node (node (node (lf 39654023) (lf 17626477227246) (lf 39654023) (lf 39654023)) (node (lf 61170343) (lf 11839088900112) (lf 61170343) (lf 61170343)) (node (lf 8740695583) (lf 6767929756511278) (lf 8740695583) (lf 8740695583)) (node (lf 128715) (lf 6274107029604364) (lf 128715) (lf 128715))) (node (node (lf 11839114384516) (lf 199979) (lf 11839114384516) (lf 11839114384516)) (node (lf 8315629705185420) (lf 13214557419544) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 11428729413) (lf 26892341306) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 7329639273875476) (lf 61196965) (lf 61196965))) (node (node (lf 14317311564936) (lf 212309) (lf 14317311564936) (lf 14317311564936)) (node (lf 50684589) (lf 17477865592860) (lf 50684589) (lf 50684589)) (node (lf 5984585725245949964) (lf 16383594257428) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 8882779749193900) (lf 16239836559396) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 3899402765) (lf 13216056901656) (lf 3899402765) (lf 3899402765)) (node (lf 48065177) (lf 8949358694788126) (lf 48065177) (lf 48065177)) (node (lf 109267) (lf 14527776727102) (lf 109267) (lf 109267)) (node (lf 17350251358388) (lf 9021516561817648) (lf 17350251358388) (lf 17350251358388))))) (node (node (node (node (lf 34311) (lf 66451131) (lf 17617720998972) (lf 34311)) (node (lf 17055257) (lf 51199006) (lf 17055257) (lf 17055257)) (node (lf 25684698795) (lf 6556273498151980) (lf 25684698795) (lf 25684698795)) (node (lf 61017) (lf 9638996088840) (lf 61017) (lf 61017))) (node (node (lf 20573393541) (lf 206083) (lf 20573393541) (lf 20573393541)) (node (lf 5372024290913567754) (lf 7259819748120592) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954186911) (lf 8950597792862254) (lf 25954186911) (lf 25954186911)) (node (lf 67484377) (lf 7330462833860620) (lf 67484377) (lf 67484377))) (node (node (lf 27821153927) (lf 210231) (lf 27821153927) (lf 27821153927)) (node (lf 14914706983) (lf 8949220450527256) (lf 14914706983) (lf 14914706983)) (node (lf 52792967) (lf 28507678796) (lf 52792967) (lf 52792967)) (node (lf 60657319) (lf 14313536387092) (lf 60657319) (lf 60657319))) (node (node (lf 4974933053049678340) (lf 207203) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 6556824359486610) (lf 17479207775260) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8317833031813260) (lf 16246160021542) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29153841) (lf 6697148158074922) (lf 29153841) (lf 29153841)))) (node (node (node (lf 83603) (lf 6849877879488034876) (lf 17624968783932) (lf 83603)) (node (lf 10280715588487714) (lf 13219146793018) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 16794286651) (lf 7190416834196524) (lf 16794286651) (lf 16794286651)) (node (lf 126615) (lf 12112897269768) (lf 126615) (lf 126615))) (node (node (lf 19682827) (lf 205077) (lf 19682827) (lf 19682827)) (node (lf 6588487181) (lf 6767925729979408) (lf 6588487181) (lf 6588487181)) (node (lf 34275679903) (lf 25011713076) (lf 34275679903) (lf 34275679903)) (node (lf 120549) (lf 8316999649232908) (lf 120549) (lf 120549))) (node (node (lf 4464141) (lf 201023) (lf 4464141) (lf 4464141)) (node (lf 25681548943) (lf 8880500973279256) (lf 25681548943) (lf 25681548943)) (node (lf 31327621829) (lf 14518905216012) (lf 31327621829) (lf 31327621829)) (node (lf 65919723) (lf 9023162071175188) (lf 65919723) (lf 65919723))) (node (node (lf 14433815) (lf 203659) (lf 14433815) (lf 14433815)) (node (lf 10844766129644580) (lf 53516316) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 32132402831) (lf 16246162642992) (lf 32132402831) (lf 32132402831)) (node (lf 12956659544530992) (lf 9020691122784298) (lf 12956659544530992) (lf 12956659544530992)))) (node (node (node (lf 39131781) (lf 6886012574028586078) (lf 39131781) (lf 39131781)) (node (lf 5299825684776764422) (lf 17345813477460) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16793229853) (lf 8881053413451820) (lf 16793229853) (lf 16793229853)) (node (lf 63059) (lf 8599298724896776) (lf 63059) (lf 63059))) (node (node (lf 10346576397) (lf 199973) (lf 10346576397) (lf 10346576397)) (node (lf 14641547789) (lf 26881331216) (lf 14641547789) (lf 14641547789)) (node (lf 11267803901884464) (lf 8950049110786102) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 28627557) (lf 12251141530638) (lf 28627557) (lf 28627557))) (node (node (lf 19499129481) (lf 211277) (lf 19499129481) (lf 19499129481)) (node (lf 17064495) (lf 17475986537500) (lf 17064495) (lf 17064495)) (node (lf 53843595) (lf 16795909548046) (lf 53843595) (lf 53843595)) (node (lf 6561611424266754092) (lf 7330466055086116) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 56963733) (lf 219519) (lf 56963733) (lf 56963733)) (node (lf 10915272581735462) (lf 6556271619103774) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 28105874121) (lf 28374507580) (lf 28105874121) (lf 28105874121)) (node (lf 6705727163172169780) (lf 6909217270168624) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 43851399) (lf 17557085609150) (lf 43851399) (lf 43851399)) (node (lf 90789) (lf 13213483677712) (lf 90789) (lf 90789)) (node (lf 17062723103) (lf 24473267246) (lf 17062723103) (lf 17062723103)) (node (lf 113245) (lf 8174063136557068) (lf 113245) (lf 113245))) (node (node (lf 14041895736452) (lf 208171) (lf 14041895736452) (lf 14041895736452)) (node (lf 89647) (lf 39860248) (lf 89647) (lf 89647)) (node (lf 5840189336935760900) (lf 33871689786) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 11427313110036) (lf 64342725) (lf 64342725))) (node (node (lf 39660179) (lf 221525) (lf 39660179) (lf 39660179)) (node (lf 13217941772432) (lf 13217510218780) (lf 13217941772432) (lf 13217941772432)) (node (lf 31864494795) (lf 14522669618212) (lf 31864494795) (lf 31864494795)) (node (lf 33349167) (lf 8316590553594916) (lf 33349167) (lf 33349167))) (node (node (lf 16005645) (lf 51195928) (lf 16005645) (lf 16005645)) (node (lf 98997) (lf 8949633572697118) (lf 98997) (lf 98997)) (node (lf 109141) (lf 16246167885892) (lf 109141) (lf 109141)) (node (lf 31247927) (lf 8601228238968880) (lf 31247927) (lf 31247927))))) (node (node (node (node (lf 4650039322884967428) (lf 65922747) (lf 16381571008572) (lf 4650039322884967428)) (node (lf 17054225) (lf 14044990838828) (lf 17054225) (lf 17054225)) (node (lf 33738815147) (lf 8878442073316396) (lf 33738815147) (lf 33738815147)) (node (lf 60999) (lf 10188751906824) (lf 60999) (lf 60999))) (node (node (lf 27017941637) (lf 222127) (lf 27017941637) (lf 27017941637)) (node (lf 25144153739) (lf 6345163505949712) (lf 25144153739) (lf 25144153739)) (node (lf 34276212407) (lf 27694505006) (lf 34276212407) (lf 34276212407)) (node (lf 57782480) (lf 8597100238495756) (lf 57782480) (lf 57782480))) (node (node (lf 23529856651) (lf 220471) (lf 23529856651) (lf 23529856651)) (node (lf 25682075307) (lf 6768201681630232) (lf 25682075307) (lf 25682075307)) (node (lf 102985) (lf 33876932686) (lf 102985) (lf 102985)) (node (lf 27576905) (lf 16787446986772) (lf 27576905) (lf 27576905))) (node (node (lf 28628560517) (lf 199021) (lf 28628560517) (lf 28628560517)) (node (lf 8527424342803602) (lf 48788508) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 106063) (lf 14523744937002) (lf 106063) (lf 106063)) (node (lf 33873457) (lf 9019316733239338) (lf 33873457) (lf 33873457)))) (node (node (node (lf 3412485) (lf 34023009005) (lf 8390123883911230) (lf 3412485)) (node (lf 47536805) (lf 17479754382394) (lf 47536805) (lf 47536805)) (node (lf 8202770973) (lf 8879266707043372) (lf 8202770973) (lf 8202770973)) (node (lf 23374361) (lf 13487288907784) (lf 23374361) (lf 23374361))) (node (node (lf 53287563) (lf 214297) (lf 53287563) (lf 53287563)) (node (lf 14641550885) (lf 6768200607888400) (lf 14641550885) (lf 14641550885)) (node (lf 8950050334530718) (lf 25817022516) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 120551) (lf 8601223407130636) (lf 120551) (lf 120551))) (node (node (lf 10876100105) (lf 213313) (lf 10876100105) (lf 10876100105)) (node (lf 32128196263) (lf 8881050729097240) (lf 32128196263) (lf 32128196263)) (node (lf 31327621769) (lf 28356671500) (lf 31327621769) (lf 31327621769)) (node (lf 62772939) (lf 9018628733160484) (lf 62772939) (lf 62772939))) (node (node (lf 40185479) (lf 211325) (lf 40185479) (lf 40185479)) (node (lf 47539861) (lf 55617564) (lf 47539861) (lf 47539861)) (node (lf 16383207115918) (lf 14525357653042) (lf 16383207115918) (lf 16383207115918)) (node (lf 65923827) (lf 8601227433662506) (lf 65923827) (lf 65923827)))) (node (node (node (lf 51718789) (lf 6885977045520137278) (lf 51718789) (lf 51718789)) (node (lf 48057991) (lf 66684542) (lf 48057991) (lf 48057991)) (node (lf 5696916990821685276) (lf 6415948594047022) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 6237280849675981850) (lf 6202226456402956) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 4830535840239196676) (lf 208165) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 23264578189) (lf 8951006083193872) (lf 23264578189) (lf 23264578189)) (node (lf 67470001) (lf 28501911606) (lf 67470001) (lf 67470001)) (node (lf 28625477) (lf 7331425174977550) (lf 28625477) (lf 28625477))) (node (node (lf 28089589385) (lf 218445) (lf 28089589385) (lf 28089589385)) (node (lf 17064465) (lf 12804923349020) (lf 17064465) (lf 17064465)) (node (lf 10354461197) (lf 14522665423892) (lf 10354461197) (lf 10354461197)) (node (lf 34019330765) (lf 9019315927932964) (lf 34019330765) (lf 34019330765))) (node (node (lf 15481371) (lf 11839094937616) (lf 15481371) (lf 15481371)) (node (lf 48064167) (lf 6556683935967262) (lf 48064167) (lf 48064167)) (node (lf 28105872017) (lf 31730751548) (lf 28105872017) (lf 28105872017)) (node (lf 34021427893) (lf 8598067143015472) (lf 34021427893) (lf 34021427893)))) (node (node (node (lf 6977933276680327) (lf 33881665) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 119461) (lf 6062589015505936) (lf 119461) (lf 119461)) (node (lf 8471207455) (lf 7190417102631982) (lf 8471207455) (lf 8471207455)) (node (lf 32815693) (lf 9018488072980492) (lf 32815693) (lf 32815693))) (node (node (lf 10611335695) (lf 201009) (lf 10611335695) (lf 10611335695)) (node (lf 14911036971) (lf 8877339877325848) (lf 14911036971) (lf 14911036971)) (node (lf 30788651653) (lf 26893914176) (lf 30788651653) (lf 30788651653)) (node (lf 118375) (lf 6204151675507732) (lf 118375) (lf 118375))) (node (node (lf 47003283) (lf 217431) (lf 47003283) (lf 47003283)) (node (lf 15450532403) (lf 45636636) (lf 15450532403) (lf 15450532403)) (node (lf 31863445133) (lf 14525353983012) (lf 31863445133) (lf 31863445133)) (node (lf 34288293583) (lf 8319476771639332) (lf 34288293583) (lf 34288293583))) (node (node (lf 16530959) (lf 25007256604) (lf 16530959) (lf 16530959)) (node (lf 25817606296) (lf 7472302250819614) (lf 25817606296) (lf 25817606296)) (node (lf 6128983214411523092) (lf 16383609986128) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973367) (lf 14317562918962) (lf 66973367) (lf 66973367))))) (node (node (node (node (lf 83589) (lf 17346914925) (lf 16795500060732) (lf 83589)) (node (lf 22051) (lf 13424502794286) (lf 22051) (lf 22051)) (node (lf 17205419664554) (lf 7190004517333036) (lf 17205419664554) (lf 17205419664554)) (node (lf 111303) (lf 11288263542792) (lf 111303) (lf 111303))) (node (node (lf 52769417) (lf 198925) (lf 52769417) (lf 52769417)) (node (lf 6556273527833738) (lf 23391656976) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25684700831) (lf 8881053681887278) (lf 25684700831) (lf 25684700831)) (node (lf 52837) (lf 13487825778700) (lf 52837) (lf 52837))) (node (node (lf 27829026447) (lf 217403) (lf 27829026447) (lf 27829026447)) (node (lf 23802498703) (lf 7261195211407384) (lf 23802498703) (lf 23802498703)) (node (lf 10890807817) (lf 34146942036) (lf 10890807817) (lf 10890807817)) (node (lf 31333140680) (lf 7331838297147412) (lf 31333140680) (lf 31333140680))) (node (node (lf 14588969297028) (lf 211313) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719492147) (lf 14044563013660) (lf 15719492147) (lf 15719492147)) (node (lf 6020685853485732878) (lf 14527771484202) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 28627505) (lf 14316489177130) (lf 28627505) (lf 28627505)))) (node (node (node (lf 9705989) (lf 9024618900871388) (lf 8390124689217604) (lf 9705989)) (node (lf 24338844293) (lf 17343530989632) (lf 24338844293) (lf 24338844293)) (node (lf 8740170269) (lf 26888671276) (lf 8740170269) (lf 8740170269)) (node (lf 56994457) (lf 16785836374024) (lf 56994457) (lf 56994457))) (node (node (lf 44906123) (lf 212253) (lf 44906123) (lf 44906123)) (node (lf 8200149541) (lf 8879262948946960) (lf 8200149541) (lf 8200149541)) (node (lf 8740698673) (lf 27696077876) (lf 8740698673) (lf 8740698673)) (node (lf 124651) (lf 5992632319232014) (lf 124651) (lf 124651))) (node (node (lf 10876099081) (lf 198981) (lf 10876099081) (lf 10876099081)) (node (lf 8386960926004390) (lf 11840967949340) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8177644761352328) (lf 14522663851022) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8812479994762410) (lf 6696735035905060) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41758343) (lf 217469) (lf 41758343) (lf 41758343)) (node (lf 47532693) (lf 6345027946043422) (lf 47532693) (lf 47532693)) (node (lf 21274189) (lf 16246163167282) (lf 21274189) (lf 21274189)) (node (lf 125557) (lf 13080339183664) (lf 125557) (lf 125557)))) (node (node (node (lf 3936775) (lf 34560929519) (lf 3936775) (lf 3936775)) (node (lf 46485157) (lf 7188076613873680) (lf 46485157) (lf 46485157)) (node (lf 8740697647) (lf 7471479764576302) (lf 8740697647) (lf 8740697647)) (node (lf 113307) (lf 8595176093132812) (lf 113307) (lf 113307))) (node (node (lf 23257750149) (lf 204071) (lf 23257750149) (lf 23257750149)) (node (lf 31856089741) (lf 8954167179147280) (lf 31856089741) (lf 31856089741)) (node (lf 101059) (lf 25818595386) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 5992633124538388) (lf 26511909) (lf 26511909))) (node (node (lf 28097979021) (lf 216399) (lf 28097979021) (lf 28097979021)) (node (lf 23802501777) (lf 14179318126620) (lf 23802501777) (lf 23802501777)) (node (lf 14651005453) (lf 14527765717012) (lf 14651005453) (lf 14651005453)) (node (lf 17349179197644) (lf 9019453366887460) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 49102491) (lf 37783056) (lf 49102491) (lf 49102491)) (node (lf 25683650215) (lf 24200636446) (lf 25683650215) (lf 25683650215)) (node (lf 54893201) (lf 32804497468) (lf 54893201) (lf 54893201)) (node (lf 17350255036596) (lf 8177091625394224) (lf 17350255036596) (lf 17350255036596)))) (node (node (node (lf 9293624183622660) (lf 67501761) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 61170313) (lf 21244165136) (lf 61170313) (lf 61170313)) (node (lf 17062194735) (lf 8879266975478830) (lf 17062194735) (lf 17062194735)) (node (lf 113357) (lf 11701117277196) (lf 113357) (lf 113357))) (node (node (lf 4866635141830415366) (lf 199987) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468585999) (lf 8878301950007320) (lf 8468585999) (lf 8468585999)) (node (lf 7473132551373956) (lf 28504533056) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62771943) (lf 12114507882516) (lf 62771943) (lf 62771943))) (node (node (lf 7121154581) (lf 212315) (lf 7121154581) (lf 7121154581)) (node (lf 5516420955041973266) (lf 13218315528220) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 29717011085) (lf 16246159497252) (lf 29717011085) (lf 29717011085)) (node (lf 34288279215) (lf 9023439096567844) (lf 34288279215) (lf 34288279215))) (node (node (lf 25543128214) (lf 17948) (lf 25543128214) (lf 25543128214)) (node (lf 8202774059) (lf 26885001246) (lf 8202774059) (lf 8202774059)) (node (lf 32939281045) (lf 16798746208360) (lf 32939281045) (lf 32939281045)) (node (lf 32831035) (lf 17616110385202) (lf 32831035) (lf 32831035)))))) (node (node (node (node (node (lf 34309) (lf 66976507) (lf 16243326221372) (lf 34309)) (node (lf 8141329) (lf 34142485532) (lf 8141329) (lf 8141329)) (node (lf 5660817894048289818) (lf 33864349726) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8600133718083732) (lf 17624163474515) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 38081159) (lf 201607) (lf 38081159) (lf 38081159)) (node (lf 5370334616419582986) (lf 6415394811697168) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5733016363415919646) (lf 8879679292342318) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 48719) (lf 8385581687526412) (lf 48719) (lf 48719))) (node (node (lf 27821153931) (lf 212277) (lf 27821153931) (lf 27821153931)) (node (lf 14914706987) (lf 8878439388961816) (lf 14914706987) (lf 14914706987)) (node (lf 20746823) (lf 33875359816) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 8597238751192084) (lf 62770887) (lf 62770887))) (node (node (lf 4973805503337735172) (lf 200035) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25146779283) (lf 12806265531420) (lf 25146779283) (lf 25146779283)) (node (lf 31867640461) (lf 14523743888422) (lf 31867640461) (lf 31867640461)) (node (lf 17486885526702) (lf 16377544472614) (lf 17486885526702) (lf 17486885526702)))) (node (node (node (lf 75403) (lf 6849983639570143292) (lf 16799258171452) (lf 75403)) (node (lf 91811) (lf 51210292) (lf 91811) (lf 91811)) (node (lf 8740173365) (lf 24472742956) (lf 8740173365) (lf 8740173365)) (node (lf 108183) (lf 11700580406280) (lf 108183) (lf 108183))) (node (node (lf 19667467) (lf 206095) (lf 19667467) (lf 19667467)) (node (lf 88621) (lf 7260369503938576) (lf 88621) (lf 88621)) (node (lf 25683648159) (lf 6556824327711796) (lf 25683648159) (lf 25683648159)) (node (lf 54851) (lf 16786373244940) (lf 54851) (lf 54851))) (node (node (lf 7259959083474566) (lf 205117) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25681548967) (lf 26883428376) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877872648) (lf 14527762571272) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29152843) (lf 8388194101403668) (lf 29152843) (lf 29152843))) (node (node (lf 8139287) (lf 199029) (lf 8139287) (lf 8139287)) (node (lf 15719492133) (lf 17480549957660) (lf 15719492133) (lf 15719492133)) (node (lf 32132931215) (lf 17620550615082) (lf 32132931215) (lf 32132931215)) (node (lf 33858097) (lf 17615036643370) (lf 33858097) (lf 33858097)))) (node (node (node (lf 39129733) (lf 17626207213788) (lf 9023582441102416) (lf 39129733)) (node (lf 10351222040579618) (lf 17344739735628) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8201198109) (lf 27693980716) (lf 8201198109) (lf 8201198109)) (node (lf 47691) (lf 8177086256685064) (lf 47691) (lf 47691))) (node (node (lf 10342375949) (lf 217375) (lf 10342375949) (lf 10342375949)) (node (lf 14642600461) (lf 25807585296) (lf 14642600461) (lf 14642600461)) (node (lf 17331157553) (lf 25012237366) (lf 17331157553) (lf 17331157553)) (node (lf 100003) (lf 8315213211259918) (lf 100003) (lf 100003))) (node (node (lf 21242377) (lf 213321) (lf 21242377) (lf 21242377)) (node (lf 6589012497) (lf 14177439071260) (lf 6589012497) (lf 6589012497)) (node (lf 5948486421909898250) (lf 15971275821070) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32823853) (lf 9018903611069476) (lf 32823853) (lf 32823853))) (node (node (lf 9857674860046344) (lf 213375) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 93751) (lf 8948671500015646) (lf 93751) (lf 93751)) (node (lf 10891858449) (lf 28369779772) (lf 10891858449) (lf 10891858449)) (node (lf 13097123365570644) (lf 16378886649904) (lf 13097123365570644) (lf 13097123365570644)))) (node (node (node (lf 43848327) (lf 17626477227198) (lf 43848327) (lf 43848327)) (node (lf 85641) (lf 11976528377872) (lf 85641) (lf 85641)) (node (lf 17062723127) (lf 7190142224722990) (lf 17062723127) (lf 17062723127)) (node (lf 104091) (lf 11288800413708) (lf 104091) (lf 104091))) (node (node (lf 14038137640068) (lf 203051) (lf 14038137640068) (lf 14038137640068)) (node (lf 16241464267916) (lf 13764315330584) (lf 16241464267916) (lf 16241464267916)) (node (lf 11427678725) (lf 27429214266) (lf 11427678725) (lf 11427678725)) (node (lf 64346853) (lf 8314801699702804) (lf 64346853) (lf 64346853))) (node (node (lf 14317311563912) (lf 214357) (lf 14317311563912) (lf 14317311563912)) (node (lf 46488209) (lf 12392873352220) (lf 46488209) (lf 46488209)) (node (lf 5984586550283113484) (lf 16795911120916) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17349177612460) (lf 16377276037156) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 8194897421) (lf 39863832) (lf 8194897421) (lf 8194897421)) (node (lf 98999) (lf 6768202486936606) (lf 98999) (lf 98999)) (node (lf 108227) (lf 15971288404030) (lf 108227) (lf 108227)) (node (lf 126583) (lf 8319478382252080) (lf 126583) (lf 126583))))) (node (node (node (node (lf 9739) (lf 66975475) (lf 14319978842172) (lf 9739)) (node (lf 17055249) (lf 17339227109406) (lf 17055249) (lf 17055249)) (node (lf 25684698779) (lf 6767379732257836) (lf 25684698779) (lf 25684698779)) (node (lf 45591) (lf 7327988395808776) (lf 45591) (lf 45591))) (node (node (lf 38081157) (lf 207763) (lf 38081157) (lf 38081157)) (node (lf 5372024291182003210) (lf 23123220496) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212411) (lf 27426068526) (lf 34276212411) (lf 34276212411)) (node (lf 67484369) (lf 8174887770284044) (lf 67484369) (lf 67484369))) (node (node (lf 23529857679) (lf 213303) (lf 23529857679) (lf 23529857679)) (node (lf 14910508559) (lf 6767926803721240) (lf 14910508559) (lf 14910508559)) (node (lf 54365831) (lf 33876408396) (lf 54365831) (lf 54365831)) (node (lf 8671741968485542) (lf 15962810120212) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 24333593235) (lf 209251) (lf 24333593235) (lf 24333593235)) (node (lf 8527424343074466) (lf 13219120837660) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8318658068976780) (lf 16383598976038) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 33873513) (lf 7330466860392490) (lf 33873513) (lf 33873513)))) (node (node (node (lf 99987) (lf 6849983638762731580) (lf 8387375104821310) (lf 99987)) (node (lf 10280714512909316) (lf 48788515) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8202775085) (lf 7260785578898476) (lf 8202775085) (lf 8202775085)) (node (lf 16934037458070) (lf 7330462296989704) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 37558923) (lf 206101) (lf 37558923) (lf 37558923)) (node (lf 14642600491) (lf 7260506942893072) (lf 14642600491) (lf 14642600491)) (node (lf 6768549873409182) (lf 7050092735397940) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124645) (lf 8317824282959884) (lf 124645) (lf 124645))) (node (node (lf 6581132813) (lf 203071) (lf 6581132813) (lf 6581132813)) (node (lf 32128196267) (lf 27688737816) (lf 32128196267) (lf 32128196267)) (node (lf 28104297097) (lf 14521858017292) (lf 28104297097) (lf 28104297097)) (node (lf 62248651) (lf 9023436949084180) (lf 62248651) (lf 62248651))) (node (node (lf 14429703) (lf 215971) (lf 14429703) (lf 14429703)) (node (lf 10844766129644564) (lf 17344721098780) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 16383207118022) (lf 23912544306) (lf 16383207118022) (lf 16383207118022)) (node (lf 124531) (lf 8317828309491754) (lf 124531) (lf 124531)))) (node (node (node (lf 43326085) (lf 6886012574028577854) (lf 43326085) (lf 43326085)) (node (lf 48062119) (lf 66143868) (lf 48062119) (lf 48062119)) (node (lf 5694805928496355356) (lf 33868019756) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 63051) (lf 9021511193108488) (lf 63051) (lf 63051))) (node (node (lf 4829408839209325572) (lf 202021) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14645746189) (lf 27418204176) (lf 14645746189) (lf 14645746189)) (node (lf 50691761) (lf 26891292726) (lf 50691761) (lf 50691761)) (node (lf 30724709) (lf 16236883769358) (lf 30724709) (lf 30724709))) (node (node (lf 23794622093) (lf 212301) (lf 23794622093) (lf 23794622093)) (node (lf 12869137) (lf 11980286482460) (lf 12869137) (lf 12869137)) (node (lf 54367883) (lf 17620543275022) (lf 54367883) (lf 54367883)) (node (lf 34019333837) (lf 8174890991509540) (lf 34019333837) (lf 34019333837))) (node (node (lf 14863981684872) (lf 221567) (lf 14863981684872) (lf 14863981684872)) (node (lf 10915272581735446) (lf 6767377853209630) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 54894285) (lf 31165818428) (lf 54894285) (lf 54894285)) (node (lf 34021435093) (lf 7331429738380336) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 52240007) (lf 131713) (lf 52240007) (lf 52240007)) (node (lf 46484105) (lf 13763241588752) (lf 46484105) (lf 46484105)) (node (lf 8471211567) (lf 8878992097569838) (lf 8471211567) (lf 8471211567)) (node (lf 24422989) (lf 8314800625960972) (lf 24422989) (lf 24422989))) (node (node (lf 14041896524420) (lf 216367) (lf 14041896524420) (lf 14041896524420)) (node (lf 6589011495) (lf 6062590089247768) (lf 6589011495) (lf 6589011495)) (node (lf 28642218693) (lf 34140126266) (lf 28642218693) (lf 28642218693)) (node (lf 64342693) (lf 7329776712829972) (lf 64342693) (lf 64342693))) (node (node (lf 40708755) (lf 210263) (lf 40708755) (lf 40708755)) (node (lf 91699) (lf 14042147085340) (lf 91699) (lf 91699)) (node (lf 28105348749) (lf 14523474927652) (lf 28105348749) (lf 28105348749)) (node (lf 29138479) (lf 9020278000614436) (lf 29138479) (lf 29138479))) (node (node (lf 8194894349) (lf 17343520503832) (lf 8194894349) (lf 8194894349)) (node (lf 50686617) (lf 7050089782607902) (lf 50686617) (lf 50686617)) (node (lf 15725791765) (lf 16383606840388) (lf 15725791765) (lf 15725791765)) (node (lf 66973427) (lf 9023440707180592) (lf 66973427) (lf 66973427))))) (node (node (node (node (lf 69253) (lf 65918651) (lf 15970863194172) (lf 69253)) (node (lf 17052177) (lf 51206188) (lf 17052177) (lf 17052177)) (node (lf 25145726619) (lf 8948810818018348) (lf 25145726619) (lf 25145726619)) (node (lf 60951) (lf 7328538151626760) (lf 60951) (lf 60951))) (node (node (lf 40182409) (lf 198921) (lf 40182409) (lf 40182409)) (node (lf 31590275755) (lf 6415532250651664) (lf 31590275755) (lf 31590275755)) (node (lf 25954180767) (lf 8880641365023790) (lf 25954180767) (lf 25954180767)) (node (lf 67221720) (lf 9019312706707468) (lf 67221720) (lf 67221720))) (node (node (lf 27824823947) (lf 210235) (lf 27824823947) (lf 27824823947)) (node (lf 23802500751) (lf 25004373016) (lf 23802500751) (lf 23802500751)) (node (lf 9816541705) (lf 34145369166) (lf 9816541705) (lf 9816541705)) (node (lf 24753131276360) (lf 17612083853332) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 28635902613) (lf 203117) (lf 28635902613) (lf 28635902613)) (node (lf 92725) (lf 17342305170460) (lf 92725) (lf 92725)) (node (lf 14919441935) (lf 28364535850) (lf 14919441935) (lf 14919441935)) (node (lf 29139505) (lf 12254899627050) (lf 29139505) (lf 29139505)))) (node (node (node (lf 9703941) (lf 34560404205) (lf 9023442586228798) (lf 9703941)) (node (lf 45435525) (lf 14182024780864) (lf 45435525) (lf 45435525)) (node (lf 16793237037) (lf 8949635451745324) (lf 16793237037) (lf 16793237037)) (node (lf 23368217) (lf 14311925774344) (lf 23368217) (lf 23368217))) (node (node (lf 40705675) (lf 218393) (lf 40705675) (lf 40705675)) (node (lf 8199099917) (lf 7190413076100112) (lf 8199099917) (lf 8199099917)) (node (lf 8950050333482142) (lf 8879680097648692) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 124647) (lf 9023435875342348) (lf 124647) (lf 124647))) (node (node (lf 12853775) (lf 219457) (lf 12853775) (lf 12853775)) (node (lf 32123997839) (lf 33862776856) (lf 32123997839) (lf 32123997839)) (node (lf 8177645701663940) (lf 14519711049742) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 6204153822991396) (lf 62772907) (lf 62772907))) (node (node (lf 48050839) (lf 212349) (lf 48050839) (lf 48050839)) (node (lf 64318131) (lf 66123804) (lf 64318131) (lf 64318131)) (node (lf 16383071587470) (lf 14526162962482) (lf 16383071587470) (lf 16383071587470)) (node (lf 64349875) (lf 9023439901874218) (lf 64349875) (lf 64349875)))) (node (node (node (lf 51726981) (lf 34560931575) (lf 51726981) (lf 51726981)) (node (lf 60649127) (lf 10464695169040) (lf 60649127) (lf 60649127)) (node (lf 5696917197382768668) (lf 6556686083450926) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 113363) (lf 9776971914252) (lf 113363) (lf 113363))) (node (node (lf 23257750155) (lf 197927) (lf 23257750155) (lf 23257750155)) (node (lf 31855040165) (lf 28491950096) (lf 31855040165) (lf 31855040165)) (node (lf 34410429616) (lf 33870641206) (lf 34410429616) (lf 34410429616)) (node (lf 28625445) (lf 8386956345506830) (lf 28625445) (lf 28625445))) (node (node (lf 28097979023) (lf 210255) (lf 28097979023) (lf 28097979023)) (node (lf 10700453750265872) (lf 13217241782300) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 14649955853) (lf 14523739169812) (lf 14649955853) (lf 14649955853)) (node (lf 34019330733) (lf 12254094320676) (lf 34019330733) (lf 34019330733))) (node (node (lf 15482395) (lf 13426105548816) (lf 15482395) (lf 15482395)) (node (lf 48064151) (lf 6767790170073118) (lf 48064151) (lf 48064151)) (node (lf 54894225) (lf 31972697660) (lf 54894225) (lf 54894225)) (node (lf 34021419701) (lf 9020279611227184) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 70153) (lf 33880641) (lf 70153) (lf 70153)) (node (lf 61164169) (lf 6344063994313744) (lf 61164169) (lf 61164169)) (node (lf 17062196783) (lf 7260785847333934) (lf 17062196783) (lf 17062196783)) (node (lf 24418845) (lf 11426239368204) (lf 24418845) (lf 24418845))) (node (node (lf 10615529999) (lf 203057) (lf 10615529999) (lf 10615529999)) (node (lf 8468586023) (lf 6133920906631192) (lf 8468586023) (lf 8468586023)) (node (lf 30791801541) (lf 27430787136) (lf 30791801541) (lf 30791801541)) (node (lf 29151847) (lf 11702191019028) (lf 29151847) (lf 29151847))) (node (node (lf 7400970914441363) (lf 218455) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5514450355327091730) (lf 17340694551580) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31864494789) (lf 14526159292452) (lf 31864494789) (lf 31864494789)) (node (lf 34288293551) (lf 9023164218658852) (lf 34288293551) (lf 34288293551))) (node (node (lf 5155429569463331854) (lf 25812566044) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 95803) (lf 25811255326) (lf 95803) (lf 95803)) (node (lf 6128983214008076308) (lf 16795926849616) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 17487962426550) (lf 16241715607602) (lf 17487962426550) (lf 17487962426550))))) (node (node (node (node (lf 99973) (lf 17346914877) (lf 17620136927292) (lf 99973)) (node (lf 26147) (lf 12805219316782) (lf 26147) (lf 26147)) (node (lf 17205419664538) (lf 24204306476) (lf 17205419664538) (lf 17205419664538)) (node (lf 126681) (lf 7329637663262728) (lf 126681) (lf 126681))) (node (node (lf 7047339141565572) (lf 203021) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245948290520738) (lf 8878438315219984) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275686071) (lf 8951422426589230) (lf 34275686071) (lf 34275686071)) (node (lf 54885) (lf 14312462645260) (lf 54885) (lf 54885))) (node (node (lf 6132957785691270) (lf 219451) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32124526247) (lf 7472301445513240) (lf 32124526247) (lf 32124526247)) (node (lf 14112033289) (lf 34157427836) (lf 14112033289) (lf 14112033289)) (node (lf 120427) (lf 8387369467676692) (lf 120427) (lf 120427))) (node (node (lf 14592728181394) (lf 213361) (lf 14592728181394) (lf 14592728181394)) (node (lf 7126927893) (lf 14182002491420) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485730830) (lf 15971283161130) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33872433) (lf 15965762910250) (lf 33872433) (lf 33872433)))) (node (node (node (lf 9710085) (lf 17626208790764) (lf 9023443391535172) (lf 9710085)) (node (lf 30783396517) (lf 17480559688768) (lf 30783396517) (lf 30783396517)) (node (lf 16794286645) (lf 7262022529488940) (lf 16794286645) (lf 16794286645)) (node (lf 111305) (lf 7331424369671176) (lf 111305) (lf 111305))) (node (node (lf 53302923) (lf 217373) (lf 53302923) (lf 53302923)) (node (lf 6588484109) (lf 8949631693648912) (lf 6588484109) (lf 6588484109)) (node (lf 17071677) (lf 28501387316) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 11289068849166) (lf 120515) (lf 120515))) (node (node (lf 12853773) (lf 200005) (lf 12853773) (lf 12853773)) (node (lf 8386960926004366) (lf 11978407427100) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8177645701663880) (lf 14523737596942) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 7330053738222628) (lf 121453) (lf 121453))) (node (node (lf 48053911) (lf 219517) (lf 48053911) (lf 48053911)) (node (lf 64318117) (lf 7189452882466846) (lf 64318117) (lf 64318117)) (node (lf 21274185) (lf 16383602121778) (lf 21274185) (lf 21274185)) (node (lf 15733664309) (lf 13492657616944) (lf 15733664309) (lf 15733664309)))) (node (node (node (lf 10228231) (lf 34560929471) (lf 10228231) (lf 10228231)) (node (lf 85669) (lf 20438855696) (lf 85669) (lf 85669)) (node (lf 8740697631) (lf 24204830766) (lf 8740697631) (lf 8740697631)) (node (lf 108235) (lf 9017388561344524) (lf 108235) (lf 108235))) (node (node (lf 27552717445) (lf 207143) (lf 27552717445) (lf 27552717445)) (node (lf 31855037069) (lf 10878086297624) (lf 31855037069) (lf 31855037069)) (node (lf 102083) (lf 8879680902955066) (lf 102083) (lf 102083)) (node (lf 62247653) (lf 6203739358644244) (lf 62247653) (lf 62247653))) (node (node (lf 12114126772360) (lf 218447) (lf 12114126772360) (lf 12114126772360)) (node (lf 50684591) (lf 14591636559900) (lf 50684591) (lf 50684591)) (node (lf 14649952781) (lf 15971277393940) (lf 14649952781) (lf 14649952781)) (node (lf 17349179197612) (lf 13078728570916) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 49100435) (lf 51191824) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 6556821374921758) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 54891153) (lf 32779583036) (lf 54891153) (lf 54891153)) (node (lf 17350255028404) (lf 8317829114798128) (lf 17350255028404) (lf 17350255028404)))) (node (node (node (lf 9293625257364484) (lf 67500737) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 119433) (lf 8877338803584016) (lf 119433) (lf 119433)) (node (lf 17062194719) (lf 8949635720180782) (lf 17062194719) (lf 17062194719)) (node (lf 129757) (lf 6696731814679564) (lf 129757) (lf 129757))) (node (node (lf 4866635143709728262) (lf 202035) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 14914708015) (lf 6415533324393496) (lf 14914708015) (lf 14914708015)) (node (lf 8036082504795268) (lf 33873262656) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64869095) (lf 6697145205284884) (lf 64869095) (lf 64869095))) (node (node (lf 11416121877) (lf 218459) (lf 11416121877) (lf 11416121877)) (node (lf 25146780339) (lf 14042952394780) (lf 25146780339) (lf 25146780339)) (node (lf 31864494733) (lf 16383598451748) (lf 31864494733) (lf 31864494733)) (node (lf 17486886587598) (lf 9023576535522340) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 25543128206) (lf 83484) (lf 25543128206) (lf 25543128206)) (node (lf 8471209515) (lf 27421874206) (lf 8471209515) (lf 8471209515)) (node (lf 8600134121530564) (lf 16386966215788) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33355379) (lf 8316592432643122) (lf 33355379) (lf 33355379)))))) (node (node (node (node (node (lf 5639) (lf 66451187) (lf 16380765699132) (lf 5639)) (node (lf 17055261) (lf 13426109218846) (lf 17055261) (lf 17055261)) (node (lf 5660817756472759322) (lf 34132786206) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48729) (lf 17624185241710) (lf 48729) (lf 48729))) (node (node (lf 27015844487) (lf 203659) (lf 27015844487) (lf 27015844487)) (node (lf 5372024291182269986) (lf 6556132301101072) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954186935) (lf 26889195566) (lf 25954186935) (lf 25954186935)) (node (lf 65119) (lf 9018900389843980) (lf 65119) (lf 65119))) (node (node (lf 21378702983) (lf 214325) (lf 21378702983) (lf 21378702983)) (node (lf 14910510607) (lf 6767789364766744) (lf 14910510607) (lf 14910510607)) (node (lf 27038279) (lf 34143796296) (lf 27038279) (lf 27038279)) (node (lf 62770855) (lf 13076581087252) (lf 62770855) (lf 62770855))) (node (node (lf 4974933052512019460) (lf 202083) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32664022707) (lf 13218583964700) (lf 32664022707) (lf 32664022707)) (node (lf 8318658068976836) (lf 28363487270) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29153897) (lf 17614499772454) (lf 29153897) (lf 29153897)))) (node (node (node (lf 83595) (lf 6849983639570135100) (lf 17623895038012) (lf 83595)) (node (lf 84517) (lf 47793718) (lf 84517) (lf 84517)) (node (lf 8740173357) (lf 8878991829134380) (lf 8740173357) (lf 8740173357)) (node (lf 126663) (lf 7330049980126216) (lf 126663) (lf 126663))) (node (node (lf 11279883) (lf 198933) (lf 11279883) (lf 11279883)) (node (lf 6588487205) (lf 24196966416) (lf 6588487205) (lf 6588487205)) (node (lf 34275684015) (lf 24474840116) (lf 34275684015) (lf 34275684015)) (node (lf 6381115388755739682) (lf 17611010111500) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 74257) (lf 207165) (lf 74257) (lf 74257)) (node (lf 23533014671) (lf 8880226095370264) (lf 23533014671) (lf 23533014671)) (node (lf 31325523653) (lf 16246152157192) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 8599300335509524) (lf 29152811) (lf 29152811))) (node (node (lf 14430743) (lf 205173) (lf 14430743) (lf 14430743)) (node (lf 15719492117) (lf 14045636759580) (lf 15719492117) (lf 15719492117)) (node (lf 27836386959) (lf 23644108848) (lf 27836386959) (lf 27836386959)) (node (lf 12956659814015024) (lf 8316591358901290) (lf 12956659814015024) (lf 12956659814015024)))) (node (node (node (lf 43324037) (lf 130687) (lf 8390129521055848) (lf 43324037)) (node (lf 10351220965000198) (lf 54101582) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 16793233965) (lf 8880641096588332) (lf 16793233965) (lf 16793233965)) (node (lf 63069) (lf 8317823746088968) (lf 63069) (lf 63069))) (node (node (lf 10346570253) (lf 218399) (lf 10346570253) (lf 10346570253)) (node (lf 8199096845) (lf 8879675265810448) (lf 8199096845) (lf 8199096845)) (node (lf 33849917) (lf 8949636793922614) (lf 33849917) (lf 33849917)) (node (lf 8530729332999330) (lf 12113702576142) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10884489737) (lf 214345) (lf 10884489737) (lf 10884489737)) (node (lf 12869165) (lf 14589757504540) (lf 12869165) (lf 12869165)) (node (lf 54368971) (lf 16246153730062) (lf 54368971) (lf 54368971)) (node (lf 28613165) (lf 12116655366180) (lf 28613165) (lf 28613165))) (node (node (lf 40185493) (lf 215423) (lf 40185493) (lf 40185493)) (node (lf 8470160935) (lf 6345165384997918) (lf 8470160935) (lf 8470160935)) (node (lf 21273105) (lf 28371355708) (lf 21273105) (lf 21273105)) (node (lf 13097123365570612) (lf 16791205083184) (lf 13097123365570612) (lf 13097123365570612)))) (node (node (node (lf 52236935) (lf 17626477223102) (lf 52236935) (lf 52236935)) (node (lf 119463) (lf 12526286288912) (lf 119463) (lf 119463)) (node (lf 8740691487) (lf 7260510969424942) (lf 8740691487) (lf 8740691487)) (node (lf 128667) (lf 6696319497816076) (lf 128667) (lf 128667))) (node (node (lf 7189451020506244) (lf 204075) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16241060825228) (lf 14039194286104) (lf 16241060825228) (lf 16241060825228)) (node (lf 5840188786643076100) (lf 27697650746) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 8385170444404756) (lf 62245573) (lf 62245573))) (node (node (lf 75283) (lf 217429) (lf 75283) (lf 75283)) (node (lf 25950509713) (lf 12530312829980) (lf 25950509713) (lf 25950509713)) (node (lf 5984586549879670796) (lf 17620544847892) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 122479) (lf 16789594470436) (lf 122479) (lf 122479))) (node (node (lf 7612941) (lf 42807320) (lf 7612941) (lf 7612941)) (node (lf 50687641) (lf 25005945886) (lf 50687641) (lf 50687641)) (node (lf 124627) (lf 16383605267518) (lf 124627) (lf 124627)) (node (lf 31254071) (lf 8389847126954032) (lf 31254071) (lf 31254071))))) (node (node (node (node (lf 34315) (lf 66975467) (lf 15969252575292) (lf 34315)) (node (lf 7614993) (lf 17343522076702) (lf 7614993) (lf 7614993)) (node (lf 33738815155) (lf 7189592200469548) (lf 33738815155) (lf 33738815155)) (node (lf 42567) (lf 9776435043336) (lf 42567) (lf 42567))) (node (node (lf 27015844485) (lf 209815) (lf 27015844485) (lf 27015844485)) (node (lf 25144679083) (lf 8878300876265488) (lf 25144679083) (lf 25144679083)) (node (lf 25954184879) (lf 8880503926069294) (lf 25954184879) (lf 25954184879)) (node (lf 67482321) (lf 8315625259687948) (lf 67482321) (lf 67482321))) (node (node (lf 27824824975) (lf 214327) (lf 27824824975) (lf 27824824975)) (node (lf 5444222897855681550) (lf 24467500056) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 60657287) (lf 34144844876) (lf 60657287) (lf 60657287)) (node (lf 119401) (lf 16237689075732) (lf 119401) (lf 119401))) (node (node (lf 28628560531) (lf 201065) (lf 28628560531) (lf 28628560531)) (node (lf 8527149196461202) (lf 14043757704220) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8318657665534092) (lf 16795915839526) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 29151825) (lf 8174891796815914) (lf 29151825) (lf 29151825)))) (node (node (node (lf 6836920372497540) (lf 34560407285) (lf 8388199738548286) (lf 6836920372497540)) (node (lf 10280715586651140) (lf 48842298) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8202775069) (lf 7471891813004332) (lf 8202775069) (lf 8202775069)) (node (lf 111193) (lf 12250336224264) (lf 111193) (lf 111193))) (node (node (lf 40704651) (lf 211225) (lf 40704651) (lf 40704651)) (node (lf 8199099941) (lf 24465402896) (lf 8199099941) (lf 8199099941)) (node (lf 8950050334534830) (lf 7190830224801844) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 117443) (lf 8388193027661836) (lf 117443) (lf 117443))) (node (node (lf 4464137) (lf 209815) (lf 4464137) (lf 4464137)) (node (lf 32123999887) (lf 8880638412233752) (lf 32123999887) (lf 32123999887)) (node (lf 31329718981) (lf 14522663326732) (lf 31329718981) (lf 31329718981)) (node (lf 62248619) (lf 9023574388038676) (lf 62248619) (lf 62248619))) (node (node (lf 40185491) (lf 199555) (lf 40185491) (lf 40185491)) (node (lf 10844766129637396) (lf 54041628) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 14321487285390) (lf 28366633010) (lf 14321487285390) (lf 14321487285390)) (node (lf 30729779) (lf 8319477576945706) (lf 30729779) (lf 30729779)))) (node (node (node (lf 51714693) (lf 6886012574026480702) (lf 51714693) (lf 51714693)) (node (lf 45960839) (lf 66160252) (lf 45960839) (lf 45960839)) (node (lf 5696917197384345644) (lf 34136456236) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 38427) (lf 5780013988191244) (lf 38427) (lf 38427))) (node (node (lf 4830535838627795972) (lf 204069) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 23801976461) (lf 8880499899537424) (lf 23801976461) (lf 23801976461)) (node (lf 67470015) (lf 27428165686) (lf 67470015) (lf 67470015)) (node (lf 27576901) (lf 16374323247118) (lf 27576901) (lf 27576901))) (node (node (lf 28089589389) (lf 215373) (lf 28089589389) (lf 28089589389)) (node (lf 17064493) (lf 12392604915740) (lf 17064493) (lf 17064493)) (node (lf 8247326714725514) (lf 14521860114452) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34019333805) (lf 8315628480913444) (lf 34019333805) (lf 34019333805))) (node (node (lf 79387) (lf 13420736819216) (lf 79387) (lf 79387)) (node (lf 10915272581729302) (lf 23395327006) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 28105874065) (lf 31193878588) (lf 28105874065) (lf 28105874065)) (node (lf 34021435061) (lf 8316592164207664) (lf 34021435061) (lf 34021435061)))) (node (node (node (lf 43855495) (lf 33881725) (lf 43855495) (lf 43855495)) (node (lf 61170341) (lf 14175560022032) (lf 61170341) (lf 61170341)) (node (lf 8471211551) (lf 6768204634420270) (lf 8471211551) (lf 8471211551)) (node (lf 32815701) (lf 8385169370662924) (lf 32815701) (lf 32815701))) (node (node (lf 73231) (lf 220463) (lf 73231) (lf 73231)) (node (lf 8468586027) (lf 6766277536267288) (lf 8468586027) (lf 8468586027)) (node (lf 27567426181) (lf 7191381591232576) (lf 27567426181) (lf 27567426181)) (node (lf 60132005) (lf 8385307883359252) (lf 60132005) (lf 60132005))) (node (node (lf 47000211) (lf 213335) (lf 47000211) (lf 47000211)) (node (lf 7933291059) (lf 14179586563100) (lf 7933291059) (lf 7933291059)) (node (lf 31863445189) (lf 14523743364132) (lf 31863445189) (lf 31863445189)) (node (lf 17074802255) (lf 9020690317477924) (lf 17074802255) (lf 17074802255))) (node (node (lf 5119330265992800268) (lf 26213891100) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 92825) (lf 7190827272011806) (lf 92825) (lf 92825)) (node (lf 6128983214411523140) (lf 15971293122640) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 9023578146135088) (lf 64874167) (lf 64874167))))) (node (node (node (node (lf 71301) (lf 8954181570909370) (lf 16245742149692) (lf 71301)) (node (lf 18979) (lf 17343525746732) (lf 18979) (lf 18979)) (node (lf 33737762475) (lf 6556685815015468) (lf 33737762475) (lf 33737762475)) (node (lf 6165082517612825622) (lf 5992631513925640) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 27017945737) (lf 206089) (lf 27017945737) (lf 27017945737)) (node (lf 25144678027) (lf 6556269740055568) (lf 25144678027) (lf 25144678027)) (node (lf 34276212383) (lf 8951010109725742) (lf 34276212383) (lf 34276212383)) (node (lf 67221712) (lf 12250873095180) (lf 67221712) (lf 67221712))) (node (node (lf 23529856647) (lf 212283) (lf 23529856647) (lf 23529856647)) (node (lf 32124526251) (lf 8879264022688792) (lf 32124526251) (lf 32124526251)) (node (lf 10890808841) (lf 8954175500646478) (lf 10890808841) (lf 10890808841)) (node (lf 61198025) (lf 8386957150813204) (lf 61198025) (lf 61198025))) (node (node (lf 28635900549) (lf 209261) (lf 28635900549) (lf 28635900549)) (node (lf 8201201189) (lf 17479744648220) (lf 8201201189) (lf 8201201189)) (node (lf 6020685853485732934) (lf 14525355555882) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33872489) (lf 8315766725174314) (lf 33872489) (lf 33872489)))) (node (node (node (lf 18092549) (lf 34560400093) (lf 9023580025183294) (lf 18092549)) (node (lf 60119717) (lf 50415168) (lf 60119717) (lf 60119717)) (node (lf 16793237021) (lf 7190829151060012) (lf 16793237021) (lf 16793237021)) (node (lf 111317) (lf 15961199507464) (lf 111317) (lf 111317))) (node (node (lf 44899979) (lf 220441) (lf 44899979) (lf 44899979)) (node (lf 14645746219) (lf 7260781820802064) (lf 14645746219) (lf 14645746219)) (node (lf 8949980942916766) (lf 26890768436) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 118467) (lf 9023985631160332) (lf 118467) (lf 118467))) (node (node (lf 4463113) (lf 220481) (lf 4463113) (lf 4463113)) (node (lf 32128196239) (lf 34131213336) (lf 32128196239) (lf 32128196239)) (node (lf 7614145052117128) (lf 14521858541582) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65918635) (lf 6274522567693348) (lf 65918635) (lf 65918635))) (node (node (lf 41758355) (lf 213919) (lf 41758355) (lf 41758355)) (node (lf 24340417173) (lf 66649116) (lf 24340417173) (lf 24340417173)) (node (lf 107089) (lf 14527773581362) (lf 107089) (lf 107089)) (node (lf 64874163) (lf 9023577340828714) (lf 64874163) (lf 64874163)))) (node (node (node (lf 6907426824589445) (lf 34560931567) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 60640903) (lf 6062176698642448) (lf 60640903) (lf 60640903)) (node (lf 97855) (lf 7190004785768494) (lf 97855) (lf 97855)) (node (lf 113355) (lf 10189288777740) (lf 113355) (lf 113355))) (node (node (lf 27552717451) (lf 200999) (lf 27552717451) (lf 27552717451)) (node (lf 31855040141) (lf 33860679696) (lf 31855040141) (lf 31855040141)) (node (lf 35395) (lf 34139077686) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 8388193296097294) (lf 30722629) (lf 30722629))) (node (node (lf 23794621065) (lf 213327) (lf 23794621065) (lf 23794621065)) (node (lf 46489261) (lf 13766999693340) (lf 46489261) (lf 46489261)) (node (lf 14651005509) (lf 28358768660) (lf 14651005509) (lf 14651005509)) (node (lf 31869737645) (lf 7330603494040612) (lf 31869737645) (lf 31869737645))) (node (node (lf 41760403) (lf 14044983498768) (lf 41760403) (lf 41760403)) (node (lf 64843443) (lf 7190002638284830) (lf 64843443) (lf 64843443)) (node (lf 54893257) (lf 31999188028) (lf 54893257) (lf 54893257)) (node (lf 32943483573) (lf 8317004481071152) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 9804456457) (lf 67501821) (lf 9804456457) (lf 9804456457)) (node (lf 90761) (lf 6555170228419600) (lf 90761) (lf 90761)) (node (lf 17062196767) (lf 7471892081439790) (lf 17062196767) (lf 17062196767)) (node (lf 32815645) (lf 6204150601765900) (lf 32815645) (lf 32815645))) (node (node (lf 10615537167) (lf 207153) (lf 10615537167) (lf 10615537167)) (node (lf 6589009423) (lf 6345027140737048) (lf 6589009423) (lf 6589009423)) (node (lf 28642216581) (lf 8880506341988416) (lf 28642216581) (lf 28642216581)) (node (lf 27577895) (lf 8385582761268244) (lf 27577895) (lf 27577895))) (node (node (lf 76309) (lf 221527) (lf 76309) (lf 76309)) (node (lf 5516420955310679586) (lf 17478134029340) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105345677) (lf 14527769911332) (lf 28105345677) (lf 28105345677)) (node (lf 34288291535) (lf 8390120394250276) (lf 34288291535) (lf 34288291535))) (node (node (lf 25677346447) (lf 26222821404) (lf 25677346447) (lf 25677346447)) (node (lf 8471737907) (lf 8879677144858654) (lf 8471737907) (lf 8471737907)) (node (lf 29181184661) (lf 16248990390376) (lf 29181184661) (lf 29181184661)) (node (lf 128635) (lf 16379155085362) (lf 128635) (lf 128635))))) (node (node (node (node (lf 71303) (lf 17346910781) (lf 16248963387452) (lf 71303)) (node (lf 84643) (lf 51207214) (lf 84643) (lf 84643)) (node (lf 17205419660442) (lf 8878854390179884) (lf 17205419660442) (lf 17205419660442)) (node (lf 111255) (lf 8314800089090056) (lf 111255) (lf 111255))) (node (node (lf 71179) (lf 204045) (lf 71179) (lf 71179)) (node (lf 8245123388097674) (lf 6556682056919056) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25684696735) (lf 33868544046) (lf 25684696735) (lf 25684696735)) (node (lf 54887) (lf 15961736378380) (lf 54887) (lf 54887))) (node (node (lf 7258857692533894) (lf 220475) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25682075279) (lf 25809682456) (lf 25682075279) (lf 25682075279)) (node (lf 14114132489) (lf 14522662278152) (lf 14114132489) (lf 14114132489)) (node (lf 29153899) (lf 8598475701782548) (lf 29153899) (lf 29153899))) (node (node (lf 7471476828873860) (lf 216433) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15717393957) (lf 14594320924700) (lf 15717393957) (lf 15717393957)) (node (lf 32132931275) (lf 16246161070122) (lf 32132931275) (lf 32132931275)) (node (lf 28615217) (lf 16240641865770) (lf 28615217) (lf 28615217)))) (node (node (node (lf 18098693) (lf 17626208790748) (lf 8319482677219408) (lf 18098693)) (node (lf 8034429470852228) (lf 52528712) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740166173) (lf 27425544236) (lf 8740166173) (lf 8740166173)) (node (lf 111257) (lf 8386955540200456) (lf 111257) (lf 111257))) (node (node (lf 7118946179815563) (lf 218397) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600485) (lf 7050087903559696) (lf 14642600485) (lf 14642600485)) (node (lf 17331158589) (lf 33870116916) (lf 17331158589) (lf 17331158589)) (node (lf 120483) (lf 8314800894396430) (lf 120483) (lf 120483))) (node (node (lf 21242381) (lf 202053) (lf 21242381) (lf 21242381)) (node (lf 8386960926002318) (lf 13215362726940) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8177645701662856) (lf 28357195790) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32823915) (lf 8174478674646052) (lf 32823915) (lf 32823915))) (node (node (lf 48049799) (lf 221565) (lf 48049799) (lf 48049799)) (node (lf 64318101) (lf 7259821627168798) (lf 64318101) (lf 64318101)) (node (lf 10892382737) (lf 16795918985266) (lf 10892382737) (lf 10892382737)) (node (lf 16807938645) (lf 14317294483504) (lf 16807938645) (lf 16807938645)))) (node (node (node (lf 10231303) (lf 34560925375) (lf 10231303) (lf 10231303)) (node (lf 43862665) (lf 8876926486720528) (lf 43862665) (lf 43862665)) (node (lf 17062723131) (lf 8878854658615342) (lf 17062723131) (lf 17062723131)) (node (lf 128723) (lf 5992632050796556) (lf 128723) (lf 128723))) (node (node (lf 27560059533) (lf 208167) (lf 27560059533) (lf 27560059533)) (node (lf 12117892221068) (lf 11840162641944) (lf 12117892221068) (lf 12117892221068)) (node (lf 104131) (lf 8950049647657018) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 6274108103346196) (lf 64344805) (lf 64344805))) (node (node (lf 14313150027912) (lf 221519) (lf 14313150027912) (lf 14313150027912)) (node (lf 46489233) (lf 45111324) (lf 46489233) (lf 46489233)) (node (lf 5984586550283113540) (lf 16246155302932) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16317982808236) (lf 14315683870756) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 49100427) (lf 17343518406672) (lf 49100427) (lf 49100427)) (node (lf 50687669) (lf 6767927609027614) (lf 50687669) (lf 50687669)) (node (lf 14390073069712) (lf 34393335356) (lf 14390073069712) (lf 14390073069712)) (node (lf 16868812368052) (lf 8388197859500080) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 9293625259201030) (lf 34560669888) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 15966584522888) (lf 8947707548285968) (lf 15966584522888) (lf 15966584522888)) (node (lf 17062190623) (lf 7190829419495470) (lf 17062190623) (lf 17062190623)) (node (lf 58043085) (lf 7330050516997132) (lf 58043085) (lf 58043085))) (node (node (lf 4866635143709463558) (lf 205107) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468059687) (lf 6556270813797400) (lf 8468059687) (lf 8468059687)) (node (lf 8036632260609156) (lf 34141699136) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198023) (lf 8597101312237588) (lf 61198023) (lf 61198023))) (node (node (lf 11422413333) (lf 207763) (lf 11422413333) (lf 11422413333)) (node (lf 24609384083) (lf 47212572) (lf 24609384083) (lf 24609384083)) (node (lf 31867640517) (lf 16795915315236) (lf 31867640517) (lf 31867640517)) (node (lf 17486886587566) (lf 9023988852385828) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 25543126158) (lf 34332) (lf 25543126158) (lf 25543126158)) (node (lf 5658706694147429402) (lf 8880501778585630) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 7755433910044820) (lf 16799283079276) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33355371) (lf 9023990731434034) (lf 33355371) (lf 33355371)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72061c30368c5986bcaa23ad61a726d8a0184dc0e231660a742f8efd4c2c3d222a4d9717584d6716843e17c85ee7249c2205b8f091b9e1a684d8d961fa872a10f86e6376847e00c80a285b9c2a8759c611b9c4e6722a1a684d8d9610f9c961b99c6271aa1ae1d39c4e8299c291b9c4e67228d9a12e9c4237ba1a684d8d961ca84d610f86e61b7874270a80a211f8dd23779c8e72089ae8299c4e8458e461228d4e46b93624c260a71caa0a6028a13636587ea10f8542058a1c2508613310fa131869e136365843e8669c4e8699c6271aa1af1fa872a1fc9c7a1e8871a1c58f6a0b79c961d39c29869e19a713a136365932f1fd9c69447d11e4cb613b4d791a984dc43212e9c41365c4d671684e6722a1d23658f8b16aa135365e1d284e84e672284ba7108dee86b8f8a7189c4e868a19e1b891c644291ae12380168699c8e365a1c9869c4ba71084e67228dee86ba1d2713a19e471910a46b848e005800e00091ca443930e47091023e29c6286886e211a846e84e872a1359c5a16e9c6a70687321cd9c2a725a1a6720a0ee2fd8eb23f161a744d8d9e3538e3a869827a06761a749091e22a88eb6869887606286a9874cf8a718a1d20289c2a875c73271a61d31399c8a1ca84d6716843e85561cf44391b1508c43e11f8dde7208dd272384d67169c1a2c58aba50861cb86f8e464758d4e447931984ec54a1ca84d6716843e84e847e871cdd2723858671a61c315284d6716843e00b816211f9c1a374858a72361af135a1ae12ea11586bc5d61359c5a10f84ba1399c4217c85ee7249c2239a816e14f85aa722a136716615326e80da2d58e0a2884f8b1ca843e3e29c2a028a1ae11f8d5a82782de1caa15186fce4614361bb1e89c7986bcf8a70a82de028872a1359c5a10fa19a713a1ae12e84e68689c428459c8a1e2a19e37ba09e47191ca35a8d763608f5a3da9026442910e72591ae4c38d9a123a12e00580b27088d4e0178e4e0ef9c9220f866e86dcf423bf90be72661b33958e5a334619f15284d68679c5986be19a3e29c2a0b7872a10f87161e2a1a3713854a135a1a2716619b16a9c8e135a19a71661ab46a935e47861531f483313e2c4d67168f8a713a15216a9c8e866c4e63cd9c89865d0323ed61538548dda725874e71a61531ca843e11f802e00ca1521c88d76150615310f872a11fa13a0269c1a1359c5a2059c7a71a83da1d38976725a1ae1f296a984ec09a70684d6716858271a4f8b1ca84d6716843e86a8f8a155855a7069c8e0268dd211f4f8b866878a86a84e6722850213584ba8459c42716a13a1caa1ae7258d9a37b84d6716843e11f8032018809a02a871e7069c8235d8f5a86589ae2f6a1524708aa22ae9102723934a3b190323e261af10f8dda3da847e00c871d86ac5021359c5a11b84ba139a116722a136152872a1359c5a16e9c6a70683da1d3a19672591c23da91024908fb6869d03241a88a22629c99866c5021359c5a866854a868c4ba1399c428459c8a37b848a46b910a471a19f865850e7068e4616e9c8d866c72a14084d6716843e12e84e6710a1167228dee12291ae44291c68659c1a026847e3749c8e391855a14361970518556142619346ba18f4d891c5850c5fe71385d61858612850618b0f6814615a889a142a17e490618726d80aa37789f9860cbd62f69c82456c9b602a8dde27f511b446915985fd35e470617b3978ebd85dd1ae85cd36247d4b2300f853d2c5cb2232b8b150cfc042285833e3208a79450d2fe450527f4d5927d85bcf6a1c8616b02681c5859d32a858d356466615f36a807a118615b39c817a1505423508a15784e847d854c146854910246a91c2122850a1e286de1fa8716718615344d92760688302275614f443930e353614b3c89c91851c5ee17ca1437089c9205ba13f39a853d84ecdd284dcf3672361331c5871a00c8d5a11f4ecb33c8c6e3494ec33b08d563b2612f10d80be180848d092cdf638d4247091803e092612b70e9c6a1d19c29849d54e56a8f8256b6123553961203b996d847c0ba37b848d721c9ae02089d62739c8628c8bda70a5c877258a32721611b05b8e5e151581715487f660561177109c5a1769c4d844cc7a2ee8d25843cbc631b8c59842cb9a2a38b5d841c16216781c5297c6528404a4f2978a4e316610339a8f0183fce623be60fb210a0f740a902636360f30ec805d29fcdee1244a7329f8c3629c60ef26d8bf63758a01398ce663988cd183ad36e4b152bb2a18ac1448d1224ae60e72848a8e2e58b5d838c51e1ab8679837d016836c51e20f60d72848ba22d760d340890cd833cbae832ccf634860c740590853c2ce6a1514f073c28d663c148370e9885e201483320d8cce20c60c30db83ae10060bf19a84b182ecdbe38d60b70ed83f582cc34e0bf838982bcf1e3c4a03d321c12a0e64c0f2f08c0e3218be582adc927238f167164167057816633460a735f8d56028847d828c43618287f2143609f0b7871d826c42e116609702581c9) (ReplayFast.packedGroup 6 0x716843e1fc8976867a1a286291c61e29c2a44282de82791ae360848e02c805d4cbdc1a443876214884d684586e65499c59443dc4271885227138436135a1161399c8a37b932e471910a46b848a1e39c7a84b9c22716a15687e846611a846e14884d68459c4e10d9c421399c8a37b9c624cb91c644291ae12380b200491ca44391fa00586e610f943671a805e1fd86f662a8f5a3d783ba72588424058fb5855d32e472910e47e8522135a11645386e6880981285587ea860620371085227138436135a1161399c8a37b932e471910a46b848a1e39c7a84b9c22716a1fb19ba1494cbdc421399c8a37b8522135a116713914e1b9932e10d850e1428d46003801a123a1761bd60fb10d91aa470848e0038511605c27a706476f009807270a4017605876e7188016012802e14884d68459c42713843610f84e61d89c8a11f8dee356848a1e2871d605c76e718801604f802e14884d68459c4e10d914e10f91ae44291c61448e467238dd21d8847d1dbc13e14884d68459c4e10d914e1db91ae44291c64cb85091dbe0fa1db8522135a1168804017710981614884d68458016718a1fa471910a46b876e880dc427138436716848a84b878e7089c7a139866e87fe14a72261fb1489c4e10d932e867401704f8522135a1167109c4e10d914e83e801672385ca391815a1449c2286ed1ca873a12d005e0fa71a846611b876e04f8052012802e14884d68459c427138436453843e692a1b6122848e84b878a0059c221c5871e05c816a1fa902620f8d763d68f6a334850a19b9c964729c924438e4e4c38d4e36b9c822b78a023408eb586dc4661489c4e10d843e46b910a471a1b583ed816710543309e86a91dbdc6a83e876e119804a14884d68459c4e10d843e50ca1b786787ea1fca1ba1c5543383e9c421399c8a37b8522135a1161b9876e11994320129c4e10d9c5a10f91c6472910a44391ae4c3848a84b878a70887161c7816a35a8d763d690263da883e7258d9a3538e4e86d9c9183edc421399c8a37b876e119846e04f805214884d68459c4e10d914e1b9843e7189c6a1fd98aa14283be83e91c6472884235a910a443901646b91fa12380121bd8f5e3ed9c9587dce4e724476f710876e605cdee1399c891dbc13e1489c4e10d914e135a1161db87ea14291c644291ae1b99812710a12e708815a1dd9c2a71a9c1a1489c4e10d86e61359c5a261a1891dbc4d6148a1161db9c2245384d6716826a0b195011dbc522713914e1b998121359c5a0569c1a71a9816718876e70a83da5a6615745386e6604852271384d6716876271a981671860a719380d614f8d6612c569f09686a9510d03245386e61fa889e71a54237069c8e26d9c822c58aba5104f8b0ee8839365cdf6829452345384d6716843e12e84e67109c8a10c8dee3e287ea365969e39a94221699c6a7068522151865a1979c7a708897602f825a12393a746a935e47886a9148d422169969e39a93a612e9c42148816e85554235a78e6a4e98f8a1fa84e6722914e10f854200b816250853a771a8f8a1d89c621fb9c7a1dd9c2a0b484661fa84e672284ba7108dee10c914e1359c5a10f853a150934a195813e05891ae70882c2706910a02f825a4e98072871d106009619b3da9c953e2cf8a5a7c4e672284d68529c593e2cf8a71887621399c8a12e9c4237b843245386e61359c5a39aa19a70880be17b848e46a9102490969e1969c7a8719c6a25d889e3cd9032723a1f33748eb9871dc221b984d671685a61479c1a0b0825a54f569f5a785a6855619b39a876212e9c421b984d6716843e05b865e14f8f0a16988167069c7a17a95270b2827a549615770686e61359c5a70882c209685ee54961474d592455a7d14e1b984d6716843e85198113e2cf8a86084e672284d6716843e866969e026a155860c4ba71084321b9877a1dd9c9670a8f5e0b486f55a7dc1a722914e1b994220289c2a71a83da5a74f8b12e9c421399c8a37b91f644291ae4d284d6716843e3e285ee17c9c22724816e39aa1814c4c30a2268382444c9721f94f8b12e9c421399c8a37b91f644291ae4d2914e1b984d67169112725877a3e29811444c4ba71091f644291ae10c84e67228dee12380be708816e005934a47f91124c484d6716843e3668f5e3538e3a860cf8a14f534b10c85d6122848e1e380be71e8656708514f1359c5a871854a1359c5a10f9c6a1609c1a026847e453877a725514f1529c6a1359c5a1619c8e1549c4e397843e1609c1a026847e05885421faa1f2720a1f61b98dae12e84e61d887767108a727189c2a10ca1823d782d21bd91f2440914e4d283122258f9587dc07e1dd9c2987cc09a2c181d587bce6e33461eb09a9c21879cbd62f69c82878c9b6877cb062804aff26b8dae2f689d52b7cafe2b78cd145bd35e47c5127449916d4d4d0be257511b3e583124469351872cf962a8a1c9876cd4e4c9935e4c1508b1999c7941ed07a32c9089875c3d622661d309e8199872cbd62f68a02)) (q (ReplayFast.packedGroup 6 0x133a116713908b4229c695e8c8ba22c97a1007ce4e37a801d422c01670e854e1e9844a29391924d791c2422814e708a0be1989c9271ea0a3393a0a1845dc8a7168b5682ac65285257771e9914e112801670e803e012813e1c587261d98d6a70a9c6a12c807a15d8a4e464919a4d79356470913a4229c4e19381627089c1a510c3da605508b0059c3a15d842e144943639387f24229c91453c44a175914e4cbc03e01284b235a8725453c5d6112932e12c804203587267088d76178914d4cbc5d63598e0e1519c921799c4d2d5dc5a1129c422d585d617ba11617c85ea7089c9271e816e39a88161514b577168b564d7919271a8a4f0059c3a10b85763509c961da8f6a2939c8e36a8456116a12a0209c82375910b2fd8fbd293c44a3da910a1da801670e842e6928dca3ce8452116a12a36d8da28279c8272287ae26d80a62fd8a4e27f4f3b372801670e8062020807a01d9c8270a9c1a26d8bf68774d4310b8db21d284552d5dc42716844a0059c3a10b91aa470932e2d5872a1d9876a70a9c6a72585765dd9442713a1a21fc9c7a3ce8d4240c903a726a0aa7248df2393a0f982ac99e3e5d0be43f4d430059c3a10b807a114919e4cc934e36c8d421448d463e34d430059c3a36c842e00381461239c1a3508dee3e59c8a2f68dba720809e8794f3b0059c3a716857610b9c8e391a0aa1448f3a0539c9a708899e85554435108e6a397a0a9510c01670e842e7169c6a15d807a114919a4d5924644ea1ae70683da6059c2205b854215185d21979c9237c848e3c8800e7228dba51061af0059c3a10b9c5a15d807a114919e4cc934e46693564ca91964d891e636c8162150854616b9c8e410a0aa196865e71e9c2225d80be1aa848e0938d3e3508e963e58aa22f681ca0279c81605c14209681995ddc01670e842e716857670a807a114919a4d5924672591c271087ea549a1a27239c4e397977636e84fd4cbd25247091aa112801670e842e1e2932e1e884863798d3e37c9c7a00380be7249c2260585127138e6a197816e15187ea71a8976241908e3bf581700598b670e4b577109c5a112801670e8b561c5871e3568d763da9c9662d801670e8db21fa91c210ba1a2713881671e9c6a25d874a115919646693624d591e649186aa549889e72390323ae85ae60561a347091aa143850a34f800e12357771fa881671e8976226889e0f690323ae85ae70655271fa801670e842e86f9c4e2059c7a71a8976410889d2d5d1c27109c5a112801670e842e012803201682ce0b982e20b79c2a01e8b56549871a3568d763d68f723da9c9636c8752117919a46793564cc932a455934e84c97761509c6a0059c3a1d48db28689c8e410a1ca3a561a30059c3a1d4807a69285ae70683da0c48bd62f6a19f720a1832b78a015ddc01670e807a10b875236c845e46793324d3915647091aa713a0fa143851237c800e051814e72484867069c225dd9c6a170a1e63e5886e0c4615719b93515ddd81219b9c7a23783f65dd61330059c3a152854e1509c4d549c01670e952662dc57671a55271fa801670e9c2a01e842e1439c4e2059c7a71aa12a25d8452466935649183d22264b570059c3a0b79c2a01e803201291c246a9c42716842e34e8d3e123800e02f9c222d587ea50d9c4e2059c7a71aa12a15d8976117919646693624d591e649186aa226889e09383da7068e7e07185ae723543710b854e1424b5700582de70a82e20129c5a112871a3568d6a3db8f6a72594367238b5613f543738e8e4650d914f1519c4d2d5c01670e875238e9a4a45385467138e4e7248f022d58c5a38d8a4e31c9c822f698b5453c01670e807a10b8d3a117919a4d5924644e8e3a5109c4e393854e724850a19b914e71e54430059c3a01e865615085ae71e854a7069c6a0f6897622a81a240ca1ad50dce4638f9c4e1979c914cbc01670e842e1e287a61229c41440c1460059c3a71e842e440850a453c7f271a5103464801670e807610b9102114510b1da87aa0b8871d440d10271091c644291ae464801670e807671e872a0059c3a10b914e725a09a34d848a1e2878e718844a3daa09e84a514f0059c3a1d29c69443c42e114510344091071339c89440d1920059c3a01d842e36884621dbc72a110801670e9c6a84a872e1d29c6272587a63daa09d005c4ba005401f144801e35346e73948eb9148c3be0ee805d005c4d67169c6a2619c6a45385227139c42135a1161399c8a37b876e83e91024789c5a1aa8f223cd9c9272386e616e9c1a4cb825a0059c2219b9c791b9c4e672284d6716914e1489c4e710a11637b876e83e91023c89c923cd9c8e3948dd2490910e1d886e660c8eba1f2944284c476f1b9910e1d8876e4539839352c4361fc8976862476f1489c4e3939c923919c8e352910e71084e67228dee135a11610d85ba71a9c1a051932e0059c7a19b9c2202fa12e46ba1b644282ce0b791061db401711a910e1d89c421399c8a37b801614884d68459c4e10d86e6) (ReplayFast.packedGroup 6 0x1fa801e0059c3a10b9c6a20f899a1309c425aa9192466935e4d591c244e96ca1b5824e8688602708829a70681460f581995b2c01670e842e175864287d850d5aac01e4d4ce5a54949d32748ec1396c01670e8d43368a099274c01670e89d271a9c4e157801e0c3883e2668e5a7069c4e0059c3a71a855e0f58d421b5863e70882565314d4370683d60059c3a01d813e692824e0af819a05c913a334935641c919a3509c95396c01670e9a4a059907241b9c96726874a26396aa60c83d21d99c29274dc4e27481d670649d33b0801670e807671a855e0c4844a69290324d48ebe35d8d7a396871e33487661da8d0270a9c9627483d25ae53530c4830e1fa844a0059c3a10b8d5a364871e1ca87661189c2a46683d24d5924622953133568d763af431301280320b9831271a854a0c3801670e9a4a163855e1649c1a7139c8e20b930b07593072b98b0a3344f8f0059c3a6928db672087132b78ebd0c4c01670e82de70a807a0c387121c082e60b3805a00c87ea10b9a4a71aa12a3e39c8e0f493067258dca3ed903240588a649193564669152118831236d8bd686753070059c3a01e842e36c8462466919e4d5933249191564c44f8f0b7801684a9c2a71a830e1c082ce007844a3e383821f9899a13086ba1b19c7a710a1426044f8f0059c3a10ba15e4679332455807a0f48309274da4a2f58bda7208dce86046ff17f86171309c410c3dc6a0059c3a10b86fe11286161c68f6a7258db227487160b79c2a01e8752118919a4d59246007830e25c89a6726903a4c2430f007801670e86fe11286161c68f6a72587160b79c2a1d489d210b8db201e8462467933245582e60b393061f983da0e09c1a3e3830d185c7a671087a271e878a27486fe007844a0059c3a71a9352725a16e01282de70aa12a01e8616549c4f272246170059c3a10b8da237b8462185935e464535371a87a271e87ae27486fe007801670e874a1f293525bc96f61fc88be21588b671397065c096ca402862e435535371a801670e874a25e995260c87f2713859e0f59c194d3c2de4c7c0960cc46170059c3a10b91aa470848a3e485d61859c4e3c29c914c1c9d21bf844a0059c3a10b871a1c58f6a0b382de7259c2a36c807a1d484624679332455830a2d5c3821f949d3007844a0059c3a2749c4e293c55e71a49d371a801670e858e16489d270646ff007844a0059c3a71a86fe163855e1649c1a71389d372381623978a4d1bfc01670e876a7258db21d99c2a01e9c6a1ca801e112842e11891924d791aa47089d22d586fe1c9878a1e887a671e9c423e49c4e167816229385368508e6a453c62a7249c22441cdf2422c0be1254f9317f87f2143850a34f800e12546ff0059c3a10b8db21ca807a118919e4cc915611282ce0b986fe3e383d20c44f8f01680320129a4a2f58bda7208f9271383d23e34f931678a4e8568d5639b8a022c08cd13e3cbda720801670e842e36c807a118919a4d592464ca8f8e3708dce7229c8e41088a622a8f0e3cb87f225c9c927269c7a19093513e3cbda7208bd601680320059c3a36c8a028798aa272390423dbce463a54b57706876670a9c6a0f689d20059c3a10b876a7258db21ca807a118919e4cc915646593624c7801e11284f213087c27229c421c98dee00c805a0b383122f58bda7208b563558f6e27f4b572f69c822f58dee0f6801670e842e36c807a118919a4d5913a46593624c791924d791aa2d581a22a889f63dbca2638a49d31da9c961ca876670a9c6a274801d2d5c01670e842e04f800e051848e71385d61514a4f1678541285ca1601749d33d68d76356801670e842e36c807a118919e4cc934e466935644e8f8e3e490324108bda7239c823ad8eba2a88b061689c1a71383da05181a107fd03a72640e326b8bda274401f7168b561e9801e1fa914e175910671380e2422801670e8d6a3838e027249c8a3689305038c7ea692802a01080e203780d62939c223db8f6a1c18c5a07f9c95441dc5a2d5801e45386527248f22441514f1e9844a4538a4e8525307112801670e842e15385e6393850e47293564668456116872a01ea09e70a4a4f1fa87a6112801670e802a00f8042035871e708872a1da9c6a7258a4e4649196466935e4d8935647091e6491930671385e205394354c1c01670e85762059c7a17d897654986aa723824e0969c1a16b81c5453c7ea1e9844a6928d6a1c48f6e3da870612c9c9600a80e203780d63169c2207f9c4e205882a1db9c7a10085f60f9978d07fc01670e8db210b85e2153814e14291ca4d5919a115875270a83960cc401f2d587a6716844a0059c3a10b914e5dda116855a1321519c4e86b8d6a3d68f6a12c9c9601080b203584ce36c87167089c8a1ca87d6053845671a91924d791c2451930650d801e1fc9c9271e895a3c083e22c981fd86bc44a1e98726010a14b85284b1855c44a3598d7612c80421c961172d5a156127a115855dc5a2d5a14b3838e0287f61177168b561e9914e))) (q (q (ReplayFast.packedGroup 6 0x125871346a935e464845d0cfc312713801684a9c2a71a87ea70e842e0cf9192466935e4d591aa49187127258e5a850981218b914d396c5a21679c8e70690422fbc3da229471370a87ea0059c3a10b84f27228dee122849285080b2168859e1499c1a508805e0f680ae2298dd686546ff0059c3a36895250cfc01670e9c2a01e93510c4c01670e9c2a01e9c6a10b855e2fc935e4649351001dc6a07f87a671087a271e878a007801670e842e0cf800615285a216d9c4e70685fe2fc935e44040070cf9c6a0c3801670e9a4a1bf9c821c49c4e1579a4a007830e0cf86fe7208712713844a07f87a671087a271ea14271a878a1fa801670e842e2fc935e46493520059c3a10b800601d850a70691c62c1936249583111c4cdce20a882e39787111bfdc6a07f87a671087a271e878a0059c3a10b8db602086fe713855e2fb91924d78bf346a91c23e44bef005a09a70e4a030059c3a157842e828850a724814e1919c211bfc44a07f87a671087a271ea1420cf9c6a0c386fa1e287ea007801670e842e692882a20b8e5e1bf9702706930602581620c481ce14f925a0a6862e4d59c2272491b244146ff3979c7a8509c6a0059c3a69286fe14f9812606817a1d2887a3349c9641c98251bfc01670e808236d842e18b862a7249c2237c80be12591aa4d79192116433f71a81fe1e99c421e89c7a0c3870a1be878a007844a0059c3a10b9c8e36a85925b29192466935e4d591aa470932a1bf8f927069c4e20b833e8508a027208b162ae981e61b983618b887a7248e3e3a54a0360c9c6a0059c3a72385922fd8bf272590861d2904260f433f0059c3a112830e07f86fa1ea87a21c287a67109c8e5b291924d791aa1bf9c1a01d842e1e29c6a16491c271e8f9271391a24bf928236a87ae69285265dd8612708833e2f58e5a72089b60298bee870805d0cfc01670e842e07f878a71a85925b291924d791c21e99c421e89c7a46a8f92713830e149844a00786fa1c286fe706919a4d5913a0f59c862a88aba72089b60298a0227d805e370833d721c01670e807610b81a2003849237b95255ddc01670e842e07f878a71a9c8e16496ca464935e47087a671087a271e91aa3e49c4e0c3851e20b86fa1c286fe706807646892fe4a0919a4d5913a4ca8daa5dd83d660c9c822c58aba63f98ae068887a0038e9662fcd3e125583302983415ddc01670e80767238daa71a8bd63969c822fd8bf272590861d2904262f56cb0059c3a07f830e1c286fa5b280761bf9c195b2dc6a0059c3a16496ab36aa099396c9ae2ae89d51bfc0963b283410c4c0961bf81ce05683111bfc29a0c4dc2225e83e624041ff0059c3a07f9c8e0c4859271a431371a801670e86fe706807607f9c8e0c48e5a7258db20c387ea10b97764108462466935649198311bfc1fe723801670e83123969c9636c830e1fa801e10b86fe1679c6a71397764108e465aa8462464919a4d79356470932a49185163a588a604f814e2a89c220a681ca02583d270a56ab07f9c8e00786fe1679c4e39183123969c9671a97760059c3a36c830e1fa842e0018516472935646684551bfc1fe72383123969c96112801670e86fe018808201e9c8270a89b61d9a09e3568f7271a9776410983e4218d063408a011bfc3125aa81fe723801670e83123969c9636c830e1fa842e118919a4d592461bf9c4e2059c6a71e904225e889d1bfd1924d791c207f9c8e0059c3a0c387ea007842e391a1be14585d61bf814e71e9c22266829a1b5481f85f919107fc01670e83123969c9636c830e1fa801e10b881e07f83be20a83b62069c6a7139c7a5dd855e1bf96ca11891924d791c2828850a72481460539c1a70885b60a68646071802a08e56cb0059c3a018808201d9c827068b0616d81d5396c44a1da8f6a1c7481f0c4830e1fa801e112801670e842e3958f7220b9016207871e71a9c4e71e872a1d9876a1579c2a725807a36c846246491a24d792fe47092825b285b67068e5a1bf85095b2c01670e9c9636c8eba3b08dce36e8aa27209c8672241ff0c4801e112801670e9a4a07f8aa22b793067209c1a36d808239697025b283d671a61174bf92815c0c01670e858e71a56cb0059c3a10b81a244e935646684625aad77671a4e5b04f81460509c4e70885a239789d318a853d07fc3120c387ea007801670e842e274854a16885b671a883e7139c1a01d81465aa96ca1458e3a3939c925c09c8a396919a4d5924607f977660cc3d62295777112801670e872a1d2a19a1c741ff40c8eb63548dca3bf9c9642f81fd5c0c4f200756ab0059c3a01d801e47293564669351274c30e112801670e9a4a27488163979c6a71e970214f816205e9c1a334858e01d9c6a0c387ea0059c3a3b096aa40c907241b919a7259c9a4d5874a25f924622757033978312007844a0059c3a10b85d6188862e18a9c427249c2237c80be3af8d5a3648dce1c79c821ca8082117848e293e13a46449d30059c3a7138a4e2748062713830e) (ReplayFast.packedGroup 6 0x1bd801a50d8615143c4520029c5a0059c3a1469c8a01891924d791c20049c4200885d610b8d46143a0aa7134617713864e87a45a34c09169146c45200484ce710449705881c5114c00671880161149c39121c09605981c507fc00a71681fe71e898212540130059c3a0019c6207f9c7a1e38022175842e01891924d791aa47c848600486e9125c0220029c5a07f9c7a1758006718801670e842e1259c221469c4219a864e7249c4e393850e471936247986a9146c78e1aa91ea4d58a7e1b344970029c5a07f9c7a1758006718801670e842e1259c421e380be1aaa1aa121449714693561db8495146c00a71685d647a86a9125d19a018445736e8ebd008c1fe71e80061c49c61002c1fe71e800671887120019c620029c963d7801670e8db21cf85d610b84967138456710863a18d86167249c22053851a472935647e930e1bd80223538dea18c44571259c4e0019c620029c963d7801670e873e07f9c7a175842e1e386ee47f933246d91ce1689c221919c923938df211545a305380be62f8519125c006718800a7258f5e0059c3a1cf81fe71e85d610b862a188862e7089c42724878e02f8df21bba176125400b07f9c7a1758006718801670e842e199800a3648d3636d8daa7209c8e1a0862a18885a23979c227108ebe3ae878e02f8b0640c906a1259c1a71a9c9a46a858e1fb872e25f935e490889d1a0c66600281fe71e85d60019c620059c3a713868270886367108a021e391ca4d58a7d280c1fe71e800671887fa1758a0129fcd3610b91b2122468307f8a7e0059c3a199800a3689c8a07784c61a04a7f199800a34d81fe71e85d60019c620059c3a10b862e18e86467139c4270887fa1e380be05384968648519199c1fe71e85d60019c620059c3a10b8d3e1859c421e38666724862e1919c4e70887fa02f849646b93624718a032809c69199c00671881fe71e8712175801670e842e1859c4234f800671881fe71e878e3939c4e18a9c2202f849646b936247d8d4611486ed185c62218ea1f6713400b07f9c7a0019c6200286661e38615199c1fe71e85d60019c620059c3a10b8666724862e18e86467139c4270887fa02f814e14691ca4d591b2121466737c8dea71086331319c89002c1fe71e85d60019c620059c3a10b8666723800a4c6925e46f91d618c9c4e18a86227089c4202f878e12547131fb9c6918cc42e1fe856686f400b549801670e842e71a8632002808201e8d4e7209c2a3d68dd61df910918cc1fe71e8006718801670e842e1cb86321579c4e18a86227089c4202f878e1c48a7d199cf3a07f9c7a1758006718801670e842e71a872e18c855e713862a1889c2271080be1e38e5918cc006718801670e872e07f9c7a1fb85d610b8462464935e46a91c21438b227139c4218a878e4229c21115c496003851907fc006718801670e842e07f9c4218c864a19986627169c4e7249c2215387aa472935646684551b3c42e46691b2116800212141ff71a8f927138006718801670e872e1578f92713801670e80621b39192708935e19b81fe7244f930019c620059c3a189865a7169c9237c934a46a935e46498b60019c620059c3a115c062114c72e71a40630059c3a10b84521158062020807a01d8daa36c9c8270a9c1a7239c962c1a0ed3e3ce5e05885ae1504bf305d8cd1076c44a4cb41d3074802e0764b2317586222809c4d274c89a241e14646649033838e6a2c884b1228cdd63ed41ff39381fd20bce5217347ab393860e05385111b3c0be180842e1b3848e34d8d3e115881e0c346cf10b91aa46b935e4d89192471845634e830d034c23a0348c590cfd332492431310295c50c3c14e180851107fc60637ca0f9007ccf23004007007830e07f86fa1ea87a21e9870a71e9c4200187ce82d833e20b86b21b3831217f86127139c22149823a00a83310c4c01e001882e1b386b20cf831207f87a20c387aa82d89a672687ce25c9c6a1e99c4271e870a1be878a1fa890671385a216785267239c1a40f83d622892420cc935e00a925208e89020f99c21241dc7a0059c3a10b8bf24d791024c79c1920bc31207f87a20c387aa007800682d89a672687ce25c9c6a1e99c4271e878a1fa844a850882e71389d228091c64d8925624089060f99092708864672449d357a9772101969920bc44a07f87a671087a271ea1420c4830e1ea801e001a0b62699c9a1eb882e4328f8e0f99c2218a86fe60a8e6a2744f8f5dc978a18b89d34249c911bfc16e274433f0c4801e001897271a81fe1e99c421e89c7a1e2830e1fa801670e842e70aa12a01e83d2226924649093564d7919a2fca15e1189c4e7238d9220a882e1688e5e3e34313007800671a830e112801670e9a4a1529702164855e7069c8e7138162397882a20b853e4c186c2074400771a81fe1e99c421e89c7a0c3870a1c386fa1e2801e112801670e842e0019c2a84a807a0c49c4e1bf833e1529702164a1427069c8e0588e5e14f862e18a9c927088df202f8e5b)) (q (ReplayFast.packedGroup 6 0x27d451b3728eb90dcc37e0dc420b08285194b3c9c67188abe4a892cd871cb3a4c6909d290ccda2718a4271861c331b92554d1d1224d161bf0db805d86dcff242661af0fc83b625761ab3a18f4d05fc17e01761a337589f9867ca8e2d64fc73b68b393eecfc63568fb9866c36e0ba61973988f01009c026353615f43ba15d864cdc227e618b3c38b2d860ccee3fd886e413616f02a8dde11f615f3f9930d856d00a43160bf2a18b2d82ccc9a41460a702989f94e1ced623d90a14dbcad633453633b48b2d4d7cdc227c535b02280922ff53570338c594d0ccf234843730dc805d4cccb763a193232af8b2e4c5d2aa4a5530310da1890c4c4120c44d4b1778d494bfcc6682c445b36d84594bec446829430f10c830d240c44624052f710ba15d49cc44282f46f310e86f11bdc43a1bd448f10c848d122c432122451310d8511142c436142451710d8515273c9ae27349d726b89d5118c42e1184b333428b312f9cbc22f94bdf2f08bdd2facbc22fa509b34390990facd120fa509f343909d425cd0e42550a734390a52cecd0a2ce4b2f3428b2d2cdcd0a2cd445f10b845d48fd27248f4ca74c08ca54b7d3024b7517f4c0917d454d35645452f34d8a1c549ed36249e51974d891954a8d3424a852e34d692e1483d35a48352e74db92e54a6d36e4a6520b4db92094bbd3864bb522b4e19229497d25e4c8528749792852a2d2fe2a2514b4bf914944bd2fe44b51574cc9155494d35e49451474d79145353d3163534ca74be8ca54bbd2f232952e74bd8ca530bd2e630b52eb4bb8c2d4b8d2e230b52df4ba8c2d4a4d2de30b4a8b4a48a89124c43212449db31c8cfe276614b0d883f5428cd0e428514f112914d2bfc07e2bf47ab10d87a91bfc4461bf450f111850d846c4468466147112a16d297ce0e2974f0b1118f0911fc43e11f49f326d89f127fc9b627f42eb2f482e912cc44212c45371118535302cbc63024bff2f18bfd301cbc63014a9f26f8a9d27dc9b627d49fb26d89f9288c9ba2884547111854514ec44614e4543111854114fc44614f472311287211c9c44a1c9471f112871d1c5c44a1c5471b1128719827c44a82760d731ea0d55c0c9265c04f8f1118f8d850c44685660cf31ea0cd84fc35e0e6613331e8d2984ac22284260fb2a38b1983bc21a0ed893e0fe52d325495251c4cfe21c452cb4029c812a6cf822a6529f32b8d252f8cc622f08cee3a189c683b8be24b492ca4c0935a4de929e41483d62b460ef33b83d20f390522b492a74de8deb4c092a52a6cbc233b8892413830237a4a432a68a41080c202083805d835ccf62eb8d2582aca8e828ccf62e68b0d7adccfa8445c9b1b38995724c94a0ff5013404900e3635c8f32d8cce421528f4d6928d460d272460522f4008d0e2388fd2426476f1db922d722d0022388835721d0ee7134c0331d8c01720c9520055c7b06e805d718cbc22f85c4f33e9c19445ce524d44a4b2828a49009c0264bf9115300cfaa3005c4336e8d8d70ecc8204b82ca0b1815a075809e0258a6e3148399708d3024b45c1b31f8d2962fc0da09052ab4e192a962dc086071586f10895f13e4c4265464c1b1118f911e7cc1a305879d276cbc627646172f186154cfd3424cf583f2518639300cbc63408c0160ccd0642051df49c91dd476d34247658272f18c01607ce12499581b0ed8401604ca8e334577745f93024de5773218904d5c0cfe643cd0f24c356cb08482c557acb4a091552732d9091041c116041805d486d21a50dd36e48b54232f089c62f753833fc8e15485d3864854eeb3ba93514daca0a4b6d3864b68c2d4d4cfda3f88d8d4d2d242229532f31e8d2149bd27249b531b4e492b74d092b54c3d00a43252c7432928b31583f54a0d0fa49248371b78835496c94682d525743b924b33e8d29300c32a3005227059805d487c91682d401f2f1801d47fccf62ed8d2547eccce41f51f71d29eb547cc79a475d35a48751674d69165471ccfa470d01641f46cf1b3938146dc92e46cd0ca33383f546ac0960cc804a075519b40889464354bfb2f18c01276c9da2fe518f2e78a8e2c4517736e8eb945acbc62fe514f0b78715442ccfa41f4ef33ba8ef236351071b79fe1440c922424c37a0fd508b0ec82020fc503f49c92253e4ce5e14f4f5b4e193813cecd0e3f488ca4264e5b0eda0b620e836e0de871d385cd0e3f488fa4264e134db936937ad37229f8be5364d2ca413935a4dc4b231b787592a6d2c64db928929fd35a4b24a0324d837a82d46833438ff24388682426897f4da876f4db93891c4cdf643146ef4c0918d1bad36e45d46cf4e192611a0d0e2199cff2413463b0d8a0b518cc3b20fd445b0208459185ccfe2768bfd146ca9a835450f058865284f445303d81ff46a935e44a40633858e12316402339a8efd005cfe6432401335d8d7e0b98721002c01670e800a71698b6004401b02581d5004c0220029c5a1758006718801670e842e07f84520049c4201891924d791c247c850e) (ReplayFast.packedGroup 6 0x107954e4378f8665c8be2462996d3e1ccf64154be32e18be1392c7ca1f587e28ca80260d48f823929a3a46d8f7b1019809392cf821f287d61f8a32a00983520be8c66423a30a6758e4a101980a487891630f9e3234c841e56b8bba8d69a09392d08e1f287d61f8a32a00983520d688ae8cd88f60ed993e0fe821a107a1250d6d9aa3e0994d0d4cf7633e928230f9e3e0d4a13266699ae34b8b6e0be8c66101841e5f0955e4a28baa2ed98d63c199a26678ed60d643533dd8cfa78f91c284c8d2e0be8ce20d3835265591666609002238938e3f490a60d189cb2ea8ed265d435333e928278f8d2e2db8c3e84c82fa31983526838406603841e56c928a2ea8bb66508f0668a9a1e3b6835b2829ffe79743534a08c3e33e91c20d4835a22b88e223d83fe63c821a10795710d6cfd20d3a13234b82fa3198bc205299c610795722ea903e673414b3f481490d4cfd20d3a35210197ce052c6de48640275989612575961e009814a0d48f763e091c659a4353575814a58496620c08ce22f093ce4f5835233e928234ba1324458c3e317964a59b921e2f98d0e3f495e27fd92c24b6840a28294ba2ea96590d4d5d658496620c08fba8ab9669054d0de798414b58496620c090fa3ee966a3e0a2ad009d6120c0961e58a802643690f643ea31659b8f828c6402758a86de21783a60c08ce22f093ca4f481523dd8f823de8f8659a8cfa4a0a132317964a78f966e3438fd27229002238923e48c923a329939a4b591d645f90a671887961e683de37c8e4a27283520d6814a009415358a86de2178302338875a481921248a9c227228be659b8c5e46d928205462272ea8d2d1bbc35628288f21bb5e4f33e8fba7935e5343d91b578fd00a41f4b233c18b214a2c92a08683fd46dd28a34a8c3a30f91b54a2ccb632c892e4a2892e43255a73438d0a569535f78f935e794536b3429369462cc7a2ee8d31415cbb634b4fd73fd8e864144fcf08d83f92c8c8f63b69e2d1d5ca9e33446ef07b82f10c1d0da43da3110bcd18a0fa41532f09ff64f493ca58a95e259a86de0ea88de3448cde3e08ff6218880648c923a48a920e47586ee32993662c887561e4879a0fa90560c182f23f38fd605480be36aa2258d8cca64de635f8589139459d96e5848c664598a7e0e29c6284889c62ed99718d6cb6e2ed8baa6869a262829ffd8d5cc3e34a635323888fa5f363478d1a3568d49f121639ced8d5c54e15e857673d6353157856274463478d19e8e730856a79a63478d19cbe1609e718d3c54e15f85767cf634b15785667e16347155855273263430288dda11f633f08882c588ecfd25875fff3368a862908f2e4b3503f3438b6e28292ea30b912640f92b688e879a03b86de55c8bb63b4a0be6725ff70d5834e5785eff3368be537ecdfe37e8c59241cb5e19b8b5922ac90622a51f77bf9ffe47d9ff57ffc7361cf9ed17bfdefe7ffa0558cecdd216e847d8cdda3a23e98098c9d6128c997b58ccc9c6718632f1ae853d8cac7e21f583398c9c4125534c1b05385e214245af16b8c197ffc72e7ff6323244a0d98c7c6c6174631765fa31659a631b2c8922e3d692052c8c8622c86313674a312598631766a9a3a8c399d58c4d9a668da30f48b88e20d386de47ccfd247c938d8c2d9aa68e966a8c1c34e1b788e23f4921b722921a1e64347107954d0cec34600c8339445d00a2469116470630331892cd8a7e29e5de52fb05b92f98bfcff22a661f3397a1f1462d18a2ce62fb058853d8bdc9be33462f306089c22c462ef3e097718bacc5610062e737d8dbe36362e323aa20d38cc09a11f4e2f38b8e3236351174208dca43c911643362df372a2db3948d8d5dccff65dc4d4f353a11627362d719a8f018b4c53220f4eef4a191a53b9ceee3b98d8d8b3cdce27e62cb0c08a418b1c3b208a83f18b0ced23fc8f5a892909e07788ae0ff62bf2888c598aeceda3d362b7079a1dd4c5d3162b24deb37a93958accff64bb62af2249e258aacdbe82ea2a735a8fb58a8cdd627c629f0628e8675a629b201a29748f937d8a4cf663ed628f05681c58a2d02243562872848b598a0c1120d9839989fcc9a2b2627b197a10189dca864bb627330e8c560e6626f02789f589ac09e899cdd627f6263282a0bd897c9fe3738b19089c22608b805d49cc0d649c625b08782c5876e1da3a562572ce82623d462533f4a1b5893cdde86942c32ec8a6e0b089de06b805d892cf5a4aa8ff23b490963098b39891ce523af52cb43b92c9890c9520fd623f4ad9392428623b0d3838988dc09e27e6233343834e3f492de4e5909588bcb2e4c6909588ac15a07362273908025888ccde0bf8f822f9621f3f98952435413b0308139886c94688462170108331884d022432518b4ad9189404d012334620f3b5909d882cff242562072c3809e27f620302581c587fcc9a42561fb14b883d4d0cc6e4d046ff40a86fd87dc04a0cc61eb36fa0ba35a8fb1879c03e04e4b533988b522a761df2828b31872c092)))) (q (q (q (ReplayFast.packedGroup 6 0x79bde6e74685767355e6f16385827a65cf33418ea64205cc77319e6e7ca858e73c5e6f157856274b5cc779b9eaa15a9cc58c5e3167af856274e631715a855e73463137cd9cfe1639e798abe3128ab9cf61599cc98abc5728ab63137509ec61589f3d8c2e30a15a858e7a0630b741855e7365f9f0a682b62d75f1754396a606298557a4df167a4855e7dd5ed77e7a30a7b585867ae630b15d857e8025f9f7a49f9e1649f755c7cb9a348556b5c7819606195695c7d4d2063971d8b2debe74e857a7df62af1659e7143cd0f230e9281896c62e888ce6a14e61bf05992d6071619b0258341862ccea06583dd49cce0e49c46ff33c8c6e34a42330ed883a20c86fe0fe422b08c822a0176123027a0f305681c97ffc44210f84fd7fdc0a23025eff02880aa2ff5e63358803636183323ed8bf9793cdf638d8d563c05e3f12c8fe238390d577fd33e3d349cb1f589ca5bf5cb73268b2d272c7d61f2994e1f887d6272841e58449cb72d802631b8cf23b287d62725cb70098c6e4a087d665f49cb34a90f643699825538fd23fc89ca84491fe2ea909665b997265d9cb34e492b628a4deb2a18ed22b28dea4254dd731b8cf24f28f6a8278dd56b0cf6a65ecdca3ed53d331b8cf24d8d16a4d88bf9375cfb63758bfd4f2cbfa45a82de4d8c0a60cc535f32c8cb620f52ff14785c14bac02a07252df01884b1185cc7218552db3598e354b5c0960278bfd080d16608052cf71183867794c2f4ad8c2d4aec49e19c4203080928b45983fe0fe837683c523f4d490d1081c206084805d046c11a042805d488c09a8ce504f3fd904d486c15a0904eeb4328eea43352074a683ce4ae51b73318b0d286c3b60fe421728682162d751670eb836e0fd516343689a91e6c7361e6515f3bb89cd449c3ae86651171539f71415c9160fe503f0db921d3decd06303ceb24204b23722876e48b4a7f0eb8cd128bc08607243532a18b350d1c30278943071478831054c3ba1c7414b0bf95d5009e32a1f887d61f2802605290da26789a643d90fa0d4815265e99a60c19a3668c82f62249e0e101841e23d980656a903e64c41533ee82fa054994e0d6a2ae66a41530be8fba05483463e0a316107a1263de9a3a0ed83fa087821a6898b2264f45a33dc871d0d1c2fa660997e28185a20d14a0710197b5168ca0678385a20f59cb1281c8e223d995640f98b9168d446512889621b983a1689955054c2fa3198ce27898be677f83d6101841e4b08a7e72d8f5a4dc8a06660997e3f48ff20544a07224888a527949a60295ae8c5989a168c1aa48781b60e2c37686f43533ee97665bf97125db976a31982fe3f48f828888ff23379dfe4b08a7e3d69372054d0963c59045052c7ca1f587e28ca802605297665bf97122f08c660d381523dd8f825da8cfa4708d2e84c97265d49e3e1b7976e3438fd2238879a48885a24b792fe28280ee5d78baa53841535d996fe0bf8c6605494e23e1918a5d597523369efe4b092d64aa91264bf83520e28b6e2ea8a42484975d0e2cd2e4158cfa3ee91150d4d18a5d48a0a28b91665d741530d397665bf82fe3198bc20d4975203b838a457916244992aa83a8c0e2f99efe3358c8a5d58d2e2db8b9a5d78a0a4ba8b323f481e605443535d996fe0bf8c7a4a08fba5da9e624378412054d76e46d9691052c7ca1f587e28ca802605283520be8406281815231e92823ee9e6210794f656b9e5243795b1054cc660be8ce22f992d644984064b0922a481834e0e2841e84894f679495b272295724878c3e4a08fba05495ad481c41e5574a071f287d61f8a32a009835205286d228151172718a3e4d74a074628f8631982fa3388be610192c24aa8a0666697c26678b8679499ae28a91666684a2b2e18a862829361281d18a3e18c660be8ce22f992d644984064b092aa83a8bc20d3838a03a8a0644597b65fe97f628a89c62e1a2ca48192132e18a8686292cd445cce279499826839a1e2e1911668a8a8628292ce2cb8f0e8b251172eaa259281d18a3e18f5a48a8d0e3f492922818a2a44583a67229002238996e4bb90a62828a823b399762ea8b5928ad7f603a8a262828a2e28a92076008baa484511703a8f864818a262828a2e28a9116484c2ca89b9e35445cbaa44599cd481d2064a08d323ee8bba79890de682520730f8c7a48799c50d4c14a1f287d61f8a32a00999a610795aa10198067949a360d4918a68143533e19a1665e82f62e18352459cbaa415de4e34b43532e18c6a6888a862829055052c7ca1f587e28ca80260d4814a3e19165052c7ca1f587e28ca80260d499a665e9a16052916710795a9445c91626a414b0528b6e2ea8bba6889a062a18a0a31a905668d91b61019805415da22342834e0bd908e3f48ed22cb84064ab92b24ad980650d92e24e49c8a3259ac242999d23c188ae40fc3b6392c21a0fe414b0d38d2e34c8cb630f84066019e5248783f668d99d222b81490d4c7ca1f587e28ca80260d48e4a65f84065ed9e526608ff2) (ReplayFast.packedGroup 6 0x893cd6e26e8d7a26fa421204c15a030823910ec0aa893443710d843a20464e3028a485937c15a08e64db0b78721935cd6235f8ebd934e18690e64cf864a2aa90e64cb8129fd615d9ef1931cc6e007a1a290364c3296935a27e64bf3a386a20639d1d322c17a1514ad310f844616f4ac72b18c8a2b46193295a1911d9c2de1d9871d92ec2de20e64b72d08cd192cce5e3ad64af36e8e3692acd663ad64a73558d763ed648f923997940bcf6640b8d568a4401743d892600564a33558d763ec649f1ed8725926e1420588cd24078541925c49a19c64933728dce302648f3568d763ad541f344941d922ce5e14e6487374847d920c162073647f149883d91ed00a42064770888b6191ccdda3ed63bb8a48fb61c38839141c506202598f4d683995f5c8c622e998d5f1e3ba5f197d591bc996607904989fceda7fe93463d3615f2e38eda7fe934686a5ffb3b68351323cc8e4145feb4cd933a3d6929a4268c8f323a27d7d3c94e857530f43b930d762de9e8d29f216fbdb566fb8f226fe5d7f7669d7e1579d897cbdf2e7d39ffa1fda0097cbdfea7cf87ee7cb5feb1fe87f27fa613f26e8bca3165fff3a38f4d7e9cd6235c8e367ff41ab06a81b60175f9731d831e84f42eb1c082e97decc3a3158c850bac35e0ba5dfb0d980e525eddfa260897a7de9f8e2f69df577ee0022619fa677e8bda7e56003783a0022f6a0115f1c8ba5f1410329e8a6e370a1a503fcbc233692e5000c0fe00081018acced2428931a0d4541f0eaa2b1506d41a507805d919d24a30ea46591ac93e82d63570fe83fe32da355919d00a25590c9918cc7a2e88d25917c3fe0fe8c3e32d8d255c5c8be22c9715724c37a724645b2eaa452915cc3634964530888ef62d9644f2ea8d2630d8c3e2d78cca0fc6333336a331912cd72110844635f8efa19d57c722c88be5f15f171af821204282b955ad56a7c54fd73398fd5892d0de89263b7232a3b54e1cfd24e164470db83f18d2c54e8d24a8b26c8a890c4c41a0c4640b3fca4095c7ccf65c7631b39aa3198cac1628ca62430dea241116c42e11649031948901910c362487640f31ba40d90fcc7e4a063431e0a34172dced272d909d2d4ccd205c8b514c8ca864c853332a18ce64cc642f0ed90163418cd18c5c3b60fc60a32158fd581dd0fa1bf542f509942e3a39489364cf823648be5509ce863a2942537acb7637a5faf26d89be828539f90b939e9079fae43da426501a072527948626da0768c5949290ecc6e33c91698c5cd5e26d8d823ec8fb631b8cf22ff832a8c5642726f8d7a26e8d6e2eaa4262d760773a18d6e26d8d7a3be947e271a0765298ed2523540726d89be33d8bb62c353db4f68406501607326d89ba31e8bba04c8a6d7ebcd6e35786fe3e1918a38d949e5218e867eb947e27194917ebc9b681ea0723d086d27eb64372718e92755643326d8d823578c762ff916a0ca8fb54e7cd5e35ea41e3ae8eb626d89be33da4324e781be2ed8b1190ce432357a41e35e8eb633d89b631f8bfe00964339078d7a3578eb633d89b6360a43231b916a47f8fb60ca939d90cc03a01683368dda42f4eea42b1029401820cc62524607f81f9fb63c5a081909c2223bf8b59908cefe2da641f33e90fa706a3174f58406500539f4e793c210493a14e7c406102939d8c4e3168c4641b113a2ae164a309208c82233463538d485c1905d01642051174459ea9484cfe648464134058cd1484c36a3164a432828cea31a89c60be9c6229092c24aa921186acb8e86a640f33c8bfd902d0e23ce4803250a2111ffc80232887fd416c6a2902504b4128c8e416640b3a28f4d8e0c16e39aa381901c9fe2c3640300f81c5878c09e373a1e18ffced267c63fb67f8ee267c45af05885ad847c44a111884110cc43284763f7111854235e805d8fcc16214d63ef20787958facf5e1bd63e72ad96b18f8d12e46863d336ca3d1510c072510635f8d7846155ed7e627197d953fd4fe22e95798e9e3a65fc63df23b99858f6c3ce60563d72078461391ce4614463d301d84618f3ced264a63cb450924d8f1d90207995318f0c25202d80f18efca4e8e763bb23588ca22f97b98d7e35e06663b723e88e25f263b30f381998ebc3e607c63ab02ea3918e9c8de66f449302e84918e8ce4e144639f02f861a8e4639b1f084b18e5c6463c1639337c848d3a8cea2363638f056823d52cd4b253c8406535638b05b8f091e5c07644347931e58c2a1e4638705b864e14f62d73948e0e2d2a2d58e0c65e14f637f03d928644c637b24a8e498ddcc7e47f63733b8909d8dbcf6a1c760f3021829683c636b3948eb5404cd064044a632988dc202489fd8b8d0028b85e3f0359e3d633d8ce48b98e98d9c37a24883fd88fced228a8fd288f411731d81160c983998d6dd127a385967e1635314e854605885d18cec0923708a6227e63373978dd216a8ebd8cac5a602681d58c6c62e14f5d277a8858e74962fb376877a3ef5e9b39aa2f979bde6e7b09d3e15e9f81)) (q (ReplayFast.packedGroup 6 0x4cda0bf4aa8f5a82f8c273099095951ccf695165e333b889697866ab30e8d299a9ccb270645070e9886614166a33fd886a141669f3fd886e0e98805883cff288366970eda6959a6dc82333a2419a5c93e83766932e6a5d92d4cb524354b4731f837a3f9895289092d298286323308d263168b4662f57733fd86de2189771974e04e7b485667d264934d4a15988dccf24d6a4c5353c1b2070805d26bc9ae35361bb214a5d131ce1ba0c34bfb9248c0a2fe8b0631ca2359a3d0be19b8f058efcdc227f4a5729589f186bcc7e34c52f716492f57ace3be1175e0b86b8969774c5664bd5dbf071815e0fc474b76fa68e9a4874a1cb9e0976fddbe7749ece1d09ea9774c7321d39eb176fddbe770873677466939a39e021cf9e259a3c7521d1873a7fc630b214888661962af8aba30a166856e72f5e43020807a79046f33d786f18f8c06e8f880f59a2cda21176687123800e1446683438a5e94cbcbba4cb667f437a1a93f3c92a3f3667b4c6a37199dc8fa88f667324b90f199bcf5a4aa8ed287f83e672d666b4e28e123f566673a1869689f66630309219308c2a60eb83f10f2ce862a18cee3b48ff23438a0a28aa22e4ab8c224a68e124b98aca0f29051983cbaa983665f0d9820e0fc62b32dda2b1996c5663db66571e887150c2c2d20c26653014803a073664f1c5914e0b88399461c2da0f043473e083450fac3ea2a191858f8e3e2116664b05b8545991c0ca12c664305b853598fcbd22f1834198ecaea172598f31d832666365b73da87190b2c1ba0b243eb0ea835623783e949ec0b6019825203d49cf3678432273927a46b635b8d6a5b58bacb528ba582731d982539bce6e15061ff4aa8f5a87f663743d86fd98cc0720f6819998bc0be17b848d8d6e62e8d6857615e9d418d6e62e747858e8d6662f164859615f9d1196de62e96d9cc2166a35996dc58696d662f7a79cda1609ec598ac0628af662724489321f966234028cfa43b907d987ce6e14e661b0b68331985c36286ba609984c9ca1f961ff2ce8b36309a1fd983c21e9138cae32d8b5e31483f1982c3620ff660740890c5980ca3a27365ff0538509919c8163c247b71ed9271911c3022229cad1a0cc161a04e7339c853d8ccc0261f95ffb43ba4655f5cb767fe57c75f597c5828d0ea8286157318a331322c3ae911464b39c8c89076c7b61928816076a15615162572e0a25586fcbc686f5e630159e618b0d0de8b04e5b96c8e59290cb7629060a3339a0a139dca9239d65fb250a28997dcdda3f0488f223a5e196dc58a7324bf72fda5b597ce342938908597bc51e1ad85c997acff241465e72f48bce1c74c2b42790a23288c2a30982f172dd0a23099cb5839ced26494b9783986462e565e33a2905196dc51a2c74ba72e9a5b5661cdd21198ebd239c8e666162f72f2a2f5977c56a7c965db2a38b61962ceb24215dfb3fd8e8a962449f1279df927bc9ee2ff4b972a38b968a150d32508ee9249cfe624990d15b2c6be5b265d71af82060ae5227312836648952ff1ad92fd4acc6b661c4a474ac928e29161fb148a1fa01765d32199871973ced25ce60bb00d80560cc507705981d5325cb8628a8ed22a18a0a4aca22e32592e11c4c71293ea0ba41d44a712980e595cc8c695c534b30d8b5d45bd16e4d261a32ffa1a22fe431b22e88d65cb42eb0c682e995fc6b695f57d723597d5958c6fa95865cb250a5c74958c3a4c365c31f0927196fc47616f65bb1b282c596dca1291465b3112844620c4a472828b7229165af7e5805d96acdce37291693d4ceda3d465a70258335965cb7a28281ee96565a311986ca174659f3b3a261276c4664bf4617185877e2764d933378d91966cd623ae65972398eda0bc65933b6861d963ca0a3f1658b21a9051941ccde941658743f9189960c0c2017657f14785bd0bac3ba0ba625f8978b1195ecaee89b65772ed8ec995cc8ce630656f36884615b8c51e5b8656b2508305959cdb6118656324c8305957d2d6072655b2afa50e4114c8f45e91824a8937e32362632dca261253cef2253655733da55343f9c19953c1be2c5654b3eea055915ccf62e6a45686765472e68d25950cbba3b2653f31f8d2594eca822cb572b27aa4394d1c8765ca4f533d493462ce65373bd894d228cbfe2288bf994cd33e4dd526b8548c59448d12249a652f22e88c665263df23ea3dd94acfe624ea289949cdce27c581f6078995040ca122e98101948e1ce44e62b731e8ba23484acf9438acd2e2cb8a2a1a2b5947ce863a3951d007cc6e007651b31e8a122e88a6d285c9ba285651731b92d6931494f3f9894e43565133a38ac9461d2e6461650f2708f7690e650b2ea8ec9941c2fe36465030ad829e19e64ff43f86fd66fcff23fd99bd93ecdba38d64f72a180fd3e9cfa63e78ef1126c49a1af867193cca864aa92ee93bcc1e82f62a73588d863ed629b354a2a55dce29a5dc64eb3578d823ed64ab354a4a984fcd6e3608fea84f64e73588d7238d642337e8e35) (ReplayFast.packedGroup 6 0x2eaa23e6225523626952290f98729d1841a1099675548d4ae59d95da10794e552bd4ae10295bd545c8c62359851544d89a54495151c4d00a1c45517545989e5c0a71261c55174b2989d544d51254596be101841e5e0a702546551354495171f495f1544d89a9cc95129c890fa248a355544d5120058b922dea762546551307798223b5908e33ea71e280951261c90fa2488d2e9a1a06e23a9861544c0169c7842a23498625469002983a706622550f3328b0d3ffc956086a6093fecffa3ffa1d9542cf5a4aa8ed22e09cb50e5e11233ea585079c6461b5401761d839600581e661c950a109841a59d983e18ea6b2280a6f25b188ae07796a260886923f4a0d65aca71e4e18ed68ac93925ad933e918a1aa33e96c1542c1e661ca70e079978260f863a9ac8a0222b81de542a11233e950d542e0d69c79512548950a3f4a2b25458ba2918956b9b7a1ad543d83e96143eb2dd8e863fca6823b4a0be4d941e791098360fa81e653943eb835a44260d977a90f97863a1a71e0938b8e59d81d20fa956a43d977e543978960dc1e6546840a5af556b835a43e3b08ba2284a46286b9d5a32b827a2d7a2867eea382268935d005d8760e580168c2551f06283dd543cff2543401700596bd543cce63a18b8e2a18ed29aba0be09e93974a58ac9005c016543a0d607981d290f8ec29c7939661a9866615956a33b8e863fc8b8e1f39d5a6108ba23f48dea6165397102a43e835a71e4e58cf23b2a4622db951e62098865de987a0d887ce3b4a2c2611936623890a686098363dd9825547e0d690f8ec270e98994e5c3a6102a0d690f8ec29c7951e7008cea70e98a2623989634390022a18bc21f38ca6613939648b5c3b0628e8621b9d41700e0d6621987a1f38ed261188e242987da60d551f835a43e3b08ba2918a1ae32d951e5de899e852551f0628b8e7568e865e18fce8529822268869a745550f0799519507e3623f541e78358bba46289a670e4017835a43e3b0a71e43d9e5298da132462a1ae32c8cd60748ba200581e6544950e5319516547a51e5398a8621b9c0250793663f541e70fa81e65a943eb3b0a71e102a29e5e141e75ac96c259d96ba5ad96a23fd8d1207983aa2f083e98c2d8760e596be8c28f933e498718c2e11233e8cb62eea0d670e918a61c8ec25af840e8c290fe5e083620fd90be817c4f281043970e595f157dca4e10c43979c898765afa73a7948c7a4a0a75a9d298a257d8396462a1122eea60e32d988e440a37a2dd8ed261398223c188f6267a05d0e5cc7a4a083959d2e75a5afa73a79495f2627a75e9d2a76398398899d7ce8631e92828358ec27948b262dd8ed29d2a1122ee8cb6821a37a3c1675b835987d9cee73a5af55bf10495bd9d1e74653167574368d319d4ccf6706674f2eaa1ad9cee73a57c674b107951952bd4c610194ad98ae13698a674710394e5722c62a9904a7f2f48a7d429cfd24009c8a1dbc76e4296743337a741825c15a825660301ba6019d0cc622f949f702989f50e5c41e547438f0e5838e316673f014805a0f0a2f59cec4065e06737546841e57c67335e0a72b10196bd9c7e72a1f898729c7a71a9ca510722c91059cbe636009672b57c9182009a7219c9c6fe8cc672361c84225af671f43a98999c6ccfa9c5d0da70667135e0a70f10396bd9c2c6fe009460318080be84ba3eb07c914a46e61932bba1917fdc2b62bb81d1038ca3a01b8e8e273407f01f80e14a1ccfe7fd51330b4a3e903ed28644c80f9573c64285654b7573818606594b5446cbda01f82d23d7874244655cf52a818e5736707282a1c54a8d2a28555ff702a9ff5887e242333a21d9c0c21a72466ff0e28c599beca0a2df8b39871cee287166f73c58f366fc66f324f8639718cd063aca4154dfc2fa71852a34b092aa898518343686fd45ec21a08092d64d682b92d4d25a25190223158b520fe4c9b4a990512b3d17a46092a24df90524128c9a2b366ef0ed8cd13bbceee27566eb33d8b9a2c466e743e8d2d9b8cd0233466df33e90fd5ddd7760f74c230d8908a3088105399ce662a761232bba1219a1cb4a3c16603367a601393c3b6408894620f4d3f37c8e4e181a6850c3e13a85fa12e34f830d7c3e0527d286067c366db25582364358cc63338b6a31484019b5e34616f98719b4c42261c66cf23188ba66266cb112844621166c713b83999b0c3620fc4f5307a8f519afd9763b698b995cc74e265512344889955e5d7965ed57bb05c82415e5d80a3e098055e4e5725e597ba22d97915e5c8b2230979595cc8ba95c635f1658daa8d766bb15c9e69928e4a214658df09ba125294d9fa67d8f8265940cf29480ce2885227637979a23798c50d7c35e4894b3f3988b3e2a764b70fba4b58b3cdce2ba8ec28b389f202986fe41a801d810e04282be0ae80a8f0e80b604380ca0423cca0458d2e6ba8d3a34a7c466bb7a39ec61569e719adc91a43c647f017852291f449301a8492293a0999acc3628c566af3b48b823fca1aa))) (q (q (ReplayFast.packedGroup 6 0x21a28d585d6160be9705457cdb6457845925bc95e055896d391c5e20538e455b1d0be9a149ef33f89ed08bc44645995da8fd8536011822e4a255ff3348c4a0fd55db111802e014816e4a254a743ea70947acc82049839934dc26a1aa91ea858a1ce8268d3698b549f197a389523c3ce874546343a88d288349db1ab89d9512cef69b654072eda45d2fdccfe2fd519b33e8d2d2ffcc3a856478345a87822ff4c0726d803a016833293a8c052b0d19a31592590f1e43e5c040ff89892ae4a68cea2a18d0a27192a203f83c62b0539f26f8bca33ea411291ced243990a11f6c18e75643cb0f28a461f681be26d89be2ed94491f6c7da518939e5058a4626f8bca0f2a42e35e8d5e3ae9405512ccf62c4539f500939e10193d550ac1be3aca5ed0f2c3ca4e7c7da5188c7e4e794160d88a0260fa13d4e7d402103939e51c43cb5238a4650093d652195fe51ca0722dd947e29094925c086fe98d949e43683ca5294a474ee8a4651293d5415c3b64154a474ee8a4690a9415291c7da5188052011a6b29bc82411f6d48e57687da50a941699c94a63b4a43e43e92821bf93d631e949251f8a465218f864ee944b107940150ad6c61f6d49e57687da43794a67948eef4e794151f6c7da3d787da500949e26d803a016a40e0cc942a152872a2f5886e33b83a6576948e26d8d7a35ba40e90ea6361e094a63be8ed26eaa0267b2941e0208db63bb846150ad49e21b95da5238d7a35b8d5e50a8eba3a2a6365298efa3b4a0451f6d49e500886e00e805a52487da4f583360be95da5238d7a35b9e2a43d94a63be8ed278847db523949e500886e0e98cee5248bc250794865768ff6835947e8208a9a1f6944904dcc8226d89ba04d8a6d570e67257056c790795d95b0df367c6857679e56b710995a9576d4725ad940281c95d94e5d0e64e556b751c948e5b196b65b0570326d803a016a40e90e96eb3ea83315b0d5fe50056b772196b63d79402527949221483a63388bc250796c2521541f3fd8d0a2a1941d5b1d472523947e50094a643993964e492b628a948657f96c38dd95d95add0ea5275677086a6c157fc4224f555db10993b9570d00a9cf552f903a34290e55170eaa59519ac66a09052c3906a2ad40dc86e3f54bdf4a592c22af90362f7539722f92e9291c9c631992a2898838629152eb4008ed2427528f405928d4b8cc6621ea5054a4cc762ff528f0eda2f53dfca028cc4f5f33ca4313b7e40e1dfa439390c92a0904d9b23a9e2d317ce5e8e14c2f4b5a28d2a2ccfa3484a4b3668a3a01f4a0f28289c64cc49b304ca5b924bcaee0724157055892a24ba0d6643492f24a815624b990e64f8c7a4a0492f24b892a650991a4a4892224a96e6437886e3f593663d6922e63544373428a864bb9395055c92a24b99420558c2e24a90de10d953a5ba841e26c443790f892a30b95364b89605055c92224a98d64a4922e10d8a0e24a92925458c2e22b953605596e5283d38a83a929240095163188c2e24a8a0e43e8cfa5768d2e2e6991a2718cda4df96e5283c382317953910dc92a10d89b3581a43e64f44374a4922e30b892a54d95164a4892a22b815657092925458cde4e28e128bb892a1f698b9055cb924e28e123379dfa4e4933e4ad938e4a394364008d0e3188bc20e9886e9a7a18210d92e63f590522028f5e3df89b2390815614491ca474a14e2a28a0e3b78e228958a494b8c41e5b952932678916248892a630892e63e8fd230b952e22b86fe63b92924a08d3234a98f65b48b6e3358cf63fc90de86d98e64e28e86062929a37a8ac663a89c62e898e14a4cc7e57f841e5b450a705692ea4864c5f5ba841e5824c2f248892a635a60e30b90a6245892a24b88ae5b98c5e4379941317cc5e650a2524e28e1263c990e21ba0d63f59919317c34e31a8c5e6508bc23438fd2894938e4b88a0a6494c5f65099323b2a5762db99260f2991930bd0a624a892e30b9946983928243e992e31e8c6e3e1991664e992229096ed30bd6764368d0e429892224aa60e1bf918a3e18c2e636992a64d9912647834e3f48bc23198cda28289c64a4a0ea4df96e930bd0da3e1918a1bfa60e429892224a92823178d0e635990e646992664c834e3f48a0a28a8bc230b5677245892a63ca60e40090a6576c92e24a8f0624898d664f9926839928243e9c0a3178c7a88c8a0a64350a724a96061f6891624a98f2248892a635892a62e892e24a88ae983992642996e5545c92a26786fe64c50a76508ed2429551334198113e4dc9a8b8401762695165448f925afa60e576967631f8c6e005988a62495f2290987e3e190fa9b4567700592564a091fe61c986222c9675576c016983a0ee548982256f987223095da47f96755a8d3924ada26159de71e627988a88f987d576d5be61c8c7e61b4f936268f925af55bf4a08c3e4875523251a5c53e4cf9290fa735544d5126125517544984a6269522005951233ea71e5e0a72a57ca43e7218c7e8dd98726278d2661f9516) (ReplayFast.packedGroup 6 0x2f480ca20f88421e8871d032c0ca69780666b584e60229b220199ad64889b3e3cd9b3905fcbc63108c3229d8a7a2bb8439032c0666b580ca1389a3d032db2a0608bce2f487226c980666b58bc603287368be9b45032c08a03a9b2a0199ad62f18c4230c80ca009817e10e915a85ba63a29e417f6ce808a6c880ea3108c326cc8a7628e898665640cb01984e66b5408b01984d66b5407f2899159019c07e6a9808a019407f0a39b3a019807a01f9a7605f9b22209919284e8092032417f13b8065024cdee98b407f01f8066124844e13b85be1708afa83c407f05f9b3201f9b460a39b3a0198cba3108caa30c9b3629a8a3202480866978b120f38ab25d340930a39b3a28c844e1248066024854a2f38bc604e87de4578fbe2ab8dca6cf417f019807a13b806620985b6032c4ca6c140930a8829616f407f0198caa30c831601f82a6349407f0c58492152807a0a39b3a368875211891a284591420199a760e49b220249b3201f8a326cd82b25b19a5d024c0661248cc232e8bca2f4809216d9b0611080ca06a817d0e4c3160938492152807a0a39b3a368875211891a245080660ab9a5e050a3b10c5c492152807a0a39b3a368875211880660c59b320e49b0613b85b70a39b3a37b8066024919284e84921138bc66c8a62e69d85b627f8a5a19acf466cd45b73588dce63685c50e4c4ca0194317124854a01e828e6ce8da21d48462468a116464a13a019844e2f18bda01f95aa28984ee1329b226c18dee98b9a760c5813a02185bd0c5cbc60098492152807a0a39b3a368846246791560e087de0c58426658428f13e8065022cbc62f483920228335019da3e01a844e0199b2220991a244b828e16d9b3a62898f669d84fe63a866a63758eb6c8849211385c68b598df3c89b41628c49211398fa62885c516ddb2216d806a20991a244b84ce6c180ba0a180f516dca266c885b66d08df693e849211385c116dc06a209919284e85b63cbc5f28ea428f01a88264689142464a13a124854a32e8bc632a9b360a38f466ce8f2e2898a366cc8dc28ef89f20278aa22c69a5e93e819e3798e0237d800e6c19b4217c848d3cbc28e01a8826468912e03d80ba16dc4ce6c1406768f806a12484f21ab86ca13088266ce9b0646880ba44b8f2e6cd8a3e3cc80666cf85b66974f2f3cb806a20991a244b849211398de6cf98ea63e85cd63accc232f8cba32a80f63c3825e6d09a762d2a68e57f82453cbc06a20991a244b849232a8c326d28d223cb9b3e637c5b669798a209b80f5628cbc62898a3a6cc8aea949584b09783e653d4827124854a826910e36c8da21ca9b462099b3957dcdf6644449364b849201a84ee68f44936ea98a264b8bc657d84f26ce84921b584ee13085d668f9b0610c91ae465a68a1ca98ee6379a5d124d84a093992e6ea9c0a13c9b3a70e98a236c8c4a61ca09a13b84c21af91a268f9b06608912e02e849203d878a2308a3e6cb9b360aa98ea69d861a6d0584b64b984a69795f630c85966cf91fe3b055f764b90320059cb6697984a13b9a3e13c95f66ce584b32a8c320ad8d2557ddbaa6288db264b86d6130984a1759b0657d845d63ecbc663e5cb71639b2970ecdee1309b05702ccaa700cc3234a49cf28e89cd6ead92e32a8c322698d29628d8a26d18bc632a8c3234a993b41aa4a164dcbce2f18fbd628d9366289b29209cbce2f1882564ddb4664b8cc232fa71e6d289a661c99361da9b2a210801621588865a959372f199163ee592f64b9b2163bc72a1d498ee6a9584b2f1872a1cf87526c99aa6612a5e5624cf82624592f6ca85762f1992b009898661c591740c8015644cbce2f28dba8b658fb2898a3a28f9b3295e9b3563dc0b609880f563bc09698f4d3717b8d3563ac64226890be78258e34109899636c0862f28bd2056a581630d8a26bd856e6b558a3164855e6cf589f30c8cd1625d1ba45281f5623c5527504573623857273b856e744457316685727c4588f7479f2215a9f85621d88615e858a1559e81621d886736854e7415887156857e72f58833548d563bf587b011805208e5423318942161dd0e643a9a395ebcdca1734b4f3108b4e33456fb5da8f825d9511f5be995e10397ad3a5d97e43a996520bcefe008882d209cdbe3ef48234478e9509dc8262084067019827603d48ab22a846119ac15a0a78b4a0358669434d02243452275e492255e2c0768d756c701ca3d9273c06e27355c31a69789457c082457537f019a3c1446c66e5b14daf9ad95c1127cdae4464113044849d319cc664df586f31ba23536acdaa9964e471568e4561ac5aa87c5133267a7091d0c74244c58670a7a121204c29620452f71d192f501fcdae01f585b196a465615e24e0f2585390983c939cc21e913417b05e8e71613dfae0f2468b1a4868a61c584b1f48339325cd0e3255847342a4f160dcb7689f578b07aa15d5e1ccda8c0577f337a2ed5b2c10a5b2577b33ca5155c1c8d68f740df12c80de84d41170d881160805703)) (q (ReplayFast.packedGroup 6 0x155a71e0518502060872a2f38bc62f487621789ae26c0a63235291366b9a17e1e8911a1c99a6e1fa8c19032c17e02285560518502060872a2f1844e01d85ba0329aae1da85e26b28db21189192468a17e450819a14585de1fc8509032c076113844a155814614081821ca8cbe2f18caa1da80ca57d908662685e2067913a8589dd21188db26ff45e31a186a6009a6d5067e6320678e866e940cb1da855601d81461ca80ca176e56e1188db26fd45bb11385021a1818216f451705f85560518bce2f4851614287ea1c985ba1e89b8916ec7be86e451705f808a17685e214583da2ab9aa1145db8a6c387b669f428f01d80726a7428305f844a02282826ad828e57d8f466ae428f6ad9aae0608caa15585021a18cba1729abe2c68ab60f596b10a0c28e0a083da6e58f3e6e9428332a818232e828e2c685021a185ca15596b20a09b962ad9ba50a0c5560608caa14086860a385ca32e8b1a5ac817e1ca85161d88072155814619882822ada6326bd85ba44e46632f19bde6f89aee5e28aba09c9bd22989a49145c72a155818232a85021a1828e1728cba2c696b205f8cbe1d8876a421989a1459be24109be9145c07215581460a08ab698c9af644ea16295b428f05f844a0228556051872a57d828e6f7876201c9aee032a56d0a3c17e112808a57d828e0f68f466e7428f05180720a08556066913a8588f4611295f61ca87624439af1092c76216f417f022817e15585021a181826aa9b5e0f6824a6db828e19885be10f8515198d3e2145d5f63d19b710a3db6e0608cba32a9b761728b1a8f9424b05f872a6aa808a6d78d4a6d983da01c855605185021a1818209ea63244e913685f824a6dd85ca391a71e69e911a6e0424b49fa1626aa85021ca828e1458bb22a88aea6da8afe6df8dca0929b7236784621de9add145c5021a185166dc95f610f85be9354517858872a145a56e6b7451739499850a3c68629a94c5022c17e15581460229b7a0a39aa9022c76215581460229a9e6be828f01c828d022c5161ca817e198872a15581462f38bd21e591921f0a17e1c9808a1fa9b1a1768509198c5560519b7a6b7a3ee0224517198851605f8556051872a01c9b5e1d8876a6eb9ae26ed808a36ca3d5145c986145466305f8556051872a6aa9ac602287621da91ca6a79aca858a3d1145c17e1988e021459ac63c89ab9179c7626a745171ca8d4a14587ea17987363c89b71179cbce2f487f5145c3da01c8556051872a2269302491924249385e6858a17e450851698c8d3a09c846269484be6be4663330817e140872a32f87a619887ea21086fa4c085d617985e212c80d66a446631ca8d4a2f38bd219885e61fddb7a9279bcd198c3da1ca8d4a01c855605185021a181821cd9b7a6d9808a474914298c981609c9a7a69086625a684be16f47a715581466b185e6022a17e47887a605f9aaa15585023308cbe20f86fa1fd891212c80d65a79a691fdc17e6aa85021a181821d8a6d51e9c17e6aa87372f38bd21e9872505fc17e1fd8cc232f85021b6884229d8556051872a2099aa21cd8aaf17985e26b1a5c269a4a7715585021a181820f696a629ac46616f4a5b8f28899209c72a155817e1fd8146176873714291ce1bdc33e19ac986875417f05f9aad16ee162443417f05f807615581461ca85b71e580cb03291a1127cbce2f2a2dd05fc17e12e9ae1124cf226bc417f05f9ae10e4cf426c0417f05f87fa1fa9aae6e284921f08391124ccaa30c899e34a43936c3807215581460e4828f0a380890e4db8a10f85021a181822f38bca6eb839211e85ca39495f63639b9e379849242f8f426f04493176814625b896219b83e269f825a18043936eb85da6e285563308c4a9c79bc242f896e258866e0fc417f6ab8556051807205f82d201c8556051872a1bd8d46145828f03291d105fd202032d142523408b179a3a1019c0666b580ca1dd828e0329b2a0199ad63308cbe2f19aa605f808a22088561d8877a2109b464109b3e16ea1e26178bda6cc408b05f83166a9828e0329b2a0229b220199ad63308cbe2f1846661c858621a9b3e8789b321d8877a2109b462f699b105fc0666b580ca0229b226ca817e6cf858632a8cbe1de9086119989905fc3166a9828e0329b2a0199ad63308cbe2f185ba8789b321d8877a13884e66c988426d19a3e6ce817e1278bda28ea1ba670428f0a383172f180250c2cf2e17c93a50a3c0ca0199ad611c8bc62f4828e0cd9b2a6979aa60f68cc2032808a6c880666b58cbe2f187621de9b262109b460c59b32456830a2988a5a19a9b390c2cbc60199ad66ca9aa63309a5e0f680ca1d89b2632f88421de9b460c59b3210e8aa201c808a6c885821ca9a3e09c81a644e91520e183090c5cbda1279722215973d0a3c08a6c89b2a6978582032872a0199ad63128c320e0828e6a980720f687626c9830a455913e6059a760e680720229b220199ad610f8bca2f480c2017813e523428f03280661dd9ad5032ccc232f8bce) (ReplayFast.packedGroup 6 0x32910e464a13a467833e46591e60e48e5e151813e01f828e1ca814616d80c90e4e71e2f38bd2175851e5a78f423c99a926fc9bae193865601c83da6c69bce379889a12287ee1e287266de4317443919647991a2450919e0cf9bc26b383da6059a9a261889a1faa11a17594310a0c7c2257427b2f18aa22ae9bda092cdc2295419b7038f1670140cb01f800e6be849201f819a00380c9066c07e0039a9e051808a0199ae20f68199068d06a3ec419b6a79afa39780720688e026b485f236e84462f38bca38b819a32f8bce2f18bd2311824a3ec87c200987861c990fe20590d5092da9e2f38bc62f48eb241a89f21e19afe6ba87c22f696e21c941a336e8bc69c784565ae9b023ae906a3ca9afe6bb8bda2ba9ae9051c14601fc00e02280663108c46139807e068824901fc4663308182139800e02280661a18c423118c4a0c5807e3868c5e12f87de0fc827a0ae8282539431713982d300386869bd9bed0b0dbae3c89b9d0a0c2ba52b424b160858a6e941a301f84ba386419f6af9bfe2f69bd5066cf266c040cb6be8f166bd40731118bce2f2807101fc4462f38bca3978dd236340733979c41003c08a01980720a3800e6a7857a01f9a6a1ca910e464919e4689196451833e45091e60b09aa20a087ea19a9aad01fc0720039a9e15e828e02280661ca949e1fa80ca6ab400f01c828e02280661a181821ca807e8e0949e15285d2970819a6c39ae206889826e2819e20587860f389926f0906a00341a311186868e0818217495f605b83ce1a18bca2f4831613f811a09e94d5066c08a019807201fa382527a5c21fa854a197828e2f183da06681a225d85ea00996d5068c072022806611186868e0818252785d257d854a1fa872a0689032229924685887966bc9ae6205878641a8391068c24a25c898a068424b0678d5201c808a019a382527854a1fa872a2f38bc6226924685887966b988163ec8785068c19e01c828e02280668e0854a52787ea1a18182174a5c2066872a068910e00389d1068db023e59ae5003cde6443800e2a8a4a9003d1a2450919284e81a2069800e1a4848d067c08a01984461a1a38201c818217495f6197816e127a1021e18b4a6169bc63d19bc9066c72a6b480cb44386f6467407f01f83da032858201c828e022806639a84461a181821ca8bce2f2819a605913a44fa1620cf87966b48e0e067828236385d21fa8dca226878625d81da6b9419b39a84461a1872a2f38bca69b9a724438e0e06782824678d8e17487ea0cf8dca226878625d81da6a040cb16080720a3808a0198e6a1118686060872a32f8caa092910e46491a2465914645091e60b0819a57d80ca17490866a398e26a5419b2f18026022806601c828e160844639a824a1ca910e467833e46591e64689142464a13a45182c26a28da21a181822f182d2174844e40c8dee066865a1188f426a6446332e8c4242f8f0620b8b5e2e6a4a9066ccc21608c4a100819a25d85ea226967e2378489113c72a26188a90b4c58264a424b16086860609a6e605913a873824a0249af1092ccbe32a95f603285d24219af66389afd01fc0720a3807e0929ae2152872a4439192468919645191424799a7e0b0c14209685ee02f981607c840e5a7424b01f80720a3808a019868606082490a0ce0e1948f0a00fa399092c54a39a84461ca8bce2f29ae26c385d238395f6363849e6e785da3739bb64689b8e8458a4a1329a4501fc08a019807e6c3819f1f0890101fc0720a3872a2f19ae269f80be17b825a050857a44391924688026451914261c81f2103981501cc08a0198e6a111824a1d8877a0a0865a12e819e6d79bb66ab9b9e6c38dee01c9a7e98b91ae85c87421fa82d101cc0721118e6a0929b9e2f28bc62f4816e8e0949e11d87ea017874202c80c24809a46845912e09c8a4a03d807e6e3419f0a0808a019858211382c2118844639a824a6ae865a69a819e09685ee16a95023d08f468cd9ace6ad8b9e11ed0be3c142c3160865a1de844639a86862f28bc62f48c4230c83da118847a119a71e5a696ba14f85ee2f6803e6a69a86267843a456868a13882c2531447b6a585ee1199699118c4668e0444f160828212e808a019865a1de87621ca9b1e6a89b0a0f6844e8e0949e16a87ea6c58742410916d113c3da16082d21fa80726c79b0a69c8742605914248042d3119a2210a0c77a1d8808a019844639a824a1ca8cc232f8c46312883a52782d21ee8282160844e6c49aa26c29a7225d80720f687ee2969815113c58232f8cc220e8462113819e6aa85aa1fb878e61044636a09bca066a522024444f0f6844e69e87ee1e39709113c5ea25d83da01c8582605914247b969d0a0db5e6ed9aae6e79b8a69f82826c342d339a84462f38bca3838652363847a88842830b4878e024a1761bc424b2f38bca37d8dc6363419f6ae8f366af419b6e29ab25109a8105fc3da226414715e85826b840cb2f38bca8b9408b05f85021a18182092817e03285e60a0808a))))) (q (q (ReplayFast.packedGroup 4 0x38c4632f90d609c824a066878a354872a0a380ca443919e0cf8bce2f18bd209e87861c987ea00990fe40c81a60b0427b2f38bc6068419b2f184aa12896ce63487de00995fa63182fa066427301c800e3108c46386824b05f808a0198e5e1118bca2f38d8e04f81461f590fe40c8eaa005419f2f38bd220587a21c9407305f8dba04f8bce2f181a202280662f3817e01c8e0204f872a01f828e05180ca443919e0cf919284e800e32f8bc62f48c461e187c213e80261c987ea20590d643f903206781a66eb9a463cb9b0d069c976227419f6e28bee6ac419b6ab89766ac417f1ca807e0a38146032910e4689142003808a01984461a1818217482d205f818232a8cba2f18f163cf9ac66eb9be60f6827a5ac81a62c782722989a5105fc68606085d20a38bc66e99abe6fe83da6059a8e3ca9be205f8a620929a4e2a88272069417f2f196ba32e8bce2f28bd232a8b1e6f5819e5ac8db636f8fb227190325ab88aa29986a61a580ae53182065a6413f01f81460038686060813e174a71e066413f1ca807e0a38146032808a0198316264800e04f8f266b1413f1ca807e0a38146032910e467833e003813e1fa817e3c99bad04fc72a0228066003814601f828e) (ReplayFast.packedGroup 2 0x2e68a8e881a0f9022c3a6507407f3a196b101ccbaa8cf400f04f807e022806605f800e0678bce2f1878637281a1003c07200380ca6f38f226f240cb05f872a01f828e05180ca443919e0cf800e022806606685d617d85fa6b19bae6a483da25da11a1fa8899066c07e051813e05f8072)) (ReplayFast.packedGroup 0 0x51c84a4d1413f22188565bc40cb)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151611834377),(1,14317711826952),(2,14317174956040),(3,14524141822477),(4,16174088808091),(5,45152300),(6,14041897835146),(7,64072340),(8,17486885510315),(9,108737),(24,15903245291158),(25,55399466),(28,14248599954056),(31,7189448461932572),(34,605617491527142007141917),(36,20217631886863),(50,4259435231867411144),(51,15833585258121),(52,1163698193148064452124298),(55,4439649310553496743),(56,1967268544432590345),(62,11439871954783236),(63,1127235968512134779421),(64,1996074709655453241476),(65,3500503712831706249),(68,13629984676999),(69,3843905729190507153),(70,6836920374334601),(77,27970078361),(78,7047339143139972),(79,6556679508621876),(81,8879260249127477),(82,10456782878741),(84,8527493062551195),(85,25954172462),(89,17209452206731),(94,27291900075),(106,3500891359399975558),(116,27425579149),(118,25682597543),(121,8422282870464655),(127,151305),(128,6838846670840452),(129,3500961728144154244),(130,27835835019),(133,14321487258247),(137,3500961729889246852),(138,3735817413582200452),(139,6697835649908356),(140,6697905176271007),(145,14179607584911),(157,7755020111804075),(160,8950050334534318),(178,7332460547608709),(186,25146241683),(188,520199608483262426000398),(193,13081846046381),(194,2001853407536357385),(195,26737793322511),(196,25809665553),(198,8949621073919516),(206,28501422229),(209,4400729124741605917),(212,11759150178277902),(214,8878992901057078),(215,2309813013807095421572),(220,6838365632402564),(226,6836922120737924),(227,16933228982933),(229,34144092305),(241,34013021889),(242,105667),(250,1182883853707441898044),(268,20217631100425),(269,577126495305366597022732),(270,28507736741),(276,10384339718376452),(278,39209687077),(279,20079522630148),(286,17693037657774),(287,15692245060228),(289,4511354643444736141),(291,20217228447238),(293,11842739051140),(294,6697629893862030),(297,6979101507784839),(300,15829952974470),(321,5660817893910927901),(323,16447085301389),(324,10492233332577802),(326,17350253728940),(328,6838640511356036),(333,12805221734026),(334,16105367754923),(335,16103756617354),(336,16105367230090),(337,16105367754378),(348,8315629294608429),(360,17273063564946),(363,31855302285),(384,1838984260057308682),(389,28642218677),(396,25543126155),(398,25550470809),(402,27295046827),(409,6849983777411741756),(416,1173624136215558388796),(435,196417),(441,17349448419500),(442,213789),(443,1016014860524095028762),(447,131285),(452,9024756739586248),(453,12806297577106),(454,16655125670067),(455,16654588274322),(456,16655125145234),(457,16655125669522),(466,16791486146613),(469,2310066133485564802186),(473,32528492181),(475,11091820987079742),(480,7755433906367141),(484,21311373730854),(486,2861375151289443052054),(487,21314999447078),(490,20493313791503),(502,2180467728832252893713),(511,11052161512006698),(512,17626476148399),(516,11978432912009),(519,153381),(520,7336230560174479404),(524,25550480554),(525,5660817893913029149),(547,6849983639563823661),(552,4548158189766797460),(569,1774244517161117179423),(577,7332601490144943),(585,17626474054327),(587,7367090867868804),(595,2356471999337510821538),(603,8949980942916654),(606,4402422453604756033),(607,196477),(619,539329297475363698656260),(620,14320674349710),(626,98868),(627,3699591022661129),(629,11406619798702596),(630,16242942762669),(635,14872049166469),(637,14595962014357),(638,15695473642116),(639,15696547383940),(640,49114783),(641,12390725859865),(643,4405617082800713),(645,7085755747341444),(646,25550470798),(648,15833181032070),(650,22969371630153),(651,14038137640073),(656,2996110820129305),(657,13449173369913918),(659,151333),(660,8881056112503360),(663,32132126375),(668,15970888681608),(671,17209450118803),(674,34426171600),(678,2310249451334429213),(679,16108059989642),(688,34288006815),(689,11688643994617868),(691,1347841336110188749682700),(692,23667754636),(695,8812407777757850),(709,16245767637132),(712,4512334934207005),(715,11759150178276422),(716,11757088458443790),(717,11759150178276366),(718,11759150178274318),(719,2208356487588320457866),(721,8984613942538896),(723,8811239142405263),(724,4601426640297082522),(725,25817606169),(738,11757019470249489),(741,14252499100335),(745,17551302418065),(759,996765215220675970566755396),(760,2310249450929689117),(761,11970670340647444),(762,11970670339852308),(764,8811239545853579),(765,1192300302709817137506956),(766,8601302889474189),(767,17626478009561),(768,34013014681),(769,8881333812947096),(770,16797136160916),(771,9024618894564013),(776,3771846210603000457),(777,13449243308645447),(778,1805126879781321694526990),(779,3970782156829040269),(793,11969020128410137),(796,3736558744915471),(801,14863981684881),(802,41756302),(803,1347057294844625117542412),(805,1182883607141959373334),(806,6003306909622384700),(809,7732475925962986522),(845,1154648567740374532),(847,10505161318356519),(848,20080191621636),(851,3699789372880132742),(868,1182847719083229604372),(869,9058839049895598),(870,2198590496517460352532),(874,12815647305127461),(875,17557481424577),(885,8881123489834648),(890,605636479971803279432204),(894,16042699105430),(900,213885),(901,13449243308617247),(908,15692245060237),(912,1903498149665244517510),(914,13080230442129),(915,34274628767),(918,8812748686059679),(920,16455553885338),(921,16451657373322),(923,17273598334602),(924,29582245521),(925,8812479994763946),(933,17343125193268),(936,2236333553466789681826),(944,33885100204),(946,109264),(951,55937205),(953,4602202692574348450),(954,2365785724841891552930),(955,51217054),(956,4602202692570930850),(961,34154060974),(971,20218437193225),(974,13449243308622391),(980,1182467938350411046417),(982,211839),(983,33878804121),(987,6561611423455139883),(990,17626208770733),(991,14593675050648),(993,67213969),(994,17205419664531),(995,31858448013),(996,1182881740580977401903),(1001,2356526148842069253794),(1006,33887201460),(1009,11757088457383438),(1011,14250881662618),(1013,13378874284210235),(1022,307653868067917305171433506),(1023,17546996429457),(1028,1196884210420189793698970),(1035,8954181571671220),(1037,13378874284209693),(1039,25953123987),(1042,13378874294458428),(1043,6849983638758520891),(1045,25953123982),(1046,6633810855836277265),(1053,4511354647745731204),(1054,34426185964),(1058,21380014731),(1060,25549422234),(1061,13449243308649582),(1062,13449243308649534),(1063,13449243308645438),(1064,13449243307596862),(1065,7262022815260301),(1076,4620673727438085794),(1084,34291942078),(1088,25952075418),(1089,3429003009867935285),(1090,34426189044),(1092,24474890305),(1093,3212766662235806251),(1094,17693038444175),(1095,7190830246303796),(1096,11795569483216944),(1097,23932512403),(1099,207625),(1100,99007),(1105,199439),(1106,207631),(1107,12806297577109),(1110,28506688165),(1111,5232362018853),(1112,25953919105),(1113,49888915),(1114,16797136956100),(1117,17349179200172),(1118,532949359870470989999062673),(1119,219933),(1120,109185),(1121,12803069782666),(1122,67211921),(1123,7754814357316236),(1125,201509),(1126,67238608),(1130,7190004537305741),(1132,9024755788758678),(1133,8847524773337796),(1136,17626207205563),(1137,34426185915),(1141,215863),(1142,217903),(1143,221999),(1146,13833189533829),(1148,13484350219510806),(1149,9023990740877365),(1150,17626207205531),(1151,56728209),(1153,3847806284220272228885),(1154,213813),(1155,215861),(1156,8986886527348377),(1157,211767),(1158,7259957204163206),(1159,25953123990),(1160,31856872077),(1161,3465321337369165358),(1162,211771),(1163,26268053304887),(1167,2365785303046307806370),(1170,67238616),(1172,199487),(1173,66976472),(1174,34274623126),(1175,208745),(1178,4439965969907002511),(1179,222017),(1180,32125832847),(1182,18151609473545),(1184,66433217),(1185,16796194523781),(1186,6838846670838916),(1187,17415606728351),(1188,15146924716692),(1190,213837),(1191,56729803),(1192,3876132708717076),(1193,195405),(1194,211791),(1196,6767586314584108),(1197,217935),(1198,6697148857523335),(1200,16240656586797),(1201,9024756325629594),(1202,34291936927),(1203,3176525669672703001),(1204,34283548319),(1205,15147331820165),(1206,31602362568),(1207,3898511326529268870),(1208,2310249450926533145),(1209,7516303143849202714),(1210,13449243297348667),(1211,7444245549811274778),(1212,7081983121665035268),(1213,20080732949013),(1214,12530075127439),(1215,8316385888651409),(1217,8812407777735821),(1218,2310119822219036398724),(1219,34291969214),(1220,32677140652),(1221,6038629745811559436),(1222,196431),(1223,12389946041485),(1224,1016519721563463126084),(1227,34417513105),(1228,4405616276966468),(1231,217969),(1232,67218128),(1234,14940098106510),(1235,12393570708109),(1236,8989020060222626),(1237,8670227165942407),(1238,15147331818117),(1239,29712021162),(1240,4403268670215762066),(1242,7444104398663094806),(1243,4511953470081047194),(1247,18145167022601),(1248,13449243309403679),(1249,26268053302831),(1253,26267906507323),(1255,34008299162),(1257,10383794401466384),(1266,4403268670215775896),(1268,16796187963538),(1270,17343520503839),(1281,14113035854478),(1286,2327141174671534258206),(1287,605617491527142007141914),(1288,11970670339856969),(1289,14044990863981),(1290,8915758775884433),(1291,17344739760237),(1293,213819),(1298,17556538482335),(1304,26267918565935),(1321,129729),(1324,6766277557256208),(1325,7188076605747213),(1343,2346092744527199895056),(1346,14539958832102417),(1347,8318658068973723),(1348,8918854247750298),(1349,2784589848002070),(1351,2621097696453347256337),(1352,34291938975),(1353,29712019103),(1355,28639844517),(1370,17484463833241),(1374,1958964517782580133918),(1385,17482433740304),(1391,34007774879),(1392,4512200185372177),(1395,4620675452405375663),(1398,25546276491),(1402,8423450695245967),(1407,8811238468959898),(1413,4582000870678620181),(1437,12047289496209),(1448,26334344288841),(1450,20080728492548),(1453,14587878474269),(1456,3753199043803634218),(1458,27963236999),(1466,4566277651749479556),(1470,17345792993820),(1472,11839114910345),(1473,6768205724679711),(1477,8949346196026908),(1479,34416467661),(1482,32809265869),(1500,605617924223379307260442),(1501,6866726921412552716),(1502,14664681465997),(1503,13378874286306869),(1505,1948551218563944980),(1508,6556823548625471),(1509,8881054496123422),(1512,3284964582119732788),(1515,8635931186251916),(1518,7261954095783558),(1521,8949636802314815),(1525,22962928639502),(1540,8811239547181722),(1542,13081841052814),(1543,13414050599303216),(1545,16797136153241),(1548,17626208786637),(1549,2309648360585321998),(1551,34274623129),(1553,3811454284453059009050),(1554,10877021199881),(1555,61971139),(1556,66684561),(1557,34142510222),(1561,28103220877),(1562,33885083301),(1563,14664681465993),(1565,34157429313),(1566,13423693340815),(1568,34154072750),(1569,8315216172442157),(1571,4256331288622159372),(1572,7470923440745004),(1573,5316995104567464966),(1575,17209454072986),(1581,11839114384521),(1583,7261679217876618),(1584,8318034482592301),(1587,1805847368189449441418286),(1605,66410540),(1613,32943220404),(1614,17693851101356),(1630,17350255041204),(1635,15146913442949),(1647,8950049647425088),(1712,17350253701299),(1792,67221715),(1798,67221657),(1800,219989),(1811,67238553),(1816,17626196965037),(1822,1894291770786889143430),(1824,17626477194911),(1825,66976409),(1826,12805624387215),(1827,34021169307),(1828,24607800974),(1830,13484419343480880),(1836,26336625990217),(1841,6274522591290413),(1852,17626208783053),(1865,2253679091003568709677),(1887,4257390680574286350),(1890,4257602202076471341),(1903,3104081186079185540),(1918,13378874288141869),(1919,14962169023078448),(1922,4582425770742852750),(1935,4602480794114018959),(1936,9020688169978373),(1939,16455281774766),(1940,66945695),(1944,4547383858291623576),(1947,8174891000975405),(1956,3428939870628241453),(1958,16447354001037),(1964,2003120250418372100),(1965,66425489),(1973,8316592178887725),(1983,15147331832453),(1987,4620071603609303087),(1989,23526185095),(1995,8316592448919611),(2003,34291936943),(2014,33191962769),(2021,28628559496),(2023,7297072978272909),(2025,26889766536),(2042,1743736115787415566973964),(2045,14388858017933),(2046,34291932831),(2047,6633809821016809517),(2048,4402422449830132796),(2064,16386971770940),(2071,16386965463612),(2077,66431681),(2079,4295746327951757392),(2085,14038809517709),(2087,16654588274325),(2088,26130198594107),(2089,15695473642133),(2090,31729752772),(2091,16248989605436),(2092,6849983637684786748),(2093,25550470806),(2094,24201998485),(2095,3811562971044052508237),(2096,25543124622),(2097,17418838718651),(2098,34416468173),(2099,67214025),(2100,17626474052795),(2101,105161),(2102,8809174867466906),(2103,8914727983733402),(2104,8386962402400910),(2106,213845),(2107,25144671889),(2108,27417975433),(2109,8847113526539938),(2111,4584082121400360090),(2112,16454879108267),(2113,12186336434820),(2114,27836910734),(2115,33073499286),(2116,57774737),(2117,207685),(2119,33603536538),(2121,8881054492453392),(2122,14252498312849),(2123,20217227660815),(2124,67221705),(2126,199463),(2127,17483789331606),(2128,27295045803),(2129,16861283575442),(2130,25543128217),(2132,32130567823),(2133,23376050819604),(2134,17626478013678),(2136,203557),(2137,187173),(2138,11841933744778),(2139,26488166565),(2142,16317171194027),(2143,199467),(2144,13378874294433309),(2145,27432946341),(2146,5118802502559740948),(2147,201515),(2148,16039741299332),(2149,4313548795871321242),(2150,14592727393421),(2151,16383207119558),(2152,3970782161138690180),(2153,15696548432516),(2154,6633810855835492369),(2155,67215513),(2156,16318114931866),(2157,13449243309435966),(2159,4511355061270552717),(2160,66976469),(2161,605636478632801317969422),(2162,14595962014345),(2167,11757088458445326),(2169,7047339142091396),(2170,17350252669128),(2171,8283473964521114),(2173,12389946037892),(2174,1182384384219803202161796),(2175,7444458926201937422),(2176,11839786261130),(2178,13449243309436014),(2180,17626476149947),(2181,12389946035844),(2182,17626476148383),(2183,34288004767),(2185,34417516177),(2186,7189451021032068),(2187,605636479971939107771462),(2188,605636479688952568639001),(2190,12527379213848),(2191,2310316863661571127),(2192,34273574554),(2193,16455824414892),(2194,14539889844461070),(2196,13449243309407287),(2198,16448965925035),(2199,2032968233056112547972),(2200,22967089928777),(2201,16864778488452),(2202,16864778488461),(2203,14595962014349),(2204,33191962760),(2205,3811453721503374023194),(2206,16454879106703),(2208,29031213191),(2209,16383207118025),(2210,17556546616507),(2211,11839114910340),(2212,17351061129396),(2213,195387),(2214,33887211188),(2216,16864779538629),(2217,33887185059),(2218,17350252662964),(2220,2310319543990647822),(2221,34417516233),(2222,6633809683578380335),(2223,2273100447006618365062),(2224,7445551224578154575),(2225,27824827531),(2226,3753198628265556013),(2227,16314620021420),(2228,8812267649719962),(2232,26268053304879),(2234,1182874106806778579205786),(2236,7754883078326797),(2238,32946890917),(2239,2310320026237037085),(2241,4472477100292633),(2243,4512334934207001),(2244,7330053753970733),(2245,25140472974),(2246,16447756654218),(2247,16243745966220),(2248,8809381025897114),(2249,12390752133172),(2250,27425327757),(2251,8246429729511050),(2252,28501960856),(2254,31326309001),(2256,32928516757),(2257,12117487982637),(2258,8315629300906029),(2259,16240626391589),(2260,4259643996797229732),(2261,34409627278),(2262,16241461893165),(2265,25952075406),(2266,17349448419532),(2267,16860746704530),(2268,6886012574018337839),(2269,53818001),(2271,11439870881041412),(2272,32123213455),(2275,7258857692535430),(2276,20218436406790),(2277,17486879220367),(2279,39489129999),(2281,2346201817042747686455),(2282,20218436406793),(2283,4866107376249082886),(2285,6768202503454263),(2286,2328711316040910203034),(2287,16040144767620),(2289,1903479536090854473231),(2291,4546888379306925614),(2296,1299467442984063494),(2298,5315868105148994566),(2300,12805221734029),(2301,3356741605425482884),(2302,8951012521705519),(2303,14182015360576),(2304,11839114382980),(2305,1116585389422719347036292),(2306,26267918565943),(2307,55937172),(2309,17626205108411),(2310,16240650246693),(2312,8213655783575702),(2315,8916104796272287),(2317,1116288797296149154519564),(2318,64072388),(2319,66421401),(2320,25953123993),(2321,2671062639776643596),(2322,8951012270366371),(2324,8986336368877201),(2325,62496461),(2326,17553048821393),(2327,27967176334),(2328,57777865),(2330,25144671894),(2331,1182847509348702779440),(2332,17350255012005),(2333,8388202044415633),(2334,17626478008540),(2335,1182384384219665763208324),(2336,7189454645172868),(2337,16310720350852),(2338,16311526185131),(2339,17350253713588),(2340,2365785831087581267106),(2341,6697630029403278),(2342,2355930438593145549965),(2344,17350253717676),(2345,33887213236),(2346,33885114060),(2347,17349178923208),(2348,17349177612459),(2349,2309813579994122501775),(2350,8809174861949587),(2351,8315625251559953),(2352,2106899606564699736713),(2353,14664681465988),(2354,4403828864796645421),(2355,2328494616801171302532),(2356,16796194279589),(2357,31863167139),(2358,16655125145237),(2359,6132957785692806),(2360,16310720350869),(2361,61182115),(2363,11759150581194317),(2365,7516303142908893722),(2366,31870799048),(2367,34157472448),(2368,4294793459256599181),(2370,55942801),(2371,55896645),(2372,5984022775292516876),(2374,27835861128),(2377,16315023724741),(2378,34288006839),(2379,3357094056730322975),(2380,195441),(2381,17557075357359),(2382,11765545116409414),(2383,57778329),(2384,55939729),(2385,56729293),(2386,4620567072915646524),(2387,8317833030228625),(2388,17488627728537),(2389,17488623796377),(2390,471220948719577189926666541642),(2391,3970782161124006538),(2392,12875151531693),(2393,10278585284708868),(2394,17548612034221),(2396,2953789015849377751061),(2397,55941777),(2398,14596633102989),(2399,6591526751773324),(2401,17488622747793),(2402,8918858814560941),(2403,11757088458169870),(2404,5443132182320927758),(2406,17349179168931),(2407,22984404015689),(2408,16242135343756),(2409,14588969297037),(2410,16317309628629),(2411,1968078747561822850180),(2412,49903267),(2413,16861284100275),(2415,6380489240287365),(2417,66976446),(2418,34291938991),(2419,7261191864614940),(2420,4620001234596689965),(2421,1792492404809806188676),(2422,16383207119502),(2423,2364359765720039447053),(2424,13378874295999005),(2425,28367743155),(2426,6849983777409644604),(2427,8316385888641676),(2428,4566454058410396309),(2429,8883330574543013),(2430,17556546614959),(2431,10488934797694479),(2432,22279223282185),(2433,17626476174523),(2434,25543127694),(2435,54345361),(2436,24474890292),(2437,4582425151189889678),(2438,12390349482628),(2439,17273598859435),(2440,66976500),(2441,13150566047384),(2442,4439156316495236758),(2445,66955969),(2447,28367202948),(2448,12805221734031),(2449,15829952974473),(2450,16105367754383),(2451,3897666902407590536),(2452,14044990873741),(2453,13150431831698),(2455,10947106513543),(2456,7259957204163209),(2457,1182846240720054148622),(2458,13484427400476731),(2459,14539958832373279),(2461,2310316863661567519),(2462,6039335844072684591),(2463,6633775671463403537),(2464,6849948453312692796),(2465,17486880005263),(2468,31998188174),(2469,17411172293279),(2470,34426678943),(2472,5660923447027194394),(2473,67237529),(2474,67235548),(2476,25140474510),(2478,1626381703966952278029),(2479,14180417068596),(2481,14867203697812),(2482,17205419656858),(2483,12806267371039),(2485,6767516929038400),(2488,8918854651188378),(2489,34014863553),(2490,14252499372172),(2491,8811239545861791),(2492,25144671897),(2494,11759150042456590),(2495,1163698193149439382459524),(2496,24607800977),(2498,131265),(2501,57750145),(2502,66400897),(2503,45154860),(2505,34407540888),(2507,130753),(2512,11971292036370964),(2515,34414080657),(2516,67213977),(2517,56729729)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32356,get4 s32356 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32356 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f887d263c88be23898c51d0d8e664898ca5b68b2262b4677721a14a32da11270690da98387d21de451731f8676852a60a32d851519dc6ca60886d21f4a37631f867663c874233e924a721991a8448d264368baa1ded942635990e88f99251d0c6d21b28ec21d0a00a3a38e8a6474743213886a64247372e38e8606946fb0d883991bdc15685246f36219e9e7c8856274746931a4887621297251a4d6fe21499551a2e6ce5f088b25f343bf14f817a14e83be33446775e4922619d88da23c97c919dc8e65ef466b311a2e9198e43a829801d182ce8643a904917ec65e0308b4a0a985e705b824107fc0f207fa3a9178c56215a9ae1145c2aa34944ab33ea4610a3cd062c441a73278ca23268ac9068cbaa91d41474d8833904fc13e0a38516178813e79484aa0a381a205181a6406900a32c82d217997961019661179ccb20b48fba21b96620bd9e25178c13e2f58025177d01a4078ef248f44ab177828e33384a9177c28e0688a0658445db31b936116ec442111867516de28e00a9219145e6360ce450b00aa215132c41e53a43cf10794f50cfc1be2c6428f32c83ce04fc1a204f8cce0a3833e58384065ea84ab890a6110cfc28e40281a205181a621b813e4068cce32c85b614584aa1328f76294a112142a43a1bf8eca31ba57602989fa42a8baa0cf45b70a381a205181a621b813e406900a4088cb2936850912ac28e40281a205181a621b813e4068cb214584aa14290b216ac6fe0ce45171e287e512ac28e0688146069886e04f901a4028cce32c84ca142833a12a86fd142c2d207284bf0c082f658e44ab0a384e20ce82ee40290220688146069886e04f901a4078cb2436824a06084aa31b91fe844849e12f854639b86b6174a5aa3ad44e300ba1f5132c462890961a1079555118d4b2107840a577428f40290220688146069813e4068cce3fb8cbe32c84621bf90ae42a90b2852828e12444bf7d19e723ed8dca12f44ab14084aa1fea0123eda4723729eba12fc5ce906987112adff23eda47273197ae61c44935fa845710295890a3c6fe4368c76349828e93682ee21b83a68dda1122ea849212784566d89fe26d69fee7aa84aa2038502182922612fa50274b44bf140818215892b29b544ab33b923a48a917e32993660f790522aa99e9127e47293444930da848b98a87b9118c46240281a205181a621b813e2948fba6ee9bb221b83a633b8cce3fb8cb270690da42c904e85293664de92ee70899f65fa83022fa840a0928aa6562a37667a446304f9965115d9661b79991113c1ea76741a704f902266d81a232c83ce408962a79484065f341a306981a232c90f670695d5068d6fe40897260518862402844e3ee83825d996fa068444f98d81a704f974105fc2fe5cf414705f81a6402813e05199f90f3d0f670643933708dbe45a41a70e481a643d892698da3310e4c3ce0e4813e40284065fb43cf7948cce89087e50e4d00a59a41a706990ae04f900a32c839270696410e4ccb23fb900a3b390ae0699c1a79495e61028d2e1bfa13252f8b6e2ed8baa599964e59580fe59741a704f900a40881a666e9e5210197d1069d0ae1bf81a50cfcd5232f8cb24d8916a01082d6278a2bd069d0ae0e0833a069885e0bd813e40281ca1f2a72509ec41e10194f9072cfba2949e25051d0f69a9413f051813e069d00a65f413f333839204f81a642ca14904fc3ce40881ca051827a04f90b2069e6a60e4413f4088972051813e6e181a60e48cb20cf8cee10384265e9978e53a83a6916a3765ec941e44741a70f383920729022051813e069833f05196fd069cc7e408833e0698cce32c840e1099c1a34990b2803a14a53a8eda2ea97b10f3c39232ca7150e4c1ca444433f22d88c2652427b5e8a52e5e941cb333a24205196fe05180df10397b5018c06203741a32f5833a789830205241470518cce8908cb20689111051d02205181ca09e840e21e8cee32c97ce0e9842210995e253d9c1a31fa37643690b234997fa6e18baa507980109ed0225c9827a42c8cb270696920c5c416575427b072814621e8cb26e196920ea841610695d65389c1a31fa3764368d265d58baa339941e5d741cb33381ca890902209e969222e972509ec40e33381ca890827a10895e10b4cc6e22842c33828a210a3cc76228427b1f481c9092ccee0e9977686041cb22b814621e90224068cce1c681ca0929106444a14a5f042733e099a5092c1ca09290225f3424b22b897233383f60d887e5072d0229b3414705f8146103900a60241a743090ae805419f11b85be1708eae072414705f90224028cce051819e0fd8362108962d067d00a4088cb242c8422706962d051c17e408901a333a2421c6900a0518cb206786de09290b20fd8362069424b70681a71089621067ccce890900a32c84220679622068c36270690b20fd419f407900a4088fee32c88b220d9fe248c90b243089564759fee1e4819e7069609067c61a1819d969929f29066d22a498417f4029769) (ReplayFast.packedGroup 6 0x43b8d2d36fe13a10c4d4b3528dbd380d25a30f91fd37ecb760d44ddb2508baa3bda452313a28936fc02667d4dbb3d393364ce92aa384a0b22cd4db36119365367d9f643a9a31352c42259848072828805351c9520de8fe62eba24288783fe3308cce8549c823478c5934ecc82331c12e0404cab0bb951d329dfea86a4c8f32383dd328c97e8b84c9f3318cca8c84c9b1a68ed623d9fea3d34c972e88d3124ac92a08da355324d38a4e492e64ada4ed317cd7235f8f01314ccc63328839306c1969444c0f08694052ffe5e294c90592fbc1569824bcb0e98cee22348071a68f51066c8b221286de265819a2014b6b45982260ff490f35f805d223ddfa8a5a6a1218c1ee96346cf1b39385202cb6a0f2479b070a5bd1e0c1ae71e4757314981919ac3b6251a21a19aa0d11b0ccb695444b333ea6e5127c49e12c9ec21669cd512cc5921659d3d127dd627b9858e80f434f17485be96aa4b10b5c2d6272434b86187810b5c2d61f2a636950834e1f8966e12c980e101976d0bccff23f4835623e8e164e2938e38491d6411879a41442d71f8834e3fc8eca2db86fe436a57695082d61278b5a680965228286c267288620bc97fa9c0a36664681de23aa1c50bcca0a3b4834a23b83aa5458bca0bc991a4e281de2479436202850212646c3127a5761bf90da3b28b6e0d38b5a0b58a025fe96521019755127c2d60d3a57633ca54281d872a2d38eca2ea86fe436a6366848e861b08756673890e280849e6008f0664988fe81947573fc88623f593663d6909e8b888ee649a70260046c33b28baa59682d63b599269c0888d127e57633ca54281d872a2d3849e4bfa07695d872a1278eca2ea86c29508cf22d3875662242d70d3a5769508eca2ea8b6e1bf90da2fb965a668a30e67382d63b5992683b888f60084065d742d73b28baa950a5761bf90da2db834e2fb965a668a30e6739a123398fd23fc872a425938a384888e0b598892fbcff23b48b5a6679a025948fd22828c6a2f6e22e324a2312d6ced23fc8ce63a18a8682f92964d9a5590d3ceca2ea86fe436a63695da0769509a0a68e9a1a6898b5a59a8c6a1f299aa3f4834d2f2c8ee4ba4b5b81da63668ea5766868eca2ea9a269509a0a1ca8b9e61486fe4368b5a602a6761f399a92eccbb268b8eda6514bb33b5a3cd1d5c75646aa3591d5d77a8d6434f0d38c950b5c6d281da5761278cf29508b4e3b28c6e2f1a31e4bf81b65de82b2933833213f80420b587ca4b7449f3b28baa33c8c6e9508bc68619efe127a40e90e8d763d987552e7cd628a986612d6c99e0454b4f31ba48e96a866112cc4b22ed8b4d12cc4b221890321fa872a98383ca0e08b5a82e833a4538c6e33c86fe66b86de26789a6459917a0809fe21769efe4b588da929a48e8d6a35260a4b5b12c87ea1ca83822d6a5b6007a3312d6c4b221899ae1ca83821b79e028cc838661b9c5d12ccb5a2e799da289872a98383ca0e08a0283b903e415891648795be08382aa0a98c3e2ec8cf279885da080a29a8aa9efe12c84fd2ecca020e0872a8cc4b9f1ca83823b28f7e6764b5b1ca8382683a1129508cb6440a3312d3c72a0e08eca8cc46fb31f86f92bfc0da3108cd22d397b92b2e40e2bb93412b1c71e1c5a5e63dca6ed12fd89260e417f12f817e5714a7704682c5085c2162a38a75240c9028664abb32d88412adcab62ae857615e9d492aedd267e34ab77b39ea21609ce12abca627e3854e7d1474f76e874e7a849f32f192d641d49e35b089f215789e127cc9f27af4aab1f5922129dc02a00f81d529adc561579c45299ddf61539de9298c55e15d87467794a5b30d8c3a3864a574058841292df1e746856a7e04a2315585827ce4a072819f4a1609d0d281c5561549d4d27cd6c21549e95278df361539f7d274c9ba26f8b5a0f2498b8d2898a27485521619e81274de9e15b9e69262e34a8d3859276247071c1a33125dc7023e248f305888f125bc162150495b3369421249cd0a93d457315c89262568556623495b2499f3e1609d05249c586162855a73d4903012803207548f302181d5239cbc69b848df089928922ecb862718ac522ac0865c09dbd1bcd8861bc48a714da64205d83f11bcc6f222985969ae48a7730856673b489f22798aa23898a5227c8ea23d9949226c0320b9930921ac04a00c81c520bcdda38c4757138a61a1d548272ff9249205cb9a34b480f0ed883d1fdd0de19d47f31bf83411fbccce32d8c0d1edd3363d345a320c85a220f47a74058797341a5891e3e14a32d9c191dec1ea871474343f8d2d19dd22e21ba669028c7e231f87d2028896e721a37604a895a98387de99398f2641991a635993e62e99265b986923fda0a233986de3428a860e993666d692ed145c3a65dc40a302887e25e796e61039905028c5161f4812a31f943e0d8a14a98287e20e68cb63308cce8449c1a349829e7e98202028867643f9e3e13f8dfa93ea35a174982119de14a32d9c1a43687de1f4a376721874219d9942)) (q (ReplayFast.packedGroup 6 0x42a41071038426108839604187de037d01633e94ba57890929838a0284483b6581965a58780de5928ed688f93862de8a0a594939247f92b694e989d041c40e10990ae0418f5656b4107221909610384260e58062338897243f81063ab94f5041e1ae2db9c1a33d8cb222184260e58ce2280a6b2077875e4d9a6823a18106566475f3fc8f5a892875e3cea74e6684e1f22b863a38750af103842610883960188ce252e95e259aa60e22190ab596966a25c83ea43f8f865945097103842610883960188ce2424a6f253d980a2218f15424d4ba83b95e141fc3963fc92e204b88d2581507723288be662505b6028a0266a504b3d6a1b5411c8d222f98f1410d7b65fe97f660083023b492a13f1d7b66028e1e04b42eb1f1895d041c2ea9ac83b6083a11e0414f570ba980a526a6b20838105081c3ca08141070d8908a98383ca0414f1740c897243f8eae706821a0d886e13abd0328dd97fa25c90fe0faa74e600439701889721088426103966e56c980e1f78bd666083023c283966504e970c893650e5e60e68aa3766878eda4a883966834323342a275041c10601783221be4e1f23488d65e74d930e883a65f3421f087a6b11b3c8d243986961b34c133ca9cfd2f9cd0646340cb33d80c92cccb823b4950a1ed46cf1b38995223cb9a867475f902946254a468b3b6a6f91a0c23697645170ed893e83644838dc89264e2435b2eda54d092c94a424412f43888863388f821a0a2fd037c8d223295f9018c0de410888e7218bd63ee84261a48ce22f0806255395ae55ca1260c08ff60e99bba43a977e364824a4d9937a31892ee70895962faa0d62a99599018c88e1f4897241080de1a4840e2239c868dd812e3388bd601897ce5e5980a3f1868a14597c1018c97241080de1a4840e2239c868dd812e2f58fba31f8362321914e01890da3c5899286b9c1a32d83f20aa9f727e386de0d64063037888e3ff897241086921039c868dd812e0c08426338806212083a6983888e8dd9c8641080de1a48ce22f0875e66799a250799a91d7c88e3ff80de2f2904231f8362321914e1a486de1b29f71120d9d6516998a63c8bca120412f3388bc265597b665f8e9665c83a6983941e65d40df223983e3ab888e60f90423388bd6093a3767218fba037830221d840e3f1979660297fa1828e864d9937a4dc93764aa9c22483933e2f9a7422fa8c125fd89c204b8bba29ca51a38798022dd8a863d59c962cc875e1a780b68f840df223983e41080dd3f1d0ea6024f1743a99d53abc4261814ea363c99ca33da0d69518d2667199ce2db8a0a07a8fc52f2c696028487f2148886675460710394f5022ceae3a8406322383622298f16018957254695ae2f29535018c88e0d88f1621fa3769838ec202280623a38e8a686406331fa00a8139ba67cf90be42ea04601880a21819f05022cce22f08016618988a022987d410c7de223487f21f8886005501b341900a73c908241f8e9a3e9a4913c5d01a66288c263c4c0f1a586a654d488f10890421088c0e58a888e3c5960622d88523f989520de842689092d2887a69a0ff94ba330821e844965a592a1522de8c5a347a0053c5d0429c0901d303c4224108a02223c9721f9842241084223c5962a303888e59a90ee33e8ce2109882684c8d2e52e8ece5928b6e2ea8bb6411965a59492ae4a889c6481504743b8cfa983a1123e18826596964a9679651223d6061a5961e22c88520e98ce22f090ea22395f210994ba983965a3b6941e594a0d63e18bb65928b7a80190be1b29fbd303c4223c5962a2558c0e7fe9669303c8520e98ce22f090ea407a60e303965a50796513c5c4223c5904310395e1218cb7a2184f173c5966a43a9042581869640789469838e02286965a59481de3a19835410e0ee407c42652e4f1725190220eda6ca19a939e3c5501b22d88b26354fe32558f7245983ca2374f73255944a08d8c560ff4ef330e8c3e46c4e832819f9139fe15a3a79351211c9460ed884535acd6a3dc49af3bd83ca3bc479f8598da91d6c9562da46e332d83f1120cf82230899691b92624998e863a08e7e485920a83a875a1d78be69d08bea1b880821e7848226b4f7335d8f013d4cbb68324d9f31f8952549a242887a60a8448cc28549211352cd4a00999f63d499323dc8d9e68d90e623496b68dda60e6859a2232499d2280a6b26698f7f0778fd28ac4c932a18b7633a8ed634383a68b890023244d9f0d88c7e67d925a49599d23679a323df96b53edceda3e5c1ea9be4f7f3fd8cee0e9a3769839a1636c9a213dcd9f610398053d4cd4a00999f63d498069bc99d23dc9a3643988be5ad83628dda702983821a68599a668883f288f8cb68449a053dcc02667d8d4a3d498063ff96b53d4c40e67d4f4f56aa7026014f1725090ee8348fa64714f0b04a86be0d8821a1be83f20ae87de0eba199391c20e0394e332d298bd36ccb7640d8eda36c466b0ed901633e90ee251930e19aa0d230e8c463f8971e8654e2f33e8e17) (ReplayFast.packedGroup 6 0x103842233c8bc625c90fe2d486071f795e1045c0a21bf840e109897204194f6300983e43f40a31bf90da10384221098cf231b8c861b3875a028925606680de3ab86060458e725538b2256c41171bf90da31b80a2495875a3218426108840e1b3819a0378eae307a542045997265d998288f996d045c4221bf90da1d68c6e0289256321842610386ce06680de05c89723078b3a0c782ee0d8908a9508eae18183a633c998e84f86923b286de2c894a26839a1e68a81163088cea257a5d6060801a0f7854a45c921648a92aa1e488361ffa26221f900637c8c71181c6fe4369572983a5423b8417358a96122c8966d037cc6e49586fe4368eca33c8bc6405928e0ed8cd2037863a9bc83629ac998e05ca4b62a78d6635d8fea3168afe0339f9608740df037966d066c6fe436840e1098bb25fe40a31b38eca2db86fe1098c8625c90fe221860a181911221d83a6028997e553997233ba0a23fd8ffe4d9a60e65da6be61140a310986ce25c86fe43f88861828606321875a444887633c83626638f5e31b819a1b7a5422ce8ffe4228b9e0c7914e017820208390be42e80a27659fee243861a7c048773d786fe33c99d655c945e6728e86983a5423ff81166738b4e63c90be303460718288861b38eca103842633c8606364980a5f397fa9508baa33b8e868288ff62d398026e88e95182c88625c86fe43f86ce3b28b6e10384221098cf22f18c862d4860660295e250494165fea5422ea8cee5fd98022a1860a4aba26221f8ece3b681de5e7a5fa3158c4e3f69f7a663a09e38c8112148475b1b386fe3b2840e108842633c8c865139452667955e653961e5f0a60e95088760458c220d899a27e5998e422805e083a6b238790ee1d690be2d399aa6358e86303ceda81146cf1bf90da103842631b8c8695d810655794f655388520d88876066925656c8b221b3957291a9535066cc86109810610394f60d893b255793ba1bf90da25c95ae43f983e1d6957230381993c5c956177482320891a53bad65a88f96493b8d9ca67399c688f99d93abc8b241d99d9387d99e668999a66b8e1e6624b530ed8b510bac21a0ba91792ecccf231b8c8653d97c2942a11260092565fd875e2ec4e33408894220e4c870188c8638c84261038f4d38dc39238d432f0cb89ed38cccf23218e320de894a9c084260419c92459998e4ec93ba0894c1f566957256895a656c8cea0e990022dd8a863b493964e293924b992b63078b2d38cc4221038ead387dcb24e54c870188d4a33c8c6e34a8d26103842232189723ab837a43f8fe6890a21e254a10e0ec83fe3878e313abc7d25784e1f254837a844a21e85483fd321c0623528cfa31b87d2108840e0418d2a495960657891fe39c8a02436966e594965a32496290dac36a2528b692f2cee23e5487f2a1887d2ecc40e6034b5f26e89be2024b3b0d88c8529dcaea81345df1778ee9221c876221997d265c6fe56a460b3a1929a3848abe9438609066c3a63fd81990fec21a25586be0fe8cb645e490f33c8bc6844a50a98a487f2dca1dd214c32627b415320c815220f475724f82361d58b5d1d7c8ca88f46773b896a28dc421f0d8908a0ed9016087a65e334890e2a743972d783c90bac442111867103fe1b23ae406303f8062108812f43990da59b9c4e61d4107108901d03fc396041867641180fe21d842604b953655c8c0e3e4412f19d82ea31f810603f872a10383968dd812e5e797ce3f197fa3248cfa6008baa349412f0ba80fe0e5810619d904604b88760c0806225ca60e1d78cfa844a3764118bca26592624998f5a83a885285599c68b8990d214d9ca8b899191d7cf0643f8bb281446770ba810603f84260e58bd619d8f0a55c8b221f4955d0bac10603f83021ca840e10984220e580622f594ba0ce95e258aa60e0e9900222f8b22596812e587966a9c08cfa581a1123c184823b8964a5948b7a2ed9e49041c0fe21d840e10983961d7810653d953628086ce557410703f8396041875e387812e31f88760c0872a103a37621482ea3f148539ac81de280a60e8dd8e1e2148cfa844887e29d99a21b3992529dced24a8a2b23f4999921fd91a1b3999d214d93e1b390591d7c1069bc8677103842653da37631f80fe21d872a0e580623388f1660282eb33ea1123498baa410410703f840e10984220e59092037907e59a40ff103842610883962f580fe55397b6584a3763c2a60e65c98ba65d88d204199560e99002120410765c8a029ac8f7e65340ff04187de0ba8cfa1038426108839601894ba578962a983a112214900222f965a59292ea3b48b7a282939203f92b65948b3a2ed91fe0778c3e42283f20eb86763c1a03119dd3d64f386be29d42eb10384260e58062338887e1d78eae19d875e018897243f9c1a32d82ea85246771d7887e10384260e5806233886763abd4f63ab980919dc75e1098396018897243f9c1a32d8cf659d824a56695ae557867655c475f21f840e10984220e5806233894ba578a60e))) (q (q (ReplayFast.packedGroup 6 0x679466702286661f88a9d2a9c40a56b4a9f19986b310280260b594b9199ca9e0188a9643f99fa3fc8cee0e88d1201886fe2948fba352866670483028bf93664de92ee318917e70899e60f78bea83386b12a6c6fe35246b32a999e909cced237e408b02294a60189966022827201897ea2d586b20188b562808b3667f8a9a66d46b30e0833a33e82f60188d4a2cda60e844a7023c18a9627d99f21ac99e52cdc0621a24a9b018a60e9c0a57667c990632499e927dced63b499011acd2a22de9e4a2ed99e9022c27202286b1132ced63b498b10f3c2d6132408b009808a0b583cd142c2d633c801e17684e21428c8a3909165022c08a10780260b5954d022c08a0bd83821078a9a2488a0268e89f60ce95ae675a60e9c09a263c1993e3b48d992a6c3828cc89f70b595ad247d5622c895751eed9aa2c899d5022c08a10787ba27d8922549a11256c47bb835802633c82d6918959a1ee95a1022c41e022951a1bac2d6009408b33b83821ba89222809526459891e00982d602285da55c95363dd8ca2413491f24780251bac9f63fc802633c82d63b295965578b6e2c895721ba83b641595a22e68fce2d2959a2d395363a18ed681149f70e08b4656c491f0b595b1227cb7a1bacc6a3f486e919dc8ea19d47bb2dd8b591baced22828bd91acc272018838293f8d4a0ce8a523ee82fa789468b107958909cc272018868a90f86b25faa43e40c8016018a69666d99fe6598b221b0c7d2664436b90f806251c99b651b99fe659836a22746b390f80625faa43e31f8cfa0188d261b086b22478d4a338990666d99660e9a2e21ee83024e299f21baa60e95183de562818a67a491f1b086b231f8cfa349836290f8062663990666d83a68b8938a1ba87ba67ca60e12aa54656299ea9318cea32a47bb8b893924ad806232499ea8dd8bae5628bca67946c331f8cfa3498b6e713a43e018901618e83b69ac8a02077911a1ac99066648ed64e19bae4e48cd292d92b62a08b3667c46b390f8a951a2d4a6291434f07a89f509cc27257c80621f8987109cc34e09c444f3fd8a990dac94a0d8952666383690d3c68a11386c22ce8026022dc9208d83ca247916654987ce0de86b231b9e621768b6a8a6a1464b59efe16f834e174864e0228fde1ee46c301897ea25286c229147372e38736323444f11386892cec7ce578468b1a28ac61f881712b1c06293f891329490fe952489f2c89991199ccee199468b1a287e2018a6f25fa468b1478a4632789124d78832578903e2b1427309c844e1a2889e1f38a9f0189965227c7ce01899fa2a5806264199b623a889e93f99f5227e2fe5df8c1641293651b0d526954468b1138a46578910232d83ae59b966a33b962a581a2e24e28e121998f761768025113c44e1f38a0201897e9113ca02578427311386c22a7868a22799aa6538c7e33b998a635a2e24e2939238492b6199903609c999e0b5a0d6951955e6668bca668489f1a28b3a65f889e33b8ff2894938a4e48e124ad905231f98ba3a199728dda0d6951954e65b8bca65d4b3b31f8b226758b2200982d655c98f21a68ed64e193924ad933e99f8ea11a2d9ae6609a3a31f802633b82d656c99da65083a63fd88da20d977248d923a48a8f764ad917e4d9801e40d82ee68783de835a5460959a0e1a29a292a7c44e05cc17258746c30188a9e1b097be5f297f22c897a91b0c95e1b0a1492a7c062589960e5868b22591444f2a78b3e910980e60297c25e78cee3fc8fd223d909a4e28e1219997960b5844e60297c25e794f65fe8fd22ce444f31fa5465e794f609198023c18ed61134b3f2a795e224583b6415921e40f85a22cf8b470b5a3312cfc37630f85e6951966e59a965252e9606587a23a2cece862e3818a3264a9f01897ea29180622a5a55667e863a22b806233b8ff22a7938a38490522b3ce8667a4a9f3fca2524278ed66314a9701899fd291c06258f49f799e97d524bc1d233fa1bd214c02e214490f3fca5e1221cce233a9a15032d882032487f2328a4521de1ca27d86f9214ca9689746e31b89c19033cbc63598d7e35d8fea31680da033a5ad1d5cb9a2a38755103cb761034847027892d0facce60fa43fb32e83f9209cd9e2d147ff40888451e4d0ee209475b01a8d411b3c2965c0460b3388c65181c0265cf460331d8851122c09e86444273398acd108e5b287e440f43aa6650fad0e20fa43fb32b8b3d0dcc14e180419b33c8c6e17485c2058a55d045ccf231b8bc600782d227b8fde3da837212241072bb8edd037e16e54b40a33a19545018c06235280a21bf90da3b2842231b8c86037811606692563008106587965259ba5422ea8eae3ba419b04580a23b2840e1088cf231b86060668362609832a0e68fae930a40d066c42210386fe02880de045860625c90fe3b28b6e31b810659a93ce4f5962a5948baa33ba0a23fd83a659693666118eda0fe9605045c0a295d87de04140df10384221098c86045a57618280de066460b045a57602886fe) (ReplayFast.packedGroup 6 0x3b48b7603341a733b8e860628735033cd0e4b992ae4e28c262cb408b033838202285aa069808a0339e2a0be86fe018802665841a702280ce0e081a5022c0a2022806243e9965064c54a831908639b8989022c08a03380a206482f1072c332986a4b9064c3821528cfa43e81920ce84e208b81ca0c0a57646a41cb0e0833a07282b63b241cb15283820ce80de13881ca15292c28c69d460d19d41072c3820ce806206581c90d1c4f23c3849d072e57667a419343e82f60e080620649df61a399061f984069c097e9064d0fa33e824e0bd854a01881ca35283469118192065906267a8bb63a69e160eca16e13784da7848a727098a3667943b36ab854a770856277a86be0ef43470bd80620ad82ae8449e1670984f27868a3e6794193152a4460ec8192065a16e13784da12d9e127869c267758a3a98080ba8df41cb15280de90381ca7fd8ec90bcc0ce0bc80a10c0c54a15ca35a97c901639b42f343e8b3508bcc6e2f18cfa418906a96aa43a17682da2b78a95072c01e41a83b1028c1ca2b180ce028802602282d60e0822d08cc08687981c508bc54a4d080de7b48232138a2027538596158822e8139f4a90e8e5e146423315280de7b49342903822e7538aca074422f06181961658a76551421f24889a9072c0ce0e080a2069c2f616a9e29028c08a03390fe1ba90fe00990fe072821e0bb822e3b28b6e107955255180a233b819610981a508bc54a0e081ca43f821e0bb84060f3850a08b8231087c54a0378c6e33c801e228a4a63d9851a86f82f1072c21e0098382072821f15280de43f82d60c083820bd90fe0b5854a0378eca08784e2880854215280de0d145430e0854a138a202929851a2fda35a4b086ba05e450b0b5854a0378cf2248837a280916618c82321768ec2074a4a615092c1072c33a0bd806207243b37709e1e1659cad0d1e43a2ba82f10c0cec207482f3269a35908cceca0b5854a0378c6e951821e14284e2880a4a6150851a4b0422f31b8c0633c9e6237580de0ed8916415903e487823220c883a176837657692fa8a4805e0e4935a13f421f31ba40e2ba9dc278789ee15f85961599df672ba10677a411710197e9033c666022821e52980ce1ac811608b802615282d60748ec210295525518e8a0659d4108bc1168dd840a5534117009811615282d60748ec2102822e56781963a39d4108bccee3a282f21f3955d045e3762a98c7e33d8d262dba5468dd8ff29789366102a66e56840cf52980ce04541733a28fba81240cf0098cf21bf854a03782d603381d23b081720c094fa5ff8e8e08b43033a294f608bc18675041731528362910998e8d692c2268822d033c17265f817231fa5463b28b6e0b580ce0c094e9033cff2978936631fa5463b28b6e0b583628b080ce552417305c980a91087ce1ee41730b58eca2db8c7e951817253d83033fc8bfe3b4980105ccff2978936631fa5463b28b6e0b5836291087ce8b080ce5568b2255b40cf3b28b6e3fca5e24d983628b08f5e1f3a4423d68e8a1808c7e95182d615281862ff8ed61bd8bee63383b20eba28e03382269669d41045c0260b5854a0458ec205c854a07480de1a1a35905cc2d6045854a3b094b607495e215280de05c92c27448922280837a72283fd045c2d652e854a31b8c0633c9e620b581861a8a0d695195e2142a4a605c8922280910240b8cca0ec892e2fd811505ccdd605c82d631b8cf224582324158c2e744421f199808a087834633e806224089123528a4631f88a6844996667999ea34983023a38b865e18baa2a199f1244ccfa0188912942a11267a99e667c8e8e33a81962e18a864c58a29244c36a15281d231b8cfa018924a10295823a39d4241aa5aa891866275184aa3b49585240c062229a37658f48a701884550d1c54a0188a46229a37665999fa67aa4fe0658a523ee99f675289020d148a7018891293f8a523ee88a5244d0fe9d48a4522ace8a3a399ed087c0625fa808a1998a4622a821e31f89123528cfa349854a0188b462ee8baa3c2887627d8f068098a9e0c09e222408b3e06599e92d1cd4a33e9c1a1528062074836a659958a67aa4461a88e8e7449d421b5931241aa4e29bca4da2299cca1cf9d2d2cfc9f63c19d452a7d95e27199590dac0620da48ab087854a018a3765fa83622a7886a22aa19a1be4a9f8dd8c7e9518062562818615299f23b486a27519d120798f06190a609244c21e0188911229c54a01881d2752836b0618196560421f31f854a0188bc633c80de93f8a9e8dd9852942a5425fa83620da908a66389f63c181d6868831e08788a62cedeca75185627d04a9f0188a9e5fa854a0748c7e93f80de33c836a1b5a35a8d1a5aa85e4a9f31fa4fe152806295197ea56286a20da86d627d8f067e2436b9bc83692a5e1b23af44273a48425199ca961f8966d069c1a6862408b0228406199449b1478932126466702286665298a9e1f48a452a7ca4631f8a9633e8062349840a664958a8dd8bba2ea99ea67ca676)) (q (ReplayFast.packedGroup 6 0x6683fa662885e46080a111bc02681d80263b291321f889ca1f5841206683fa11b885e460808911bc78a58a86fe43680a2107891d104c4121f29711104c02681d80263b291321f889ca1f5819a5c995d60fe91828c3976d0fecc6e33c9e623018bc679490f604f90ca4338ee213891863348e620fe8ad64d48ada11ba31d0ddd06a26a436f24690f626a427b0d588fa47c9381012c892028403f014803e00b804a3d3419b0098c6e4a091320098eca0b5827a1f887d61f284123758832147852a2d48c5231b8c060b58cf21b183b641595fe487903e40983760db93d29a185e611a997a915819909ec02681d91321b1916296c8f621b187e227287d61f280263758eca20c851e149852a2d480a22248c6e30182d633c853a10783d609e921e28695b654e95620e2a6863b588f64b59d5114ed5e659c9622582853a4158ed623da6867e84b5331b8c0633ca5b21b1902243d8f5e433a2128a68f022d48f664d44f6352991321b191623d84f6733c82d65c7a5aa0664f631f889ca1f58026101840a9cb80a222482d652f4f5f4f28f8a4d84f5761e98553d3e5b291f497796c90222028976108480b0f2822235788093cec54a0744f0b21799653bccf0e7ef491f247955221b953d247c8922474eeb0f483d672e491f24795b53b8cc3a3f688a10dbe5b20ed836e0e285261684eaf2e79e49336c06266d886e3874cbb32d91f92d3c9462b08cba39348ef1a68ead1dbccee1db450b14288ed230c25a2304b372dc8cd9243c65e2cd46e301886e1129d0de243437f0df84a5085c2162d14ac71938ac52c7ccf22d3489b0128899201cb92201484b21291050b4ccf20b4422708d83ca08948e740aa2d114ed60a1a694bd05dcd06850a48a14e85368fc81762c78d5600b88e627f4eaf07aa5913aac6be4ae48e35a580625fc45072388fd24008ed61414ea35c98a025a447ff11284461ff945536cc3a63fd8cee36c4e97339941d366c40652e4a4301895de36697e22908d913a3d542107960d39fcd9e5fa4e735a494e21069741336c9c63368e711bdc9561bd8ef234a476f3fd83a64bb43134378311118c062118475f439875d141c76e141412f04b963d39cca0a4c84e432ef8d2d38cd9fe43799f9387d76a01899f9328d7c63284e0b10596911a2c68a58f4dfb5d08d9f101963d309cc2656344931249741366d7e6018968d364d7da018968135dd57e01894d9350e51a67c441353884125a44677400867534fcd564b6497f25fa5e9344d6262389619328cca28e99995343d59223bc8ee53c4ca35c18ca1338cb825ce4cbb8e08a1932ac41e58948df45988dd0cbc32e2ef42cb2ed82c9328e3b65ef4c9f0bb81a5326e3760c54c1f0188c1e5384c973b68a0d142c8d6142400b2e480ee00286d67164c8f4a98abd0c4ce860c44b630888baa2d84c870188972844807d1f6cb8e3a387d931ccc7a29b48ef23b956531ac41e5d04c675fa84065d04c5b2359679315c40a5fa4c2f5628c0e5d04c275d1840a5fb4c231079645307c41a5a44b6701894e210a95d52d8cb622d94c0f107963d2d8cb6230d929d2e7e3fa641448f4e9848d013c04e2e74a9f2a78c0d158dd861589d792ffcbfe70542f30f982f129ece0a29e4c170a5a661303e02a71a8a3a8064bff712856270d4bf773a9d3e70589ce74d4bef1559d390e5c9ba26f83952f6ce5e2f6a4892fadae26d4857a6994bdb40583bd003c00e6d44bb31559d852e7c0560f045e301985e26994b6b7b09d3e1589f392d6deba7cc856274c4b573aa8e7d2d4cf6291c402338386520084b4700aa401169c162169a1692cfd00a3de4b3737d8b4a8404b2f54c806253245b70ad86462d285b5031c0c64d54b2315281c52b7ccb654342570959caa0979c1526bcdf6840480b36089be26b8809034e6fe0344ac703585e52a9deca1599f412a7ca9e8078a3e7194a9f28c8a3671b4a7729da03d2a5dc3671c85667124a2b28aa02d095c25609b9c1d29ddec21599f39291dd7a1599d8528adf361599ebd27ddfe67af873a78549ef19795e9268c5a67a649230e28401245cc4632f90c5003c00e699491385f8d3d0a4c29280b490317ca391202c9ba20248cb02d826607d430f0c3919211648c3050809202f9895229cb4a89e483b08689568d547bb97397491cdc7365c5972e23297091cdd71a5d288e25c346f732d8cb225592c51acc6f61ac96d222c96cd1bdd71a5b588da5c346e31b888b6234972d1b8d6d222f96ed1acc8b62309709199cb8e2e194d9192cc7a32545db1768ed23b596dd18cc3621b841e318ca3c607881ee561463353c97e207a9799180ced25d745db5bb8eda5d845431589d4d0c6c31a5c688ee5d2441310495d5142c8be53b4313339a5e901fc07e59f94c210a95b901fc312535841652a401701f80163a3975901fce8a01f449f192a1ed109e43a2ba8ec90f3cd5a35d8eb90ecc06233a8cee67b434701899ea6798a4267c430388f99f10bcd57a5f7422f2809991033ca86) (ReplayFast.packedGroup 6 0x3ae46cb1b2836d1abc6ae0db451f147836d06dc1b60db47971e5836d2f1ceb20db41bf06f836d2e3c0860259c722d7c38678741c72d181c6148816220f4b5735297652d4c0662d485521539ae12d4db521579ad92bfc2ae62d4ad333e9085281c7d600980df15280dd1b7d4ce1b794d127ac1ba080491384e8911274e02e7af857e7df403b00e8d4d08ac03a08a48df00e88dd034c03a034492300e892126fc03a3c542eb00e82e926ec03a40649b700e8b551e0c03a1e045df00e85dd046c03a046438b00e83890d7c03a0d7499b00e90d1108c03a108494f00e894d262c03a3e941ab00e81a924ac03a404452300e8521080c03a080490700e9289205c03a3b9480b00e93511fec03a83d47f300e8d8d017c03a01745431509f4a743858e7a247ef3a897111f6c7da7b9855e7d747db164856e79f43fb00e83f91e9c55270b474f7b39ef21619ea11cfc74e7a340471ca80451aec36e12fa31a8d6465f5f780625a145ff33f997a30245c37a1858e7424543170855e15045c37b4856a73945bb1fb836d0ddc376138c9ea51b44b7111843e2b4a3460db447f170898a0db4377361843e0158036358844a511837611f86fe1fc8fc21d2447f0dd89a6028836e35f844610f8d623ae89890ddc37626680a20db844610fa34613889890ddc446112883251180a20db837611f888a4f9447f111844a20c90f25198d7e35c84b63bf943a11f8ed67d044b711190f211086ba912867216e8b4a12c447f111844a20c946635f844235c8efe50e8ed680385fe7c2437751180a20db844610f844a216837611f84b67319eaa1599f2e138e4d62be84b112dc47e51180a20db885a10f805600d87fa7ae89a61ce87f2783447f51180a20db885a111843e01580361129f2a79c873a77a89a61fc437751180a20db885a111843e112898a11f9f2a79c873e0dd9f4511fc44610f847e1fe9e921539eb911fc43e11291150f2c7a60db43c72518e590e5ccb246d42d7405a61d074c58e79f41cf659813701896fd016caa20638e923b081d275040535c4972648b976d011c88a022403b30180a2016804626d803a35e805235782d654b81c62d48a05016cc060f180470118062500404704d83ca26d8d7a35781ce51d9496028836e0168ec6522804643d942e61493be994818e1f69d562e889c6520405b04d8d7a357847d011c13607383ca00e805a01480460e5a60e9d393da506439707381364ef9476028836e35e8d5e3ae984e522a65213884d692f41cf07394720e580a20db8e8a35e8d5e04d8eba0f284b69838eed12dd84e52180a20dba6524ee84b6063903a75043970288d7a35781363ae984e521836e0f290f6614a6524ee83961f68ba251f41cf073813635e8d5e51c9486028847f3ae984d073d47235781362a88d7a3ad8d823ec83ca00e89be26e8052028836e509a04a11f853e7d9855215a9fd67599f9e073447f35781362a88d7a3ad8d8a11f880a614447f0288aa2357803a994847e13844b7028836e35e805275aa04e15a85827daa32e7f6439726d949252193ba063a43504dd4020e583ca04d8b9a2f198522d793ae43e8b8d0e5c40a12d941504dcbc661484b63d588160e589d2197864624a813650380624f741372f1985212d8f560e589d219183ca26f89ba2418afe01881365024aff2058bc661489d212d8f560e5865e191947224ac03a01480a20db90fa07185c904dc97201888d62d78afe1059f9a4f08b9204d93f112dcc06028836e2f188160f2803a35e805a0148d6e357804633e90fa90fa22656f8d2e24a8336071a3f62e6943e3bf85ca3af823a12d9f0e3ba9401172c5ca3a04bc75008bc633e8dad314ccfa8ad481731490da33e83ca2059485314d0da2e38c075008bc701894712e3c3ca33e8aa200e8d7a360805235780a28898ebe073907a8be84e12d7d3a201893a911fc7d611f4a073b184e1172ca069779d29138c36e35e805212fa35a138853d15cc572172836d2d4c3ca26d89be9ba4aff4fb86a64e845cf0f9837112fc5ce4b0836f5afa71e2bf99166268b5e6458b522bf96be018987298d806261c90f6626a71e3ee84be815840a10183d6224886e54195ee75b982e0db82b686b4b532bf96be01898726458b52626a71e2d7c04a60e4aff2bf96bd2d4de525e04aff01887d661c478b1a1878a23d423b974823a7bd856e7a2423b15785927da416b2bf816a036823927ac0624fe43933408fa20e489ea37849cb66d80625c949ab51e8ed251a47af1ec87ae20c491b246883d247c88a21688725c6491b1e88a5523fc8fe7ed9fca3c49fcd23fc8fe3cc8f1e7f448ff3bc9fb923de07e3ca8f3e823478b3c88f4682146c75b5974a23f967d179c56e75d453b081867914acf825bf44978d68496262452733fa5a9138c62e18a8b5d081c222081449f3ea802511bce862e388f61a68ed63f48ca5104c49e151419b06695b10fed022148883d066d0de56b40a31ba802681d80263b291321f889ca1f587ca11b8412)))) (q (q (q (ReplayFast.packedGroup 6 0x4d8e8e3dd458f2ce8bea160858e6b64607290865d141d7325cd97461818a0e5ce44b339a8e5211f449f6d79ae21ce9aad0bdd3c610793e9087c0c2017419b3398bdd055c1564399589055d08e06694e2436899642387ca1e98fa652e815655382f6028888a4368bd60ce849e53d95be12c95722e6a306568955e3b4a366087a396788449f3e98d99055c7ca1e98d063e980a243694ba1278cba470957210194f61ef92825578c3e14181551f2d0da1f2849e41e415705583f51f2d0da3e994e25538cfa52ea41655ca3061f2955d3e9d08e90f8199210ccc232f8bce2f4883e21089361c74f9719084013e4c0663e49a661549a613e4c56a1559b513dec02658e80625744ea31579a592dacea279d858e2da4b3b2ce8be93a8cb5a15a8b69395ce567424bf37408bf274f4e573959d21132c4ca5854e571549d452fbcbee7468f1a7484bef2fb855274f8f227514bef7428f227404b6b2d69cfa1579ccd2ceda6215d9a5929adf7e1639e951e9c7a69c24a677cd8bee7df45c32ce85c215a855e73747a702890fa302454f1538e562da83861e99c31153cea21538386299454f29a854e7124ea3770838670d4e5715d855e4b34b6b76e855276d4b231ba89a60288f5e2c88b6a41a8c0a2c1851a3958e922d484869038ea12dac7d602889a63d786ea21a8b223a48f7a4c78b693dec6ea02889a62c88f5e3ce8afa94f8e9341b8b0a3024b6b3d78bfa0094b23269847d071d01607140cb2e6a4563b280c9291d0d68a28e9103eca3a980806e03e40e730d8c3e03945e775f8a4616485e528aca2a2c8856e1649e792c8df5a1579ee129ddc2e15b9c3d179c5e675f45631588f7903fcf3a2c88b0a057816641880fd074cb6a074856a29d4f8b3728ec53dfc0a21ba8f39356df62811855e7bb42d33eea3ba35682d13dedca2727855e72a4a771579cd50b5ccfa0b5453705e827614d47db1f68a752fcc552746453705e8e922fc85353ddc1365bd41d30749d013dbcafa3ce42d70b590813d9d7aa10296f53d8c932925487f3f4887d3aad08a322811924acd5624a43c740883c5246d01624646c723886c525dc94225d4a930848ea90e4cea60e448c317b88c11bcc08295944431108a91171c6f21714f5f8d185bd226cbd22264cb3949843a89b85d11dec8d21de45d38d685d12aeccb22ae40ef67880ee58d4f5729a9c31156c066156855215b9b55156db521569ba53cdc3361e14e4701888962229969386d9e60189751012c72a0124d6725b8d5e355a405316cc5a6b69af61619ae1316cc5a15d85926d54c5b6e9857e6d4456763080666e985666b84b4f102974125cc06253848e301888e231696ed238c97223388d22384b137ee85927a54af31f7807d2b4c7d201f4463028807f118807d2a4c15a035805d281c0ba1148f2d148c522210482f247882e219884e5bd48ff2bc936d237c31e017482f5bc806265447770e28e46017420f2ed8cf6083408f0238f850dbcdd20db435b3698f6d0b2ca5620f89368db420f2c58b123748a92301408f1ba808d042ca06028408f042808e13582c9042d0fe341a11223d8d0610f8bb6349820230c8c3630f908a0d6882e418820e62788de90b83ee04296ca0df895d083cdae30f908a10f8cca0fc820e1dd482f0d68bb63418d2630f843e2c58b0e0e58ad2332882e35887720fc912608387810d6cbc60d648f795d91591e2c8fe1e28f3623d492b3598a9224a4a7f38687f1237ca7e10f805e1e080aa2c4477701787761d89125152c94a23741c715281c52bfc54a2bf496f152896d1aec54a1ae42d715282d51b9c54a2d3405b15280590dbc54a1b9433f0cf836d125c54a125435b0d6836d0c1c3060db403b00e836d00fc03e0db40a3028836d3d3c54a88a4f17968836d05dc54a05d423315282313c4c54a62d400b152800923cc54a23c4b471528b452f6c54a2f645b715285b52cfcb3e0db43cf15283cd3bfc54a8804017152801527cc54a27c492f152892d126c49a0db40ff15280fd145c5160db49b726d836d085c54a085479b1e6836d3bcd42a0db448715284853bbc54a54b482f152882d3bac54a85a43bf15283bd1b3c54a1b3486b1528869226c54a2264ee71529175067c19e0db4ee3152993926cc9b20db4ec7152a2453b0c54a7fd4ebf152a16d079c54a0794ebb718836d3acc54a8b34ea3152a4a13a7e6960db4e6f1528e6d3a4c54a987417b1528179146c54a1464e8397b836d398d2fe0db4e5b95f836d378e56a0db49db276836d375e5620db4daf152a485363c54a9204d8b152a49906ac1aa0db4d871529e99360c54a8964d7b152a38135bc54a8a34d63152a341006c54a006450f152850d357c54a8504d4f837836d340e0e20db4ca73a7836d11ac46a0db447711d836d16cc5b20db41c3070836d167c59e0db41b306c836d119c4660db453715285351b5c54a1b546b71ad836d302c54a3b041d715281d514fc54a14f45d3174836d171c5c60db45bf16f836d301c54a) (ReplayFast.packedGroup 6 0x42857217480de054816a0059d4105ac686174819600380621a398fe044c47204441530038cf62ed820e2c680aa05e81137c58975042c6860038062408810a065857a15581120548f5e3028bb60db9f363ca9f41054ce5e61a858e0ef8cf667a4113408894230281122ed8e5e61a8ee62fc9ec1042c686003902204289423028bb674e8112397986a3b98f4679b411330284b63d7883e0db820e0ee80aa14e410b1a1800e0428f5e3028bb60db8a663ca9d45042da664088e5e0ef8cf6302400f0548112063800e018816a17483da037c0de2948fba042a04905ac062301800e1b9818e044815205a8c7e61a8c0a2928a221498ab61f78a5105ac4b640885723d78dd205a89420f3883e20c894e0ee87621c7416b3d7857205a8246078873a2ec851905acc0a0db8cf6223816a9a441531b9800e0188151044cc061f78111054c89630941130038e460188e1e06181521118c061b5852e18b862a97e8c4e3f681121568a5205c455b31f88de33c88a1108ca523eea04a75285967b34187054818e00380620f68e463028a4a288972a2949d4a0619589054c18e301800e40884d612f86d60f389421f487de05443db1f78c05063cf3a33d8c06408a53e3db83da06385a63ba855a05943db3018c7e408892e3cea0d633da53e95e8b461b9a5468e38d4a21a800e01886d625084221f781220258e462948fba8009da26129c75063cc063ce8cf694f8f6e2b6a0d631fa546408892e00380621258c5a11f8086025827689ca28a29784fe87a87de294857d003cc064088c7e60f8cfa43b910a2a2836a3728cfe3db90ee4428cfa0da86d616a8dca2a2806212d818e2f38f92245993600389ee20581e269a83da695418f1b590ee33e836a4428dca0188c422f68c525c785ca1c4818e3b18bed33fc94296c8999310c0621b581e20918bda1ce851a061868e2cb4c071b9807d2fcca6a3d19e8d29ae2ca29a85761609cd116ad07241a877e70685a927dcb52121415f058815e2d49305039c29a0ab80e51cbc72e27d4b4f2d386b63074b4f1ad80a256297ea0288b4d2c8d1661c94b0b28f8d751c1c70e1c149cf70a9e3679189ce77640ff08080fd087c38a8c5415b021815a08745f717d83e626097992aade5a7978f0e79540e37849dd678680e27874a972bb809e3634a4b3728a233978c05269c0129c2484f2138eca2ee8eb1267cf061708b9e01885d924acbba2ed89f9213cc6e24b86d63d7482b272886621397411bac96e36085d1162ca96562410b7e3858a75240131ba8011009cf9a3e887f1004c02600489a604285d205880a23bf8012269810a1748c4202847e339a8d951f5df861e9e03e3c8a045009c6ea00980a2269801215c847e3ce8eca2bb8eed004c012009451b1ce9d8215a9d8d004c7a6028801239790fa301851a5ca401302887a600489a63d78eca2ba8eed1f3cbf22888a491dcc7860dd40ff35b8905004c7a62be8b0a3498c3202886ea0048b220268dd203f40131e98afa2c28b0600480a23e38aaa1dc87ce1baa40e3498ee230f87861d2921e8c947cf1e98afa2c2a53d1dcc16202886ea3bf40d7035a4dd1d3c43a835915917fd7524da975d004c0121d880a200487a617f8dae4a1802517fcd623da877241aa5f63af85fd004c9a61d380120b485d1004c74e00482d341a876a6b040131d38f6a11289a6028847e31681621da8f7e0b48d5e25b8e6e00487d50b4c74e1da80a23da82d21c786ea21a42d3269847e20a874e267876a1f3934e43e82d11f5cd56334892a33f8fb11d4c28a52e474f1d387a610980251d3c7d61f8457f15fa4c9164c75277d457f1d3859215f9f8d1f8c9a617487e202889a617486ea310c496027a40e0094a7f3108bce29f4deb42d926936fdc9a01440f702e8a3a01b80f61a38dbe44a47671d987d24d348df0c988dd366d76601899f5362e53e58f473367a80625d5472f1cb9e061d19ead1cbc7321cb9dc5356c12e02241cb3cf8f2a81185767bb413f0ce81620068cfe025a61a98f813e3628cd2072894205e47e30b787e24c748eb64199b623a99fd343d60258988ea59145c705b815a1714cbb372906a177880a5734a9b46e914a8eb403711280360158f35055cf860d1412f32e812e2fa806267f815632e812e2fa80622a699f298381152a6d0da3e18b2632e812e2fa80624368e3233e932e0d18a99055c41e0554cbb2fa80629c68e312fad742439976d2f7e0ce82a8b9a4d0a2692daccfa2d6cafa34b4b3b2da8b592c4c6a21a7958910fc43e111847d2a9cafa30249d358d8b7658c401722a806200545872748b1216185767b84a6b29a9d152a5cb822e499e129dc896302a02d290e0d24328e5220247cb3f48de90dad0ee91e418f0da818d15bcd5a1f2856e1649e85142c50a53f8d0d157ca9629d85921579c51063d4d606397351efce1e22087bd265c3620fc863e85247cb2a98d591efce1e22597411cedca672a8552728449f127873a6aa87466b7473b1cc872e6a7465f)) (q (ReplayFast.packedGroup 6 0x24dd9a3b3800280ba5da0998b2a561806253740831679f3e053860e1ea91ca474a162452875a80f845a808848a80b8b2a23240237669d4217484be008808271c89a6094800202484c67c1861a2cb409302d825205085d6189862280280927c1408317484f6008c022808a03e7b19d4212f85d2000808271c825202d8a3a49ea3e244aa13a269a39e7c186221b5408313b85d1008e03e174802201dc4ee71c4023174802244a806f84ea39e05c4023750937e2d79ec6750937e0e0825202d807600093b6368814210b80a60089f068e79eb246b872a4bc82ce0cc402313085d1000c00205c9ba600086ca03d9c7203a802201b84be09380ba7669d42050808280f811280285360af8d1a040411302d86120f9a3ea10c410300086ca1b480ba00880f60af9c7203a806e7b1808280f8da212f9d42766a04e0b5810201890ea5da410301d84be43682d62ea8bb62ee86fe67a8422065872a7ac850503dc4ee00040eb02e9d9a008806e12f80021889f0602f8626802862e81185d6750814209380932a6a3a9020c4f2000406f1358001008c0021359ec600082ae71c806a02e9d9a02d82b680b824e1af86ca13ca0421308d8680f9f067cf8dee28f845284b400302e9d9a0939f86000a04601b80ea7c1a39e46b919602080227b1847e0249c7213f806a2818a260588f2a80b848a8088d3e14f845903ccf2a80b40eb000809b13387d5024df86000a0463caa02e0ac808300885d101bc0227b180021f585d28119f863caa02e122a02236d82b271c806a02e9d9a11f824e1339f0619fa39e28181867ac91ae28983821ca8d3e989919625b8459008c18e000c02200084ba7c140230009f063839f8610f80ba766847e17484b21948162008850e06d8546028821e01b85f6991893a802406f0009f0611f8a5e02e8baa0b140037e180ba766800201b80927b1847e17481be0268d3601a808271ca33a808409b2648982813a00a19687e1024c4e6000406f000806e13e9c7101bc00237d80ba7669f8617b80be09380ea0b182ba122a02201b809a03c83820e19e1e1399ec611f84b21ba8db636187ea196a00a26083e60249192117872a04f80723be40934519252024409b00080ba03a82ba37d9d9a7e185ee02f824e44a914649484e611f84b21ba8d861fa865a80289820f9809324281fa4238b263be400302e9d9a7e185ee02fa03e02491ba452824e0409f3e05381f62c98dee0dc857211f809a84e91e244b91ae86385ce80281520ac9c723d0a04e42f80f606f86aa144841638e80023be8d5204440f70ac9c720269f8680f824e03da0223778929054c16a7e141037e1a03e0409c7205482b205acf4680b41537e180ba766809246e914a17b80be0939d4205088c207c8b260f9a00a1968f0642f8f42813410303a8e6a7e180ba766809246b91960ae82c60588102260a00a196853e268875a7b1410305880ba766809284e91e217b824e1aa80f68088aee05440bb093816a7e181020a9829e71c857205e8192229911a35e8b4a2978de68029f0626080ba17a848d064c1020a7816a174818f13987d5061c0ba17c81fd05ec10205a829e15c9f86813817a3c9a04505ee04e2438f4280f410305a9f8605e80120618eca1d3847e174809e0a5818e8358c7a040a1a63548dc289e87a5063ceca1d385d202785c611f8cb227fa26a2c08ae247f833e3558c3a35e8192359853e97e8741061e02e05aa02205e80120638062061a0d60728ab22dd9d420a58d41072c06205a817a00499e9061e02e05aa02205e80120618e19063c16a05ea02e7e18f2a811818e80881865d4418f004816a7e1a11233e90fe00490be80289825d0418705a8a3628c9c7280f829613a85d105ee02e7e18f4a813416b05a82aa1b28d7a81741731309f0505ac2aa80b82a271c816a28f84f280f416b0a684be0a882aa05c816a1378a7105ac29a12f82aa05a82aa0a6a0d605cc4be05ca02223da18505cdd4280b89c22ac8b165d3806226999dd05aceca10e415302781d5044ca2628e89fa808410b0188e7d037cf8633e910a3e28369005c01639380620374017005801a30e8c323618a469818d1614d401b003806283b801a037cc7e39f401b006800e83b894200580de1a18062408810a2ed8aa63468bba0a799fa8ca88aa27c8cb22259ed676682f2808410b0058686003810a97e8d7a0b191fe23c410b0068532005844620290b60428e92349410b1a1878a37181ca161401b003a0ee376801603781621a180622008c3a3d48c0a8ca88f2075801a22a809e9038d4a042858686b89d20be9e1e15d9dc9042c0622eea2723678605037c4464088cfa43b910a0da8dca26685ad005c686003902212d801633e90ee442836a4cb8dca26680de7008bd9037ccfa43b868617287123d087cd005c68600380161608552037810a3d78c0a0db8bb63048e55042c0de003986a39786863028ee62ed9e6e3d18a69037c01639188961a1800e01885d21a3811264240171a18062) (ReplayFast.packedGroup 6 0x2cf804212f81c206c81be11f8aca833a26a0e580b211880c6100806e00e80be03286ae1b840cb02886ae2e740c7028837a0e2873635c806283f89aa02f803902ccd06706407b78c9eda7d4a01602ca069009cd060099c1a2f180262cf84be41e8bde83380922b2a26a02880422a8812e11f809a40c803a02f80c679080ca01e800236a932a85896a9032d0327968aaa36a84c64c9891277840c740c9ede7bd835a3c393267ba84c62449e6501ec0a201e874602ca07a36d86f246491a285fa1161ea89d676c863e0a084c902fe0527bea09202c9e5d00edf4a00e9f6d026c6423c1403b7a29df27d59f6a4bd8da638f8821009d0ee00980422f187c2028847e1ab895d009c0422f1847e0098bc602880222d38965009c3760248bc612f81be11f80a243b8086025803a02f865e2f184be11f81be024804243b8086025837600e80be02690da00980a243b837607081be2f180860258226257803a03680be026a0d606c838a436a6561ec849e84380d2020817e347858a3ab40272f184be0dd847e06f8086025803a83581b2070838a010809202883f23339c8e39da1461f980821ab84ee130837e1628b9e287872e0098aee05f9e3a75c9dde773830e77b40bf31fa281010c0420f2876a29583b62f184be06f80a22bc40b31e792f5026c64211e404340580922f184be0708376026804214882e202c847e02dcc7e9b140b3405809a0ee8bc612f8d062f4981206f847e028809601f409b0f28bc612f81be028809a01f8bc612f837600e809202c8c7e2468366330839a1eb80c502cc0b20f28bc612f837600e80928db8a5602d8c828a040b73ae83ca0708bc68998ade347a28102ccbc612f83ca024809a34180b202d929102cc1be118409b40583b60b2409302480be2f184be11f809a0dd803a02c81c24c78342070a63e341a53e2b6a42e31d81b20dd838a0e4a0d69088aee2f18022021838213b87d22f18022028812e2a886ae3c180822578b9e23a9c7e81680fa81840bf024809a2f184be070847e02880221df83ca72380be0cd8ede2bb8ec902fc7c6852899625740b72bba53d024cbc612f809a02d83ca024877e86640932f184be070809a02d83ca0248c023e6802211f80a21ab87661f4896a20c40b72f1847e1ab8bc612f809a06f847e02f824602d87c21f4931d030ceca94fa5a502fcbc602ec022021409b2f1847e00880862f182da0b78a5601084be06f847e025a38e02686ae02dcbc600880a2328896204b84be06f847e3c180822e781e276a409b2f184be11f81be02580a22b440970108c8a4868c8a18f9165024d6ea0cd40878358b9a2a3a45695180ca1919349020c1be40c806283580a21a18aa238694e22d993fe5db93f62e48c7e951975e28286ae5b988d2201877a2cc8e223898ff901dc4be06f8bb61f6856e3c78a2901ae156366402333e8369000c002269802202d401300490fd008c06a7e18092020806a7e1802281180862d28075021c096021808201a843e008a046000809a76680c2056a0f2305a38e0eb8bae19ba14a04e409b01a826a7e14097020806a7e180228119d4215c825a17e9d99024c28671c408301a82927e1407709a9d9901bc6469a1406b01a806e71c406b01a826e750406f01b9d9a01a8022811807617e84da12f407701a9d4209fa02d01ac06a766806f097807501ac06a008a04616da02e0a286ce71c406b01d85b27b1802281180020a2825e80b9d9a02486462d291a28459866429a0222a8915e9808a26793a03d008c06a0088ece063406b135802301b85d211f9f8610f806a00880026e980be0209f06035809a056844271c80962e382861be94b9026cac62d080d645981da02e91262bda095020c0be020806e174802203a9c72026881103ac06e1749f8601a9ec63cb8a4e024409b01b808202f802210f9f86174809a80285c611f806a0009ba63058b4202e8af628b409b22b89820269c72056916620440bf020806e11f802219386567c1a00a7e189820269c723b384fa1f5409b0a18309020c06e7e180023c9a04e0048b1101bc06e020809902ec16e0fb8276104409b13b9c72028809a750800209b80b725c9589026c06e13b9c7201a9ec6020809216791927cf891205c408300089a61b5406f7b185d613b9c7200886367c1a3aa46b9196000806a18a84be024806e46f925e37ca02213ca03e3688a3a38a406f2bb809e3d3406b03c9f8613ca0ad008c06e7e180f2766806e7e1808271c82627b1806a008838206180b67c14023766806e7e1808271c82627b1806a008847e058800252e809a2a5a02236d80b67c19eb23bf800278782fe90395a902dc06e7e18f22133a03d026df8602d8ece024919284e89020269f05024c75a116a03e122a021020c06e7e180f2008808601b847e0589f867669ec600080827c180be24091ae46580921168846808409301b8002125408301b8ece13487d501bc0760089d9a7b1800226980823ce8aa202484f23b0a03e808a60201b9275))) (q (q (ReplayFast.packedGroup 6 0x5b2895d01dc7061fc96ca12b8f06296406700e804e418906a001801e0098d06019807601e802e00c8bb6988899e2f9a60e54480a60f087862068b3a1b188e20458d8901ec076009803a013906201e884e00e804e41aa43901ec02601da0d600e804e0018ea627f8be643b899d01dcf5e1af8005010c4f200e804e418906a001801e0098d063d78b52021815e2c181ba4c18042015878201da4fa04684ae37f87761f783c201e8eca0cd407b3d78bfa1e1881a153963e25e8f7901dd06a06e804241880561e08b06285810e31c40570b6889a1e14043015a4e601086161f78335013cf86001c03a3a9801e009800601d807a3d7854201986d601f812e4028cfe26e804e23f407f001919901ec0062da803901dcd060018d2e001803a3a980260218afa1b5854204b84e226f400700e801e00990ee01d80060218afa2e68ad61b5806690b84ee1f787c201e85c207986422ce8736018958a095841e219962501ecb665628c0e1ee400700980063d786d68c490ee00e906201d8e9a00784f213b87c20748f1e17086420318b3a2038736018807e562400743b8026341803a41880762c4906a3a98e9a39e801e2b98b0621a80c21e1807a059a42e3c486fa00189e23d5854e1d440071be90da2a886d613c84c21f085d602086822d98a722c4958a162800627380ee0e196463448b31020c6d60798642917407f2e48e1901ecc4a3118cc22d486d601e81e63e5407b01084f21308a7d01dcaf2007403b11f80ba01f8076008847e12fa0d60208026835802200e856611f84be0078d061b5958a21a807a41781661f78afe15780ee09785e6079856e1ee8ed2308407701f8022124847e13c80761af8f0501fc47e12f8026341806201f80920ada3768448a2a57584163648b7a5a24093307807f008847e12fa0d601f808306e829a0ada57647f940630f809a0fc80768ef8add01fc01e1f78b6501ecd064219c8e831900e09289961c987869698106030403b0098d0691e812e08e401f00e89a604b807e020803a0098046007a376009808226983761f980963d7847e2d481ba41a90624c1807a9868782024874a1a7868e1e88a925b5409700989a6007a3762ed808200e837613c86be13080960a691fe95d8c36039833a84287823c1807641a90622268749025c7e612f899e41a8eca983833a1b1874a1e88b3901fcf86007c01e0258d0660c89a600e807e00940972698026007808200e9016403812e08e854241991f621a8721007c0822698026341809641a906200780b22c480931cf8aae2988591007c9a6009803a02090da02480961a184ee13c801e2c180a21f4804629c80b6562973200295c502dca7221c8a9e536842a57240a3341a53e1f9401f02d89a600984f213b8096418906a3a98e9a02490da020803a0dd8d06007804602881d28c486d63c785c219081e62ce80c689789fe21480be332887220f89222a7831a36440c72e58c7a29e8ef9028c03a00990da020804602d89a613c81d2024a31213b80ae2778f1e17081e602f88722ff80a22c240bf5628b925cc40b7269802613c81d2024a31201984ee02586d6418906a00e8f1e17086420798b3a02f80b60b6a0c220f850a20b80a102fcd0600a80a60a38a723328a8e0b0a0fe381a43a0e3833902dc4260d040b327d8f5d028cbfe0998561025c02611f809613c87d9025c47e00989a61b5809228a80820258b963cc800221c888a3389589025c026269809228a84be020837634180962a38b0e027847e1b584be3c78f3215b80021908872216888a0719719025cf32000887216240934368082269803a009804639c809212f8aee2b6802615989a602186d62eb8b9a347808200e8d06025a42e0288362265a6c63338485028c4be1b585d6436804624782324c7855e90384f213080e20528b55024c02626980861b585d600e90da02080462eb8d1e0dd8d062a88ea641a90622be8ad62ba916a01988fe39ca42e0eb891e024814613ba33202b8549024c0660d8a6c690883420488bfe1f484c24538bf6731826e1b740873d78afa11f406701985e215a8ea1020c9a6073407f04b8b5a150403b9cb803901ec89a0b6874900ec03a11f8f5e2be8d06385403b00e837600980229888e9a32e86d68dd87e500ec03a009900a43b806f037879100ec0267d386d5009c02643b8039010c44a1dc402701e87964038bc67238026010809212f81be028808201f8bc612f8092010802601e879640381c206c806e1e187c22c8406f2f19c8e0dd806d020c0a21f7808204d95428528f65020c74a1f4871901ec0922f184be06c81be11f86ae01e808231f80868a08241020cbc611f86ae00e90da009804202484be06f80a2020958a0218f062e78c6a34395c680383d278b407b01e8bc600984be06f80a201f81c202884e2241407b2f184be00e847e02487de41781c234183760d780b500ec0a22cf812e00e406f0e283f500ecbc641e84be2f790322a88bc6024802601e8d064208cbe41e85ba) (ReplayFast.packedGroup 6 0x1884e214597ea102958a1ad8079013c942147935e4368075009c9a6138974201b80965a48056147805a5c488c6028976e25080264d789a65da96925d08c1e105a11291686b65759faa8dd804d028c9a65d080965a4805a5c488c6015851e01b84165758c1e02b8cfa2ae976a1b68279016c9a65d0809630789a65d08056375813624c80965a4806e13886b6028976e408802694aa536016976a3b3975e5d58e86339887a2dd8dba0f99f75028c9a601586b624c9742025969201b908e2359faa43f8ef2126975607782225d786022dd82724c68c29015c9a65d080965a4806e028976e02980565c487d20c540572699742235841657580ae3358cfa015976902be3765d58c7e8448d2601f8baa88f975d029c9a65d0809630740a326997425a48c1e269974213880261ef976a3a280023268c0901cc69e01880965a4868601b93fa1a994e201e976e235841626195d68dd87d204a97565c480725d783ea88f976a7ad807d01ec51e40889420c18a9220f82e60fe81aa01e409783ba6f22d9406f26980624fe90ea04b80265da405b018805a1caa3765758f8695d90ee5d9833a3ee976a0bf852a789405b018887a21c80965da404f269806200196925d7807e5d58e8601389ca215841602980025758d9a1f78b1d013c0625d58ce63a1975e2a1807e2de80065a4804e5d98bc231889c62838abe3b38eda4a5a52a5b9971297e83563f285fd013c0625d5807e2828c6e33c804e3028b1e96a8ede19889c20b493323788eda5b9404f2698cf231b80625d58ce63a18a8601f8b7a28280065a4800221e87be04d834a3b789c24cc8abe3b692965b992aa3988b8a25c4007269800a5d089a6001800a67e89a601383a6002807e33b886e01b8d4a2f08c62028805a113963e65982fa107958a98399f20d18d0a33d8bb602b93664de876e45f9c222a083de8bc860902bcff64149dfa39e81be3c5405b269806e352800a028963e4368059028c9a601b8d4a013886e33b8ff60e9800a001807e31f80ae436a756706863233d887602889c60268ace67c80022d2a4ae8098f1a80740af269807e01b8d4a318804e113800a024c7de659406f269804e21b8ff6002800601f8c6e33c80920d8806e706998e43680ae56280ba95199f213899923f899063ed88da4ab943620d87de07340bb269886e93182ee06999e902bc9a633c8362663a376931832a2c78ace0004093269800a1a289a602b800a67aa60e02b86fe4368cf231b804e21b800a0018e860008c0a2c7a5aa3ad8d7e02480b726999f236c990502bc9a6002a5761a240a326999e9026cb722a18bc231889c60c8819901bc9520de8c7e1e3806e88740931bf8cf231b800625580b6024407b11a8f5d01bc3fe01e83f5016c41e562a60e0554007870a6220088dca43b8cfa4028006983806e20e8f8697192561e48ca68a88c3230d8c3e3178d6a3c0908a3ef8e0e3998cd20eb83ee3aa908a1dd81b611d877e02b4007269800a43b9c4e870a6220088dca4b2900a01387ea56280a226f809a02e809605d8006016a2f902ed0ee33e8e41028c9a60bd409b988802237290ee71392ca01688161e4405b3e7a331013c00a269804e56289ca5488059013c9a61ff804e026894618e80ba26980a259040bb10789a65d180a30098669026c9a666e971a33e90ee7068ca9013c9a6272804e00289a660f8c2d013c04e40c805b251a5b2393a60e380a0ee1b98a1a2b0820206da27a35aa4aa3c583c5013c9a6272400b269809a01880a2002975e01380ba272404f43a80623dc96e622d8b6631fa5460209755002c9a601880a2538809a01f80ba27288561a990ea00296e622d91223ed400b269809a02880ba272806201694e2255800a351971210a95d645987de013400b269809a43a806253886a6215807e2dfa03a02c9f7e22c97121ab87d257584ee002405b43a806253886a6215807e2df8b2640c97562ef95c20169f7e1ab96e502ed83e2d940a3269809a018a60e5d780a2272894683b8a1a38096e6077840e5d540a301880ba028971102ec09a2158062983975e01f837a9c08952890a69a88796e60ff8cc22de88b637a8d1e02c40a3018809a215a60e5d7903201f88b202890da2de80b23468bb634797560208e8602996e600097662558c0a02dc6ca0ba40b3801895642f96e63b6a031029ccde2de89c62a1a0a23a18c8d028c07e983975e3e1883a1bf97565b98c965d9409b018807e5da90ee0089c4e39e95d610a94e23e1a60e1e486fe5d5975e3b38b365d940573a28882015409743b8b3d024c9a631b8eca43f8f720cb8fe1009c94243b80229888dca0094083215a0a21a5981d01fc9a6386407b3308de901de6aa20040671a5a2b9017ccf61d0405725fa409013c9a63dd871621240434a688b900ec6ba1b240371288671009d022290401f001806606b81ba00e8b062b98afa010804e418906a3a98e9a0078026341a376988a43a00d8d26627805601780c2085878601d83c203f87a2)) (q (ReplayFast.packedGroup 6 0x2f08e9500fc006255821a2eea45d00bc01a018802e00f80425a48cb62558e4900bc02e2d94043018801a00f9692844800900fc0620c5802f006802e0098ef62d8801a3dc8c1d00bc062006802e43a9c865da402f269801a00389ca138802e0d8800a2559ffa3f8a0d68528e1e47a80160e788560c98e962f08d9900bc0625a48c1e269800e27283aa31f801a8dd80164958b763878ff6215802e3398e868288e9600093662f09b9292a8c0a6118d9a2ee8d1a1ad8e3600adb4e3c89b99006c9a600389ca0068cfa04b802a00f80625db88be01095d602b87d25c44043269800e272803e018976e400802a04b801a33e804e00984165a4a70284480425c4404f00f806200a804b9838e0900fc9a600a812e0068cfa00389ca5d099fe0e98036400803e58f804a009a60e00c404b269900210197ea9c0a1126648043227807d00fc9a633ea3763008016221a53e3668baa2f080ce009402b269800e272802a018958a00d841e1f7963d00dc9a60188f0a356402b269974253886a62d989a65d0800e272976e22f812e1f786921f48dbd009c9a65d7806267c401b26990fe269812e269802a00580260068e1e5d0800e2728cda6ef89a602283a667f8e961fd99f2664a60e1f1868900ac9a600697429558f861a24027269800e00697423368e1e5fa812e43f8026005807680e8bb611540272699bbe00389ca5d083a63a5840a101802a67c401b2698e1e018987600480265a4806210694e2006802f269800e27283aa2159bbe0188e96105975e9d395d5009c9a60188e1e00389ca215976e22f9876805894a01489a64e28e120188e1e00389ca215802653898763f5842a005a556575402726980625db8e1e983975e43f83ea006cf86005c9a61cc400f269802601c974200389a6436812e250804e005801a4d78d29003c9a600980725d0800e00b97ea101840a00c963e5628cfa9d38dda43f402f269802e003802601c803e66497421a184e20ed8f7283b875608da0c260699fe5628b1267a8c3e3f4818a1478d4e1458036340935e1688e1e43f87fa3b389da2b3a20a8ada5aa4e2807e01099f5011ccf600c402f009807224f800e00b8cfa00cc9a65fa9742101840a3628baa562402f269802601c893e5fa8942003974243f8406102802b58fa74e562400f269802601c803e664974267c802a562a0ee5fa800e25099fe101963e8dd99ea025a67633ea58601f400f269802601c974200b99fe00389a6009807200b99fe1a184e200a807a562402f269802601c802a562a0ee5fa99f200f99925d08fd223e8ed2428938a101929a58fa37667a8cea2dd80962a1935e306851d00ac9a600980725d086861a8851e00b802a19e803610297ea0ed8e4e2398ef900bc9a624f8c5500ac9a600986a201c974200a90261458c5500ac9a600986a20c1824e01c803e5d0868600a8c56269851e00980725d084e23938e9e0898e1e1c0804a659402b269851e67c999200a802e00c846a08f871e16f847e3938e9e145879a0608e7a67f8fee67a83b21f2403f269802601c86861388932011958a1a8851e0c18f621c38056408a536393894e00f823e00a819d015c9a60098072011958a1a887c2659974235688920164047269893200980725d087c2659805601183061c284e2126821208181aa11a8e59015c9a600980725d08686138800e01e402726980260188056562840a02197e9016c06e67e40572698026018805602999e9015c9a6009806201599fe0168ed267c8baa02f405b26980ba1ad8026018a0ee015812e030805a67f84e27f79fbe34680a2025999102ec9a6009806283b80c201599fe02f80ba2eaa3fd030cb6e02f405f269805d02fc9a60168026018805667f80860298eca5fa99ea67d83a21028406562963e362a1ae32b8cfa43681a2387804a67c8ff265989261f1938a4e09991016c9a601580260188ece01680a667a80865fa840658f80ba2db956a36240bb26980625fa840a562840667f812e7ff93364cea66e38499f21298baa67e8cfa36240a72698cf6009806202197ea10284065628bb63624087269806224f863a83b868901dc9a62db8cf6018a0ce348807e30d8b922de958a84a99f1016c9a63b38026018805667f812e01699ea021958a0298e1e99f93364ce8f5a384a20a0c48fd22248075029c9a6018806d021c9a6009806201699ea015812e1478ece67f87ea13880863a780a26648cfa02540a3269893212683060778222084870a67c81aa09c8b763a092aa39e87b5025c9a601897ea23e84068448d8a01f8baa0c0408726986b601899ea04b85d638790fe3a19f927c99fda224a4aa8da8e523be8dd237382227a99fb276486f2207a5fd016c9a60098062016a37683b8e7d01dd9663759991016c9a61ab80561478026018958a016806f3a78c55016c9a604b806238790fe012a0ce659807e2e49fc61198085015c026015800f269800e018a5ca83b8e1e1ef97ea3a28406000963e8dd8c09015c9a64088026) (ReplayFast.packedGroup 6 0x5b9800607b83e22c9800a1768c1e10595d600aa3762dd8015002c00a0068062001841686b95d5002c9a6002800e00680625b9800607b83e243b90be3878696103801633d8012003801a01896e600188ce07b83e22c99da68019f9a09188821b2400b269800e00680625b9800607b83e22c98eda00290ee387840e005801e76b8c9a091401f006800e01896e600181ee103801633d83e2004cb822de94e201fa376321400b006800e01896e63b6800a2e08b762de94e2005807e33d932d002e032263a089001c00e00680625b98eda00680625a4800a0018b762de801d001c9a6008801a00380622c98032077a45e0018bea3c1a08a80c801233e8d2630fa31678287c21a4400726988ae0068062001894631e918a272925602c885638740332698022003801a01896e600a800631ea0d6495801600bc40e387402b269801a00380625b986962c98bea3c1976e80c9fbe76ba1fe0a69336757806616686c9008c01a01894e22e0802a0088cf694f8b6500ac01a01894e22e0800e5b981ea9be8352007c07e8358015002c01a018800e5b98b6e002801e53881ea9be835201f8bae005400b26992b64e48b6e00680625a4800e5b9801e0088bae0028bea5dba2e221f87ed008c00e00680625b994e207a8016103976a33e80224369c1a2d94023269801a018800e5b981ea103976a4ad93924aa93364af91de0198e7a008976e234a2e221f834e23b89ca5c48fee14083b624d883d007c9a600680625a4800e5b98bba2ed807e00280162fa976e1d786761fb401b269800e5d09906006958a00c8026007802a5fa8bba2ed807e001801667f8b9e04ba26232492b62729392280802d00ac9a60078b6e00c8026006958a00399065d083a21018bba58f807e3b686ee1b0401f269800e00c80362e7802a009801a56297421388cfa00f97ea8448eca94f8d263c1807e366963e30c8b7a0d1a03202383d60079d5e06f853627a403f269802a33e97422698406362403738b802b00f89a600a801a562974258f803600481164b4a1120014037269804200a963e387801a56297424d08d9a10197ea3e18d2e00d8015010c9a600a963e436812e26997429a6811500dc9a600c802600399065d08a024b489ca66f99fe23a83a6120402b269803e01097ea011803600a805d011c9a61f94037269801a5628e1e3b28d9a005803646290fe269801a5628e1e00f80425fa8eca366801600d813246290da00c80265d0800e2b38b7602d8a7627286ca26c8e4e1198ac249c89ae13f40432698df900fc9a63878032009801a56297423b2a37636680161f799662dd804100dc9a600c80260039906325807d00cc9a6006958a5d0803200f8baa00d963e94f8cfa3878092010cbd61ca88923e08fba80d403f2698d9a006a50a562403300f8032011801500cc0322e1807d00dc9a600f8c6500cc0362698b6e00f801a562803200ecc7a284811e29b80aa02789de279820a32b8cfa8a1a36a00e85d100dc9a600d801a562803e5fa97420108cf634e8d9d010c03e00c403700d803f269801a983958900dccf200c402f4e19991006c9a65d0840a10797ea58f8c7e00690da34a86fe34c9c4e3358cf63668b6e38780162f0818a04b8ace60f80062728ba20e98ff610d8025006c9a65d0840a5fa841e58f801a00b89a660f9c86336402f269802e009803e005974200683d2107963e003990667f80422728cda8b8803612a938a300807e83a8069010c9a600399063b5802e009803e005869a5d0801a0f5840a5fa841e58f836231f8a0282da31666488ae077846e4e199fa4e48cfa40591da349a4b618787de140884100bc9a600f80165d0841e58f840a5fa800e64195c207a97d667e92b6721939200b99fd00fc9a65d0841e58f8c7e10297ea0039906835a54601f800600999fe2f292b64e4802f8b8938608b89c9006c9a65d0841e58f801a67e9c861f78089006c9a65d0840a5fa841e58f903200689a6955802b8358005006c9a600399061a6974210297ea107963e0d88c7e093801606281a657082ee00986fa8b18a2e9b19d11003c9a6138801a00b9742003802a562803e3878042436804e5fa80061078fe2835963e049801632786f9013c9a600b9742003802a1154043269802e003802a562974231586f6006403f269802e003802a562974200684e20158956315400f269802e5d0801a00389ca1388cda20a885e988802243b89b6262996500ac9a600b801a00f97ea5d0802a67e8cfa43b9c1a367402b269800e272802e5d083a640c8ff633b805a58fa3760058ace010800201fa4aa302a4fa2e186b6014804e40d8baa4d980260c8802a61140538dd801643680529d38025016c9a600b9742006803e0454057988802243b8dca1774053269802e5d08cee00389ca3fd83a6436809a1bf8d99013c9a63b28d9a006802e387800e5d08cda010807e2728ff600f8be2005a3760424043269800e272802e5d083a60068c7a2ee8ba6950a0d69d580263668016))))) (q (q (ReplayFast.packedGroup 3 0x2c9a604b801a018976e001802600396e60028cfa94f8baa5388c1e10680128b893861fb4013269800600983620028cfa12a807e31fa546005800e00680625b9976e234812e1a584e24e2939a83a926e1f78f760048d9a663a4c60c787d208aa615004e15695c8959002c9a6001802631fa546005800e00680625b9976e3b5812e1a58e1e43f94623a1864a9d393921999dfd001c9a6004800a003801a01896e600181ee0f88c1e1058bb65758016721802d004c00a2db800e00680625b9800623381ee0f88b26176976e4398c2a30793922ee92b6218807d002c00e0068062) (ReplayFast.packedGroup 2 0x307882660f86b202089c9000c9a60008006009801231fa546005800a4958e1e006800e01896e61a58baa942a53e366801e01f8b861f786ca14a8fba7f0401f9428baa31f803a33140032698006009801231fa546005800a4958e1e3a18c0a1ef8001004c006009801a01895d60128b65)) (ReplayFast.packedGroup 1 0x2698006009800e00680625b9801231f800a95192560058e1e43a8002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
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
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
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
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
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
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2473:=zu 47 1 [45,43,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32356 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk45.2.2.2.2.1.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z776 u111 111),(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1488,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1488,Z1488⟩,⟨Z2204,(zp false [53,63] [40] 0 0 (by decide)),Z2204,Z2204⟩⟩,⟨⟨(R Z167 u20 20),(m.conC 0 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1042,(zp true [7,21,22] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1593,(zp true [22,31,38] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk109.2.1.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 24 4 (by decide)),Z328,Z328⟩,⟨Z1160,(zp true [11,22,31] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1782,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1782,Z1782⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z478,(m.conC 10 (by decide)),Z478,Z478⟩,⟨Z1286,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z1987,(zp false [17,63] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R Z2836 u120 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zu 61 0 [57,53,29] (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [25,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1517 u94 94),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 5 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1093,(zp true [7,25,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1613,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1613,Z1613⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z349,(zb 29 0 (by decide)),Z349,Z349⟩,⟨Z1183,(zp true [11,31,61] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1858,(zp false [3,24] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.2.1.1.1,(zp false [9,33,63] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 9 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1317,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2026,(zp false [20,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2858 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z954,(zp true [35,61] [32] 0 1 (by decide)),Z954,Z954⟩,⟨Z1534,(zp true [21,37,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z247,(zb 13 5 (by decide)),Z247,Z247⟩,⟨Z1109,(zp true [7,31,37] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u16 Z1633 16),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z369,(zb 33 4 (by decide)),Z369,Z369⟩,⟨Z1200,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1200,Z1200⟩,⟨Z1890,(zp false [6,30] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2745 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z565,(zb 62 0 (by decide)),Z565,Z565⟩,⟨Z1353,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z1353,Z1353⟩,⟨(R u56 Z2059 56),(zp false [24,63] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2965,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zu 62 1 [60,54,30] (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1577,(zp true [22,26,28] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z292,(zb 20 0 (by decide)),Z292,Z292⟩,⟨(R Z1143 u94 94),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1731,(zp true [28,35,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z402,(zb 41 0 (by decide)),Z402,Z402⟩,⟨Z1235,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1235,Z1235⟩,⟨Z1965,(zp false [9,54] [40] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2784 u120 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2997,(zp false [23,39,57] [] 0 0 (by decide)),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk109.2.2.2.1.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u16 Z782 16),(R (R (zp true [14,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1492,(zp true [21,22,25] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk43.1.2.2.2.1.2,(zp false [57,63] [40] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨(R u84 Z175 84),(m.conC 3 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1065,(zp true [7,21,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1600,(zp true [22,35,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z332,(zb 25 4 (by decide)),Z332,Z332⟩,⟨Z1165,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1165,Z1165⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z484,(zb 48 3 (by decide)),Z484,Z484⟩,⟨Z1299,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1299,Z1299⟩,⟨Z1991,(zp false [18,30] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2843 56),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zl 61 0 [60,63,53,45,29] (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R Z904 u20 20),(R (R (zp true [26,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1522,(zp true [21,26,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 9 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1097,(zp true [7,25,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1617,(zp true [25,28,31] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.1,(zp false [5,30,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z354,(zb 30 0 (by decide)),Z354,Z354⟩,⟨Z1187,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1187,Z1187⟩,⟨Z1870,(zp false [3,54] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 57 4 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1327,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1327,Z1327⟩,⟨Z2038,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨(R u56 Z2865 56),(zp false [20,30,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zu 62 0 [63,54,30] (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z960 u20 20),(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1538,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1538,Z1538⟩,⟨bk45.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z264,(zb 17 0 (by decide)),Z264,Z264⟩,⟨Z1113,(zp true [7,31,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u16 Z1645 16),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2522,(zp false [6,23,63] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u16 Z373 16),(zb 36 4 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1209,Z1209⟩,⟨bk109.1.1.2.2.1,(zp false [6,54] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2754,(zp false [17,23,30] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u92 Z605 92),(zb 62 3 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1381 u28 28),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u56 Z2068 56),(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2970 u60 60),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u84 Z1025 84),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1581,(zp true [22,26,41] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [5,17,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z297 u78 78),(zb 20 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u94 94),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1755,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 41 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u84 Z1244 84),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1969,(zp false [17,18] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2795 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [11,59] [32] 0 0 (by decide)) u60 60) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(zp true [14,28,61] [] 0 0 (by decide)),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,bk109.2.2.2.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨(R u16 Z789 16),(zp true [21,37] [16] 1 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1506,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1506,Z1506⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z181 84),(m.conC 10 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1071,(zp true [7,21,62] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1604,(zp true [22,37,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [5,23,54] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z336,(zb 26 4 (by decide)),Z336,Z336⟩,⟨Z1175,(zp true [11,26,61] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1833,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1833,Z1833⟩,⟨(R u56 Z2634 56),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z499,(zb 51 5 (by decide)),Z499,Z499⟩,⟨Z1305,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z1995,(zp false [20,23] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 Z2847 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z35,(zu 61 1 [60,63,53] (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),Z35⟩,⟨Z908,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z908,Z908⟩,⟨Z1526,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1526,Z1526⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 11 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1101,(zp true [7,26,61] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1621,(zp true [25,31,41] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z359,(zb 31 0 (by decide)),Z359,Z359⟩,⟨Z1191,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1191,Z1191⟩,⟨Z1879,(zp false [5,23] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.2.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(m.conC 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1335 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2046 u111 111),(R (zp false [24,29] [46] 0 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zl 62 0 [63,58,54,46,30] (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z969 84),(R (R (zp true [59,62] [16] 1 0 (by decide)) u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1543,(zp true [21,61,62] [] 0 0 (by decide)),Z1543,Z1543⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z272,(zb 17 4 (by decide)),Z272,Z272⟩,⟨Z1125,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1125,Z1125⟩,⟨Z1660,(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1660,Z1660⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z385,(zb 37 3 (by decide)),Z385,Z385⟩,⟨(R u56 Z1217 56),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,(zp false [9,18] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2770,(zp false [17,23,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1387 92),(zp true [14,25,26] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u112 Z2080 112),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2989,(zp false [23,30,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zu 63 0 [62,61,31] (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1585,(zp true [22,28,35] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 23 0 (by decide)),Z308,Z308⟩,⟨Z1151,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z1151,Z1151⟩,⟨Z1771,(zp true [31,35,38] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2574,(zp false [9,18,63] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 42 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1258,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1258,Z1258⟩,⟨Z1976,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1976,Z1976⟩,⟨Z2807,(zp false [17,39,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z724,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u92 (R u84 Z1456 84) 92),(zp true [14,31,38] [] 0 0 (by decide)),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨Z2177,(zp false [39,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.sepC 61 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [22,25] [32] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1513 u94 94),(zp true [21,25,31] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 3 5 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1083,(zp true [7,22,31] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1609,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1609,Z1609⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z344,(zb 28 2 (by decide)),Z344,Z344⟩,⟨Z1179,(zp true [11,31,37] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1849,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1849,Z1849⟩,⟨(R u84 Z2670 84),(zp false [9,30,63] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 3 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1313,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2018,(zp false [20,33] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2852 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 61 1 [57,53,45] (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u84 Z923 84),(R (R (zp true [31,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1530,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1530,Z1530⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 13 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1105,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1105,Z1105⟩,⟨Z1625,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1625,Z1625⟩,⟨bk113.1.1.2.1.1,(zp false [6,9,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z365,(m.conC 11 (by decide)),Z365,Z365⟩,⟨Z1195,(zp true [11,61,62] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1886,(zp false [6,18] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 2 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1342,(zp true [14,21,22] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2050,(zp false [24,51] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zu 62 1 [63,60,30] (by decide)),Z88,Z88⟩,⟨Z988,(zp true [7,11,31] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1573,(zp true [22,25,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.1.1,(zp false [5,9,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z283,(zb 18 2 (by decide)),Z283,Z283⟩,⟨Z1133,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1133,Z1133⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [28,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z392,(zb 38 2 (by decide)),Z392,Z392⟩,⟨Z1229,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1229,Z1229⟩,⟨Z1956,(zp false [9,30] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2780,(zp false [17,24,57] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,59] [16] 1 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1393 92),(zp true [14,25,38] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2088,(R (zp false [29,57] [40] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,⟨(R Z2993 u124 124),(zp false [23,33,63] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zu 63 1 [62,61,31] (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1033 84) 92),(zp true [7,14,31] [] 0 0 (by decide)),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1589,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1589,Z1589⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [5,20,24] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨Z321,(zb 24 0 (by decide)),Z321,Z321⟩,⟨Z1155,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z1155,Z1155⟩,⟨Z1778,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1778,Z1778⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z469,(zb 44 0 (by decide)),Z469,Z469⟩,⟨Z1278,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1983,(zp false [17,51] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2831,(zp false [17,53,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1468,(zp true [14,31,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2199,(zp false [51,54] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk45.2.2.1.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨(R u16 Z778 16),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1489,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1489,Z1489⟩,⟨Z2205,(zp false [53,63] [40] 1 0 (by decide)),Z2205,Z2205⟩⟩,⟨⟨Z172,(zb 0 1 (by decide)),Z172,Z172⟩,⟨Z1044,(zp true [7,21,25] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1594,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1594,Z1594⟩,⟨bk109.2.1.2.1.2,(zp false [5,20,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z329,(zb 25 0 (by decide)),Z329,Z329⟩,⟨Z1161,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1161,Z1161⟩,⟨Z1784,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z479,(zb 48 0 (by decide)),Z479,Z479⟩,⟨Z1287,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z1988,(zp false [18,20] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R Z2837 u120 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zl 61 0 [60,63,57,53,45] (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [25,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1518,(zp true [21,26,37] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 6 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1094,(zp true [7,25,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1614,(zp true [22,61,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z350,(zb 29 2 (by decide)),Z350,Z350⟩,⟨Z1184,(zp true [11,31,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1859,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,39,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zb 55 4 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1324,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2029,(zp false [20,57] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2859 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R Z957 u20 20),(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1535,(zp true [21,37,62] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z261,(zb 14 1 (by decide)),Z261,Z261⟩,⟨Z1110,(zp true [7,31,38] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u16 Z1639 16),(zp true [26,28,31] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 33 5 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1201,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨bk45.1.1.2.2.1,(zp false [6,33] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2748 56),(zp false [17,20,54] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u16 Z576 16),(m.conC 6 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1358 u94 94),(zp true [14,21,61] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2061 56),(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2966,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2966,Z2966⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1022 84),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1578,(zp true [22,26,31] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 20 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1742,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z404 u80 80),(zb 41 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1238 84),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1966,(zp false [9,54] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨Z2785,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z676,(zp true [11,31] [16] 1 0 (by decide)),Z676,Z676⟩,⟨(R u92 Z1442 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [30,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2998 u124 124),(zp false [23,39,63] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,bk109.2.2.1.2.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨(R u16 Z783 16),(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1503,(zp true [21,22,28] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z178,(zb 0 4 (by decide)),Z178,Z178⟩,⟨Z1067,(zp true [7,21,38] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1601,(zp true [22,35,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u112 Z2473 112),(zp false [5,23,39] [] 0 0 (by decide)),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z333,(zb 26 0 (by decide)),Z333,Z333⟩,⟨Z1166,(zp true [11,25,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [37,41,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z485,(zb 48 4 (by decide)),Z485,Z485⟩,⟨Z1301,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z1992,(zp false [18,53] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2844 56),(zp false [20,23,30] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zl 61 0 [60,57,53,45,29] (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R Z905 u20 20),(zp true [28,31] [16] 1 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1523,(zp true [21,28,37] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 9 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1098,(zp true [7,26,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1618,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1618,Z1618⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 30 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1188,(zp true [11,37,61] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1875,(zp false [5,6] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1329 u28 28),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2041,(zp false [23,53] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2866 56),(zp false [20,33,63] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zl 62 0 [63,60,58,54,46] (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z962,(zp true [41,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1539,(zp true [21,41,61] [] 0 0 (by decide)),Z1539,Z1539⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z267,(zb 17 1 (by decide)),Z267,Z267⟩,⟨Z1114,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1647 u28 28),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z380,(zb 37 0 (by decide)),Z380,Z380⟩,⟨(R u56 Z1210 56),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨bk109.1.1.2.1.2,(zp false [6,57] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2759,(zp false [17,23,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u92 Z607 92),(zb 62 4 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1382 u28 28),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2076,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z2971,(zp false [23,30,33] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1582,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1582,Z1582⟩,⟨Z2329,(zp false [5,17,51] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R Z298 u78 78),(zb 20 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1148,Z1148⟩,⟨Z1756,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 41 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1251 u120 120),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1972,(zp false [17,20] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨(R u56 Z2796 56),(zp false [17,30,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 (R u84 Z1450 84) 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨Z2155,(zp false [33,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),bk109.2.2.1.2.2.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨(R u16 Z791 16),(zp true [21,37] [32] 0 1 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1507,(zp true [21,22,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z182,(m.conC 11 (by decide)),Z182,Z182⟩,⟨Z1076,(zp true [7,22,25] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1605,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1605,Z1605⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [5,23,57] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z340,(zb 26 5 (by decide)),Z340,Z340⟩,⟨Z1176,(zp true [11,28,31] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1837,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1837,Z1837⟩,⟨(R u56 Z2640 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z500,(zb 53 0 (by decide)),Z500,Z500⟩,⟨Z1306,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1306,Z1306⟩,⟨Z1996,(zp false [20,24] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2849 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 61 1 [60,57,53] (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u84 Z920 84),(zp true [28,62] [16] 1 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1527,(zp true [21,28,61] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 11 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1102,(zp true [7,28,31] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1622,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1622,Z1622⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z360,(zb 31 1 (by decide)),Z360,Z360⟩,⟨Z1192,(zp true [11,41,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1882,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 61 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1336 92),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2047 u111 111),(zp false [24,30] [40] 1 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zl 62 0 [60,58,54,46,30] (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z970 84),(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1544,(zp true [22,25,26] [] 0 0 (by decide)),Z1544,Z1544⟩,⟨(R u45 Z2312 45),(zp false [5,6,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z273,(zb 17 5 (by decide)),Z273,Z273⟩,⟨Z1127,(zp true [7,38,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u92 Z1669 92),(R (R (zp true [26,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z386,(zb 37 4 (by decide)),Z386,Z386⟩,⟨(R u56 Z1221 56),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1950,(zp false [9,20] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨Z2777,(zp false [17,23,63] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,21] [32] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1388 92),(zp true [14,25,28] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2082,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨Z2990,(zp false [23,30,57] [] 0 0 (by decide)),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z139,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),Z139,Z139⟩,⟨(R u92 (R u84 Z1030 84) 92),(zp true [7,14,21] [] 0 0 (by decide)),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1586,(zp true [22,28,37] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z309,(zb 23 1 (by decide)),Z309,Z309⟩,⟨Z1152,(zp true [11,14,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1773,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1773,Z1773⟩,⟨Z2575,(zp false [9,20,23] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 42 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1261,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1261,Z1261⟩,⟨Z1979,(zp false [17,30] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2827,(zp false [17,51,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [14,31,41] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2178,(zp false [39,54] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 61 0 [63,57,53] (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [22,25] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1514 u94 94),(zp true [21,25,37] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 5 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1089,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1089,Z1089⟩,⟨Z1610,(zp true [22,41,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z346,(zb 28 3 (by decide)),Z346,Z346⟩,⟨Z1180,(zp true [11,31,38] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1850,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [9,33,39] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(zb 55 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1314,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2020,(zp false [20,39] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2853 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zl 61 1 [60,63,57,53,45] (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z926,(zp true [31,61] [32] 0 1 (by decide)),Z926,Z926⟩,⟨Z1531,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1531,Z1531⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 13 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1106,(zp true [7,28,61] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1627,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1627,Z1627⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z366,(zb 33 0 (by decide)),Z366,Z366⟩,⟨Z1196,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z1887,(zp false [6,20] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨Z2731,(zp false [17,20,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 61 3 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1347 92),(zp true [14,21,25] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u56 Z2052 56),(zp false [24,53] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2946,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zu 62 1 [63,58,54] (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1016 84),(zp true [7,11,37] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1574,(zp true [22,25,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.2.1.2,(zp false [5,9,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z285,(zb 18 3 (by decide)),Z285,Z285⟩,⟨Z1137,(zp true [7,61,62] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z395,(zb 38 3 (by decide)),Z395,Z395⟩,⟨Z1230,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨Z1959,(zp false [9,39] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2781 u120 120),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,59] [32] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1397,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1397,Z1397⟩,⟨(R u112 Z2090 112),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R Z2994 u124 124),(zp false [23,39,51] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u112 (zu 63 1 [62,47,31] (by decide)) 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1034 84),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1590,(zp true [22,28,61] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩⟩,⟨⟨Z323,(zb 24 1 (by decide)),Z323,Z323⟩,⟨Z1156,(zp true [11,21,61] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1779,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1779,Z1779⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z471,(zb 44 1 (by decide)),Z471,Z471⟩,⟨Z1279,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z1984,(zp false [17,53] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨Z2833,(zp false [17,53,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R (zp true [13,59] [16] 0 0 (by decide)) u60 60) u78 78) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1471,(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1471,Z1471⟩,⟨Z2201,(zp false [51,57] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.1.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,bk109.2.2.2.1.2.2,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.2⟩,⟨(R u16 Z779 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1490,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1490,Z1490⟩,⟨Z2206,(zp false [54,63] [40] 0 0 (by decide)),Z2206,Z2206⟩⟩,⟨⟨(R u84 Z173 84),(m.conC 1 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1063,(zp true [7,21,26] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1596,(zp true [22,31,61] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,20,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z330,(zb 25 1 (by decide)),Z330,Z330⟩,⟨Z1163,(zp true [11,22,61] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u60 60) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z480,(zb 48 1 (by decide)),Z480,Z480⟩,⟨Z1292,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z1989,(zp false [18,24] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R Z2838 u120 120),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zl 61 0 [60,63,57,53,29] (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [25,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1520,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1520,Z1520⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 6 4 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1095,(zp true [7,25,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1615,(zp true [25,26,28] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z351,(zb 29 3 (by decide)),Z351,Z351⟩,⟨Z1185,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1185,Z1185⟩,⟨Z1862,(zp false [3,39] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.2.1.2.2.1,(zp false [9,39,54] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 57 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1325,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2032,(zp false [20,63] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2860 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z958 u20 20),(zp true [37,61] [32] 0 1 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1536,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1536,Z1536⟩,⟨bk45.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z262,(zb 14 3 (by decide)),Z262,Z262⟩,⟨Z1111,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1111,Z1111⟩,⟨Z1640,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1640,Z1640⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 35 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1204,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z1913,(zp false [6,51] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨(R u56 Z2749 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z589 u28 28),(zb 62 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1360,(zp true [14,21,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2062,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨(R Z2967 u60 60),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1579,(zp true [22,26,37] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 20 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u94 94),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1746,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1746,Z1746⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z405 u80 80),(zb 41 2 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1239 84),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1967,(zp false [9,57] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2786 u120 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z679,(R (R (zp true [11,59] [16] 0 0 (by decide)) u60 60) u124 124),Z679,Z679⟩,⟨(R u92 (R u84 Z1444 84) 92),(zp true [14,28,31] [] 0 0 (by decide)),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [30,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2999,(zp false [23,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,bk109.2.2.2.2.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u16 Z785 16),(zp true [14,61] [16] 1 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1504,(zp true [21,22,31] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨(R u84 Z179 84),(m.conC 4 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1068,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z1068,Z1068⟩,⟨Z1602,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1602,Z1602⟩,⟨(R u112 Z2475 112),(zp false [5,23,51] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,(zb 26 1 (by decide)),Z334,Z334⟩,⟨Z1167,(zp true [11,26,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2626,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z488,(zb 48 5 (by decide)),Z488,Z488⟩,⟨Z1302,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z1993,(zp false [18,54] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R u56 Z2845 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zl 61 0 [63,57,53,45,29] (by decide)),(zp false [30,33,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z906 u20 20),(R (R (zp true [28,59] [16] 0 0 (by decide)) u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1524,(zp true [21,28,38] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,23,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 9 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1099,(zp true [7,26,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1619,(zp true [25,31,35] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z356,(zb 30 2 (by decide)),Z356,Z356⟩,⟨Z1189,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1189,Z1189⟩,⟨Z1876,(zp false [5,17] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(m.conC 8 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1330 u28 28),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2043 u111 111),(R (zp false [24,29] [40] 0 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2893,(zp false [20,39,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zl 62 0 [63,60,58,46,30] (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z967 84),(R (R (zp true [59,61] [16] 1 0 (by decide)) u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1540,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1540,Z1540⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 17 2 (by decide)),Z268,Z268⟩,⟨Z1115,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1115,Z1115⟩,⟨(R u92 Z1656 92),(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z382,(zb 37 1 (by decide)),Z382,Z382⟩,⟨(R u56 Z1211 56),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,63] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2768,(zp false [17,23,51] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R Z613 u80 80),(zb 62 5 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1383 u28 28),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u112 Z2077 112),(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2978,(zp false [23,30,39] [] 0 0 (by decide)),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.sepC 63 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1027 84),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1583,(zp true [22,26,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.1.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 22 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1149,(zp true [11,14,21] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1768,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,18,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 42 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1254,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z1973,(zp false [17,23] [40] 1 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2797 56),(zp false [17,30,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z688,(zp true [11,61] [32] 0 1 (by decide)),Z688,Z688⟩,⟨(R u92 Z1451 92),(zp true [14,31,35] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2175,(zp false [33,54] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.1,(zp false [23,53,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,bk109.2.2.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u16 Z794 16),(R (R (zp true [21,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1509,(zp true [21,22,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨(R u84 Z184 84),(zb 3 0 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1077,(zp true [7,22,26] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1606,(zp true [22,38,61] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [5,23,63] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z341,(zb 28 0 (by decide)),Z341,Z341⟩,⟨Z1177,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1177,Z1177⟩,⟨Z1841,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1841,Z1841⟩,⟨(R (R Z2652 u20 20) u60 60),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z501,(zb 53 2 (by decide)),Z501,Z501⟩,⟨Z1307,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2006,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R u56 Z2850 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 61 1 [63,57,53] (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u84 Z921 84),(zp true [31,38] [16] 1 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1528,(zp true [21,28,62] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 11 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1103,(zp true [7,28,37] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1623,(zp true [25,31,61] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.2.2.1,(zp false [5,53,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 31 4 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1193,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1193,Z1193⟩,⟨Z1884,(zp false [6,9] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 61 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1337 92),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2048 u111 111),(zp false [24,33] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 62 1 [63,60,58] (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z971 84),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1545,(zp true [22,25,28] [] 0 0 (by decide)),Z1545,Z1545⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z276,(zb 18 0 (by decide)),Z276,Z276⟩,⟨Z1128,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z389,(zb 38 0 (by decide)),Z389,Z389⟩,⟨(R Z1222 u20 20),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1953,(zp false [9,24] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨Z2778,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,31] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1389 92),(zp true [14,25,31] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u112 Z2084 112),(R (zp false [29,54] [40] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2991,(zp false [23,30,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z141,(R u56 (zu 63 0 [61,55,31] (by decide)) 56),Z141,Z141⟩,⟨(R u84 Z1031 84),(zp true [7,14,25] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1587,(zp true [22,28,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z310,(zb 23 2 (by decide)),Z310,Z310⟩,⟨Z1153,(zp true [11,21,22] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1774,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1774,Z1774⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z455,(zb 42 4 (by decide)),Z455,Z455⟩,⟨Z1275,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z1981,(zp false [17,33] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2828,(zp false [17,51,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z750,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1466,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1466,Z1466⟩,⟨Z2180,(zp false [39,57] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨(R Z3047 u124 124),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 61 0 [63,57,29] (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [22,28] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1515 u94 94),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z189,(zb 5 2 (by decide)),Z189,Z189⟩,⟨Z1090,(zp true [7,22,61] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1611,(zp true [22,41,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z347,(zb 28 4 (by decide)),Z347,Z347⟩,⟨Z1181,(zp true [11,31,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1853,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u60 60) u124 124),Z1853,Z1853⟩,⟨Z2681,(zp false [9,33,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),(zb 55 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1315,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2021,(zp false [20,51] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2855 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94),(zp false [33,53,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z927,(zp true [31,62] [16] 1 0 (by decide)),Z927,Z927⟩,⟨Z1532,(zp true [21,37,38] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [3,30,39] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 13 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1107,(zp true [7,28,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u16 Z1628 16),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zb 33 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1198,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1198,Z1198⟩,⟨Z1888,(zp false [6,24] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2734,(zp false [17,20,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 61 4 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1348 92),(zp true [14,21,37] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u56 Z2055 56),(zp false [24,54] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2956,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zu 62 1 [63,58,30] (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1575,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1575,Z1575⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z286,(zb 18 4 (by decide)),Z286,Z286⟩,⟨Z1140,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,31,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z400 u80 80),(zb 38 4 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1232 84),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1962,(zp false [9,51] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(zp true [14,26,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u112 Z2093 112),(R (zp false [29,57] [46] 0 0 (by decide)) u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z2995 u124 124),(zp false [23,39,53] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u112 (zu 63 1 [61,47,31] (by decide)) 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1035 84) 92),(zp true [7,14,61] [] 0 0 (by decide)),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1591,(zp true [22,28,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [5,20,30] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩⟩,⟨⟨Z325,(zb 24 2 (by decide)),Z325,Z325⟩,⟨Z1157,(zp true [11,22,26] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1780,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1780,Z1780⟩,⟨bk113.2.1.2.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z472,(zb 44 4 (by decide)),Z472,Z472⟩,⟨Z1281,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z1985,(zp false [17,54] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨(R Z2834 u120 120),(zp false [17,54,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1477,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1477,Z1477⟩,⟨Z2202,(zp false [53,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk45.2.2.2.2.2.2,(zp false [24,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.1.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R u16 Z780 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1491,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1491,Z1491⟩,⟨bk43.1.2.2.2.2.2,(zp false [54,63] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z174,(m.conC 2 (by decide)),Z174,Z174⟩,⟨Z1064,(zp true [7,21,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1599,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,20,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z331,(zb 25 2 (by decide)),Z331,Z331⟩,⟨Z1164,(zp true [11,25,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u124 124),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z483,(zb 48 2 (by decide)),Z483,Z483⟩,⟨Z1293,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨Z1990,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1990,Z1990⟩,⟨(R u56 Z2841 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zl 61 0 [60,63,57,45,29] (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z883,(R (R (zp true [26,59] [16] 1 0 (by decide)) u60 60) u124 124),Z883,Z883⟩,⟨Z1521,(zp true [21,26,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 9 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1096,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1096,Z1096⟩,⟨Z1616,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1616,Z1616⟩,⟨(R u49 Z2505 49),(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,(zb 29 4 (by decide)),Z353,Z353⟩,⟨Z1186,(zp true [11,35,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1866,(zp false [3,53] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 57 3 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1326,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2035,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨(R u56 Z2864 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.sepC 62 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z959 u20 20),(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1537,(zp true [21,38,61] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk45.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z263,(zb 14 4 (by decide)),Z263,Z263⟩,⟨Z1112,(zp true [7,31,61] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u16 Z1641 16),(zp true [26,28,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,(zb 35 2 (by decide)),Z372,Z372⟩,⟨(R u56 Z1205 56),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨bk109.1.1.2.1.1,(zp false [6,53] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2750 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u92 Z594 92),(zb 62 2 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1371,(zp true [14,22,25] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u56 Z2065 56),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z2968 u60 60),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1580,(zp true [22,26,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.2.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z296,(zb 20 3 (by decide)),Z296,Z296⟩,⟨(R Z1146 u94 94),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1754,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(zp false [9,17,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z406,(zb 41 3 (by decide)),Z406,Z406⟩,⟨Z1241,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1241,Z1241⟩,⟨Z1968,(zp false [9,63] [40] 1 0 (by decide)),Z1968,Z1968⟩,⟨Z2787,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [11,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1445 92),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [30,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.1.2.2.2,(zp false [23,51,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,bk109.2.2.2.2.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨(R u16 Z788 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1505,(zp true [21,22,37] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z180,(m.conC 5 (by decide)),Z180,Z180⟩,⟨Z1070,(zp true [7,21,61] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1603,(zp true [22,37,61] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u112 Z2478 112),(zp false [5,23,53] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z335,(zb 26 2 (by decide)),Z335,Z335⟩,⟨Z1172,(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1172,Z1172⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2628,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z489,(zb 51 1 (by decide)),Z489,Z489⟩,⟨Z1304,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z1994,(zp false [18,57] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R u56 Z2846 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 61 1 [60,63,57] (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1525,(zp true [21,28,41] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨Z2242,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 11 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1100,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1100,Z1100⟩,⟨Z1620,(zp true [25,31,37] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u16 Z358 16),(m.conC 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1190,(zp true [11,38,61] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1877,(zp false [5,20] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2044 u111 111),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk49.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zl 62 0 [63,60,54,46,30] (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u84 Z968 84),(R (R (zp true [59,61] [32] 0 1 (by decide)) u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1541,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1541,Z1541⟩,⟨bk45.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z270,(zb 17 3 (by decide)),Z270,Z270⟩,⟨Z1124,(zp true [7,37,61] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R u92 Z1658 92),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z383,(zb 37 2 (by decide)),Z383,Z383⟩,⟨(R u56 Z1216 56),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1939,(zp false [9,17] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2769,(zp false [17,23,53] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z618,(zp true [7,11] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1385 u28 28),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2079,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2079,Z2079⟩,⟨Z2979,(zp false [23,30,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R u56 (zu 63 0 [62,61,55] (by decide)) 56),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u84 Z1028 84),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1584,(zp true [22,28,31] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 22 5 (by decide)),Z300,Z300⟩,⟨Z1150,(zp true [11,14,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1770,(zp true [31,35,37] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.2.1,(zp false [9,18,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 42 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1255,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z1975,(zp false [17,24] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2804,(zp false [17,33,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z696,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z696,Z696⟩,⟨(R u92 (R u84 Z1453 84) 92),(zp true [14,31,37] [] 0 0 (by decide)),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2176,(zp false [39,51] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,54,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zl 60 1 [61,62,56,52,28] (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [21,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1510,(zp true [21,25,28] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u43 Z2225 43),(zp false [3,17,20] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z185,(zb 3 4 (by decide)),Z185,Z185⟩,⟨Z1082,(zp true [7,22,28] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1608,(zp true [22,38,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z343,(zb 28 1 (by decide)),Z343,Z343⟩,⟨Z1178,(zp true [11,28,61] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1844,(zp true [38,61,62] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨(R u84 Z2664 84),(zp false [9,30,54] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z505,(zb 53 5 (by decide)),Z505,Z505⟩,⟨Z1312,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2017,(zp false [20,30] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2851 56),(zp false [20,24,53] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zu 61 1 [63,53,45] (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u84 Z922 84),(R (R (zp true [31,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1529,(zp true [21,31,37] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 11 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1104,(zp true [7,28,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1624,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1624,Z1624⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 31 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1194,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1194,Z1194⟩,⟨Z1885,(zp false [6,17] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 7 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1341,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1341,Z1341⟩,⟨Z2049,(zp false [24,39] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z87,(zu 62 1 [63,60,54] (by decide)),Z87,Z87⟩,⟨(R u84 Z972 84),(zp true [7,11,21] [] 0 0 (by decide)),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1572,(zp true [22,25,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z277,(zb 18 1 (by decide)),Z277,Z277⟩,⟨Z1131,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1131,Z1131⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z391,(zb 38 1 (by decide)),Z391,Z391⟩,⟨(R u84 Z1228 84),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1955,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1955,Z1955⟩,⟨Z2779,(zp false [17,24,39] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1390 92),(zp true [14,25,37] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u112 Z2086 112),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2992,(zp false [23,33,53] [] 0 0 (by decide)),Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z159,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),Z159,Z159⟩,⟨(R u92 (R u84 Z1032 84) 92),(zp true [7,14,28] [] 0 0 (by decide)),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1588,(zp true [22,28,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 23 4 (by decide)),Z320,Z320⟩,⟨Z1154,(zp true [11,21,25] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1775,(zp true [31,37,61] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,20,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z459,(zb 42 5 (by decide)),Z459,Z459⟩,⟨Z1276,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1982,(zp false [17,39] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2830,(zp false [17,53,54] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z764,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z764,Z764⟩,⟨Z1467,(zp true [14,31,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2196,(zp false [51,53] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z3105,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 61 0 [63,53,29] (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [22,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1516 u94 94),(zp true [21,25,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z194,(zb 5 3 (by decide)),Z194,Z194⟩,⟨Z1091,(zp true [7,25,28] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1612,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1612,Z1612⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z348,(zb 28 5 (by decide)),Z348,Z348⟩,⟨Z1182,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1182,Z1182⟩,⟨Z1856,(zp false [3,20] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,33,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z509,(zb 55 3 (by decide)),Z509,Z509⟩,⟨Z1316,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2025,(zp false [20,53] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2856 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z934,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),Z934,Z934⟩,⟨Z1533,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1533,Z1533⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [3,30,54] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩⟩,⟨⟨Z244,(zb 13 4 (by decide)),Z244,Z244⟩,⟨Z1108,(zp true [7,31,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1629,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1629,Z1629⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 33 2 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1199,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z1889,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨(R u56 Z2736 56),(zp false [17,20,51] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 5 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1349 92),(zp true [14,21,38] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2056,(zp false [24,57] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2963,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zu 62 1 [63,54,30] (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1018 84),(zp true [7,11,61] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1576,(zp true [22,25,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z289,(zb 18 5 (by decide)),Z289,Z289⟩,⟨(R Z1142 u94 94),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 38 5 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1233 84),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1964,(zp false [9,53] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2783 u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1440 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2098 u120 120),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2996 u124 124),(zp false [23,39,54] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1038 84),(zp true [7,14,62] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1592,(zp true [22,31,37] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.2.1.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z326,(zb 24 3 (by decide)),Z326,Z326⟩,⟨Z1159,(zp true [11,22,28] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1781,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1781,Z1781⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z475,(m.conC 4 (by decide)),Z475,Z475⟩,⟨Z1283,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z1283,Z1283⟩,⟨Z1986,(zp false [17,57] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2835 u120 120),(zp false [17,57,63] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R (zp true [13,59] [32] 0 0 (by decide)) u60 60) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1487,(zp true [14,37,61] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨Z2203,(zp false [53,57] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk45.2.2.2.2.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
