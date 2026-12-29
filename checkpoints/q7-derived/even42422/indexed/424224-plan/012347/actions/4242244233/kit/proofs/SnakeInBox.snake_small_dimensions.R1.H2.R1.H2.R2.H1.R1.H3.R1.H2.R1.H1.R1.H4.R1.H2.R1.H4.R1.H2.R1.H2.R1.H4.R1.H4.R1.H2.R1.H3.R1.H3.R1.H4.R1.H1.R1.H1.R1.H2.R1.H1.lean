import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31449 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197927) (lf 3589) (lf 3589)) (node (lf 25440785) (lf 34132786206) (lf 25440785) (lf 25440785)) (node (lf 38467) (lf 6204150601765900) (lf 38467) (lf 38467)) (node (lf 100003) (lf 32004693096) (lf 100003) (lf 100003))) (node (node (lf 4758337233298133508) (lf 214359) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6051088909) (lf 32264740936) (lf 6051088909) (lf 6051088909)) (node (lf 8247326714725514) (lf 12251952079892) (lf 8247326714725514) (lf 8247326714725514)) (lf 66969323)) (node (node (lf 27824824975) (lf 51195928) (lf 27824824975) (lf 27824824975)) (node (lf 15450533427) (lf 58542116) (lf 15450533427) (lf 15450533427)) (node (lf 6128983214411523140) (lf 17614231347236) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 130807)) (node (node (lf 14592728181394) (lf 8458012553416720) (lf 14592728181394) (lf 14592728181394)) (node (lf 93877) (lf 6203737748031496) (lf 93877) (lf 93877)) (node (lf 113307) (lf 15966568226864) (lf 113307) (lf 113307)) (lf 34560929519))) (node (node (node (lf 99979) (lf 207153) (lf 99979) (lf 99979)) (node (lf 24338844293) (lf 66649128) (lf 24338844293) (lf 24338844293)) (node (lf 28642216581) (lf 26343409676) (lf 28642216581) (lf 28642216581)) (lf 29151847)) (node (node (lf 11279883) (lf 202083) (lf 11279883) (lf 11279883)) (node (lf 6626779844921484) (lf 33878505556) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 29581743244) (lf 31177363476) (lf 29581743244) (lf 29581743244)) (lf 12956660217204816)) (node (node (lf 12853775) (lf 51206188) (lf 12853775) (lf 12853775)) (node (lf 8201201173) (lf 23644119088) (lf 8201201173) (lf 8201201173)) (node (lf 61011) (lf 6626916315456550) (lf 61011) (lf 61011)) (lf 131817)) (node (node (lf 78361) (lf 26883428376) (lf 78361) (lf 78361)) (node (lf 25684694683) (lf 8174474916549640) (lf 25684694683) (lf 25684694683)) (node (lf 32815701) (lf 8597929972496434) (lf 32815701) (lf 32815701)) (lf 67501793))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 60640903) (lf 34136456236) (lf 60640903) (lf 60640903)) (node (lf 8106588688450694) (lf 23928005646) (lf 8106588688450694) (lf 8106588688450694)) (lf 6489131342348980264)) (node (node (lf 10346576397) (lf 219505) (lf 10346576397) (lf 10346576397)) (node (lf 50157223) (lf 8882981853782092) (lf 50157223) (lf 50157223)) (node (lf 8389164117101710) (lf 8174478674646052) (lf 8389164117101710) (lf 8389164117101710)) (lf 30729779)) (node (node (lf 19498866824) (lf 58769475) (lf 19498866824) (lf 19498866824)) (node (lf 25414690469) (lf 16795921606716) (lf 25414690469) (lf 25414690469)) (node (lf 126615) (lf 17614499782694) (lf 126615) (lf 126615)) (lf 66975467)) (node (node (lf 49102491) (lf 47212572) (lf 49102491) (lf 49102491)) (node (lf 16793237021) (lf 9020136803563528) (lf 16793237021) (lf 16793237021)) (node (lf 115423) (lf 8176268602279996) (lf 115423) (lf 115423)) (lf 201993))) (node (node (node (lf 43848327) (lf 218445) (lf 43848327) (lf 43848327)) (node (lf 10492233063875594) (lf 30112530486) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31325522569) (lf 6626089265810452) (lf 31325522569) (lf 31325522569)) (lf 17075330663)) (node (node (lf 14041896524426) (lf 211867) (lf 14041896524426) (lf 14041896524426)) (node (lf 90673) (lf 17622153887758) (lf 90673) (lf 90673)) (node (lf 15187876369) (lf 9019453366887460) (lf 15187876369) (lf 15187876369)) (lf 34021435061)) (node (node (lf 7121154581) (lf 14175560028176) (lf 7121154581) (lf 7121154581)) (node (lf 8597930391455892) (lf 64077428) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 56988313) (lf 17615036653610) (lf 56988313) (lf 56988313)) (lf 34021423805)) (node (node (lf 25677346455) (lf 12528165343262) (lf 25677346455) (lf 25677346455)) (node (lf 8471211551) (lf 5780426305054732) (lf 8471211551) (lf 8471211551)) (node (lf 51747) (lf 34409611326) (lf 51747) (lf 51747)) (lf 214297)))) (node (node (node (node (lf 4650039322884967428) (lf 208167) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 26147) (lf 15417347172392) (lf 26147) (lf 26147)) (node (lf 100933) (lf 6626775386841100) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 32811575406) (lf 27576901) (lf 27576901))) (node (node (lf 20573393541) (lf 212315) (lf 20573393541) (lf 20573393541)) (node (lf 8200149517) (lf 28507678796) (lf 8200149517) (lf 8200149517)) (node (lf 10891856397) (lf 12939146852372) (lf 10891856397) (lf 10891856397)) (lf 8953355324476622)) (node (node (lf 41754247) (lf 83484) (lf 41754247) (lf 41754247)) (node (lf 24609384083) (lf 17622159654948) (lf 24609384083) (lf 24609384083)) (node (lf 29181184661) (lf 32792176676) (lf 29181184661) (lf 29181184661)) (lf 64874167)) (node (node (lf 8139287) (lf 8458424870280208) (lf 8139287) (lf 8139287)) (node (lf 95803) (lf 8174062599686152) (lf 95803) (lf 95803)) (node (lf 128723) (lf 31184703536) (lf 128723) (lf 128723)) (lf 9024756340341950))) (node (node (node (lf 68101) (lf 212277) (lf 68101) (lf 68101)) (node (lf 15692245060258) (lf 16519547359272) (lf 15692245060258) (lf 15692245060258)) (node (lf 8036632260609156) (lf 31175266316) (lf 8036632260609156) (lf 8036632260609156)) (lf 64869095)) (node (node (lf 44898955) (lf 207209) (lf 44898955) (lf 44898955)) (node (lf 12942525941900) (lf 34150087776) (lf 12942525941900) (lf 12942525941900)) (node (lf 14919441935) (lf 9023986704902164) (lf 14919441935) (lf 14919441935)) (lf 34557255401)) (node (node (lf 10876099081) (lf 51211318) (lf 10876099081) (lf 10876099081)) (node (lf 15717393941) (lf 17620552187952) (lf 15717393941) (lf 15717393941)) (node (lf 6165082517612825622) (lf 6909078489036838) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 128635)) (node (node (lf 40185493) (lf 30104666136) (lf 40185493) (lf 40185493)) (node (lf 6697975103968410) (lf 12112902512648) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 32815645) (lf 9020279879662642) (lf 32815645) (lf 32815645)) (lf 34560402145))) (node (node (node (lf 43326085) (lf 202053) (lf 43326085) (lf 43326085)) (node (lf 14103629349) (lf 27427641396) (lf 14103629349) (lf 14103629349)) (node (lf 14112033289) (lf 37265422) (lf 14112033289) (lf 14112033289)) (lf 61197001)) (node (node (lf 4830535840239196682) (lf 203659) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 62750379) (lf 15346490689544) (lf 62750379) (lf 62750379)) (node (lf 10892384785) (lf 6626778608066596) (lf 10892384785) (lf 10892384785)) (lf 65922739)) (node (node (lf 23660402824) (lf 66143868) (lf 23660402824) (lf 23660402824)) (node (lf 32930883237) (lf 55409726) (lf 32930883237) (lf 32930883237)) (node (lf 23374361) (lf 9023989120821286) (lf 23374361) (lf 23374361)) (lf 8954181570909370)) (node (node (lf 16005659) (lf 53516316) (lf 16005659) (lf 16005659)) (node (lf 16793229853) (lf 26342361096) (lf 16793229853) (lf 16793229853)) (node (lf 115297) (lf 17617452572732) (lf 115297) (lf 115297)) (lf 199949))) (node (node (node (lf 43855495) (lf 218447) (lf 43855495) (lf 43855495)) (node (lf 45438603) (lf 26892341306) (lf 45438603) (lf 45438603)) (node (lf 8177644761352328) (lf 22855832596) (lf 8177644761352328) (lf 8177644761352328)) (lf 12886153900119118)) (node (node (lf 10611335695) (lf 219519) (lf 10611335695) (lf 10611335695)) (node (lf 15179469329) (lf 55388180) (lf 15179469329) (lf 15179469329)) (node (lf 15192072721) (lf 8597928093448228) (lf 15192072721) (lf 15192072721)) (lf 64342741)) (node (node (lf 11422415381) (lf 25002275856) (lf 11422415381) (lf 11422415381)) (node (lf 10915272581735446) (lf 17624993693812) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 63069) (lf 34404368426) (lf 63069) (lf 63069)) (lf 17626208778428)) (node (node (lf 15281266963598) (lf 15414394376222) (lf 15281266963598) (lf 15281266963598)) (node (lf 50165431) (lf 19900934156) (lf 50165431) (lf 50165431)) (node (lf 118501) (lf 31189946436) (lf 118501) (lf 118501)) (lf 215325)))) (node (node (node (node (lf 83589) (lf 203051) (lf 83589) (lf 83589)) (node (lf 91811) (lf 15418152481832) (lf 91811) (lf 91811)) (node (lf 5840189336398889988) (lf 8597100238495756) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 26511909)) (node (node (lf 10464723799172) (lf 207763) (lf 10464723799172) (lf 10464723799172)) (node (lf 25413638827) (lf 34144844876) (lf 25413638827) (lf 25413638827)) (node (lf 11687544482993164) (lf 8175850916707348) (lf 11687544482993164) (lf 11687544482993164)) (lf 15195755057)) (node (node (lf 74257) (lf 41436702) (lf 74257) (lf 74257)) (node (lf 32664020627) (lf 17620549566502) (lf 32664020627) (lf 32664020627)) (node (lf 7755433910044820) (lf 6204154091426854) (lf 7755433910044820) (lf 7755433910044820)) (lf 126709)) (node (node (lf 41759383) (lf 10878088920088) (lf 41759383) (lf 41759383)) (node (lf 8471209515) (lf 6203875186985992) (lf 8471209515) (lf 8471209515)) (node (lf 128667) (lf 34405941296) (lf 128667) (lf 128667)) (lf 131713))) (node (node (node (lf 18092549) (lf 213303) (lf 18092549) (lf 18092549)) (node (lf 85543) (lf 25009615916) (lf 85543) (lf 85543)) (node (lf 27038279) (lf 9023985631160332) (lf 27038279) (lf 27038279)) (lf 62770855)) (node (node (lf 53302923) (lf 203119) (lf 53302923) (lf 53302923)) (node (lf 46487183) (lf 7262026287585352) (lf 46487183) (lf 46487183)) (node (lf 6020121941324106766) (lf 6626091413294116) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34423037160)) (node (node (lf 21242377) (lf 52528712) (lf 21242377) (lf 21242377)) (node (lf 15717386773) (lf 58549298) (lf 15717386773) (lf 15717386773)) (node (lf 111255) (lf 9020140830095398) (lf 111255) (lf 111255)) (lf 33355379)) (node (node (lf 56963721) (lf 21216902172) (lf 56963721) (lf 56963721)) (node (lf 8809037429298330) (lf 6626912288924680) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58043085) (lf 17616110395442) (lf 58043085) (lf 58043085)) (lf 199555))) (node (node (node (lf 51726981) (lf 213321) (lf 51726981) (lf 51726981)) (node (lf 6587435529) (lf 32259498036) (lf 6587435529) (lf 6587435529)) (node (lf 5911824443228325896) (lf 6274108103346196) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 32300651)) (node (node (lf 27552717451) (lf 211325) (lf 27552717451) (lf 27552717451)) (node (lf 62738063) (lf 15972884860936) (lf 62738063) (lf 62738063)) (node (lf 15192072783) (lf 23665336356) (lf 15192072783) (lf 15192072783)) (lf 16807930421)) (node (node (lf 40708755) (lf 20438855696) (lf 40708755) (lf 40708755)) (node (lf 64322229) (lf 31193878608) (lf 64322229) (lf 64322229)) (node (lf 59093717) (lf 23666909226) (lf 59093717) (lf 59093717)) (lf 13378874296035388)) (node (node (lf 16005653) (lf 62971932) (lf 16005653) (lf 16005653)) (node (lf 34006726325) (lf 31174217736) (lf 34006726325) (lf 34006726325)) (node (lf 34553051865) (lf 32798468156) (lf 34553051865) (lf 34553051865)) (lf 203023))) (node (node (node (lf 5509489161) (lf 211285) (lf 5509489161) (lf 5509489161)) (node (lf 49108619) (lf 30113579066) (lf 49108619) (lf 49108619)) (node (lf 20748875) (lf 6697145205284884) (lf 20748875) (lf 20748875)) (lf 63299307)) (node (node (lf 9505144613903878) (lf 13425300239376) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 46488209) (lf 15348108648484) (lf 46488209) (lf 46488209)) (node (lf 6056785156821258256) (lf 25544391716) (lf 6056785156821258256) (lf 6056785156821258256)) (lf 34021427893)) (node (node (lf 24333593235) (lf 28491950096) (lf 24333593235) (lf 24333593235)) (node (lf 48064151) (lf 6624300948789256) (lf 48064151) (lf 48064151)) (node (lf 63051) (lf 8597242509288496) (lf 63051) (lf 63051)) (lf 17347440239)) (node (node (lf 8141329) (lf 25005945886) (lf 8141329) (lf 8141329)) (node (lf 66944699) (lf 6625950753114124) (lf 66944699) (lf 66944699)) (node (lf 117411) (lf 60870736) (lf 117411) (lf 117411)) (lf 210207)))) (node (node (node (node (lf 83591) (lf 219437) (lf 83591) (lf 83591)) (node (lf 13569907237) (lf 55617576) (lf 13569907237) (lf 13569907237)) (node (lf 27567426181) (lf 6909074999375884) (lf 27567426181) (lf 27567426181)) (lf 64342725)) (node (node (lf 13764334260870) (lf 217441) (lf 13764334260870) (lf 13764334260870)) (node (lf 25413638821) (lf 33876932686) (lf 25413638821) (lf 25413638821)) (node (lf 29715958413) (lf 15962810130452) (lf 29715958413) (lf 29715958413)) (lf 17343763025)) (node (node (lf 10876100109) (lf 15419376713758) (lf 10876100109) (lf 10876100109)) (node (lf 8527424074368146) (lf 17622161227818) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 45651) (lf 12116929044518) (lf 45651) (lf 45651)) (lf 67496681)) (node (node (lf 48049811) (lf 23125317656) (lf 48049811) (lf 48049811)) (node (lf 25685227179) (lf 8174200038640648) (lf 25685227179) (lf 25685227179)) (node (lf 25475661) (lf 12943173384242) (lf 25475661) (lf 25475661)) (lf 17346912865))) (node (node (node (lf 9710085) (lf 215355) (lf 9710085) (lf 9710085)) (node (lf 5299825683971458054) (lf 28499290156) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 52792967) (lf 11426513046542) (lf 52792967) (lf 52792967)) (lf 119401)) (node (node (lf 6047408653) (lf 213361) (lf 6047408653) (lf 6047408653)) (node (lf 62743207) (lf 8459669337063496) (lf 62743207) (lf 62743207)) (node (lf 16385086166214) (lf 22323153956) (lf 16385086166214) (lf 16385086166214)) (lf 17624595026096)) (node (node (lf 23794622093) (lf 55658068) (lf 23794622093) (lf 23794622093)) (node (lf 49638067) (lf 14526165583932) (lf 49638067) (lf 49638067)) (node (lf 126687) (lf 8598065800838182) (lf 126687) (lf 126687)) (lf 66451187)) (node (node (lf 15481371) (lf 20508) (lf 15481371) (lf 15481371)) (node (lf 8202775069) (lf 6909074462504968) (lf 8202775069) (lf 8202775069)) (node (lf 49759) (lf 9023990731434034) (lf 49759) (lf 49759)) (lf 206083))) (node (node (node (lf 10228231) (lf 211277) (lf 10228231) (lf 10228231)) (node (lf 10421727417092104) (lf 26891292726) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 27030030985) (lf 11289879398420) (lf 27030030985) (lf 27030030985)) (lf 65918635)) (node (node (lf 27560059533) (lf 217469) (lf 27560059533) (lf 27560059533)) (node (lf 16378902432910) (lf 55384076) (lf 16378902432910) (lf 16378902432910)) (node (lf 15187876425) (lf 12254099563556) (lf 15187876425) (lf 15187876425)) (lf 13097123361892404)) (node (node (lf 7400970914441363) (lf 15412515321872) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25414683285) (lf 60931688) (lf 25414683285) (lf 25414683285)) (node (lf 59093705) (lf 8597928898754602) (lf 59093705) (lf 59093705)) (lf 34560407229)) (node (node (lf 81439) (lf 16520352668700) (lf 81439) (lf 81439)) (node (lf 33872508084) (lf 9023572777425928) (lf 33872508084) (lf 33872508084)) (node (lf 34418834652) (lf 49848382) (lf 34418834652) (lf 34418834652)) (lf 202005))) (node (node (node (lf 4757210232804084740) (lf 218453) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6588487205) (lf 27432884296) (lf 6588487205) (lf 6588487205)) (node (lf 61709003) (lf 8597101312237588) (lf 61709003) (lf 61709003)) (lf 34288819919)) (node (node (lf 21378702983) (lf 15419373043728) (lf 21378702983) (lf 21378702983)) (node (lf 32258742416) (lf 15349987703844) (lf 32258742416) (lf 32258742416)) (node (lf 124627) (lf 26349701156) (lf 124627) (lf 124627)) (lf 126583)) (node (node (lf 28635902613) (lf 34129116176) (lf 28635902613) (lf 28635902613)) (node (lf 64843431) (lf 6906325683415048) (lf 64843431) (lf 64843431)) (node (lf 114397) (lf 8598067143015472) (lf 114397) (lf 114397)) (lf 6886012574026480702)) (node (node (lf 25443857) (lf 28495620126) (lf 25443857) (lf 25443857)) (node (lf 34275683999) (lf 6626088192068620) (lf 34275683999) (lf 34275683999)) (node (lf 118435) (lf 62446672) (lf 118435) (lf 118435)) (lf 199973))))) (node (node (node (node (node (lf 5637) (lf 200999) (lf 5637) (lf 5637)) (node (lf 18979) (lf 8459663699918878) (lf 18979) (lf 18979)) (node (lf 101059) (lf 6626363069977612) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 32810002536) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 20573393543) (lf 217431) (lf 20573393543) (lf 20573393543)) (node (lf 8199099917) (lf 33875359816) (lf 8199099917) (lf 8199099917)) (node (lf 105037) (lf 23929578516) (lf 105037) (lf 105037)) (lf 34288291535)) (node (node (lf 54338191) (lf 26213891100) (lf 54338191) (lf 54338191)) (node (lf 5516420680164066322) (lf 17614231348772) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128138514200037396) (lf 31181557796) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 126695)) (node (node (lf 14592727393412) (lf 7262018771392528) (lf 14592727393412) (lf 14592727393412)) (node (lf 93849) (lf 6274106492733448) (lf 93849) (lf 93849)) (node (lf 128735) (lf 46178352) (lf 128735) (lf 128735)) (lf 34560925375))) (node (node (node (lf 83603) (lf 202035) (lf 83603) (lf 83603)) (node (lf 30783396517) (lf 14045636759592) (lf 30783396517) (lf 30783396517)) (node (lf 8036632798268098) (lf 15961736388620) (lf 8036632798268098) (lf 8036632798268098)) (lf 27577895)) (node (node (lf 19682827) (lf 207203) (lf 19682827) (lf 19682827)) (node (lf 12942929384612) (lf 34146942036) (lf 12942929384612) (lf 12942929384612)) (node (lf 15145852569740) (lf 31982672916) (lf 15145852569740) (lf 15145852569740)) (lf 12956660217192496)) (node (node (lf 21242383) (lf 47269428) (lf 21242383) (lf 21242383)) (node (lf 15719492147) (lf 15972895346736) (lf 15719492147) (lf 15719492147)) (node (lf 48711) (lf 8175028698899494) (lf 48711) (lf 48711)) (lf 131801)) (node (node (lf 6564361) (lf 27420301336) (lf 6564361) (lf 6564361)) (node (lf 33738815147) (lf 22852686856) (lf 33738815147) (lf 33738815147)) (node (lf 24422941) (lf 9020142440708146) (lf 24422941) (lf 24422941)) (lf 34560926433))) (node (node (node (lf 43324037) (lf 222127) (lf 43324037) (lf 43324037)) (node (lf 15829951136902) (lf 24474840116) (lf 15829951136902) (lf 15829951136902)) (node (lf 102985) (lf 12938341545998) (lf 102985) (lf 102985)) (lf 63296231)) (node (node (lf 4829408839209325572) (lf 199029) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 44912271) (lf 8953350598484044) (lf 44912271) (lf 44912271)) (node (lf 10892384841) (lf 22860026916) (lf 10892384841) (lf 10892384841)) (lf 64875251)) (node (node (lf 12114126772360) (lf 58820192) (lf 12114126772360) (lf 12114126772360)) (node (lf 25414690453) (lf 17622165946428) (lf 25414690453) (lf 25414690453)) (node (lf 8670640303869078) (lf 31182082086) (lf 8670640303869078) (lf 8670640303869078)) (lf 66975419)) (node (node (lf 49100435) (lf 47737884) (lf 49100435) (lf 49100435)) (node (lf 8201198109) (lf 8175849306094600) (lf 8201198109) (lf 8201198109)) (node (lf 114383) (lf 26355992636) (lf 114383) (lf 114383)) (lf 206089))) (node (node (node (lf 52236935) (lf 210255) (lf 52236935) (lf 52236935)) (node (lf 5372024290913567754) (lf 32260022326) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 15971962424516) (lf 6696458010512404) (lf 15971962424516) (lf 15971962424516)) (lf 17075330639)) (node (node (lf 14041895736452) (lf 213375) (lf 14041895736452) (lf 14041895736452)) (node (lf 6588486161) (lf 14523470733332) (lf 6588486161) (lf 6588486161)) (node (lf 15192072777) (lf 12941294336036) (lf 15192072777) (lf 15192072777)) (lf 66448101)) (node (node (lf 11416121877) (lf 23123220496) (lf 11416121877) (lf 11416121877)) (node (lf 93751) (lf 67223168) (lf 93751) (lf 93751)) (node (lf 111257) (lf 31183130666) (lf 111257) (lf 111257)) (lf 17626208790748)) (node (node (lf 25677344399) (lf 12803044298782) (lf 25677344399) (lf 25677344399)) (node (lf 17062196791) (lf 5850795049756684) (lf 17062196791) (lf 17062196791)) (node (lf 54887) (lf 9023992342046782) (lf 54887) (lf 54887)) (lf 217369)))) (node (node (node (node (lf 69253) (lf 216361) (lf 69253) (lf 69253)) (node (lf 84643) (lf 47737896) (lf 84643) (lf 84643)) (node (lf 11428729413) (lf 12113439383564) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 34422194286) (lf 27576869) (lf 27576869))) (node (node (lf 27015844485) (lf 215387) (lf 27015844485) (lf 27015844485)) (node (lf 8199096845) (lf 30118297676) (lf 8199096845) (lf 8199096845)) (node (lf 11687544482993220) (lf 25271760916) (lf 11687544482993220) (lf 11687544482993220)) (lf 123505)) (node (node (lf 54337159) (lf 34332) (lf 54337159) (lf 54337159)) (node (lf 25146254995) (lf 15349719791654) (lf 25146254995) (lf 25146254995)) (node (lf 32941386389) (lf 34402795556) (lf 32941386389) (lf 32941386389)) (lf 66973415)) (node (node (lf 14430743) (lf 8459661820870672) (lf 14430743) (lf 14430743)) (node (lf 8471737907) (lf 22047377416) (lf 8471737907) (lf 8471737907)) (node (lf 108187) (lf 9023165829271600) (lf 108187) (lf 108187)) (lf 9024756338244798))) (node (node (node (lf 3412485) (lf 214325) (lf 3412485) (lf 3412485)) (node (lf 15691169481860) (lf 15420836846632) (lf 15691169481860) (lf 15691169481860)) (node (lf 8036632797480068) (lf 31980575756) (lf 8036632797480068) (lf 8036632797480068)) (lf 61198023)) (node (node (lf 53287563) (lf 209257) (lf 53287563) (lf 53287563)) (node (lf 12942929381516) (lf 33885845616) (lf 12942929381516) (lf 12942929381516)) (node (lf 14918915655) (lf 5992772710976548) (lf 14918915655) (lf 14918915655)) (lf 32409244337)) (node (node (lf 12853773) (lf 48842298) (lf 12853773) (lf 12853773)) (node (lf 8201194005) (lf 17622162800688) (lf 8201194005) (lf 8201194005)) (node (lf 111315) (lf 12941562771494) (lf 111315) (lf 111315)) (lf 33356411)) (node (node (lf 40185481) (lf 32252157976) (lf 40185481) (lf 40185481)) (node (lf 8809175004832938) (lf 8174887233413128) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 59095765) (lf 26353371186) (lf 59095765) (lf 59095765)) (lf 67494625))) (node (node (node (lf 51714693) (lf 204101) (lf 51714693) (lf 51714693)) (node (lf 6587436553) (lf 27696077876) (lf 6587436553) (lf 6587436553)) (node (lf 14116233801) (lf 16374323257358) (lf 14116233801) (lf 14116233801)) (lf 63296201)) (node (node (lf 4830535840238408708) (lf 215971) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 62740111) (lf 15348101308424) (lf 62740111) (lf 62740111)) (node (lf 13040393801) (lf 6697147352768548) (lf 13040393801) (lf 13040393801)) (lf 8813030826419378)) (node (node (lf 75283) (lf 66160252) (lf 75283) (lf 75283)) (node (lf 32930883221) (lf 58555454) (lf 32930883221) (lf 32930883221)) (node (lf 25473609) (lf 6626779413372970) (lf 25473609) (lf 25473609)) (lf 129661)) (node (node (lf 3899402765) (lf 54041628) (lf 3899402765) (lf 3899402765)) (node (lf 11122461266434076) (lf 15961199517704) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 25473617) (lf 31187849276) (lf 25473617) (lf 25473617)) (lf 203021))) (node (node (node (lf 52252295) (lf 201041) (lf 52252295) (lf 52252295)) (node (lf 61692587) (lf 27429214266) (lf 61692587) (lf 61692587)) (node (lf 15971962424456) (lf 9018901463585812) (lf 15971962424456) (lf 15971962424456)) (lf 12886153900117070)) (node (node (lf 9501844199707654) (lf 13420736819216) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 10703752284622864) (lf 58533908) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 6056784125626454032) (lf 9020140561659940) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 64342709)) (node (node (lf 4973805503337735172) (lf 26881331216) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 10915272581729302) (lf 5005819820644360) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 47643) (lf 9023989657692202) (lf 47643) (lf 47643)) (lf 17419646122172)) (node (node (lf 15281266961550) (lf 23126890526) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684700831) (lf 9017388561344524) (lf 25684700831) (lf 25684700831)) (node (lf 120549) (lf 31995255876) (lf 120549) (lf 120549)) (lf 217373)))) (node (node (node (node (lf 99973) (lf 204075) (lf 99973) (lf 99973)) (node (lf 84517) (lf 52465704) (lf 84517) (lf 84517)) (node (lf 5840189336935760900) (lf 9019312706707468) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 64344805)) (node (node (lf 7047339141565572) (lf 211297) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 23801976461) (lf 28508203086) (lf 23801976461) (lf 23801976461)) (node (lf 11687544079550476) (lf 8598063384919060) (lf 11687544079550476) (lf 11687544079550476)) (lf 17343766097)) (node (node (lf 2285640201) (lf 42810398) (lf 2285640201) (lf 2285640201)) (node (lf 6556824359486610) (lf 17622160179238) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 8600134121530516) (lf 8174478943081510) (lf 8600134121530516) (lf 8600134121530516)) (lf 67497705)) (node (node (lf 40185479) (lf 21246262296) (lf 40185479) (lf 40185479)) (node (lf 5660817894048293914) (lf 6274243931687944) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8811378329097370) (lf 9023578146135088) (lf 8811378329097370) (lf 8811378329097370)) (lf 17347443313))) (node (node (node (lf 5511685) (lf 214327) (lf 5511685) (lf 5511685)) (node (lf 13838864935) (lf 26888671276) (lf 13838864935) (lf 13838864935)) (node (lf 19172871) (lf 11289074092046) (lf 19172871) (lf 19172871)) (lf 64868007)) (node (node (lf 7118946179815563) (lf 205711) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62743211) (lf 7895344989902920) (lf 62743211) (lf 62743211)) (node (lf 6020685853485732878) (lf 6696460157996068) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 17624595026096)) (node (node (lf 10884489737) (lf 53560908) (lf 10884489737) (lf 10884489737)) (node (lf 10840916898629652) (lf 17620552712242) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 108231) (lf 6909215927991334) (lf 108231) (lf 108231)) (lf 33355371)) (node (node (lf 14863981684872) (lf 41434140) (lf 14863981684872) (lf 14863981684872)) (node (lf 8809174868251802) (lf 8175024672367624) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 66435797) (lf 31185227826) (lf 66435797) (lf 66435797)) (lf 199939))) (node (node (node (lf 6907426824589445) (lf 214345) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14105727525) (lf 33870116916) (lf 14105727525) (lf 14105727525)) (node (lf 5912387943877872648) (lf 6625951826855956) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 29152811)) (node (node (lf 27560057483) (lf 212349) (lf 27560057483) (lf 27560057483)) (node (lf 62750351) (lf 58527752) (lf 62750351) (lf 62750351)) (node (lf 13040393745) (lf 9019315927932964) (lf 13040393745) (lf 13040393745)) (lf 15729994293)) (node (node (lf 47000211) (lf 37763088) (lf 47000211) (lf 47000211)) (node (lf 47532693) (lf 114256) (lf 47532693) (lf 47532693)) (node (lf 56994505) (lf 23935345706) (lf 56994505) (lf 56994505)) (lf 6849983639570135100)) (node (node (lf 16005645) (lf 66123804) (lf 16005645) (lf 16005645)) (node (lf 34006726317) (lf 31979527176) (lf 34006726317) (lf 34006726317)) (node (lf 17622443342040) (lf 34409087036) (lf 17622443342040) (lf 17622443342040)) (lf 206095))) (node (node (node (lf 9804456457) (lf 212309) (lf 9804456457) (lf 9804456457)) (node (lf 61699755) (lf 32261070906) (lf 61699755) (lf 61699755)) (node (lf 28089931) (lf 6908251439390740) (lf 28089931) (lf 28089931)) (lf 34288819943)) (node (node (lf 21378702987) (lf 42803216) (lf 21378702987) (lf 21378702987)) (node (lf 63267501) (lf 12941295122468) (lf 63267501) (lf 63267501)) (node (lf 43603) (lf 8598065532402724) (lf 43603) (lf 43603)) (lf 34021419701)) (node (node (lf 28628560531) (lf 30102568976) (lf 28628560531) (lf 28628560531)) (node (lf 64843443) (lf 8172413332232200) (lf 64843443) (lf 64843443)) (node (lf 38427) (lf 9019454977500208) (lf 38427) (lf 38427)) (lf 17347436095)) (node (node (lf 25443869) (lf 26885001246) (lf 25443869) (lf 25443869)) (node (lf 34275686047) (lf 11288805656588) (lf 34275686047) (lf 34275686047)) (node (lf 120551) (lf 16386402865232) (lf 120551) (lf 120551)) (lf 213279)))) (node (node (node (node (lf 99975) (lf 198961) (lf 99975) (lf 99975)) (node (lf 5263725831013024772) (lf 58769448) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791799493) (lf 12938073110540) (lf 30791799493) (lf 30791799493)) (lf 64342693)) (node (node (lf 13764334260868) (lf 218465) (lf 13764334260868) (lf 13764334260868)) (node (lf 23801973389) (lf 34145369166) (lf 23801973389) (lf 23801973389)) (node (lf 29581743300) (lf 38838292) (lf 29581743300) (lf 29581743300)) (lf 17343762993)) (node (node (lf 4464137) (lf 99880) (lf 4464137) (lf 4464137)) (node (lf 8527424342803602) (lf 14523746509872) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45639) (lf 8174891259944998) (lf 45639) (lf 45639)) (lf 131829)) (node (node (lf 41758343) (lf 24199063576) (lf 41758343) (lf 41758343)) (node (lf 25416263339) (lf 22315813896) (lf 25416263339) (lf 25416263339)) (node (lf 32817757) (lf 8175717504284722) (lf 32817757) (lf 32817757)) (lf 67501821))) (node (node (node (lf 18098693) (lf 219451) (lf 18098693) (lf 18098693)) (node (lf 10351222038742022) (lf 30109909036) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 60661447) (lf 8174475721856014) (lf 60661447) (lf 60661447)) (lf 15194181161)) (node (node (lf 10342375949) (lf 215409) (lf 10342375949) (lf 10342375949)) (node (lf 50160271) (lf 8458432923343948) (lf 50160271) (lf 50160271)) (node (lf 15283559959694) (lf 9018628733160484) (lf 15283559959694) (lf 15283559959694)) (lf 34423034032)) (node (node (lf 23794622089) (lf 55674452) (lf 23794622089) (lf 23794622089)) (node (lf 47539877) (lf 28369264700) (lf 47539877) (lf 47539877)) (node (lf 114327) (lf 9020278269049894) (lf 114327) (lf 114327)) (lf 66451179)) (node (node (lf 15482395) (lf 27669319708) (lf 15482395) (lf 15482395)) (node (lf 16793237045) (lf 12937536239624) (lf 16793237045) (lf 16793237045)) (node (lf 48719) (lf 13081954516028) (lf 48719) (lf 48719)) (lf 207763))) (node (node (node (lf 10231303) (lf 212301) (lf 10231303) (lf 10231303)) (node (lf 87595) (lf 27428165686) (lf 87595) (lf 87595)) (node (lf 31325523593) (lf 22050523156) (lf 31325523593) (lf 31325523593)) (lf 61707947)) (node (node (lf 27560057477) (lf 219517) (lf 27560057477) (lf 27560057477)) (node (lf 16380783056014) (lf 14525079779342) (lf 16380783056014) (lf 16380783056014)) (node (lf 10891858449) (lf 8175028430464036) (lf 10891858449) (lf 10891858449)) (lf 66448115)) (node (node (lf 76309) (lf 21244165136) (lf 76309) (lf 76309)) (node (lf 32932981413) (lf 17623379935336) (lf 32932981413) (lf 32932981413)) (node (lf 115417) (lf 25545964586) (lf 115417) (lf 115417)) (lf 34560404189)) (node (node (lf 8140303) (lf 16522768597020) (lf 8140303) (lf 8140303)) (node (lf 33872508076) (lf 9023985094289416) (lf 33872508076) (lf 33872508076)) (node (lf 34418834648) (lf 31188373566) (lf 34418834648) (lf 34418834648)) (lf 206101))) (node (node (node (lf 4758336132710927364) (lf 221525) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8200149547) (lf 27701320776) (lf 8200149547) (lf 8200149547)) (node (lf 53843595) (lf 9019313780449300) (lf 53843595) (lf 53843595)) (lf 66970351)) (node (node (lf 38084231) (lf 39863832) (lf 38084231) (lf 38084231)) (node (lf 91699) (lf 15971281588260) (lf 91699) (lf 91699)) (node (lf 108179) (lf 15964957614116) (lf 108179) (lf 108179)) (lf 33353331)) (node (node (lf 28635900549) (lf 7191375148781584) (lf 28635900549) (lf 28635900549)) (node (lf 33199842983) (lf 19899885576) (lf 33199842983) (lf 33199842983)) (node (lf 113363) (lf 9020279611227184) (lf 113363) (lf 113363)) (lf 6886012573489609790)) (node (node (lf 7614993) (lf 30106239006) (lf 7614993) (lf 7614993)) (node (lf 66944671) (lf 11426244611084) (lf 66944671) (lf 66944671)) (node (lf 124651) (lf 64022608) (lf 124651) (lf 124651)) (lf 202021))))) (node (node (node (node (node (lf 5639) (lf 202023) (lf 5639) (lf 5639)) (node (lf 20003) (lf 45111336) (lf 20003) (lf 20003)) (node (lf 102083) (lf 22853735436) (lf 102083) (lf 102083)) (node (lf 117349) (lf 34420621416) (lf 117349) (lf 117349))) (node (node (lf 27015844487) (lf 218455) (lf 27015844487) (lf 27015844487)) (node (lf 8200149541) (lf 34143796296) (lf 8200149541) (lf 8200149541)) (node (lf 10891859525) (lf 8597238751192084) (lf 10891859525) (lf 10891859525)) (lf 66969319)) (node (node (lf 41754251) (lf 26221245468) (lf 41754251) (lf 41754251)) (node (lf 5516420955041973266) (lf 17620549042212) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128983214411523092) (lf 9023164218658852) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 126647)) (node (node (lf 14592728181380) (lf 7895337473710096) (lf 14592728181380) (lf 14592728181380)) (node (lf 92825) (lf 6625950216243208) (lf 92825) (lf 92825)) (node (lf 114331) (lf 16791205093424) (lf 114331) (lf 114331)) (lf 34291441343))) (node (node (node (lf 99987) (lf 207155) (lf 99987) (lf 99987)) (node (lf 30783392389) (lf 14183076237352) (lf 30783392389) (lf 30783392389)) (node (lf 7473132551373956) (lf 36741132) (lf 7473132551373956) (lf 7473132551373956)) (lf 29150759)) (node (node (lf 37558923) (lf 199017) (lf 37558923) (lf 37558923)) (node (lf 12117892221068) (lf 32271032416) (lf 12117892221068) (lf 12117892221068)) (node (lf 29581740172) (lf 32787982356) (lf 29581740172) (lf 29581740172)) (lf 6633810031208865840)) (node (node (lf 10884489743) (lf 51210292) (lf 10884489743) (lf 10884489743)) (node (lf 7126927893) (lf 55402544) (lf 7126927893) (lf 7126927893)) (node (lf 60999) (lf 23934297126) (lf 60999) (lf 60999)) (lf 119513)) (node (node (lf 9857674860046344) (lf 27688737816) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25145726619) (lf 6626774849970184) (lf 25145726619) (lf 25145726619)) (node (lf 32815693) (lf 25548061746) (lf 32815693) (lf 32815693)) (lf 67500785))) (node (node (node (lf 51712645) (lf 198981) (lf 51712645) (lf 51712645)) (node (lf 6587436581) (lf 25011713076) (lf 6587436581) (lf 6587436581)) (node (lf 14114132549) (lf 25270188046) (lf 14114132549) (lf 14114132549)) (lf 61198025)) (node (node (lf 4830534739116168196) (lf 205173) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 62740135) (lf 7895895551027278) (lf 62740135) (lf 62740135)) (node (lf 13040393805) (lf 9018903611069476) (lf 13040393805) (lf 13040393805)) (lf 64349875)) (node (node (lf 23660403852) (lf 62998128) (lf 23660403852) (lf 23660403852)) (node (lf 32932981427) (lf 25523167294) (lf 32932981427) (lf 32932981427)) (node (lf 25473621) (lf 32792700966) (lf 25473621) (lf 25473621)) (lf 65922747)) (node (node (lf 49100427) (lf 48788508) (lf 49100427) (lf 49100427)) (node (lf 16793233965) (lf 25537051656) (lf 16793233965) (lf 16793233965)) (node (lf 130783) (lf 15968178839612) (lf 130783) (lf 130783)) (lf 208137))) (node (node (node (lf 43851399) (lf 213327) (lf 43851399) (lf 43851399)) (node (lf 10492234942923786) (lf 33870641206) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14870436743304) (lf 6907564244618260) (lf 14870436743304) (lf 14870436743304)) (lf 12886153900119142)) (node (node (lf 14041896524420) (lf 215423) (lf 14041896524420) (lf 14041896524420)) (node (lf 15179471401) (lf 14525081352212) (lf 15179471401) (lf 15179471401)) (node (lf 13040390673) (lf 8175715625236516) (lf 13040390673) (lf 13040390673)) (lf 66448085)) (node (node (lf 11415071237) (lf 24196966416) (lf 11415071237) (lf 11415071237)) (node (lf 8470160935) (lf 17624188387438) (lf 8470160935) (lf 8470160935)) (node (lf 47699) (lf 31988440106) (lf 47699) (lf 47699)) (lf 17626208790716)) (node (node (lf 15277104901262) (lf 41439262) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062196767) (lf 6202638773266444) (lf 17062196767) (lf 17062196767)) (node (lf 54851) (lf 51421252) (lf 54851) (lf 54851)) (lf 211229)))) (node (node (node (node (lf 71301) (lf 197931) (lf 71301) (lf 71301)) (node (lf 85667) (lf 15417615608872) (lf 85667) (lf 85667)) (node (lf 13576213061) (lf 8174887770284044) (lf 13576213061) (lf 13576213061)) (node (lf 30722629) (lf 34423767156) (lf 30722629) (lf 30722629))) (node (node (lf 27017941637) (lf 217435) (lf 27017941637) (lf 27017941637)) (node (lf 10559441249519628) (lf 32265789516) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 5984022775292528652) (lf 8597925945964564) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 17343766121)) (node (node (lf 54345359) (lf 99868) (lf 54345359) (lf 54345359)) (node (lf 32664021683) (lf 15349988228134) (lf 32664021683) (lf 32664021683)) (node (lf 32939281045) (lf 9023576535522340) (lf 32939281045) (lf 32939281045)) (lf 66973367)) (node (node (lf 14433815) (lf 20411594776) (lf 14433815) (lf 14433815)) (node (lf 8471737899) (lf 9018487536109576) (lf 8471737899) (lf 8471737899)) (node (lf 128715) (lf 31990012976) (lf 128715) (lf 128715)) (lf 9024755801373886))) (node (node (node (lf 5509637) (lf 219445) (lf 5509637) (lf 5509637)) (node (lf 15692243223684) (lf 24204306476) (lf 15692243223684) (lf 15692243223684)) (node (lf 101959) (lf 32785885196) (lf 101959) (lf 101959)) (lf 61197991)) (node (node (lf 44899979) (lf 197999) (lf 44899979) (lf 44899979)) (node (lf 46487207) (lf 34154282096) (lf 46487207) (lf 46487207)) (node (lf 14918915599) (lf 6203878945082404) (lf 14918915599) (lf 14918915599)) (lf 34557255345)) (node (node (lf 21242381) (lf 51213370) (lf 21242381) (lf 21242381)) (node (lf 15719492133) (lf 12943174170674) (lf 15719492133) (lf 15719492133)) (node (lf 111303) (lf 8175715893671974) (lf 111303) (lf 111303)) (lf 32831083)) (node (node (lf 40184457) (lf 33862776856) (lf 40184457) (lf 40184457)) (node (lf 8809175004832922) (lf 23657996296) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59095757) (lf 46702642) (lf 59095757) (lf 59095757)) (lf 17695063007456))) (node (node (node (lf 43330181) (lf 209221) (lf 43330181) (lf 43330181)) (node (lf 14105727527) (lf 28501387316) (lf 14105727527) (lf 14105727527)) (node (lf 14114132489) (lf 31981100046) (lf 14114132489) (lf 14114132489)) (lf 16524007557320)) (node (node (lf 4830535840239196676) (lf 199555) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 50155151) (lf 15349980363784) (lf 50155151) (lf 50155151)) (node (lf 15187877449) (lf 12116660609060) (lf 15187877449) (lf 15187877449)) (lf 125557)) (node (node (lf 13380115) (lf 66668158) (lf 13380115) (lf 13380115)) (node (lf 49638053) (lf 17622166470718) (lf 49638053) (lf 49638053)) (node (lf 25473561) (lf 6908254392180778) (lf 25473561) (lf 25473561)) (lf 17346914877)) (node (node (lf 8194897421) (lf 55617564) (lf 8194897421) (lf 8194897421)) (node (lf 11126790997698604) (lf 35692552) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 33866321) (lf 9023167439884348) (lf 33866321) (lf 33866321)) (lf 206093))) (node (node (node (lf 6977933276680327) (lf 203089) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144153739) (lf 27697650746) (lf 25144153739) (lf 25144153739)) (node (lf 15971962423432) (lf 6274932737073172) (lf 15971962423432) (lf 15971962423432)) (lf 34288819947)) (node (node (lf 9505142734590982) (lf 26210220048) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 20905766180880) (lf 17622155460628) (lf 20905766180880) (lf 20905766180880)) (node (lf 6056785156821784592) (lf 6909215659555876) (lf 6056785156821784592) (lf 6056785156821784592)) (lf 64334517)) (node (node (lf 4974933052512019460) (lf 27418204176) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 50163379) (lf 5850244757067784) (lf 50163379) (lf 50163379)) (node (lf 42571) (lf 6626917657633840) (lf 42571) (lf 42571)) (lf 17626207205564)) (node (node (lf 7824008685366414) (lf 24200636446) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275686071) (lf 5992632050796556) (lf 34275686071) (lf 34275686071)) (node (lf 124645) (lf 32800565316) (lf 124645) (lf 124645)) (lf 218397)))) (node (node (node (node (lf 71303) (lf 207147) (lf 71303) (lf 71303)) (node (lf 7125357093) (lf 53516328) (lf 7125357093) (lf 7125357093)) (node (lf 28642218693) (lf 23927481356) (lf 28642218693) (lf 28642218693)) (lf 61196997)) (node (node (lf 13763258682500) (lf 213345) (lf 13763258682500) (lf 13763258682500)) (node (lf 25412589221) (lf 30118821966) (lf 25412589221) (lf 25412589221)) (node (lf 11687544482990092) (lf 9020275853130772) (lf 11687544482990092) (lf 11687544482990092)) (lf 17343766065)) (node (node (lf 4464141) (lf 41453086) (lf 4464141) (lf 4464141)) (node (lf 8527424343074466) (lf 55399466) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8599858840176788) (lf 22860551206) (lf 8599858840176788) (lf 8599858840176788)) (lf 131831)) (node (node (lf 48050839) (lf 39866392) (lf 48050839) (lf 48050839)) (node (lf 5660817894048289818) (lf 6626087655197704) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113245) (lf 9023990462998576) (lf 113245) (lf 113245)) (lf 17347443297))) (node (node (node (lf 9705989) (lf 210235) (lf 9705989) (lf 9705989)) (node (lf 10347921624810502) (lf 27425544236) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 54366919) (lf 22048950286) (lf 54366919) (lf 54366919)) (lf 60657319)) (node (node (lf 72205) (lf 209263) (lf 72205) (lf 72205)) (node (lf 50160295) (lf 8458294947518536) (lf 50160295) (lf 50160295)) (node (lf 6020685853485730830) (lf 11429465836580) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32408981680)) (node (node (lf 21258769) (lf 53577292) (lf 21258769) (lf 21258769)) (node (lf 10844766129644564) (lf 17622163324978) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 108183) (lf 8175853332626470) (lf 108183) (lf 108183)) (lf 33355323)) (node (node (lf 79387) (lf 24441802780) (lf 79387) (lf 79387)) (node (lf 96829) (lf 23926432776) (lf 96829) (lf 96829)) (node (lf 66435789) (lf 32795846706) (lf 66435789) (lf 66435789)) (lf 201987))) (node (node (node (lf 69127) (lf 216393) (lf 69127) (lf 69127)) (node (lf 14103628297) (lf 34138553396) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877871624) (lf 6696320571557908) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 28087851)) (node (node (lf 23257750149) (lf 213919) (lf 23257750149) (lf 23257750149)) (node (lf 13080367549582) (lf 17620541702152) (lf 13080367549582) (lf 13080367549582)) (node (lf 15187877393) (lf 6626916047021092) (lf 15187877393) (lf 15187877393)) (lf 13097123365570612)) (node (node (lf 47001235) (lf 13763241588752) (lf 47001235) (lf 47001235)) (node (lf 64318117) (lf 34415116368) (lf 64318117) (lf 64318117)) (node (lf 111317) (lf 9019454172193834) (lf 111317) (lf 111317)) (lf 13378874296023100)) (node (node (lf 8194894349) (lf 66649116) (lf 8194894349) (lf 8194894349)) (node (lf 34006723245) (lf 32784836616) (lf 34006723245) (lf 34006723245)) (node (lf 30257297624) (lf 9023992073611324) (lf 30257297624) (lf 30257297624)) (lf 208143))) (node (node (node (lf 9808650761) (lf 214357) (lf 9808650761) (lf 9808650761)) (node (lf 8245948021818506) (lf 33871689786) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5948486421909898250) (lf 12114513125396) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 32409243343)) (node (node (lf 38084235) (lf 37783056) (lf 38084235) (lf 38084235)) (node (lf 63267473) (lf 14525085546532) (lf 63267473) (lf 63267473)) (node (lf 109267) (lf 9020278000614436) (lf 109267) (lf 109267)) (lf 32943483573)) (node (node (lf 28635900563) (lf 32250060816) (lf 28635900563) (lf 28635900563)) (node (lf 50163367) (lf 18826139656) (lf 50163367) (lf 50163367)) (node (lf 63003) (lf 25279100976) (lf 63003) (lf 63003)) (lf 6886012574028586078)) (node (node (lf 8139281) (lf 27421874206) (lf 8139281) (lf 8139281)) (node (lf 50163359) (lf 22048425996) (lf 50163359) (lf 50163359)) (node (lf 124647) (lf 16798721298512) (lf 124647) (lf 124647)) (lf 218399)))) (node (node (node (node (lf 75403) (lf 201009) (lf 75403) (lf 75403)) (node (lf 5263726380768838660) (lf 62971944) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 28641168005) (lf 25269663756) (lf 28641168005) (lf 28641168005)) (lf 60132005)) (node (node (lf 3938827) (lf 220075) (lf 3938827) (lf 3938827)) (node (lf 25413638797) (lf 30120394836) (lf 25413638797) (lf 25413638797)) (node (lf 15145852569740) (lf 16787446997012) (lf 15145852569740) (lf 15145852569740)) (lf 15194169905)) (node (node (lf 6581132809) (lf 27691621416) (lf 6581132809) (lf 6581132809)) (node (lf 92725) (lf 15349722413104) (lf 92725) (lf 92725)) (node (lf 61017) (lf 23665860646) (lf 61017) (lf 61017)) (lf 125673)) (node (node (lf 48053911) (lf 24467500056) (lf 48053911) (lf 48053911)) (node (lf 25416263323) (lf 9018624975064072) (lf 25416263323) (lf 25416263323)) (node (lf 25475613) (lf 25279625266) (lf 25475613) (lf 25475613)) (lf 34560932593))) (node (node (node (lf 18106885) (lf 203069) (lf 18106885) (lf 18106885)) (node (lf 48057991) (lf 32257400876) (lf 48057991) (lf 48057991)) (node (lf 54365831) (lf 22854259726) (lf 54365831) (lf 54365831)) (lf 15194165801)) (node (node (lf 10346570253) (lf 216433) (lf 10346570253) (lf 10346570253)) (node (lf 62750385) (lf 8459669873934412) (lf 62750385) (lf 62750385)) (node (lf 16385086166158) (lf 6204153822991396) (lf 16385086166158) (lf 16385086166158)) (lf 124531)) (node (node (lf 23794621065) (lf 58769443) (lf 23794621065) (lf 23794621065)) (node (lf 47539861) (lf 55408700) (lf 47539861) (lf 47539861)) (node (lf 126663) (lf 15965226049574) (lf 126663) (lf 126663)) (lf 66451131)) (node (node (lf 41760403) (lf 30089957404) (lf 41760403) (lf 41760403)) (node (lf 8202770973) (lf 8175711867140104) (lf 8202770973) (lf 8202770973)) (node (lf 65119) (lf 25550683196) (lf 65119) (lf 65119)) (lf 220075))) (node (node (node (lf 37556871) (lf 215373) (lf 37556871) (lf 37556871)) (node (lf 10488934528992266) (lf 27696602166) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31329718981) (lf 8596276678510612) (lf 31329718981) (lf 31329718981)) (lf 17211874710698)) (node (node (lf 11839114384516) (lf 221565) (lf 11839114384516) (lf 11839114384516)) (node (lf 16380783053966) (lf 19080716302) (lf 16380783053966) (lf 16380783053966)) (node (lf 15192072781) (lf 23933772836) (lf 15192072781) (lf 15192072781)) (lf 64349909)) (node (node (lf 11415071251) (lf 37769232) (lf 11415071251) (lf 11415071251)) (node (lf 32932981397) (lf 17623383081064) (lf 32932981397) (lf 32932981397)) (node (lf 59093657) (lf 26351274026) (lf 59093657) (lf 59093657)) (lf 34560404157)) (node (node (lf 16530959) (lf 17349552955420) (lf 16530959) (lf 16530959)) (node (lf 33872505004) (lf 6202226456402956) (lf 33872505004) (lf 33872505004)) (node (lf 52837) (lf 8389849006002238) (lf 52837) (lf 52837)) (lf 211225))) (node (node (node (lf 4758337232222555140) (lf 210263) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6588487181) (lf 28506630216) (lf 6588487181) (lf 6588487181)) (node (lf 61710027) (lf 6626913899537428) (lf 61710027) (lf 61710027)) (lf 63299279)) (node (node (lf 27821153927) (lf 42807320) (lf 27821153927) (lf 27821153927)) (node (lf 7933291059) (lf 15972892200996) (lf 7933291059) (lf 7933291059)) (node (lf 109141) (lf 43032612) (lf 109141) (lf 109141)) (lf 33353271)) (node (node (lf 12389946041476) (lf 7261743893483536) (lf 12389946041476) (lf 12389946041476)) (node (lf 8668436843023510) (lf 5851894024521736) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113355) (lf 13492660766768) (lf 113355) (lf 113355)) (lf 6885977045520137278)) (node (node (lf 25442841) (lf 32253730846) (lf 25442841) (lf 25442841)) (node (lf 17480431529118) (lf 8174200575511564) (lf 17480431529118) (lf 17480431529118)) (node (lf 124611) (lf 67174480) (lf 124611) (lf 124611)) (lf 207141))))) (node (node (node (node (node (lf 9735) (lf 207143) (lf 9735) (lf 9735)) (node (lf 22051) (lf 47212584) (lf 22051) (lf 22051)) (node (lf 104131) (lf 6274931663331340) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 9023997979191400) (lf 30724709) (lf 30724709))) (node (node (lf 27017941639) (lf 210267) (lf 27017941639) (lf 27017941639)) (node (lf 6588484109) (lf 27702369356) (lf 6588484109) (lf 6588484109)) (node (lf 10354461197) (lf 9019451219403796) (lf 10354461197) (lf 10354461197)) (lf 66969295)) (node (node (lf 54337163) (lf 17948) (lf 54337163) (lf 54337163)) (node (lf 25146780339) (lf 17614231354916) (lf 25146780339) (lf 25146780339)) (node (lf 6128983214008076308) (lf 31986867236) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 66973427)) (node (node (lf 77335) (lf 8458287431325712) (lf 77335) (lf 77335)) (node (lf 47802520) (lf 6696318960945160) (lf 47802520) (lf 47802520)) (node (lf 108235) (lf 17615841959984) (lf 108235) (lf 108235)) (lf 9024756340350174))) (node (node (node (lf 6836920372497540) (lf 211253) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 12392634598532) (lf 15420031537192) (lf 12392634598532) (lf 12392634598532)) (node (lf 8036082504795268) (lf 17611010121740) (lf 8036082504795268) (lf 8036082504795268)) (lf 62771943)) (node (node (lf 40704651) (lf 201065) (lf 40704651) (lf 40704651)) (node (lf 12942929384588) (lf 33881651296) (lf 12942929384588) (lf 12942929384588)) (node (lf 106063) (lf 34398601236) (lf 106063) (lf 106063)) (lf 12956660215619632)) (node (node (lf 4463113) (lf 47793718) (lf 4463113) (lf 4463113)) (node (lf 15717393957) (lf 58548272) (lf 15717393957) (lf 15717393957)) (node (lf 60951) (lf 9019453635322918) (lf 60951) (lf 60951)) (lf 17625267687640)) (node (node (lf 20574972553) (lf 28494047256) (lf 20574972553) (lf 20574972553)) (node (lf 33737762475) (lf 6697143594672136) (lf 33737762475) (lf 33737762475)) (node (lf 24418845) (lf 8598067411450930) (lf 24418845) (lf 24418845)) (lf 67500769))) (node (node (node (lf 39131781) (lf 200005) (lf 39131781) (lf 39131781)) (node (lf 5513169417) (lf 26890768436) (lf 5513169417) (lf 5513169417)) (node (lf 10890807817) (lf 15962004824078) (lf 10890807817) (lf 10890807817)) (lf 63296229)) (node (node (lf 4830535838627795972) (lf 207221) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 50157199) (lf 14521856968712) (lf 50157199) (lf 50157199)) (node (lf 15187877453) (lf 6274934884556836) (lf 15187877453) (lf 15187877453)) (lf 64874163)) (node (node (lf 23660403848) (lf 63014512) (lf 23660403848) (lf 23660403848)) (node (lf 24340417173) (lf 15972899016766) (lf 24340417173) (lf 24340417173)) (node (lf 23374409) (lf 34403319846) (lf 23374409) (lf 23374409)) (lf 65918651)) (node (node (lf 12803069781130) (lf 52465692) (lf 12803069781130) (lf 12803069781130)) (node (lf 16793233949) (lf 9020274242518024) (lf 16793233949) (lf 16793233949)) (node (lf 114335) (lf 49324092) (lf 114335) (lf 114335)) (lf 198925))) (node (node (node (lf 52240007) (lf 216399) (lf 52240007) (lf 52240007)) (node (lf 49109675) (lf 34139077686) (lf 49109675) (lf 49109675)) (node (lf 15969948371080) (lf 22318959636) (lf 15969948371080) (lf 15969948371080)) (lf 12885191691914318)) (node (node (lf 73231) (lf 217471) (lf 73231) (lf 73231)) (node (lf 15179471377) (lf 15349983509524) (lf 15179471377) (lf 15179471377)) (node (lf 15187874321) (lf 25275955236) (lf 15187874321) (lf 15187874321)) (lf 66448053)) (node (node (lf 11422413333) (lf 24465402896) (lf 11422413333) (lf 11422413333)) (node (lf 8470154775) (lf 17624990548084) (lf 8470154775) (lf 8470154775)) (node (lf 47691) (lf 32793749546) (lf 47691) (lf 47691)) (lf 9024618900863164)) (node (node (lf 15281266963606) (lf 14177439076382) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194719) (lf 6624851241478156) (lf 17062194719) (lf 17062194719)) (node (lf 6381115388755739682) (lf 17618526314564) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 212253)))) (node (node (node (node (lf 75397) (lf 199979) (lf 75397) (lf 75397)) (node (lf 87715) (lf 48788520) (lf 87715) (lf 87715)) (node (lf 5840188786643076100) (lf 23659044876) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 30722597)) (node (node (lf 27017945737) (lf 218459) (lf 27017945737) (lf 27017945737)) (node (lf 23801976485) (lf 33876408396) (lf 23801976485) (lf 23801976485)) (node (lf 11686719445829644) (lf 9020138414176276) (lf 11686719445829644) (lf 11686719445829644)) (lf 15195755089)) (node (node (lf 7258857692533894) (lf 30115938332) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32664022707) (lf 28363497510) (lf 32664022707) (lf 32664022707)) (node (lf 8600134121530564) (lf 9023988852385828) (lf 8600134121530564) (lf 8600134121530564)) (lf 64868023)) (node (node (lf 40185491) (lf 39860248) (lf 40185491) (lf 40185491)) (node (lf 8202774059) (lf 5992768952880136) (lf 8202774059) (lf 8202774059)) (node (lf 104091) (lf 32795322416) (lf 104091) (lf 104091)) (lf 8989227831901374))) (node (node (node (lf 9703941) (lf 210231) (lf 9703941) (lf 9703941)) (node (lf 8034429470852228) (lf 24472742956) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 20746823) (lf 34396504076) (lf 20746823) (lf 20746823)) (lf 62770887)) (node (node (lf 44906123) (lf 201071) (lf 44906123) (lf 44906123)) (node (lf 50160299) (lf 34157427836) (lf 50160299) (lf 50160299)) (node (lf 6020685853485732934) (lf 6274247689784356) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34557252273)) (node (node (lf 12853769) (lf 52512328) (lf 12853769) (lf 12853769)) (node (lf 15719492117) (lf 12943177316402) (lf 15719492117) (lf 15719492117)) (node (lf 126681) (lf 25276479526) (lf 126681) (lf 126681)) (lf 32831035)) (node (node (lf 56963733) (lf 34131213336) (lf 56963733) (lf 56963733)) (node (lf 8809175004828826) (lf 9019312169836552) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 66437853) (lf 16791473528882) (lf 66437853) (lf 66437853)) (lf 197891))) (node (node (node (lf 51718789) (lf 211273) (lf 51718789) (lf 51718789)) (node (lf 14103629321) (lf 30112006196) (lf 14103629321) (lf 14103629321)) (node (lf 5912387943877872708) (lf 34397028366) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 120427)) (node (node (lf 23257750155) (lf 201607) (lf 23257750155) (lf 23257750155)) (node (lf 62750375) (lf 15971274248200) (lf 62750375) (lf 62750375)) (node (lf 10892382737) (lf 8174890991509540) (lf 10892382737) (lf 10892382737)) (lf 15733664309)) (node (node (lf 39660179) (lf 66684542) (lf 39660179) (lf 39660179)) (node (lf 49638037) (lf 55412804) (lf 49638037) (lf 49638037)) (node (lf 23368217) (lf 8174891796815914) (lf 23368217) (lf 23368217)) (lf 13378874296035420)) (node (node (lf 7612941) (lf 58769436) (lf 7612941) (lf 7612941)) (node (lf 25416264365) (lf 17610473250824) (lf 25416264365) (lf 25416264365)) (node (lf 6345578553394901072) (lf 31993158716) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 200975))) (node (node (node (lf 70153) (lf 209233) (lf 70153) (lf 70153)) (node (lf 31590275755) (lf 28502960186) (lf 31590275755) (lf 31590275755)) (node (lf 104011) (lf 6626776460582932) (lf 104011) (lf 104011)) (lf 32409245391)) (node (node (lf 9505144613903882) (lf 13421542128656) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 20905766178832) (lf 14523474927652) (lf 20905766178832) (lf 20905766178832)) (node (lf 6056785156821782544) (lf 8175853064191012) (lf 6056785156821782544) (lf 6056785156821782544)) (lf 34021427925)) (node (node (lf 4974933053048890372) (lf 27686640656) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 48064167) (lf 6202088480577544) (lf 48064167) (lf 48064167)) (node (lf 63059) (lf 23936918576) (lf 63059) (lf 63059)) (lf 130687)) (node (node (lf 8141337) (lf 24469072926) (lf 8141337) (lf 8141337)) (node (lf 50165407) (lf 6203738284902412) (lf 50165407) (lf 50165407)) (node (lf 117443) (lf 34411184196) (lf 117443) (lf 117443)) (lf 220445)))) (node (node (node (node (lf 75399) (lf 208171) (lf 75399) (lf 75399)) (node (lf 7125355013) (lf 54041640) (lf 7125355013) (lf 7125355013)) (node (lf 30789702341) (lf 9019450145661964) (lf 30789702341) (lf 30789702341)) (lf 61196965)) (node (node (lf 13764332424324) (lf 215393) (lf 13764332424324) (lf 13764332424324)) (node (lf 23264578189) (lf 32266313806) (lf 23264578189) (lf 23264578189)) (node (lf 27567950477) (lf 26345506836) (lf 27567950477) (lf 27567950477)) (lf 15195742769)) (node (node (lf 6581132813) (lf 51199006) (lf 6581132813) (lf 6581132813)) (node (lf 8527149196461202) (lf 58545194) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8600133718083732) (lf 6626778876502054) (lf 8600133718083732) (lf 8600133718083732)) (lf 126697)) (node (node (lf 41758355) (lf 15413589069848) (lf 41758355) (lf 41758355)) (node (lf 25685227187) (lf 6696456399899656) (lf 25685227187) (lf 25685227187)) (node (lf 25475669) (lf 6697973865543730) (lf 25475669) (lf 25475669)) (lf 17347437153))) (node (node (node (lf 18094597) (lf 212283) (lf 18094597) (lf 18094597)) (node (lf 10351220159693830) (lf 27693980716) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 60658375) (lf 9018488341415950) (lf 60658375) (lf 60658375)) (lf 8671741968485542)) (node (node (lf 6047406603) (lf 211313) (lf 6047406603) (lf 6047406603)) (node (lf 46485135) (lf 8458432386473032) (lf 46485135) (lf 46485135)) (node (lf 32132402831) (lf 8174203796737060) (lf 32132402831) (lf 32132402831)) (lf 34423037104)) (node (node (lf 19499129481) (lf 54101582) (lf 19499129481) (lf 19499129481)) (node (lf 10844766129637396) (lf 15349993995324) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 114375) (lf 25544916006) (lf 114375) (lf 114375)) (lf 66976507)) (node (node (lf 8141339) (lf 24979722268) (lf 8141339) (lf 8141339)) (node (lf 8202775085) (lf 9019449608791048) (lf 8202775085) (lf 8202775085)) (node (lf 17347430951116) (lf 34406465586) (lf 17347430951116) (lf 17347430951116)) (lf 203659))) (node (node (node (lf 3936775) (lf 203083) (lf 3936775) (lf 3936775)) (node (lf 14105727497) (lf 25012237366) (lf 14105727497) (lf 14105727497)) (node (lf 31325523653) (lf 6907426805663764) (lf 31325523653) (lf 31325523653)) (lf 62772907)) (node (node (lf 27552717445) (lf 215421) (lf 27552717445) (lf 27552717445)) (node (lf 16380783056038) (lf 17622152314888) (lf 16380783056038) (lf 16380783056038)) (node (lf 13040392777) (lf 6697284791723044) (lf 13040392777) (lf 13040392777)) (lf 6705727163172169780)) (node (node (lf 47003283) (lf 14038120544272) (lf 47003283) (lf 47003283)) (node (lf 64318101) (lf 34418262096) (lf 64318101) (lf 64318101)) (node (lf 56994457) (lf 25277528106) (lf 56994457) (lf 56994457)) (lf 13378874294450236)) (node (node (lf 5119330265992800268) (lf 14045636759580) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25416001708) (lf 34395455496) (lf 25416001708) (lf 25416001708)) (node (lf 17622443342040) (lf 15968447275070) (lf 17622443342040) (lf 17622443342040)) (lf 198933))) (node (node (node (lf 9808654857) (lf 217429) (lf 9808654857) (lf 9808654857)) (node (lf 88621) (lf 34140126266) (lf 88621) (lf 88621)) (node (lf 54368971) (lf 23661142036) (lf 54368971) (lf 54368971)) (lf 63299303)) (node (node (lf 27821153931) (lf 51191824) (lf 27821153931) (lf 27821153931)) (node (lf 32392960657) (lf 15349719267364) (lf 32392960657) (lf 32392960657)) (node (lf 108227) (lf 13491050154020) (lf 108227) (lf 108227)) (lf 8883330578753716)) (node (node (lf 28628560517) (lf 33860679696) (lf 28628560517) (lf 28628560517)) (node (lf 48058007) (lf 6202225919532040) (lf 48058007) (lf 48058007)) (node (lf 6237280849675981850) (lf 25547537456) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6886012574028577854)) (node (node (lf 25443865) (lf 27690310686) (lf 25443865) (lf 25443865)) (node (lf 66944695) (lf 6203875723856908) (lf 66944695) (lf 66944695)) (node (lf 118467) (lf 17623358165072) (lf 118467) (lf 118467)) (lf 198949)))) (node (node (node (node (lf 83595) (lf 203057) (lf 83595) (lf 83595)) (node (lf 5263726381305709572) (lf 66123816) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 30791801541) (lf 25538100236) (lf 30791801541) (lf 30791801541)) (lf 16798750967972)) (node (node (lf 11278859) (lf 197987) (lf 11278859) (lf 11278859)) (node (lf 25412586125) (lf 32267886676) (lf 25412586125) (lf 25412586125)) (node (lf 27567687820) (lf 17612083863572) (lf 27567687820) (lf 27567687820)) (lf 17343750705)) (node (node (lf 10876100105) (lf 45172268) (lf 10876100105) (lf 10876100105)) (node (lf 8201201189) (lf 15349990849584) (lf 8201201189) (lf 8201201189)) (node (lf 42567) (lf 9019316196368422) (lf 42567) (lf 42567)) (lf 125657)) (node (node (lf 48049799) (lf 25004373016) (lf 48049799) (lf 48049799)) (node (lf 25684698795) (lf 6204150064894984) (lf 25684698795) (lf 25684698795)) (node (lf 24422989) (lf 8386823738390578) (lf 24422989) (lf 24422989)) (lf 67501809))) (node (node (node (lf 37032581) (lf 205117) (lf 37032581) (lf 37032581)) (node (lf 60649127) (lf 33868019756) (lf 60649127) (lf 60649127)) (node (lf 60657287) (lf 23659569166) (lf 60657287) (lf 60657287)) (lf 12674084653025320)) (node (node (lf 6047406597) (lf 218023) (lf 6047406597) (lf 6047406597)) (node (lf 62743183) (lf 8881882342146124) (lf 62743183) (lf 62743183)) (node (lf 16385086164110) (lf 6626366291203108) (lf 16385086164110) (lf 16385086164110)) (lf 32303731)) (node (node (lf 12114126772360) (lf 58803808) (lf 12114126772360) (lf 12114126772360)) (node (lf 64318131) (lf 58554428) (lf 64318131) (lf 64318131)) (node (lf 102039) (lf 43556902) (lf 102039) (lf 102039)) (lf 66975475)) (node (node (lf 41760395) (lf 45111324) (lf 41760395) (lf 41760395)) (node (lf 16793237037) (lf 25268615176) (lf 16793237037) (lf 16793237037)) (node (lf 48671) (lf 13494271379516) (lf 48671) (lf 48671)) (lf 198921))) (node (node (node (lf 39654023) (lf 216397) (lf 39654023) (lf 39654023)) (node (lf 10492234943190562) (lf 28501911606) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 29178038921) (lf 9018489146722324) (lf 29178038921) (lf 29178038921)) (lf 122479)) (node (node (lf 14038137640068) (lf 210303) (lf 14038137640068) (lf 14038137640068)) (node (lf 16380781481102) (lf 58530830) (lf 16380781481102) (lf 16380781481102)) (node (lf 13040392721) (lf 8597240898675748) (lf 13040392721) (lf 13040392721)) (lf 64349877)) (node (node (lf 11416119827) (lf 13763241594896) (lf 11416119827) (lf 11416119827)) (node (lf 32930876053) (lf 64071284) (lf 32930876053) (lf 32930876053)) (node (lf 111305) (lf 44605482) (lf 111305) (lf 111305)) (lf 34560391869)) (node (node (lf 5155429569463331854) (lf 17486992433180) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 97855) (lf 6624438924614668) (lf 97855) (lf 97855)) (node (lf 54885) (lf 9023167708319806) (lf 54885) (lf 54885)) (lf 213273))) (node (node (node (lf 4758337233298133510) (lf 213335) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8199099941) (lf 30117249096) (lf 8199099941) (lf 8199099941)) (node (lf 54367883) (lf 6697282644239380) (lf 54367883) (lf 54367883)) (lf 34288293583)) (node (node (lf 41755279) (lf 39880216) (lf 41755279) (lf 41755279)) (node (lf 7395894803) (lf 55396388) (lf 7395894803) (lf 7395894803)) (node (lf 15725791765) (lf 16789594480676) (lf 15725791765) (lf 15725791765)) (lf 126707)) (node (node (lf 14588969297028) (lf 7895062595801104) (lf 14588969297028) (lf 14588969297028)) (node (lf 48065177) (lf 5992631513925640) (lf 48065177) (lf 48065177)) (node (lf 128733) (lf 26352846896) (lf 128733) (lf 128733)) (lf 34560931519)) (node (node (lf 25442833) (lf 33864349726) (lf 25442833) (lf 25442833)) (node (lf 35395) (lf 22316862476) (lf 35395) (lf 35395)) (node (lf 124579) (lf 17624968783952) (lf 124579) (lf 124579)) (lf 208165))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3319e520f55c572e39c557b2c1ae0135c570869c557b1c9e62815e932e38b5e7a45ec31ef81fe0f55ebf2e08bad7aec85e2295e5f75a9e5d45dd19645d5eb70ad9deb2aa9de97acc8162274f7300491223dc5e073799e05289c9ea2d98a257abc5ea0a35e5f51d83e67975eab2b0811e0a4828e05281c6025808e7a9c8ca29f8365797dd6a7975ea342a8fc57a7c2067145e9b44e90f17a5cb827a4caba2eb50c747090c57a3c07e06e5d8f3808f367639e8b3939dca74e5e832e29e8177ac9ea77a5db727a9db5749c9ea7495e8720b893d7a0cf3a33d8f1545ed17e45e5e7f3818c863935e7b2a18e4e325888179dcb6a3b14a1f20d8a1d79ccb8a3cd8e023c4504727a8b66379904579bc7e62e29d2977acdca77a5e6b3d28d6d799cb8e74a5e632e39c2d781c9ea2d99e05797d4764f58b8e0fe93321f79d29796cf4a75c5e570fe9331794c21a51b5e4f27a9e050bac2f60ba804d792cb8e0ce83820f65e472d98ed5790c8ee2c95e3f3f6913a46d5e3b1dd8ea5753cb8e7535e372ab9dbd761cb022bc9d8578cc112041804d78bc6d21c990634189e2b46a906d789ce5675b505f470905d788cd027865e1f21790fb47090fa2945e1b3838e163014a272ab8a25785d1ce433d17e4335e133798b663b35c3f17e9c3d783cb8e1f99c2d782cb5e2eb5e070bc8a25780ca962718b9d77fc2027185dfb3168c9977ddc260135de33bb89967785df33238c0639d8ec577bcc2e1145deb2d98a25743c9ea7435de72d68ba9778dd7e2e75ddf1b490674659065776d12e3f0d1963f05dd73818dfe3015dd33a08e7e3015dcf02382fa00e81c5772c9f239f8d953edc9ea3ed5dc72e28e861f98f1d770c20225d5dbf27a8b622895dbb27a8a2576dc82a2875db323b893976bc8de2515dab05a827d769c9ea287513744e9135768c2a61895d9f2e287f633d8f1904dc33621c8a8504cc132005813574ecc8e74e5d9b17e9b45765cd023428c05764cdbe3758c05763cf3e3808b8a36d8dc639b9d8d183c60e1d45d8f3c39d8b3368ce63015d870ce83cd760c37e07983c975fd12675ed1c246f5d7739e9d732da8ed175bcb7a37e87ce3bb447f11f86f975acb8274c5d6721a88d5469d1aa4695d6346b9d522825d5f43a8ea646591ad22ac8aa756d0e6755d1aa4285d5346590e9753c7d60ce9c2d752d1a6751d1aa4715d4343991aa3ef5d332ad9d3174fcc4e3c35c6771991a574ece022e28c863018e823368f0d74dcdb63718c053fad13a3fa4fcf46a8fcd74ccb5e3d38bad74bce563a95d2b0c89c2d55bcb8255b443701e8435749cb6220a8a21400c0fa400919a3df5cd33868f1131ac41a31a9cd1733ce067335d2302381c5745c15206e5ce70239c2606e4ccb3b98d1a33241cb09c81b9070c1c200681c91bdc42236386f67398485744c42274551673299d1141fd16641f5d1f0ff931d746c3e24c75d170a986967285d1305084c1743cb562895d0b1bd8a85741c3ba4f55d032c99c2624b81c573fc3421c35cfb0a99cf702382f973cc52613a5cef21c804d065c13e0655ceb1ff89fe2085ce700b8635738c13a08b8185737caa62a15cdb0278a1a0c15cd77218c99734c0d61215ccf31a8a8571dc09e71d5ccb0e283860134f934678f913d7cf5e0044f673d98011731dcb6177518f1ff8c1a27f8825411caa62894f771a69cbd36bcb1a25042df36b82de3dd918d3b6d04646490213b2ceca2bf8ed9215c8062155cc30358a85462cc4e326509742591664625cbf105809214f844d72ecc3610586aa1144f631058f61402d19a4004f6f10580a230e845931fcc7e400496f3db9009033c80a033896e317888172dd002466903572cd036175501f467901d72bc8060288c3a213501b20180a230e88513edcaaa28a4f773dd8fb5252d19a406493f2528afa24f5cab23d89413e6d1223e65ca73e590934649091728cd8a18c5c9f10580a230e845555dc09206e4ff74648ff5058ccb605884e9452c2a6362873618c4f6330d8d8a18c801e1174c7f3d8914a31f51433db91422f3556f2d58aa22ea556310380b611b4fe34708fe14bed2fa55d9c9e26c89864c452fb5589c9e4c0898e4be5563558956a264956d558c9c226a956155dc9ce26d899e55d5c9f4c1930e26692f5726c0b2311846d42ad17e42a5c972e08ab22ea5713126848a5c45c932e08ab63d58bad723cb867155c8b054852606e5c8722e88ae2a15c831d89c7f3a38e8a3015c7b70c83da236c37e01348cf2368a5a2335c772018a1a30c885571cd12a71bd1aa4395c6b43a91963f45c6746a9129434c8e22464f7b3de90d1718cb8621a88ee25d5c5f39e84ce1e9875d716cb82715c86a25f5c5321a8b8225d5c4f3a18f152e9cb822d68ba5712ce7a3b55c4723b8935710cfea44e91d170fc3721dc872570ec88e20789e21d5d08e46790d51d4c7562c8875170dcc423298ccd70cc32e0de83d970bc3820f35c2b3479b95709c14e0558b25708c2a618b5c1f1018435) (ReplayFast.packedGroup 6 0x182446f102846d11dc40a11d44c310384c112ec40e12e44c710384c512fc40e12f44cb10384c9207c7fe20748231ff8821209c7fe209443f101843d258cb762584a0b2798a09280c9e62804a0f2798a0d2e7cb722e74eef2de8eed0efcb7e0ef4ef32de8ef13bacb7a3ba4efb2de8ef925acb7625a495f2dd895d259cb76259443b1018439442d13a44250af44e90ad3f6d13a3f6401346480113ecd1923ec4f834648f813d9d19e3d9508f467908d3fcd19e3fc50bf45f90bd405d17e40550ff46590fd415d196415510346a910142dd1aa42d505346a9051441d1c2441506b4709069420d08245a511b4209155437d082437509b42090993e9d1223e94f874488f852f3d19a2f34f5f4668f5d445d19a4564bcf44f8bcd444d1462f34aef4468aed443d1162bb510b4478aed441d10e2bb51034448aed294d10629450ff4408a5142bd10a2944f6b43f8a5123ad0ae23a40133da801111cc40a11c5d832dc9e01758c67e36282aa1b8862d74fcaa62d89db574cc3220f34ef72de8ef5287cb66287523f2e2923d74acac27b44c671089da11bdcc661bd518f01d918d459c40e4595ca31089ca13d8c6923d85c4f2e29c4d117c416117445b1058459211c80621148532018851365c9f236542b327d82b1114c41611444571058455113c416113448710684852eacb822ea4a2f27a8a2d288c9ea2884a2b27a8a29240c80e240484b2018849213c80621349772e18975220c80a22044eb10784e925ecb8625e49732e1897125fcb8625f49832e189813c7cb8a3c74f0f2e28f0d3c5cb8a3c54633108863118dc42218d462f108862d189c422189462b1088629708c42270843d72e383d50f2cb8e0f243cf2e383cd3c4cb8a3c44f1b2e28f19741cab277847d71f59e4970cce6e79c5c2f3839dc9058c41e05854832ac8ba551fcb8e70c547b0c7836551dc08a04854730ce87ea0f6cb8e0f6546f21b8a8551ac9fe0d25467753870d518c9ba6fe545f2388915516c8ee250540b2af8f4a4f5cc96393533307f92c70e087de0f4cb8e0f4524301f8121287c9ea3778a1d48fce1674f51bf2e1886a2a1517712799610e4c39245d956e51d51770e48aaa27a9d3251f923e49083fa0ff83e64cc92c64f58b8e0c890ea1c2870645d87ba516945e519878e7b482e60bb804e07c81360f28e2a3808dfe0e0948218a94623ca9d9945dca960fe93320f993d60c88b8e0ff92c62dc9d3251f8b521c28706516945e1e3917651e8f327809d2a4499462470837239785fa41a9ec21c951770fe9eda4cc50eb2e39d81439c8122324a0722d8a85242cda2758439343990ea2af947274c947e43c947a45d8f223d094822de8e5670b9de251a890a7258a067aa93322a482c60f783924f58eea3bc8dfa1ef9d865174a077258b022be947a2e09e9e51b898e6fc857e15e98926ec83d2741490b51e9efe5024393778946a2798b5246f91c647091aa438916e46891122818eaa20483922bb88e2242946e350886a31c88c5778cb827795c2f2e08cbe331946e21a89722be8ba945dd0ea4398bb72e08abe2ed50f32e08abe3d58bb5439d0ea51c9d3251f94762a28b722af89e62d483fa0ff83e64cc92c64f58b8e0c89ed21c182b6517870a516878e3688a0a43990f246a913a471905a19a85fa5189e6e70b94821ef8e563ca9e5143ad0ea2b18ab67be50eb51c946674c947e77891767c49f0e43a947945dcf227c350eb43a8f4252050eb7c68b8239590ba7c550a745d90a542eca8e2798b522059f1e28190f243a913a46591b642e8eaa0e989297c7cb520e8839e3aa892a46d90c344e90c17c6cb8226c9f172ea8b5a51a5d632798b521e39d617c4cf567c3cb822ed5d5721790d22289d5642d5de351d83fa7785f0b30b8c99778d33251d946674c947e7c38a8e2798b520ff83e64b193d674a94621e08e5e1c29f0a5169d633a982d27585d2b0c88b8e2dc9e6e74a838275394821ef83ca5178e560808dfa778946d7c3d47e3ca94821c2945a0b49f0a1e389e62a38b5228290f244e905a19a83e64f59e6e1c1946217e945d7c2cda21c294597c1dd5a2275eff4b185f21749efd7c0c1e607c804d7bfd2c651a81c205d981d7bed3320fe94757bdcb8274a5ef31a7870d77bc41677b5eef2d79c957b9ce7639c8c057b8cb022c88ed5421d1964294fdf4218fdd7b4c3220478365715ccfa7155e8339b87f67a05e571a787ad2ebcb822d78f522eb5e0b4708b7a46f8eed751cb827825d337b89e567518b8a7b49d3251d5ed37518e6e79c87f67b45e5f31a8a85751d4827b89e5e5189ee675194797bace6a2de87c6794cdfa3bb5d473cb83e64f583221c1870a517945a37e9ede794906f751906d7b9deda7b8dd6a51d5edb0ff92c67b69ed17b7ce6a1f19c3d7b6d23e4909ed70c88b8e17a81fe0a383ca04181120de88d92eccb822ec5daf76b895d7b4c3e64f55dc32e3886a7705e072ab9e05734cb8e1fc9cd17b3d0c64275e5339a8b7a2e38eee3ba87be)) (q (ReplayFast.packedGroup 6 0x86ec05e70761b701a9c1d80ecca6175a03a13061b302d8c4672dc5d672d846d86bd09a3e261ab2ae9de1869cd8a18b611b01f826e84654633cc94610d3c0be0d3a171868caaa2d98dca769619f33a887625c619b2d888ee20f89357d2cb6a7d261972308c2a0228851864ca962658b9d863ca962cd8b9d862c5ee35a61874d09d3e4d161832688cc685f8eea28e8a4a2e79f92257617f47391d243391362578a362e75c7b3319c7a37e9f7985ecaae04482ee0d961772a589c67825a470228c2a230884d656c52e02481c55d9d17a44c57232d98b6a215570330c8ec95bed702129849a12b96f95c0d70212a84925c8570365697015c9d76612a84925c95767691848e5d96173020812d85bc35a0c0616b60e99ce1409aad859e1661418516661616760284fe5fa616309c8975857c01600b82fd856db7a6ad850660f61576bb99e21429b79854cc36114614f024844d852c02206e61471939951656c49e65661436a999ba140982984fc03a0c1613b769830584dc08e0c161332d381820eb612f2d98dde3b1612b2cc8b9d849cb3226e8b9d848cb3226b8b9d847c096846c14a06f611705481bd844c09a28b610f02680a2288610b2b8895d7fbc8e233189227fb8ee9841dda676e809e0be61032bf8b021d760ff133854583eca7e0cd897683dc8fe01360f325f897a29f8b1e0f65d272a99d2583bc08e0258a217c0e0ba7c0a0eb82e83d60f4833623660e77868f19838c1ea07d804d3a9ce5e3a95e233c49e223c560138048821837cbda18a60db320911a3ff60d70e790d1834ce6a78260cf2c68935832c3820f460c72988a7e23460c321e81fa25d60bf007862d82ec37a0cb83cd82dc6461b45db70de9db582ccc8203e91533e1915182bdede41b9ee982ac37a2c960a701f81bd828c98a827c8e225957cf06097cd826c2d264660971338751824ce7a1d65e730cd9e7171ec9b2238885e71e5efb26c88e27be608f2d68bb142ec9b242e608b2ac88d5787cb7678750ab2dd885e42a607f3978ea96cbc21a0f4597f17e87c21dd9b2d65ed10a46d58073fd8f95600ca627af57db5f6980665e9a961459801601c4f2143850a601597b13f850260457db5f699925f7850665e57db81f97da144997d821c4f21429aad820c4fe6ba607f13e84f65f8607b026a07730d845d81cc2060a3606f41991ca7ba5d7f3bd9d7e2e7606b3158c522a1605f8178975819cb2e282606326c88a9817c5a625c605b7b9a0573098ec9814cdfa782de0a2e7604f2059ec5812d1362e76047133875d810c4de3015ddf7ba87c60c585fa37e9dde472603f0c5906317e87c637e9ede41886d180ed01e40e60373788ec980cccf63c65e0b78291250c2cb6a24d43030c2801e0c0602f2afa02b32588c5809c01a04960232a39ef9807c15a01348eb45088e9806c21a26060173958909804cbce422600f33e8979490c0c2490600b0228855801ccf225c5e3b3689e39800c8166df5fff3139dd111ec47a0135ffb024845d78ece5e78e5ff72b989217fcc8822a1517f45f89217fbd0c24745feb36882d21e399197f9cdfa43f91c97f8c8122515fdf05281b97f6ce863c75fd729e88d57f4c86a25c5fcf7b98ec57f2cae22485fc723891057f0cdfe3655fbf2978a820d95fbb02588497edcb1e2505fb30258c322145faf2179d997b0cb2e2a289ae2059ec17eac3da7e9c20a084804d7e8cf3639b9f9f3808f0d187c61e3655f9b37e9e517e5cc3a2155f9343391317e3c98a7665f8b32588d62338a7a71d94097e1cd0a3409d357e0ca7a2605f7f1fc83cd7ded0ce4738ef522ac8162cf88aa7b15f77025884d7dccb7a0c58dfa42b91d23ba5f6f2579e163ba5f6b2d082ce3688a097d9cb1a2515f6338687f23c75f5f24890be3f55f5b1f99f4d7d5c1267d4c02e0be5f4f3a18f117d2dee62c95f473958ee97d0c08a01f893d7cfc08e06e5f3b23c8c057cdcae23ba50ab29490aa229519b2a891997ccc3820f65e4b00e82f9756cd0e25e4a037568a010ccc3327925f2f21a89757cade7e7b98ecd7c9c8f624e5f2321789617c7c08a2125f1b23c8b257c4c14a07151972ad9f110cfc33e4655f172ad9de17c1dc722805eff0f48a822c88f1d7bec8167b189167b6d0be43b5ed31fd9c317b0dec671b912a2e75eab2cf88167c19ec53dec95e3508f7a4605e730cb804d794ce563bb5e4b18482b1780cc322135df32178969779c8e22585dcb3059c1d76dc32e0ac51133dc911176bcb5239787823a95da30288c3a1175d9b238895d74ecae23aa5d1b7699cf3027884d726c8ee25d5c7b331895d70ecc2a211537f21a88c50e4c3924df571304b91c3020808a28851ab0318a85467c83e769519b2d59ebd465c3320135193245895e45fd0c642c516b2dd9dad456cc8677c51571ff9c39452cb8e71e51473cf9d39332cc42332513f0fa9d1910dcc2210d41372e3813544ec41e73c512312597111a1c686452511f1279c9911ac40a11a46071048605182c412) (ReplayFast.packedGroup 6 0x8bacf6e23362e730d84598b8ccfa8b7c20625e62db2e1886a73762d713385ad8b4c21601362cf2c789758b2ce5e8b245bb110855511ec5ba11e85b58b2c77e3aa62c7262952d8b0ce5678241ef21a81ed7c1c9ae2059f062e7530326b93018afcc363b562bb47083657f2dbf664d89fe6f2587b45b917275e90b63bb8ad27f2518343091811c8d9a28209aa11c7d88a61a84fe61e47171c59ab66d2871e6de47171c89aae1c59aa51c8c7221c69b398adc80a27b8a858acc19e06a804d51ecaae0b994798abc6168a962ab6c784f26b362a70c782b18a8c482121629f0c980d98a6c5ea81c62975e39bbe12a99e98a4c872036628f23588ca8a2cc2a215628702e807e04a4a034719e2a1c941032798b3e44040ff280889d000c0fe0008101206c9b220689158a0ccc63bd9e16827627f0c9810e0d95e631f79e61600c3d20f58b02600627b0819f2d89dcb022ea62730ce87ea0f5626f331898e351626b2ea8a5a29889762c783c9813cb3e81361b3126a1b1860cf2e860607f2d2a07d818ca8e81848ab2a388a97aaca8e7aa44831068481899c32e0f2608313ca081892cb8a892620f2cba20d286cc32286595b0549959898c0861135f7f0ce9f7d7daca927da443710184351a1c4221a161db2a8a1d981ec6be81e4a1f2a98a1d897c61a70b610b331a10a3bc60f725f897a21ea0f5896dd82271913245e8d4d383ce163839dd27628f15737c9ea7376257265885e25751932389191894c3822e38e7a2da8b25893c3820f2624b27b880a2b18e022a1624739aa181890cdce3b2623f6af9b0613d9b8d598d662580864e5b05d5f3689d5d812e04a46d5d5f7578a097fbc98e7fb596f2a88b567695757203880a5ccc20625d56fb2059bd1487cb223b451235be9756448996e128973147cd21e0f983e247c521f48783f2476616b0f991d9859c9ee2028e3e3888a85801e16685a47431d08b250c2c8062038309800c806202811e2b088c968dc986800599f203880a80157575be9756667848e68d602f201880a80b623b2aa8a2188dcac627b880a382832a2a1623348083fa486622749a881649d513b0549139429c99a7ae90a635341ef07b88fe25d621b3cf9f9d7becb4e2a782c67be620f2a28b9d87fc9c235161ef32f8c7235961db2d58a21286ca1a2144eaf1f89f4d3a8cea22b48ead72dc85224d5c3759f9602142964d5b1d4424f287ce505569b0fc92a15a3ccee3388c0558fc70a58f5687108841e1d8563302d9cb5447c40a447524309e9241565c0c204855935649595589c022071561b30b95db0248455570cca612f460b360860910fc06a10f55a33e0902141fcc2e409c0861154ffb3e180f12fbc0fa3e18ff919fcbee179968e876867d1e6c3e64a9467f2fb95a215e856a1578576179968e13b863a2e28b8e19f9c365a1963257096ca589916631280b6408902625b907e11d86c61fea1ee1c487961e683a257686965b1467f5a38af22c18ece5a395a219fa1ee1bf963d57ecb0a2c1a045568d68e2c18af25688ed257e867e5b1a1fd57ed68e2c195fa2c2875a88355fb5688bee179968e2c18af25a68ed270d55f34d995cf0fc939d568cbee179968e876559356495a212895f9564c4a65644d1316a8c62344559b31884854c6d22e0f992192fbcbee889931a2e28b8e58695ce1a987021fe959a57c55cf2fba2265a395cd58fcb8288655cf2e28b822e387021c287fa573561b2fba2262e28b8e586963d87cc06a04e843f87c843d886e21a591d6464e783ee4c756470f795e30f993512fbcb065a38b0a133876219d8545120cbee120804d565d5e256584aa591622f316848588ac0c202e85b1889d68e2c28b061efa046883447b1348479888c3de4d7568f1e7a20e5a3621f0f99551886cb822e3a2174fd93660fe9325884d4e20f99389883c7022e28b8e883a1e640ed03a500620f2e28b8e4f794ce882c7ca52b46fb19c86f970ddc3687f568f5a5879e2e38b8a586c7021fe4edb3b68605566c4a612284a25a3961a566a207316a203030848587fcb822e3954e4ff966f0f993a5573d66e57383a24c793660fb939d87ed3a6871c3fa4d6559312b95910ccc2e20cc5c373a59c368718b8a2e0a1f970dce963c9a1c558ec95270d561757b963a122961587ecf3255456c759f96c63a696c187dca9653e61f3601818587bcb0a2c18b8a2e387fa133876187ac3e64f261e71f387c64f861e30e78185513c0b2513503b1f094ed3fccff240e85d5877c3fe4fd447302c8471876cb062e28b822bc8f5a3738ed5875cca613061d308881bd873c73e1fe61cb02d944d871cb8a2e0955a5558f2a552544f312846d512c14280e5447513944a26294454f4d2a24ad83de4a953c74f2937b0f994354d8d43650b898a50a532f3e0903d4c8c0ba087531b1c28b824c8932e4c693794c8cb8e4c893614cbc3de4cb53232e08b8e4f483fa4c8532f0f9932d4c6c3ee4c6536f4f183e64db61c32af8ac604b61bf01b881e7298189))) (q (q (ReplayFast.packedGroup 6 0x62e58fb6d098fa19399196d0c662195864a6d0658b00a801a048658709e807e72242db0a682d9960c142459a57f0768fa640a657b11b800a130611f847a11a23265772c883d9942c7ce71e60533caa051842dd7a4318cc694283ba842657333e8d6d8fdc21a89c5f270478ac22d8882a749a3f623282e673b81a27c96283263a28195bc3fe4a8656b4b283fe52742d70a682d568fc48e1289a3d5a6d3265a69351959e56695a98be19099c195ac65618f990d959d9d6647864a6d146971a59c21958cd22705655f005802e0c1a27d7dec98e7de655b1898c660aa8365955c2a20e361af331a509826cda2826415b056854d4f0c3e64f0557f2d38b5255f5af73db845a30b88d169dcc12224800286b881d5e3daf669d849a125848a6ef978e67aa553021a54f30b8459952c9f627a83056c5e54a6c58d1e6c3654b34b8d226fb62bb2ab82ee8ae653336286298c7c3760c687c20ef46bf1afa31d423c0ae015822603e5007304911e207908e401652f94ca52d793c0ea26d97992a9caae79340a72a980a5625ccb213a41d30749895599e49259947d707f87d5942d0c675ea509951ccf239ba219950c6aa8b9653f04e818d94ec0b611b6537030812d94ce532142850e60e653360785166ba652f66897ea14499cd94adcce7fc652737e86d5948c5e65a38d65947c7a6928651b1eaa241945cb762cc9fc5944cb6639b8ec5943c2a20be495728f8956440650b25a89662929f3589ac20289a8afa2c08976941ca7e0f2645b33ea459940c3220f54f0f3a18f0d93fd38252783e64f664fb007801618b8bea12164f7007801a1cd852a13aa4f32fd863193bc22291794fe273954993acab63d09ebd939d5463cb953d938d4c63cc94c9493c70649364df53b8cc653964db5508f2a55164d75418f2a54260672cd8f328b2519f3748aaa4674e132a2a065187ce12187604f2a3a04d8a1c26e8a1627f2b0a27d899c37a8995e7b79f9e79934cb663b1515b3d2915985dcf2e85d60fb0cba0f97e2cabe7e25d572619d55455c06245562473cba245933c8f232e64cb3729d3d931cd8a37b64c34bc8f2e4ba64bf322a4bb21b88c592dccbe92cc7e27f664af33da21992acc7a89664a7026845d928c4ce178854d927c80e2018945926ce563aa649739e9e59924c9f627c862d923ca6625d610b3bd8a4a842648b4d68f324d56487921955e3cc9559921cf2e3ca9555920cf2a4d66447718857e915640f911a40e5406447271a44591fcaaa76f647b32588cd91dcc2a35a64731429a01059c8f6059646f2cd8ea991accbe895646726994f5917e45e4b589d254064631db94e9917c9ca27192e9916c2068b4c8ee25e5e432e19e41210c842288600f23ba00d083c20e8b4514f423914d915c8ee7f4645321aa3e1913cb6a250640f271a40d5e5d79667d848e69e644b1de94e1911c9a253d64430f9921177dca6a0c99df590fccbe16c60ff178a0fd90ec8762a164371e1a13190cc76a1e9a1320e45f7b3319f7a7665c4371083bd90bc5e20e462c726ea2c590ac77a0e46427331939511fc7d211f64230b18a09907c16a0a4641b70981c5905ddba28b8aa672b4e0f3838f11904c9c626e94f1903c99654b4d4f1728d4d825c7a68254a1b0278a19902d08240464072889e0276e64032da81b251663ff026844d8abc2e28ab63fb17884ce16a63f72b082ee02963f3178827d513c49651363ef108841e1d463eb5c08855791cde679163e739b9e758f8c20633e897d8f7d53a0f993998f6c5ee15563d70f994fd8f4cb8623ba19a8679c7e2c9a3cf8309cc98f2c85e26188a18f1c16a0eb63c30f99391713c7e271363bf16da3bb03284858eddf2e54a63b313885bd7a8c34a7a89eb98ebc08e0bf63ab17b83918e9c3fa4cf63a30f9938d8e7c31a0ef639b2108939757cb4275763970a2829207aa39302e804d8abc3868ab638f3d18bb58d2c1068ac828937acdea20f8a2d20ec9168d28e9d029c83a470a0ee84380a57ebc9867eb634f765a34d8e2c1b224f638720a88cd8e0caba2ea637f7328b258dec14a0a463772d28eaa2b889158dcc4ce152636f0338a85779c98a779620b1f3a2098dac8e25254acf0c98acd8c9d0e243b9d7a42fa3263bb6367387946d1f6ce1a1f69fd98a3c86a8a3636323791017acc9b27ac49031d78cb6240635f8d28925743caa2743635b2ac886a2325cef2029ced8d5e28e02588c98d4caa283ba3118d3ce1a1fb8f1d8d2c812366996d757c2ce75763473958e5e53b634323881018cfd11e02c90018cecdde3b56337024a2e58cce0c60d9632f73384858cac59e26063272b889197e5c0a27e5510f43f910d211d70221163231a9a31f02684598c6c2a618c63176e89b1e1429a118c4caa27439e02876630f173817a6074acf21c9cdd24ac50a6854543105841e150491f2478ace24a630b0a9867a18b630703b83498c0c0ba04862ff30d853657662fb3868f198bdc98a84a62f307e828d136c4da1d762ef1e28ea1) (ReplayFast.packedGroup 6 0x7cdcdfa7cd520b3318dfa3ba51e34c6891648283fe4785f373319f354c6d31a9b9c916496651f31e9eb988ecb6288e531b4cc9319945ce023ab62b73808f3e7d6624b06ca51d88cc9fe64562278499f927eb597b3978b7623899797c1c1ce89c5233685985e1409ad1481d1ee48083f648651db0ce83d52bbca8a7c149172bb891688c9285475d1d60fe91d947cd1f248c91de0ff92052bbc9162bb91ee4a1a0d70ff9219814ca324404b2f1e0a07d2bbc91649ba0524a188062bb92968689276279921a0dc8b2e4319d7a8358f220c2926a9459fae3948e6a32f9f9e4a760d79b98ac68ad83224949eea8924b2f4a1899649d8b2e42c90e20c2927649aa226835a04d800cb223b14aef4a1a0024988a962658aee48666e70f9922d814e0024984aef2cd8e5e2b183e648ba2b60c8925289287c6814491749b8b762e0a6e688d925286a919675a926a4a39296238898e4868e5e20183721e0891649d996e2d58dda466a4ea4928f2282b929d245cb4a2798aee44290be46d89163aa88163c88bb649866e749b8ab69b99de249a66e79b99276480921a01280260bf82c6465928e26399359bcd2020f792197f9c3167f99ee99bbce6a3318ef19bace023cf9d9d9b9c806009804a876996e37682f9288caae28862b73828b8e0cea2b59b8cb122c18a85487c1160a44cd72c0921d334c5ea5734bc73348bc6335621f8879401816e05a3b466df14ca6719b6ccca9b5d08240b46b302686b21134003098889a00066d3303889273a48eb1479025218c85e21888e99b3ca8e750a04d9b2e5423935ecf2178816238a3ca7b389617cac6b68b94e133688e11434df2a201a1a13dacb76261885e2798b3e2058f6a43e90b642790d17cacaaa7ca60df83784599b1d70a12599619b0ccc696b66bf0f28b1e77066bb3439fa19adc8d6233883273b600f086a00d3fec0563fe66b33d39e919abcb1e24d66ab1fda50307fa5019a9c2f298566a33769d0d9a7ce562d289c22388cc687fa5ae095a69b42c892165ed97a81f66970c8a69307f83c99a3c322798668b08692c5434e3ca03790d19a1cc32802652b730a52903fca8e205898621780fd82ac9f682a668306b990999fce0a2a1506f37e8e6a7b7906e3be667b2da9c451a5cd8a1a566772bf8cb999cc6b68545f570209f5599bca8e2825fff38099be7ff8f1199acafe93a5d572059d557cae1a23728b665c09f29999e1523b25d437508349844e152844844d998cf227a5665f1cb867218a556302d95620758fa64035d030259d017ddcc2a7dd657f050895295f84c9996c40e05080ae3d766572ab9da5994c07e09e9fdd73ac07673a435702f8356048460b0a68609072c14a072664f29e8e4d992c91209492f5991ce4e382a64337f862d0b7c9fe01d829a36086520b7663f32f8ef5989e6268136113028a11198edf7e2c89f6198dc1fe89c641f79c8a85434e41e434496b217899e25a5d8f2b19d8d7a2ce027a25ef71f79ef57cddf3689566332daa48598bc2c67b1662b2d98dca3b1662743890c67eb5f4f3809f4d988c1fe7c0a0ee470827d8d7cfd63f790be46e8eaa3a88ae28d7661f0e08b25908cb46908661b3809f59029c2f60296617376a47d984c2ea76e5e3f78f83ad983cdda2a9660b2bd8a857e1df867e8660736e8dd27655afb2059af9980cf423ab65ff2c78b0220c81ae24e65fb2af88d51afcc361af657b0e08e861f9875d5e5cc4a329a57931fcc7e65a849e5e54c7f10984aa5e5446f31f846d97dcb6220a893597ccab67c365ef9648d6197ac7f60868f1e2c68b222608a7e0f665e74b98f2a4bc65e37e9858e82e624b892929d977c3220f245cf977943a17392b9977c5c617292e9976c23608a96dd975c32646a57bb106841e16c56ef5bb824e5ee5df70c79df5314cc5281a9c86974caaa2145c2b6e79c2a6e3608309c83c96a5d9ce821a0826a565cf355a591972c37e0f265c7043811a136c04e73284d98bacc968ba9121970c10604783567fc65bf3019c7e36f861a7f065bb0d6808209da30196dd9fa3089bc996cc32289361ff33189aa395a1fe45ba5af4319d7a766a5ab2928ee9969cb521e48ea9968dd4a81f5c67719a129280c5fa2809ee91c9ce5e1e083721c965970e0a595967cf4a946659b7c68c05965c7de71765934518e7e886658f12d8549921ce7a1e98ed1901d1c290163132d591c28c461df3958f263ba5b4306981b601359d30ce83cd66fce023c64db33068db1646e48655295523c9954d642cc2a21450972ae9f0d36cc9fe73a909636c58fb29886ee63058df93e8459630cc6a12180d22a158bb34a8d3e6fc581306e814e0f257f353f899e54a55cf5fc981257392a5604c3e20f992e55fcd36687792b55f1c02a00681295f0d7c262e839e0e897f212298115f0d7c65f083a662957c75f183a6637848a63057c75f2848a5f158a36289b4263e865a18f990962ec39e0e897e1628d8a262e99d219499a962ec64219799bd628d8a26298646)) (q (ReplayFast.packedGroup 6 0x6cfcaaa2a15b372da8939613d84e093979d6b6c85a690cabe23259ab6af984a14099f965fc0b2447889a01690011f0cf321f0565f1519a960e4565b161827d3a0ce7e3a09d9683954070fe83de501522f39f8e82762a0e53bfc16a9634e530059f51256c1b225047c326e9c6681f4397690a73a6cd8e7e39b8e862c887b27dfa4ea99a87c23bf895a1b1862a65f839674c93f50e5cefe1e085fa65f8f3e3c88b222c68e520e59d324fc9b324fe89c626e93e697d93e9256c7c23bfa66a7df9a421c18b2253083e674c93dd1f0e66a93a9f7e39b8e861ec9a429ce9b361e087c21c194c22568f0b0f993dd256d24e1c192522b18e0239f8e8239b8e522c48afe2e283222a1895a531a4e20e594be9d48c06315886e6e694b231e9415256ce0276747c37df87c22c89ad91f0da429ce9b361e08e8639f86c618a8e6e1eca4ea17e965e596a66a7df83722d48b1a394922e0f987c265f9c3e3c290766cf8fea442a31e073895a25e952948bce8639f862a6d18ac63808e8239b8b122bf8b8a4fd922648b8f324fe9e8a45199aa4f2569f5a7972993adf7e2c88afe93a9ada93f5f7f9d88b2299a9f7e9d093397dfe66a9d89a422c8926e0fe9f7e53067631b1870d9d7d19a0c0675b0b482c24d35e4b0069e499d5d3d20fd83e24c967532aaa7516cdda426cd8e862bfa4ea0f994e16cdce862bf9b3693a94e19d4e74a3748e4d6cdda420fe8e862c893e24cf9adb1fd9d31690d3829ce8e864e287769d4931e486921239b87b239f8e822c48afe2e28e022b193729d5a75a9d793a24519e8a1c1938617e99ab6cd8cf63c6a7622f48dee69099aa843a541690c4921299a4215a9ad99d8cc066308c36690849266a675f9d5a7524c793829ce8e864e2877639b87b22bf87064e185fa6d18f327a5939d9d5e7524c793829ce8e864e28e6e1ec8b223bfa75a1c1a7559d6ce8639f870618a67574e1997e74c93659d4cafe93a83422c8926e7df870d0b3c2ce4e667437df926d9cee73a39b93a59cee7521fda7529cea7419d4e74239b8afe9d4954e7a58e6e9d48f42553675339ba74f0f993fd9d2cc2a3099da59d1c3de4ff67439d08e6e4d667430fe8e6e99a954d9cfc01e04a57db1c1926d508d7da0e4446f02d8c4611b541b50685fa508569f5a79a5978fde320d94c5f317888176bcb520dc9e3e76b673b2c89d31658c09a953569f12a996157dd5d25af89fe5a7559f41085d9563d58e12984a2567558f56384ae57d673713583919ccc5560e4672f3e690492f2cbca130518f241918d9c8cb0e27a8af69c8444311083919cac9fe4e6672722190199c8c9427e5653b311a5399c7cc161248c46320671b22181319c3c69e9c3460b1c48609401c89240167171c487b59c4c0ae08e80f99c3c08e95263932c389ea2bd894221249ef0f295cd275c07e27b89f6052a3911d5c81e1d589d5902cc4a872a40a333670b254a1ca4038fa6076670713d98399c0d81e6a885066ba60db836850e13e9985836d7ea13c9809703cc4201784aa226a0da707556b27289d255a57b76a49c0e12797b5559d56627089ba4bf55674bd89d255966ff2be89711d1c7466f7664b223a6491d1dbfa244985d1d0c7461d066fb3d68e323b566f70a982fd9bcd3529b9d2e60fd939d87fc8925e64823224882136ccf2687f4a4701d8db1255ca462555007018900569dc06269d415b05281594a5c2624a550d33d290d10b7cc1a0b740ff2cf80fd41bc7c641b662f2a4a62d8c4caa28c462f3042a2f1958cd369584aef2cc8aed209cc22209460b1948609997c6da99764232a4a42173acc1a73a64f7021a5351a0c68293d557f2ce957d5d5d7562456603021a54179ec536586519f2d8919d667d99e24557bb2459e7911ed7ba11e5ea32a79ea197acb4a24860232cfa0218f6c1b28f65e3b2d09e3911fce1e11f63532d5a351209c07a209496b3ba9e1625a62370c8a17a7c0621701f9fdd187ce8a18761837029a1612a97ad728c09a1a9844d1a2c68a1ce82ae728602f192865268748432d8884172ddcb680b999a12699f580bc4921229b0172dda7a68c84a665a5817114844e2f5801a13a56472b0811a0d95297097824e605526f591a215498d56e2d69d0672d51d7343a5e90e5ca8a24241037eb90ca42d8b4e2388b76205a62604083962464917245922e9b991d6860929d475d1d688d8b5a49b926a4a5898e261928e80b92614a5d1d688d8b5649d921a0db926e2dd8b5e4a58e562d6926a238810247190ca98091964a366033319d9a292a1dd88dd1d649ba6023c88f564a38b829bca236725a1aa49492629429269980cbb247561834758e0298051d74759285245e182245669f3c9a69d245d21a47b8916496a68e0fd9201860d3329b958fb2a098f985ac98a2cc8a3a2928b9e7e49d99835d126883531b0378c727ae51e32cc88e285fa5ae3ba912628e8b9d477cb322388e5686051d783591d53abce023cd8ead475d31a475a16a47751d7478931a9a391d5) (ReplayFast.packedGroup 6 0x3d2a4e339e8ec592be88289c643f3728f4a3b144b711884b690f647f91fa4e16efc39692b5bbb6bba5626ee8d2a6ef65133728f3694468972aa8dd23238e4d746ccba9338afa7469db98b5c4ce8b568932619f21a23cc96a1848430bb8841955c9ea2d888ee9559e428308806732688b897a7ef765a4b1984c86a690659b1f7821a9fb897592ecab6520882a74f8dba38ca4ba96663e72aa8dda9844ecf8f98ecda21dc2e765659b27a919e2d89c7e96668830b982ee7e95f1b3819dd671f9f19a1dc1fe7234ecf3cd8e6e3808b8e27a8aaa2d98dca77aa1a284b8ece3939cf21a79c860c8a875a1fe0060e4687b39ea629a1dc396734870d8e1cc968e16873106841e16a63e73728f368f9686fa0a8ba97b3ca8e2619ecda1add7a794686703a97997f1c9168385aa31a79aa1502cb767f14a7b325940a29ea863047a5f9806d68e203a01a245685f2a180ce359685b3d59095a15db8a671849269568533258d757f3ca622a08e4d4dfcc962af937d7cecb6a7f35db32da9db1250c93e250882e7ce684f06981b679c9fa9811c3821f7a045a12c21a96c59d31fa99d1836c11e390a0d98efc7a63b262d78efa2d5a11c85e2619ea9a10c7f6a0fa0ba245a791a0fc7f6475821a2a083d595dcafa32e4f173c68f162a0a575a0ec7e60e087655f1c07e5f181bd451c7062458ac63cf8e022e28c9638e91467a289f27fc8625a0dc5469f5854d7fcc02e0c79ff1a0cc5468cd854da0bce027d6926d765cd0e2459d95774ddd27e7466b0b48da219a682b2c083c9726c2027264d4b31e8d49947c99a9476827226a0b1a08c9ba351681f4688ea9a06cd0e92c68172d78ba9827c1f20365c630869c6174ec98e8274967351916e45c90c64699d3a259680397f9cc99fac3de4d348fb23e8cb98a3cac2047a28d845e116151637b8de828d9f9cafa7106707060892199ec7821f0522f99e97029c14e0f48b8e0d25accc625a527749d87069fa67e317b81b20a4835aa0064e782e9fa60f55277a01a7ea9f9927652fa4e60ff92e29aa954682b870a52664e79399ed29f85277a01a7ea49da815a00c5ee8e29d2aa00681749c83fe7b592e1a03cafe7d96803a03a801a04cf4a35d680f0a4828a865a80b1658d69a01c3e64fc680340685499ffe38a8658d759fedee675c67af9eb85499f9d39a537a7e60f9a7f916ec1b616e67fb9a393f19a0cb6a913a68224d67f78e28f6e8f6498326089157e0c8ee3439f8292c67f317a8d75135c4d6153677b3d2a44e35d9e7623ca7797b2c1a27b267ef29f9f319fac3fa4d367e74d383fa4e667e35508f3254f652b047a0d982dd85268185166e55f731bc86ee94a4e9f3958dfa0c687ce75b91c647291a64198e9e82d8ea92b6df6e2b69f7120eccc63958b4a238a5ae42c91a220e67df1f2a6ed947ca9e03ba51d6a8caba6a8661f2e3862e189a492364a61d9f6c62e628517745d97099f5c092953675b108841662842cf9d682ce4c767d352294a61e093815e0d78267584aa6e667cf74d8ec99f2c28e01f82899f1c7de33ea0f1920d35e9209351936e4da54e67c35108f2a50d650733ca5059efccfa941c20225e897e2c7a505970e7aa84d64072c087616b8caae0d6a405504c362970536f1989ae14dad4124db85fa4da582b616865260a67bb224a0b194ec49a731dcc694e67b7005802a07160b302c8c4682c608739e87615fec80e5fe5043316a3b9333cfa64104bbf2ee8bbe3335a97202880e25c89151c8da961c899a213d99851c8e0861c867b338e8ec99e9c1529e9664f05484e995fca5a99363431aaa665606cca695f57fb2028976245568f33e89165a3562700f96255b9cb768d056db5b6849a12596e55b6d6da12b97f95fbd6de5fb849e60667af0a1859635b67072c6a19e7b967039c0a7ae13ea7059ebdaae14498099eac03a00781c59e9c07e0715cbf72f844e9e8c08609f679f662a786669679b00880460c1679700b80160c167937e9a0e99dde7766bb678f26c8816247581301fa2166044a2f2d98a2d9e2d7d213e98ed0e3c2ae0e3678713c9a159e0c03a00781b984fc01a84f677f02082f99decc8674d677767884f26ad677330d9ff99dbc62a1898bf600e84e99dacaf22c18ec5143da16143985d385cd0a385a4b19d9e63a16883d5361ce7e3618f1d9d8cf264f0674346683059cecb6a3b5666b026a31a2f6845997dc9d281265a33808f11963ce020e58f11186c61a36565572d88aaa76964eb2ad8ba94f0deea1e0a5a14ded3ca4de93714dad3c24da64e32138a29836cac27595c4325c897632f81ce7108ef924ecb1e2c081ae080893a02282817dfce6e3cd8ed16a8c3220d9569b3a18765506e0da6689aa2140981d504d41a50443eb5a69f7e10083ea4fd63a30a8a5561e883058cfd83e67885026ad631f7099d214f5cabe3808f3e4f560e771aa04d7dfd69a4b983ee4ad5f532af870e1a88e4d707cc1612a9c1d767cb9a55e5d8b8e893e5719cdb63655b47015a33d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee8ab6826870686a91965d5a26a752818246e9839752d51e5249512546950e52d8e567529c3d826c4ee1ee9f1607091ae60e60731c193dd818c4ee4cd956e0c082ce75a87ba6455dab4d1883a4d25627540881654651bb589a7aa9708bdd46bc17206092d919ac0e619a95524d79d6a46b94aa0db84ee55787ba2d49daa55182d236883ae3f791ba8bb5dab5578b5246b836e2d5a1aa72595228d7983a8d483ad46bc182a2b466b55494024d79ef61c1935e5009d6a19a40e703983de46b5baf13485b656685a946bdbae03983924d4949e554a09a1c191ae838a276552949e54e95520ec94c2573a24a54594360ec82d25738dfa1f38b460db85e276a94fe047a07254aa28226381ce842827e3f2a3c576acdfa1f3a50a81389b231ea062205952a8c980de0819da9838d1ae0ec95ce77a82ee0b9928649fa08b178a0e28d251af554949e55391ae806605f17ba02306c82896ebdd6a0399bae4cd94a652a9eab7aa8e562d4a83a7895eab1c194856ebdbae1c19eaa0db8b7e4d68b52395a022466934e0b389e68058da22a3a8a64d091a246d94824418fda7a693460eb890e28360237aa935a3958b520db8b7e3d593560f892a255b934e279a0163688a3a2a3a8a64d091a275e910687788de3319e9e4d25eab1c1935d6ebe0226eb9096a275baf3d58e42a2783e2a2c94ca4bb955650f87ce37ea1aa547956e55082d26eb9506047a52a82295322169f796ebd4ca1f3955694289b231e9eaa54c885a93a9bae2bea05da2ccb5239591ae4b394c686a94b63aa91a246d90c675e9e9aa2d83ba74e94ba55ba52aa2c60234d790964d7955e3d58e4255694420f892f286a9522808811e94aa08a55b88ce54d8c6a7e5898ea2ecc7e5e6602386a952254289b255b95460b490ba2b8a021a2dde5228ea01655b94bda2cd4be52ca8ab0b4a04d74eccc674e689f4d6933a46bcb523a750570f892cd039d1ae415834275a93f6039a89b98d870d7f8cb462799c6e440a5c62379fe1039d05646b9d6a9b940e303892ba03b92d5038c0e60389425a24c3f64ba686b93794d9a07cdca0c064e70b1991d46bd05646b93f652783f64b9a4e698d94c1939e4e65544adb2668ad9939e0ae8dad33253851af46b93da4ff94023959d3e55b93f146bcab646b94a652a8b5239583f64b2a26a77891965259492528898e331a5aea074adb2a78dfa2b651af2ad83420b0956e0c091ae0fd92ee89a9de24659532547955626399124cc87b146bd1ae3959d3e8da83f698d92e18dace5674f94be82b94de0fd93324b8483b26388397dac21a8324adb331885e2b651af557956e5519f6a3689d5246b8ea1415d05675a93520e493f68069552527a0ae96594e189dc7a63d29ba578ee0ae4b350574159e3a89d62bb397890989dd49e4d49552826d4e282ba01b1c194c1761c7ea0c89d868aea01978ed0564fd90f39a39351415d05643c87b21c1935a4cd956e4d383020b3a09a38d991d43ce89e415d0f2a248abaa26866a415956e78e87be89d5e3b3958b522de832278e9486522949a7e6837227991c6440a3822c08b5a0f29492086a36978ede3a52ba86a52f5e3b7e6a0ae47194de4699c3f368a8a5415d4eaa2a94a519ad4aa55794ce53b85fa70f954678e91ae415866970fd4ce52a94ee8d1929e4a683222d5a2ba93987be70f906a468a07ea2be1aa54868ab82b94c9a29cb5274b68a34f7a0ae50050f3a289ef64f693de4ff940237e8e56a298eea32f956e4fca0162a393e643c93fa48293ee9bfdc9621aa6fda29ce562d4a839a28d33a4d693364d793262d48e564b1821a4d2956e4d38da28059d2e2a391a24d09d7a43c920a4d55d4b7529209a1ae01678e8a3aa1a91a1a27c7067539325a26d3de4f8940282b93d989de27674c68934cf93364cea0ae4d7683b4718e1b4698ea91bec33a1fc8e1a1be682b09e8365852c03e85267ff74a82e673b67c7395a5a59ebc4fa1ca666b2d18b4e544634b8d2828d98be7fe06ca7ad7a5e82a7a563530ada35197bd0ce766659b23ba599387c8ee3879f497d5df568c451e326291e1978cf3e9784a0339a8a0183dda9683d5ed72029ed572ac1a272a58fb086a7c5208cc12208563b3479639260ca6a63e480b2028981707ce86a0e468f1a3a6693a2c05e707461b3a28619719cdfe719621709ba215971cb4698b48432ab8841339dfa23368ce6951891674d48638fba5c5200c802218635f2d2a35d314cbd23145f373cb9f35978da9697b5e8b3cf9e8977dca7677d4a031f18a01040c98604062272a5a225558c1425584c7f0378c7d757c41e9785d3f2a49d5d749dcee23546bb74986ba74f640b254a409988c7f63a060ef07fa872988469f1a7a0ed90ec5e68dc60ef1a89d0d806c32a1faa4e523eddb62f744df33784de23e4e1f2e18e1e90e5e3f83ba10e1525e23238a8912f7c32243a9e3d12dcdfa39a905e41a9d7a1b5872a12d8ef9260cbde2fea019203c80a20389813a0ce8278865633728b66) (ReplayFast.packedGroup 6 0x8bbe7b28bb65ab105841e59765574e78f2e4ea652b597a83299964e71078cae9f364d74e98f324e762ef8bb9ba692393a18bbe2ee33d9ba64659681929c02a006812d644db32671864a644648f34f9b8d34dcd366e564274ef8816936641f54a95363ca95318f3c416764a3358f1cb8e907635f79c83d98d6d4360fc93c98d4e5e64bb62ef8bb9ae9565c0865655f673db8b6a3b28ed28cd9f658bec092066c0a22514193064800606647ef1fba2f94efe4d653f53bb54795223ca951503fd3924e3939603f93994edd3be4ed8f2a4ee454f153a7020e4634b04a81322b1a5d55a0d39e4e98f2a4ea56735a0967227f95c95e5c94a5e55eaf3168e4a7ab62ef6e9a0e235b93a189de6c6128848a5ca624b09a9b8d453cb9a5524c2326f954901ecc2201e881e453a71d88ec3ba4ad61bf221884d86ddf766e1617394ba731841c41e71f9895838cd2a6e7609b01f827a0d558072218c99065c196601a1b5065c06a06560632218129801c35a85c445713b8455731cd3a73157675d9a1251bcc6f22a152f74bd956b26f9569454c23a175508f42391523205fe304e82324c35f0b094891286f53033139f094bdd2f626e93014c3c88a2448c1286f52f74c389c64bd5f2319d87516e6c4926e65f134669f957abce2e6305eab3169f093daca8e3da5e97545953a20594fd773d5521f394c13c5c7f633d8f1572cd00a72c5db390993a9752c4ee17c5d0f4e293aa1f1938570fc3227a5530b26c9309629d2a24d080ea4ca57cf4e287ca4ea57331c187f9579cb4a9264e933a4952152fd36644f92a53a4c7ca5354cb332c8e914a0c99a7c851bb2d38b5254750570b18b463f3a3c67f8505362d98d213c98ed3fae26a7c59532547816f2388cc6263816d3f5ce6a5b991c69f748e798d88e5369d4daa1a895f263a5ad239d5124f094bd210c2c627983722d4a07e46891b64418fda7a683ae243a5c50b0d0564f7416f2de910243291c696a895d039c16e0d0884203988e60b08301239c0e6210845e05b991e0b1949a0b0d19a52740e7039845e210816e0d082c1210c8962108f4e5274843225845e05b834203984ee2398f4e21083027928b66369a1a23729da23f4c4ee7128ed66258721369c3420c08b6679284ee8688dca2aa9da2027a106943829e36984ee7128ed6625a005369e08249b484305b845e2104d4b0f793f9239c16e22583423d3a6f1225c8e6225845e05b8342527919a0c0a4e652648e7039816e0d0845e22582c30b0991e9d782c264784ee50d842a72899d5225c0e605b845e225949e05b82c2039845e225834213b954e5548f5a3959d3e54e88e649b8da63529515369de4a9bc928649f84ee467a4a6369808e9439e729a44da717aa52d239c8e675298a5239caaa13b9da288e8a2a545a7725f34897225834223983025268d9f0b19915239c8960d084ee2a888e677894926458d4b773818260e48e70ad8e3674348970d0956e0c088430b0991519ace5674f451b1259975117c16e0d080e613b87ae146845e17fdd4e49b451b73f816d117c4ee75a87b905fc2b684c416f46e866a0399352527816e545a09a11793f60db817e54e82d284c8fca3f48fe275e9d5281394fe0478706530831a1f38dfa0ef8ef60738cbe723952a3319eae552446710a85ca146417f545836e05f954e77a82b684c8fca3f59d7a42fa01a86888120608b4e75b8ae2249445f7c4949d05fcb4e395a5a64689d7a05f93f63a7a01905fe50298d87be7e694c105bd1ba527935219aa0624fd836e22591ba039866a4d4845e81893f6826884254e8b6a5278e7a1c194c2352954a05f816e29f846654a88ee5cc446749e9282119416f04481ae2b1927a4a0836650d809e05b95e505fd53a527928649e927e4a0817e54a846705b943505fc8ee081a48e43f416f10a8dfa1f3831a0b48b46279836e2de8cc63bd91c647291d23f390524198fea0eb866e199a5260ef817e05b8d9e36985fe11980b64448e662399101579ddb254a4d4b3d29e7638ea7f1210c36e5278842225c896538484349f9f2653f8dca2108e7a958a556552952a331899a842916e50d85ca35250ff23ba3ce7904897280a019117d1ba527935219a954e81893f6117953a70f91a275e9e26806445f46ea06203984ee1ee949e4d4866a210a09a467845e7aa93f65538f5a916884213b919e117927e7c994fe5278b7a54a885e1c18e4253094360c68dfa789842a47295e667199ca22590fd826d1ba573a06346e9352527866a7c4c706530a0ae9a394e17aad9d6752c42a50d51bb19a80e646e9d6a13b87ba7c5956e7529f127aa94a57c4c4ee1ee87067c4954254782d2060991697098397c4e66a0db8e563aa8e9e46d8fda52f94b60b4a435752d3360c082ce6455c5b0a9a13546ec66a039a06275a956e13b87ba46e93da4ff93f22d48e568058da270f82d228e8a8e46891b64f99d7a7a68eea2838cbe20491964fe8cc64fba35a716a456046811e89885f27c4a52d46ec4ee)) (q (ReplayFast.packedGroup 6 0x27680c2881a4f6870832a5ee49db5df80ee1c2a481267cdc23b246f70f18d6d1a3c70241043c700d855a00d85720f184ee2769b96267983a6ab813e00d9b9e329856a130a6da6de43c700d85726ab9b9e32989da695839226780361549c9e6e19b96277983a04f856a8568cca458915e424901e13287121c586f63d8868e3c68eca6e8991646383c5276c9de00d899e154857227649df2678036154983a15b988a6e382321798392727a69224f85ea46b92ad276c41a3168c2e15b880e774991a8169ee695da7cd267daae267822209e82725df988a6e38b9a69480ae0509b8e6e7977a25481da3ea90de42089de276963a221888e241a1b66e5499f00d857226785e62819586267c5f200d85722674a07695954a281827a34d4a07695803628182722038272552841a15aa7ba2e6a75e6219b7602483ba83a93f9281da562815a5315c8035561c03615b880e316841a17995868159ee69f3a5763b458338b492dd5d2c15214b9575560c3fa4d554470f983fa4fea5de4d552370fe92a134dcd364ba4a0728192e934dc3fe4e84d3339b9d71281cd324e849ef747a6f100dc0366e9421f02f91a900dc21e00d8a0627b8d353b9e48e6ba4a070878a0635d4d9f021a2e534dd43a34d9ae927bc0360878a0627b8c4e69692363b28dce93949ef27b9439281c0360878a0648da52a33da731281c21e35b49ef8389ae900dc036281a48e27b4a070879ae919fce2e3928356281a34906ec4ee06e4037697821e35d8d9e3b9a6023b28086087a5aa30b907e954a32219f86763258e4a38b870a04b803602f80c67a29b3e2a1a19659ca4d94ede2a678c4ee70879aea12299cd39fc0c68f14d9f0879aea125977d308cb029ab480b89d974a66444471789ca1087c21e6e943c74ed8182560426309896e1087c21e2028d9e3b9991a1118e7e3088c3a10588060288e0260ca6ca7ffa7223db8b8a5de918a72188c21c282820f1926d308c80a3b98d9e39f8c3a646841620180a238098329b29ffe1118c220878dae5119f9d60ccaaa2af9019511d3a230e991a3808b8a9c8918a72188c255282820f1923f0f993f936bcafe36b4e7f308821e24f4447308880a3b9991a367821e17c8e7e2bfa49e11195cd39fce027e7857a3c44d330ff9549111c41698887f6111a58d308c80a3b98d9e0878c2239f8d329794e7f087880a3678ee6308951a34ce6921789c9d308d91a38084163088d325de8c2e765857a39f8f11308d51a4e892ea05d8c2260d4ee7367880a0878eca3739f663db8e3a34ca6925464d9f2028d9e646821e154855e15999bd367c21e154841e2028eca367a7aa39b9fa232b923650e9d3648f8d31367cee63b28dca38e944634c9d9ea15480b367880a10785669784d9f17a8d9e20257bf2c09fb5511e69260c97028024ee775c8b1a9134d9f15785666de9b9e3b98d9e4ea528b0c883d9367d2f20ff9551202c21e202855217b9c9e24f9b8608884164a297be6678e029739b96304a5e2511a692409a262a25870a54493464e49ca236757bf24fa6924ee528b20285ee0879289202c5e608797be15f85521058392573880a4a29a529889a9730b8d61694d6828d4817260e528b4a285515efc5525ef90268988c3685257bf0e495ce3c585524a296828d481725b897be08f98354a2e3423b2421f6e9821e09e9a964a2853660c9a5a3b28e3a34c94394a2c21e09e9a969ee983210580928bf844e3b2991aa10914f1c2926d27bd14e6e3421f6e9a65214d9a969b1807e27b814a15d857e8a1a11a8c080ba915821e4a299be646528b3359d3127bda9699485369b1807e27b991a4a2a842573528b694928927bda9699485369b18cd682689ed9b1e7ba5a7a6c638b8e3a15d857e3b28f1a64667bb9eaa7b2696da5a50e67b37e8857a70c67ab50e94363cb94419b1d69e38b8e3a3b2991a57387f63c48b220f466536a585f1852ceca8528f16573614b5a0870a92083f68d45a976e985ea6a585e633b8cf633e857e070a14a245988a6e3a652091a351994e7fa75c8b6a5c0a0cd6e0d37250d83fe4ae5a976e985e617a899f85281c23589a963218c8e325a5929fe9b8e9e0a7324efa35203a89ca267977e49f952a01fa65283d5a5b50d8f3250f5587646857215a99bd560d58655e8f2a5605a576e58d1a6e75a5349f8f324a45567273956560cd9ce697848e5df4d336e38d326e5577b6e38d266e757735de9b822269771511cd165119b7e6e0983269497729b1a7a9511cd162339a5a9cc8cf25119b8a5e69a5660d8c12015a7b9511d4465dec88a22397799eac056a09675f6e299c612a97759cce7c250f670308d82465e65a5b6969a5d9a4db8e9a49839696d77e1279b955c2cac61c3569f5a79a5a124849e5c25a5b672977a1239a596cfc9ea6cf66c76e097721279a519a4c9126e14553154a87d8bbe2ee6ba652b3b28dce313a4e7939a529979d51e3cc95155d2c48e5d265d70a680118bbdba68bb8d364e8a2ee35d652b94a8ec9) (ReplayFast.packedGroup 6 0x1ef9b2d1a7c8e60038ef21c08f422d48e963458f221da8ab6778869e5514ef32398f220fd8f422ad87027789d9d239c00e6958f224c98f424d78e56239879e1c083924cea5a637e91a275e8eee48287be7da9349239da563d0935e00393262d48f221da933e0dc8ef289a9f164d29daa4d1997a2394ef33d0935e0b08f221c0933e4ce93c24d19d0604c431332f8206561400f3d39a563c8876a003a05a83893824c78f4274f93a9003cf221da800e8158f424ea9f1654d9391003c00e3d0879e0e49a563c8876a0f89dd27c590e688891ba0db8b7e395a7c646891b646c8fda45e83de4d1a1320ad932a9a885ca4d3a26e27990ba4d291064d088de7a7400f6958f221da800e4c7a0564e283123d08ab639783764ea97ce778939257991a23f89d7a0efa7de3bc81ce4e58cbe561400f695913e3d09a56888876a3c89a561ed84ee1ec863a7c583de4d693464cf95e64688fe241a9d7a0035dd30ec93d1695cf4e1c287b23c88b921daa05a86a8f4211793824ea93922d29dd24d99d4e6955dd34ea8e9e774605b3c88b9281693a5838cf222e4a05b3d080e5815cf4e4e960272e0a1da8c488b2737600b0f892b96ebe8726eb804d794cb569835a574e193926959e513f5c3763f55fe72de9fe57eddeca24f55472e480e650093fe55193e17dbd2ee39583921eda7c61c091a24b39d7a482a59a4b756ef4cf9eea4ce56d70db93e13a2ce8a6b24243090a5da5bb4243097824209596d540ed33e1f1933937dcdf640e94cd5b7d6de4bc5c874ff87ce53256df5b792b537de20a37d42c33d09c864ea9f6e4c782c24e08f221da8f4e4e99d3f3959d3e55b93997dbc2c27218f221da8f423d393aa1ec93a62ae87064e19e5247191a65799de24e45e5337e9e5278987be7999365721c2c23c88b921da9aa33d0845d5eed7ba4bc58874d186ba4d04edb82ea7910b0cf563c882c23d08f4e4e9955e5558eda1c290e64ff8feb7c5a26a547953233188e2263933253a8e6a3fa8a3e2909f6d3fadf1646e837239a8fe9439c3de4d64edb0b08f4e4bb977a3d393a66a8988537de1e64f742c37c582c11f2c3f64d542c31f282c1249cae243989251f2cf223d09c861f2870a4d147cb72187ca293c70a4d747cb1da95e64689d7a78987021c9c70a4ce400f7898e560db87ca9f787267948ef21ca8a4e37d83be96091660038ed9774c7064e15c8772183de4e45c870f7876a4ea953757991a275e9e261c09385173c70a4d542c372195363c88f420b085ce257c70a4c945cf1da9aa289a935e4d1934a39595e6331895d0b0cf423d58f2275585ce1e79dd24c994024fa93e24f087060b05dd36a8935e4d192a24cf93c29a7933a8fd934954ddc863d58f221da8f427749f662d4953650093ea39595e646891b675e90c255193e21e7839206087024f78dfa4828eea4fb8cbe081a2de72388de4f989b224855474fa93c21c093dd54dd3321c08b521da869f1a7952253594b6369deea210d1c6469a4991a7c76a1a7a34689a8b523aa91a22108da653b484389a8b520dc884254d954665ec9e665e48432de88422395f674d993924eaa26a5798e564e59db2257c95e4685dd33d08f563c89d56173879e1c09dd1173c39207091ae17385f26075dd30fd9d9f4bc92da4b493c24b35d573d08f221da93664e493aa5798e564689d7a1c093864829eea7e693964e287be7da5c873d593a24fe9aa24d59c863d58f223d0955a747d3323958702531a26a54b951a53983727ba91c65b9956e2395c873d593a23d5a891707ce161f8a2d56dfc4aa6785b771fd81fe694a87206aa0e968bda2e83246fb1be833a1fca765696d0b6469a375695d1c646995e5694c1fe8fc569b1f8969968bc59619c9c1d5d4cb3e75556df1f292d14a5d2965d4825a5b759bf5de92ed667d3a6621c3e24ff57bb0fd935d5ded35a0fd93a5561d58625f57770f893c9597d3964a989924e4558725e8a5a511cafa2ea540702b98193a2da0e14098552fbc05e12a889a2fb8e894afd2be72392c1407e4264ee46f35dc901d1bbc6ee1bc480b20289ae26294f5208c062208518f26489be54a5163047926d437e4d64e843c74ba83c64b94263437825a098515f0aa862527bddce4fd49df27789ed437d8360939775407db8a5dd88926df4fab02184593d8c0c62314f1b4a6927e3b9cf2a4a44dc393092e534dc02a8094ccb00786250d3c8c20228c9a8e4834e3144bfb9a395cd281d99e96449df100a6f1276c322573480b53f898654a46f7202a27668b43c73cc92ed00ddba60f18ee600d83c68bb86f655289da27785a23188e022e2859e9638f121c289822c893560f69405277d9be1fd923d276c3c68bb86f6552991a3b2a242372953e52882d200d8cd627686be64549db597858651146f70f186f635d499f03095961c184851bdc6f60f18036267858a153499f1bd8cf61bd803616283c6597a7d658f809232380361bd8c621068ce25a38cfa27c8bfa267a732325a3ce77593be))) (q (q (ReplayFast.packedGroup 6 0x4e7800e1ae954a19c991a29394e21e783923ba87025304eeb9f191a275e8e567e6920a1ef9f6a54a4a4f00386ba19c991a1c487b6003a6f298d81fe17894c24f0a02254546bb1ae93a61c2a1c51aec7021ae472719c93aa0fe935d1aec70a19c86ba003991a49b87261c28a4e56093a1293ce562cd876a293a49a4689d7a4e1920a3ba938aa1293953bac76a2cda49a46d91364689d7a395920a2cd9d824c7938e4e58a9a718a1264e44a4f1c28a4e0fe9339293ce562cd8dfa29383929f183fe46891b675e91364828eea76083fa4d28cbe4d0a8764a84a4f1e7a3a51c9d14a47546bb1ae800e45346bb003867264686ba42985cd1aec76a2938e5e1c48b361c99d0e4e19f9a37e91c6474a17646991364e3a07e4e486ba51ad39a88389d2774472751a83fa1c9546b3978b3637e9eea1f183fa4f091d285d913651a8a8a49d870a621546b2cda1761c28eab4d18eaa4d04a4f4ea83fa29351d74d7a68e53b514b0fe93a9429c3fa4e84f132a7a30519cc70a19c4ea763b9afe27f9b1d259e44248948a32a2a1f51bece029fb8dbea2246a30f993e11a6c41e807914919cc00e49b86fa5ee800e1a894364d4928649f954e380876a22894e21e7a2b698687e677183924e7954a3c88cbe1728b523a994fe475867254a92e683289aa073896519ccabe3809dc60e087e63a18b8a7988e1607f8d0229a98c2764a88a324869a19c876613885668d781164484ea750d8a9e03b8c7a42991d654a48a300386a24d48e023a98f3e2288f129b9800e50d94fe03b8f3e1c494c20c58d4b00394fe54e939e35282c69b395153a9c71200386a21eda6f2003946a3a9553777081ee2bea3e551ad28649f87f61788eda0459b753a9d39e55294c24d494360c58e0253fa6f231e80ee4a191d61fd85e207f952a2669ea20b183d20f5953a2c08a6283b4e1b4d68b364d5a48a17287c25d49b2e92a93463a992a11a8c00e1a88e1a49ba6ea9224e1b0038e1a437e6ea49b4f133259f51386c6a200390dd1a8c00e1a8926d228cf3e3808dda2aaa8964f59ef219c9da91a8c6a22288e1a4cf4ea73a99341386ce0277187e668b48a31a895367478b362a686a23809d561e787e6771839232f83fa4e8937222884022e792a6268a0ca0809395228c5ca44c917a1008d464a989c626e89a24e39db24e446a31a888a29ba9355228c6a24c7935a38088a2386934d3aac3fe2e792a22688ea777f9349386c76a3978b36475934a268a20e34dce1a44a48a30dc935a3978b361da8dda2aa9ef29859dba4d18afa3aa87c24688a322a5940a4d0934a0ff9dc24a846a31c487b634d8e021da8a9a7478b361a88f3e7d48f120fe93864e693724e3831603b84024a9a5064e58996864885e44a912e46990863f08ea651a88a13c4cdda2aa8e4d1a8cf120fe93a24dc876a2a687c24e4939a38086721a89c2e7675dd34a989a276cddfe4e55d9f48491d61fd9396268a20e100912e4a9908606ca51e4e39e867658dae3c74f132a6876a7bca6160fe93a21f0939134dce0231c8d363c4933e4d691fa4ca879e8ada61a7718b360e4935638c85ca897a25a4d08c9276555378ad9d553c4cd363808e427d69d5534dc7121ed8e021da8e4a1a69ef219c86a23909db6767935a48091fa7a2935654d934e2a287c24d187f69888f1230a8b2234d55374ca8e423928b8a27aa61628a9eae691953576ae61628a880621380227a25d9f3908e021fd8f122c884020fe83d207f92a5755c3fa4e250df0fe90dd74fc34a7768b9d747c3fa4e9523727792364a95c6b27289be53c5b2f2cda066268a0496a8c00e4e75a578b8952965ec00e57357bb003926d5d4cb3697da065579c18226388e297a4deb2d88de9551c3f64cd55376859a8e12397ad4f4cb4e0609f5e84c51c33978372441491b43b90f642f8fde2468ae60eb519f0fd934144fcf265794feb2a397513bcc2b677a82cd003c00e97c4e7f20582c69719c6a84c43770dd9389352c7b617ba38a406a62d34de84ea034d133c993a925addb24e848e75489eea52d469f39a87290c4cd1216d42c337e8969049c2e28a9400f00381263d58f4e555412700382c23d58b921da8f220038f4203981265568ab60c493560fd92ea7789d1d0c4cf422e4876a3c8870a03941270038f222e4876a3d082c204980e50b0cf564e841273d581260038d49049cf56173800f049a0563d381260c4800e0b08f423c88fea55743130499a563d399bd0b0cf4e4ff41273a5800e69582c23c8876a0c49212486931e4d98f424ea88e61a793821ec866a4e681264e49f5620e93961c38e0a0cea2d9049cb562ad91c227a83822e0919e92e9f1a34d8e7e04948e77c59f651a7c3120039f1675543133c88b921da9aa20038f221a7879e0e488e63d08ab677893321c08b524f794024fa8e569f18dfa06091a27fb9d7a4fb83123ba48e71a7879e0e488e62d48e966958f221c083f64f492ce0e08f425ee8e569f19f6e37e91a246b92da75e9fee7e692de) (ReplayFast.packedGroup 6 0x337a7cd1f0ca321f040a7029a8993b9c3921eb87860c34a3b1ec830e9f4878e210c77253a469f17b81b236ba779029c3fa02945f33b9929905fcf2e54840a72e480a605f85f2051830e3c8a61a4cf8782946935917ccb9240ea59e92040a717c83fa1c08842373817e9678b3a47e92024d590a60ff869e76092a228d8a3a2a293424d38b6686180a67c087be46d935e7de85e24d2a2f254d50a74499d7a5bb935e3cda519210c3fa4d6933e1c088429ba8782429935d210c7024d6935647e817e2e4923617881fe210935e9f2a841210d33a4cfa76280893451a7dd821a7417f05fa6ea17c83fa05f81464d788424d691473d2a241210c1462e483924cf877a0c38b3a48da636210503b4d58f2e4d74e1b1e48e1905fc17e17ccb924cc923505fc5f20e491460fe93560518b924cf877a0c383724ce8b3a7b48dce4d7903a39a96ee37e91c6474a1763f391361a78a8a4d39dea05fa18546dce6e3cd8ef9451c3fa98da56d386c77a53a45f387183920518b9242a879245185c217c91b60fe8e1946dde622a080363d6a4b2159a579386c7922ce8b724d5932a4cfa2ca0dc8e5e386a4aa46d8a322a29342430910a4d388de376a27a86195e64d251470fe8392051935a4d5932a1e485ca6ba50ab0c387920e4509f2d491c1415c98e9b050172239f093f1ca8e7ac430b0c29d713efd7fa83e423f08f94053a3c22255949df08889dd117c14611744df3a384dd3eecabe92f4a770519e45183c146183498329d89813bfc14680d4efb0519e111b0c1461b047bb05187b91ebc1461eb47b305187b13bbce7271944b71f184b53aacc864514e7f18e9369250cbd6746480f927894111ec80e11e430b0c2922d369c9f67fc4cab127a0b12b2c14672f4a9f2d9a43d20ecf2620e493b5b697ed200c49e6d147ab127997d1e8c78276b446f126846d1e7c21a2459fa51cad7fa9f29f0119ccf32a08430f3c88035051c146003830e4e7460323ba0c2790837e0de893a01341471c2800e19c926e7b4870a051830e003870249ba6f24d486720c3800e530831655487a253887c60dc87aa0e4927e4a1876a2b2951617a81fe1e784b653f8fca39fa1327ad9539051c70a003830e55295521c094c249ba6f2003830e4d481462a79539051c00e0c386721e894e21ea839207f8e6a2de83721da89e62d182c6051951639fa13253f8fca12cd10650288de8ed41471da86721ea83921e8830e00394e21f18dfa2d182c636984b239a8b7a0dc8b6a05194fe718952a3318efa41591c512cce6a0dc8d2a3be91c63f39e2a9eb83ad051c9061da800e19c830e1e894e20b18a922d189e60c58dfa1f18e6a2de837249e9e2e50d860203b8c7a0d28fba3ef8fc641a910643e9c6e405872a32a8146200a42230784b1369c2c62d189e639a8b7a0dc9eea4718fce71b910284c83ae97188de545816a2049b352a7c6721ea87a22a74acb3738f4a2b24d4b3cb94012b2cb6a72a9e762c88dae39c81ae4569e72820a8111c9cafa2c68ec51adc5ea2e1a45a8f8a2e20818a662be8b1a0a2a7ca906430f003914e003830e1c292350c3c6720c3a6361c99e821c293864ea8dfa4c7831619c931e2a685ea1ea87a23d2879e4dc86b64e380ee4e589962b28a9e4e64acb27990aa31c8d751c9c30e4e8870a19c830e1e8931e2a6a6364e1938a7b493aa7438f2e39a8dfa3bb91d244da1264e487264e3a4ca51a472739a8f2e2a68ada76093962b29c9a2169fe50c3c70a0fe86720c39ed24d7430f0fe8672003923698d933a37e87a24cf8e6a0dc81fe2ce87aa2dc8dce1c9935617a879e1ad93424d28a960c38a9f7959de90c3d3422178f4a4d389e61ed83ca298830e2a0910e3da8e4e237a6824d147b72c0a0011e7c5ea3d2a8511c9c6724ce8dfa1e8933e39a903a0dc8b3a1ea83921da8f2e85d96ee47191d23f391361a78a8a4d39dea05f98851a7e1263aa467319c800e553870a87e86731a786720038726554469f1c287261a79aa11aec5ea487a3951ade3e2081a29a9f2887a04b469f003869e1c9a6f11a7c00e49b800e1c9a36a00387264d48702530879e1ae87120dc87c61ed85ee2a787121ed83722d48672003876a3668dda1ada4da0b1a42243890f641a8fde1a78efe0eb4a9f1ae87121ed85ee00394c21f193520c58f2219c876a9cc81fe81784b6545909e3eea85200394fe2a780ee352834a2aa82b628a9dba2048afa8f29a551e7d5821c9879e0038b521da870236994c1560c726003a6f213b87b600391d74cc926d3bada5a44a47271c297ba1c291d61c287263ba93324e24eeb1c983fa4cc933d1c9c70a003926e1c98eea475c00e48d514b17b81aa4874eeb1c08f2a9c58e5e1c48b361ae86721da90a62a683fa743938637e9eea78291d244d8eea4e381fe914a05e4e5898a4e450a73ca87122cd884321096ed3bae19226b93964e482028174a4f1439b211aec00e1ae954e19c800e1ae95521c28a4e5ee479f00383921e794e1293c70a1ae800e)) (q (ReplayFast.packedGroup 5 0x2904a4b1788a4a2fcc90e2e487127b48a39292cb9217887122438a3a0298dc21c1a6960de8b222c0832243a8ac62718f222e38ec685990a678c8a4384d9a51271c7121eba42a0c345e324389c61788a420ff92ca4b3a0ae6ef92f116ec14616e49c702985e22718a4a1c2832285e811e74a90eaa238c968e1a7fe2339c7649392464f5a0ae4a64a4b02989c61789d2a1c29039271c0a617889c61c2a7be0c88b8e29280a67b585e1292c0322fc924e491888282b9b3e3809299271ca4224389c61dc80a6178a7be24588a21c48ac629291b649d80a62b185e29ef89161c4a2ba48b90a6319924a7b094b2541a0ae7639509492d4b6547a0ae7639521429d0a62f7522f4979ec249951b70ad82d242992722f74a4b029a7be9f892761eb82d2292903b9e69ed5292cac624583222e390a664783665728bde38a8bf250449c702985e2243a7be2908b3a521948e525a1924499d7a7baa6aa52a45e317889c6292890e0e580a60c88e020ff91e64ae87f6a1083d63c7a58e046964602685a215f8fcf3909121292e45e2438a4202987122ce8b920ffa56a4ba92ce4b585fa2a59d8244b90862928c663f38f366d84fcf1dca45e1c487b26cc4a4b2b183220d980de4ae8c7a7aea83e4b749c7178890e2718a431c180a5271cb920ffa56a78e92f1155e116155490f1c280a5239c04e73ba09d178c5e29aa80a5178c0a6178929a493a0ae49e45e348b80a60c890ea1c48b8e2ce8b922b1870a1c1924a49487729a58b022c58b1e0dea61e78c8bde46d88e682b85fa510890e00d976e67087ae12885e26b9490f38a8e422a18c6a5c999b6657849e5c148e72ce80a61c287069a5837a2c7924a0c890ea78c8b1649487722b18b8e53394c650588e652c903a770890e52e8e3a3908c928919f3a23894b5243cb8e75994ba89188de23894b6235a6b62338a6621b837a20b9f49239d4ce39a80a60dc8b3a2dc8a9676089c631e912644a912e75e8fce421a5029a587be2c08b162c8837a85da6ee2f78a4a29094ba0ad889e44086020eb890e239525352194a252a9eea37e87c639a91d285d91365239252525929f080a6bd494e24626888e288394929329499492d2524a7a0ae492522f02987122e487b248b80369aa8f5949ec70a491522f1e08772480c70a52951c36c997b21289a19236c32223651b71af8f6e026a139429c3222e3837a76d83ca18a82022fa8d8e36948db0f2a29e236503b381946d029cb92029923533accea) (ReplayFast.packedGroup 4 0x49692d25398ac61c2a696522837a3b98bde0c1914a245460329080a62b1890e22885e20c8925a4b494de52287060b4a69652b8b022c58b220de8bde0c1a1361ae929e18094d27b094d51aecdfa0de8b1e2a2925a5368d62534a5fe535a2f6449a5021ae9d7a1efa86a3bd4d637b0a44e5354a439a380a5228c3fe22880a69a385e20299ed64b44a3b26ba18d228c90e2e48f5a17880a69a387b253a948a1e38035178c0a6228924e2e48712178870a49185fa28e8f222908dca2d98ec62c883fe9a591e5290d24610892729e682d264148a302988a22e485e23c887121c28a3a201cb660c89dea372a1a23b188062c8a8820f248a30ff8b9217887122438a3a3c880a629088a22fccac63398e029518eaa3934a4b989a1eea1148a32e485e2271890e2908f2202988a2325870617b92f24b292ce41b8cbe35845ef17ba851228cb9217889c61c4890e28e8a423c883720298b3a2dc88a224592e24bc92ca4b589e639a87720b487064b39ede41c90767548fda4429ec681383ae23788124b6816a6cd49172b183222e385ee9ef8706245a6964298b022c58b220de835a3b1a13638e8e22a17827d290c5e22fc80a62928b92178890e2718dc274a811e9a5837a))))) (q (ReplayFast.packedGroup 3 0x3caa015029c3fe029a68e0de81361789ed253b437b02981360c885e20de9e0e04d929a228437b4b4a6aa53b413702985e204d85f20de8f22a1e9256201437b0ff8b9202985e204d8f2e17ca68e495837917cc1363b785f222841c313b81c104dca420ff85e24958ede228925a02983222ce92d2180890e43aa1a277a82e60bba2369a58f6ea20804e78c8b1e04d94da21ea32a23641373b7832243a87069a58b2252b8dfa495925a88d87be77a82e678c82ee013941e27a8ac624588e67b58136167856a9378e2a47049173b794d22a78a96265a4de75f46bb8ef83910decf22) (ReplayFast.packedGroup 0 0x37b00ba73d04dca8a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9295900658642953),(3,115389),(4,7154040715702963204),(13,34418554940),(30,2021312224493325861),(41,41730589),(51,32130567823),(56,26881307145),(57,8949217221441565),(63,3826314510307741724),(64,2201632750865519133),(73,12462156493459),(76,26883465353),(77,4477018231302685),(81,96949),(86,12942929370763),(88,27295045803),(89,7224499296082059),(91,605636479794780565183002),(95,8950866627576396),(100,9434640312967181),(101,923707849044886042637),(102,7754676507580549),(110,9914565593133),(112,27418237485),(114,12186470390404),(116,4292430595993910801),(123,27835835019),(131,7296518382493316),(135,8670640303837831),(143,3911039375384073),(144,12113723592721),(152,12938087790609),(172,12252775786643),(176,605636479793885997703694),(179,28494031381),(181,4973807084423358980),(182,4974933056136686084),(183,4370911592200213),(186,3843905110712587398),(192,28501422229),(194,4620604253796661410),(195,30114120252),(196,2347068200328217318542),(204,12599998100115),(207,6838365632402564),(211,2217814681016895608969),(213,20304695940),(221,24972638235),(222,26882154633),(227,12805889144458),(228,88108),(229,66975412),(239,10066995192540174),(241,8882984543388176),(242,21381065870),(243,25543128214),(244,25543128206),(245,25543126158),(246,13078081645710),(250,30106267792),(269,20075359784997),(270,10280715587439108),(271,923275503066725489162),(272,24336730668),(273,23799868049),(275,24204364420),(276,30648916133),(277,30644963373),(278,30648912516),(279,8949835696732189),(281,5408299517184594444),(282,20210784423430),(283,3947878653644303),(284,10351222039006729),(285,20217230544390),(286,2198591731346216393860),(287,15899345904790),(288,15896651830404),(289,30917873286),(300,511811785499632434225550498330),(301,1951963233420784617403414),(302,20486200251914),(303,20492646373419),(304,20492642702858),(305,10492234943190538),(306,20492646372874),(309,16174356191884),(310,605380804738976608546262148),(311,16592989419181),(314,16105367230090),(323,9018488072987181),(326,2364179410627099641865),(336,12942929381004),(339,25279157388),(340,25277581452),(341,3681564075777663108),(366,14111832365701),(371,32259760152),(379,17624585296529),(383,30113885848),(385,10774259140945426),(386,21053289293333),(387,13081847360170),(390,16937804199605),(391,32812922551),(393,12806297577106),(394,16655125670067),(395,16654588274322),(396,16655125145234),(397,16655125669522),(410,2310320025827830297),(412,6633704478090762800),(415,8213242644075140),(416,13012050987653),(417,16861685962389),(418,32932980379),(419,31320264335),(421,32931145365),(422,1792762938340823075972),(423,4566136370148754577),(424,12803054531613),(428,25412323989),(429,32400824465),(430,17626207188524),(431,64309909),(432,16791892478100),(443,7825802248416935),(444,8176268610671164),(445,3392910798750775337),(446,17554117323426),(453,13081980261435),(455,6626366312700430),(456,12942928594989),(457,34426185931),(458,6697147109810830),(464,4006951489216804523),(465,17618529484877),(468,13081982624938),(469,529828845200978394488836),(486,19352796688),(487,11153934196356),(488,2310249035110557708),(490,3699930586947593),(491,49640620),(492,66157242),(493,34426185883),(494,66157228),(496,2255782324680816699),(498,16513104886289),(501,25146769041),(502,34288006839),(507,34426707127),(512,3699312110344713),(514,15420864111181),(515,4367591990727361676),(518,5984763092229461065),(519,11406618723912196),(520,22279225379337),(521,22276404709925),(526,4060742680068791885),(528,8879260248074781),(529,4620602260527876796),(530,14595962014340),(531,15695473642116),(532,15696547383940),(533,15696548432516),(536,605413898233909788423824521),(544,15833181032070),(549,4584536069885687837),(554,1876493624525727752),(563,31191304328),(570,15691842144905),(574,1995749427243638925457),(576,1182495317449808838210698),(578,2310249451334429213),(582,1611176964751698051737612),(583,22825623914508),(585,1569821548542651303762444),(586,9018486444810797),(590,4185544329946747404),(591,53840012),(592,2310246912508688699562),(594,199467),(597,7516304312079519258),(598,15145852557969),(599,24334842904),(600,11757088458443790),(601,42810465),(602,17487013404188),(603,203559),(604,31998186694),(605,27836124302),(606,31998186638),(607,31998184590),(608,60378775),(615,15827937337481),(625,15416282084893),(629,14521590422153),(630,30104956560),(631,58798097),(635,8952248142446655),(640,2310315555570870810),(641,17555875549858),(642,11970670340647444),(643,11970670339852308),(646,32935873173),(647,34017225417),(648,15146924716692),(649,17418832654996),(650,16796599290004),(651,17418832677012),(654,12393711870974537),(657,4370911999584277),(658,2365530909776874344980),(659,9019315931119661),(660,7642263195390348310),(669,34022730421),(670,8918446090039953),(681,16797136153241),(690,6661964081472142),(691,8670639898833543),(694,1182883749597433589273),(699,4511584128113225),(715,13378874284209693),(743,12393708111573072),(745,34418831565),(746,59095256),(747,34020377304),(748,67224284),(749,67224265),(751,25166390020686),(753,25168269336142),(754,20487408211466),(755,7011619336587609122),(763,1894364806262034950),(764,2365785831287284647065),(766,30113870480),(776,53840027),(788,4205497726623100036),(791,16451656322694),(793,12806297577109),(794,52260007),(799,8174203790447113),(810,1034912703361480397316),(812,8954181570884779),(818,12806297577093),(819,156431),(820,32405283486),(821,34426157211),(825,17557488001698),(826,2365749380143183919266),(836,17472094003740),(844,17626477992636),(845,12428896249624636),(850,8947705531646494),(851,6633810030397250089),(865,17556413734078),(869,17212950832818),(871,32930613897),(873,2273100658525167760019),(875,65903244),(876,2292234433139597329),(890,15765402380948),(893,17479759379519),(899,4620674625356528802),(900,11971289486223892),(901,66965179),(902,17342288648733),(903,160640589042863799521590318281878),(916,24199113351),(927,4041782087497573928),(928,9024753373904034),(930,8385584916651053),(931,7895344994361873),(932,8950874268270111),(935,2310320026766043679),(936,26130613856316),(937,8598479468276272),(939,66976443),(946,34426185916),(947,34291952287),(950,13357122403972),(953,7894104289864221),(954,6363594874166741052),(955,66447026),(956,33996958229),(957,13449243307596862),(958,17626208774837),(959,34426178229),(962,12528176622621),(963,17626476174523),(964,9856646216166420),(965,17626474823310),(966,17488628762241),(967,17557085609150),(983,7009925527627107332),(984,8177644760797831),(985,7081983121665035268),(986,1625929723878000857622),(987,51734693),(988,7298155903778819076),(989,49629837),(990,1182631125187496285254),(992,203529),(993,207625),(996,201485),(998,207629),(1001,207631),(1002,30648912521),(1004,203541),(1005,32805062804),(1006,60658372),(1007,7294318957894788),(1008,215833),(1009,5912705703410438726),(1011,9054500577939497),(1012,2337916392065358435373),(1013,1182883431013940491807),(1014,219933),(1015,221981),(1016,211743),(1018,2996110820120584),(1020,10316724191645712),(1021,203557),(1022,7297240422642094598),(1024,5316783586016496644),(1025,7225763712521),(1026,199463),(1029,1804294530492797961),(1030,28506688165),(1031,2347284021680812393029),(1033,30646815369),(1040,31320526479),(1041,17414668774036),(1044,6204153849207316),(1045,7444458927821200973),(1047,211767),(1048,4472477100292630),(1049,215863),(1050,211771),(1051,4475982331013661),(1055,31317904009),(1056,208751),(1057,215881),(1059,529875341137308366412297),(1060,203589),(1061,67224217),(1062,208709),(1063,7444351101583259165),(1066,7894241728854557),(1067,7732335187937758230),(1069,213837),(1070,1182847720801220989469),(1071,217933),(1072,219981),(1073,211791),(1075,217935),(1076,17418430019746),(1079,34288812184),(1081,17337741753885),(1082,21380014731),(1084,15418303234072),(1086,7444104811786046486),(1087,605503771077880293263745668),(1088,7516303143849202714),(1089,7444245549811274778),(1090,7732475925962986522),(1091,295536007888346133676176406),(1092,276136600307031751799606276),(1093,199535),(1094,208745),(1095,39487557129),(1096,8174891275718697),(1101,220001),(1102,16105368540813),(1103,13378805574179388),(1104,7155734524663464994),(1105,34020358325),(1106,16588417081989),(1107,58813086),(1108,5480321169726905865),(1109,1034822491254899875849),(1110,2337917169771341776034),(1111,12806297577111),(1112,15420182045321),(1113,20493313791503),(1114,1579303246984036436975174),(1117,1736990112678251876900),(1118,217969),(1119,11793097599259660),(1120,189261),(1122,16524813650120),(1123,15420832913937),(1124,1984826306456751172),(1125,123617),(1126,67224277),(1127,13764315331089),(1129,213885),(1130,4439367835568378503),(1131,14038112418317),(1134,33876392477),(1135,8670227180917398),(1141,30113869969),(1142,25549422222),(1143,4477020381945421),(1144,2310319823034555981),(1148,30115970192),(1152,33863039028),(1153,51196048),(1154,6886012574027259447),(1159,13836275226757),(1164,9018903614259245),(1165,30104690785),(1167,16513910227485),(1168,12185801661065),(1176,15698293527684),(1179,58801304),(1181,28479629341),(1184,11759356201177614),(1186,13078081647246),(1189,12113454063633),(1191,14251951205521),(1199,4292503163491078160),(1201,49102478),(1213,8458294955917905),(1214,8458432946446417),(1216,16524813635749),(1218,2069715347879191941648),(1219,1894366523040995850),(1222,5916930096207273545),(1224,7258857692533897),(1227,156425),(1228,49102481),(1240,15420865159720),(1243,2253715536025596480021),(1246,58801192),(1247,32400839364),(1261,917783781660757141558409),(1262,8954177937015372),(1263,8954177935966792),(1264,2310320024753827357),(1265,30106210333),(1268,739259479406362768404),(1269,34289607369),(1284,2273100658112838574729),(1286,12117487982637),(1288,6626779710703756),(1297,59093195),(1298,1035018993425958576143),(1299,20218437193225),(1302,29582269068),(1303,11687544483519044),(1304,17608992932429),(1305,25145982616),(1308,24603604110),(1309,13558175830662),(1310,28628559496),(1311,25543124622),(1312,34418825929),(1327,21246320668),(1361,12389920553489),(1368,1838984329988415503),(1370,8458294943588881),(1371,115413),(1373,11841933744778),(1375,17347426433565),(1377,32002907790),(1379,8177296181584425),(1380,8178122433302569),(1381,11498338459785),(1382,32125832838),(1383,27777713854480),(1384,153353),(1392,20493317462059),(1395,58801296),(1398,30646815373),(1400,15413572024856),(1404,30106204177),(1405,16795923720277),(1406,15349994059437),(1413,4023837646518253609),(1414,31317904013),(1417,8458294947523141),(1420,1034856863838970322959),(1422,12885122160547343),(1423,114357),(1425,13833189533829),(1430,6204222970599560),(1431,14183630414364),(1432,16797529622581),(1433,9021723539210290),(1435,33855423007),(1436,4402950633113561660),(1440,17488628744732),(1441,17205151221402),(1443,16662522611874),(1446,17548612031642),(1447,4185966545633048617),(1457,17479216168488),(1461,12803044293147),(1463,8949633577418256),(1465,14680278366460442),(1470,8176257323014729),(1472,17626203261628),(1474,56978612),(1476,3970782160589230726),(1480,17416687291012),(1481,4185614698131509797),(1484,17480431516825),(1490,22994559117),(1493,99985),(1497,12991844585877581),(1500,4186249528665739836),(1501,21216901649),(1502,33862776849),(1504,2365369207839256508457),(1507,2364612322455541808169),(1509,7017952859361398823),(1517,2365586928871181183017),(1518,49626264),(1519,53819020),(1520,1737170328962028556829),(1521,14045654620809),(1523,17479728119324),(1526,58814110),(1532,7895482428858897),(1534,99982),(1536,17622434922126),(1537,16524007557193),(1540,6062658566560393),(1541,12806027040421),(1542,2002452160196910598),(1546,8597237660920332),(1548,8387987414490128),(1555,9016838268690449),(1566,3405734601143537138700),(1573,17273598334602),(1576,8597929985124405),(1577,13764334202889),(1582,31977693745),(1584,4439649723683007655),(1591,8034567987220133),(1598,32400832159),(1602,16040144767620),(1604,3392981027893835829),(1606,17488632987777),(1622,27425327757),(1624,31320001173),(1627,32808217284),(1630,49626256),(1639,33864349713),(1642,11704359493677),(1647,33862787196),(1652,48053914),(1677,3537442621590114876),(1679,4617889892538796553),(1680,27029768328),(1681,31326309001),(1693,1894190602793263113),(1701,17624595024549),(1704,49594396),(1718,27029213255),(1720,7755226541011593),(1725,3898195767496872068),(1726,3537020409259266608),(1733,9023165829276271),(1741,17413595302028),(1743,16934843550870),(1744,3699789372880132742),(1759,6696314800198153),(1760,58794024),(1766,2365369205355131981349),(1771,917894823188599894772868),(1774,4620075867450696254),(1775,66970292),(1795,1035020967604187580937),(1799,8988395264630957),(1800,16654588274325),(1801,8811378329066123),(1802,16386423317052),(1803,34289608370),(1804,66976446),(1805,15349722466349),(1806,16040145817797),(1807,17622426792590),(1808,501451035869788665234076694),(1809,29582269124),(1810,17418834507963),(1811,34426707131),(1812,15489718391438),(1813,32400839327),(1814,14592735259277),(1815,17411578092186),(1818,14045642269201),(1819,213845),(1820,181077),(1821,32936921749),(1822,1182883430601354148919),(1823,8847113526539938),(1824,1088250721305268557792410),(1825,8878989950908479),(1826,12186336434820),(1827,31998186126),(1828,63292124),(1829,59095241),(1830,14252498304657),(1831,51730597),(1832,45173397),(1833,166669),(1834,29581714059),(1835,27432946341),(1836,10387092935823376),(1837,8174891275690025),(1838,64313509),(1840,4439367835572841607),(1841,1894365150268104719),(1842,6838640511356036),(1843,8142874722520726),(1844,17626477194911),(1845,1163919969537734050679446),(1846,16862759955090),(1847,8670639898856598),(1848,4829585862192536068),(1849,2309849960698873192589),(1850,22280832846357),(1852,15695473642133),(1853,12389946041485),(1854,12393570708109),(1855,47802393),(1856,2309849960702234670221),(1857,59087561),(1858,2051487104609012240022),(1859,17479759330844),(1860,32932193941),(1861,11842739051140),(1864,14041897835146),(1865,2143720505839333216388),(1866,13833995626641),(1867,6849983777411741756),(1868,25543128217),(1869,8918513877615778),(1870,11760322838567438),(1871,605359237321278036125704),(1872,12003921557465096),(1873,34426176216),(1874,32258727981),(1875,49114783),(1877,24989955097),(1878,34279888014),(1879,13354571472516),(1880,64317079),(1881,15971963998856),(1882,129761),(1883,13449243308617247),(1884,17626208770748),(1885,17626196965563),(1886,211839),(1887,605636407631978352910398),(1888,12393710260369481),(1889,7507627437801113),(1890,26885014088),(1892,8636282440346274),(1893,17556010027170),(1894,11759150178277958),(1896,26488166565),(1897,16797136956100),(1901,23932512403),(1902,16797136956052),(1903,16796599294612),(1904,14252096437905),(1906,10281058111080964),(1907,8952248126176799),(1909,17005177570466),(1911,4512334934207001),(1912,59093197),(1913,11758256690334734),(1914,66431636),(1915,31320004773),(1916,11759150178275854),(1917,2309813013807095421572),(1918,16524007018663),(1920,16863704746628),(1921,34013014681),(1923,34274623126),(1925,196431),(1926,8989020060222626),(1927,7444104398663094806),(1928,22962928652814),(1929,13449243309403679),(1930,213819),(1932,3500503712831706249),(1933,16796194517652),(1935,3970782157373527173),(1938,24199113355),(1939,9356202758673),(1940,30254918297),(1942,17419645328060),(1943,4439367835576782486),(1944,49102486),(1945,25550470809),(1946,34020383920),(1947,34274623129),(1948,6836922120737924),(1949,17626208790733),(1950,31319214733),(1951,17624998465240),(1953,30789702284),(1954,4602273197143450786),(1955,11839114384521),(1956,17626202193561),(1957,7895895309860933),(1958,219989),(1960,960674628298933282824),(1961,7613663332870280),(1962,16523999661733),(1963,16041489558695),(1967,34418833624),(1968,4510276845343252),(1969,11969020535539732),(1970,3699788614818142854),(1971,2996110820121608),(1972,66976415),(1973,16583178924689),(1974,174925),(1975,11056628142729757),(1976,34021144731),(1977,8918925657080994),(1978,26268053304887),(1979,66437833),(1981,30248091289),(1982,2038623142391593497),(1983,8988395661241998),(1984,6838846670840452),(1985,48053775),(1987,67224280),(1988,17622438611621),(1989,115405),(1991,14595962014345),(1992,6697975104754853),(1993,7508385767961233),(1994,32932973188),(1995,27836125838),(1996,13081841052814),(1997,3529349403374287360567),(1999,11839786261130),(2000,53809797),(2001,13449243309436014),(2003,34426682555),(2008,17557083483807),(2012,4006810752267677351),(2013,16039071025805),(2014,1182883608859946290238),(2015,34291955900),(2016,17551303472782),(2017,17557487977634),(2018,8918234965551752),(2019,11759152459979334),(2020,181071),(2021,28507736741),(2023,34426713326),(2024,66976494),(2026,1792762621682012202116),(2027,22967089928777),(2028,16864778488461),(2029,3699861184733323910),(2030,14595962014349),(2031,33191962760),(2032,33618519730),(2033,7259132839403140),(2034,16793897839184),(2035,34423820439),(2036,31998186697),(2037,17004905992840),(2038,17556546616507),(2039,11839114910340),(2040,3699934615313933),(2042,4402138085548386845),(2045,11687544482969100),(2046,15692245060237),(2047,4620674075600714914),(2049,26882675334),(2050,19337854493),(2051,32400841375),(2052,276136600307667688697119748),(2053,2310320026237037085),(2054,30104928310),(2057,4439473181720914057),(2058,16590437715140),(2059,4620282292405036565),(2060,17626476176062),(2062,1035018993425958576138),(2063,4472477100292633),(2064,2236207379969595496098),(2065,17205151226527),(2067,23376050819604),(2068,7516303143851037722),(2071,16588953952910),(2072,9914027673673),(2074,8213862748890262),(2075,21388970456631),(2076,21246536734),(2077,16860476164740),(2078,32928516757),(2079,13378874284210235),(2080,6238580965450381),(2081,8914590545564826),(2082,3500891360339763844),(2083,67224269),(2084,8914728121099418),(2085,17411578094765),(2086,23796193929),(2088,11759152459979278),(2089,14038137640073),(2090,8811378326978195),(2091,4512334934207005),(2093,8175715634696237),(2094,49888915),(2095,16654588274309),(2096,27836097159),(2097,15969947823752),(2098,25550470798),(2099,33746426564),(2100,605636407174237379394619),(2101,28329629755984),(2102,17688741360273),(2103,6556824359488132),(2105,19596479599124),(2108,16383068421774),(2109,8388127270444164),(2111,12944405776529),(2112,15212555105962),(2113,4529722125584520842),(2114,7444458926604590623),(2115,15147331832453),(2116,15146920532133),(2118,27417975433),(2119,3898301529181986445),(2120,12393708110518857),(2121,12393710260367437),(2122,12393708110520397),(2123,17626208783061),(2124,5118802502559740948),(2125,14592727393421),(2127,28501420683),(2128,6274522591290413),(2129,2365583970761425308180),(2131,24204364429),(2132,32930617509),(2133,6697973623847981),(2135,28494080647),(2136,7297072978272909),(2138,4511792034520653),(2139,28501420681),(2140,25279154316),(2141,1173570164832963957310),(2143,3534861210083680886346),(2144,9023164220768297),(2146,16593398618769),(2147,12393711870976073),(2148,12393708111568457),(2149,31328406153),(2150,30791802573),(2151,32407133898),(2152,66431684),(2153,16860746704530),(2154,59087513),(2155,7444458926604590606),(2156,2021310365301481487),(2158,10280714513697289),(2159,15695472822345),(2162,20218434833935),(2163,8949980405257886),(2164,14037734197265),(2165,20493313791498),(2167,13449174319686254),(2168,4829408358172988420),(2170,21231849501),(2172,923275503066725490189),(2175,9359962706501),(2176,30917873289),(2177,31320526473),(2179,24206461151824),(2180,30113559583),(2181,23123008137),(2182,34291180270),(2183,17484853345309),(2185,2309826415442041417),(2186,16378902418055),(2187,31320526470),(2188,6624848161049148),(2190,10877021200399),(2191,12942928551981),(2192,34426157237),(2193,2291811122908271675),(2194,25248686609),(2195,25140472974),(2196,8916104796272287),(2197,11759152459977801),(2200,24204364425),(2201,41756302),(2202,30253334161),(2203,6633810993677638192),(2204,48053902),(2206,27836125841),(2207,27017947271),(2208,1182883608859946286094),(2210,16040145816196),(2211,3826349694823768708),(2212,7083486392946823),(2213,2365369278208000687145),(2215,6977933679333511),(2216,6415051504815236),(2217,12252776573075),(2218,8597104265026085),(2219,25146241683),(2220,3500891359399975558),(2222,2310247114462751261),(2223,8918856801286309),(2224,605636534014242895994942),(2225,16520348738125),(2227,27835053710),(2228,31998188174),(2231,31998186641),(2232,32400839825),(2233,32930613892),(2234,4348554492746731561),(2237,12393708110519885),(2238,15145852553861),(2240,10464725373572),(2242,32528492181),(2243,6202085401188881),(2245,8597929716672557),(2246,16655125145237),(2247,2309849960703174191757),(2248,59853461),(2249,825093045384174586555300876),(2251,4006810749037784198),(2252,4186954117532690568),(2253,32930613901),(2254,8918856801299132),(2255,6696735056362541),(2257,34140125819),(2259,4602484373706075810),(2261,3898583210733935240),(2262,30106210321),(2263,1792762621682010100868),(2264,7519155002404807706),(2265,4169151857939541654),(2267,2273262788112289967247),(2268,12874209904780),(2270,23660402312),(2271,605513308098504043514104964),(2272,59095193),(2274,27566103185),(2275,34288812745),(2278,7755226675746949),(2279,10066998415078414),(2280,2337338838533113451652),(2282,32392946220),(2283,14588969297037),(2284,8386962400025739),(2286,30917873295),(2288,27405883423),(2289,1163698193149439382459524),(2292,298876484633112268705953817220),(2293,15420025224733),(2294,8493546444507281),(2295,30120388639),(2298,4620602260527085700),(2299,25550747299),(2301,54357663),(2302,6697904502284942),(2303,24204364437),(2304,17413864512145),(2305,8811305308611754),(2306,2021525393510518287),(2307,16520375747153),(2308,14045646471761),(2309,8600133716494996),(2310,2309849960703174187652),(2311,8954177937539662),(2312,23380213643801),(2315,46473772),(2316,2624001963996864590868),(2317,5118802021523403796),(2318,16586538043532),(2321,27836912305),(2322,7894094071487005),(2323,34010928268),(2327,16519555760721),(2328,8879260248074797),(2329,7261737586036753),(2330,11768017272476745),(2331,13378874296025660),(2332,4617465062296412717),(2333,16593397844656),(2334,32399263880),(2335,4403550145197713540),(2336,8954177923383832),(2337,17626200897197),(2340,28367743155),(2341,17418427922619),(2342,13378874565244988),(2344,12944405766796),(2345,26883462793),(2346,2309825521416167465),(2347,3843905248154170005),(2348,34290130107),(2349,34290103919),(2353,8883328695494835),(2354,34013027017),(2355,17211874712234),(2356,17626208790741),(2358,8954177939112532),(2360,17626207205563),(2362,115420),(2363,16522791658001),(2364,16174088808082),(2366,12531150966405),(2367,30112037940),(2370,1182883430601354145311),(2371,12390349482628),(2372,66976469),(2373,67239611),(2374,34426153645),(2375,11548249968366105),(2376,2365551221281361844898),(2377,10915891057019926),(2379,12942927009837),(2380,16861284100275),(2381,13766349623940),(2382,3947871805906959),(2383,4830535838628321796),(2384,64309892),(2386,28367202948),(2387,31320001156),(2388,31320001161),(2389,17484845736476),(2390,3897666902407590536),(2391,14595554095751),(2392,34020371131),(2393,4618312934497517621),(2396,34423021232),(2398,17548748608671),(2399,34423820487),(2400,2002345645007969798),(2401,23801436809),(2402,20438914697),(2403,34426682548),(2405,34006194847),(2408,34426713278),(2409,13378874295999005),(2411,3811562971044052508237),(2412,25140474510),(2413,26349718096),(2414,23795670665),(2415,4223477350927264418),(2416,7473129860442765),(2418,21380013195),(2420,15697218472580),(2421,3662869445675231742980),(2423,21381067406),(2424,34288819362),(2427,14960928038361670),(2428,131297),(2430,31191305352),(2432,64309897),(2433,8988883288425634),(2434,8670640976530582),(2435,29583829657),(2436,27835861128),(2437,28642208404),(2438,34426680991),(2439,3970287446398942866),(2442,34426189013),(2444,17626196965037),(2445,48053905),(2446,34288004767),(2447,13456871306095678),(2448,16998185658002),(2449,4620286977173972626),(2450,3681984076846471689),(2451,16105367230093),(2453,16797136160921),(2454,7009926146103710212),(2455,32530856627),(2456,30256738945),(2457,9024610562562213),(2458,28507683357),(2459,11970670339854868),(2460,32932976805),(2461,16386834666666),(2462,2255782325351904797),(2463,7825802248416918),(2465,16864779537033),(2466,54359711),(2467,49102489),(2469,21381067409),(2470,14502294250099724),(2471,4477020377225745),(2473,28642208409),(2476,34016149145),(2477,2143720649259030746248),(2478,66976463),(2484,11407790846519817),(2485,188203),(2487,32932979365),(2488,17281662946454),(2490,66970271),(2492,30104690784),(2493,14592593963652),(2494,2374991083310113994940),(2495,32002907849),(2496,35660303),(2497,5984022775292516893),(2498,1025254872427242722310),(2499,28369562253),(2500,4758337853920645636),(2502,20438913609),(2503,12674084645129765),(2505,28505885257),(2506,14584250644501),(2507,157453),(2508,17488628744744),(2509,61691436),(2510,17419646114492),(2512,9022685335331972),(2513,17338547059225),(2514,16042431721685),(2515,17338547094045),(2516,17625263749333),(2517,21246320669),(2518,16792828061749),(2520,2292234432866446877),(2522,34426185951),(2523,6556824359491755),(2524,16860476164749),(2525,6697148184820781),(2527,12389946041481),(2528,23124058253),(2529,9018486441663019),(2530,6202638772491796),(2531,11688988263092748),(2533,28501420679),(2535,4617890172271352356),(2536,6203807700162693),(2537,14041903602313),(2538,17487018132008),(2540,66976433),(2541,27425577607),(2543,32400817809),(2547,4620603775844448418),(2548,17342319852084),(2549,31320001165),(2550,1154492870975979347059765),(2553,535324570651412630351918102),(2554,14588952198685),(2556,34423034001),(2557,8493546446346897),(2560,1894419000296146281094),(2561,14589760940061),(2562,16592578631311),(2563,33742489740),(2565,66437848),(2566,34290114235),(2567,17418958221461),(2570,3897348246159303309),(2571,17626470381208),(2572,8633114628807338),(2573,8210902163741354),(2575,66952863),(2576,34268069508),(2578,27832172185),(2580,34423018160),(2582,63292057),(2584,15969948349073),(2585,9356605411857),(2587,15490915052686),(2590,34426170043),(2593,8988814572872866),(2595,16588423639697),(2600,2346020685824654588957),(2602,11968538019654173),(2606,8174203805147177)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31449,get4 s31449 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31449 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe45c839658391625c4ee62555e75798391056c15a0e45c7f946839171ce3da0e45c6713ba075718e4a20e45c5f83f8391700e0960e4447b11e8391560d5820e4507f13b907d586c4ee58655fb57e83916fce18a0e45baf13b9fdd6ddc4ee8985b0b13ba079556c4ee748491713b9c9d058c4ee05847cb717839114cc5320e4453f14f83911e9c7a60e4452f14b839114dc5360e4453b14e839106dc1b60e4452b14a8391147c51e0e445271498391148c5220e444d31348391069c1a60e4445313b8451113c4ee11345e71798391071c4ee07144eb13b84e9152c54a0e447bb13b87b91ebc4ee1eb44cf1338391067c19e0e441ab06a8391173d54a04085ce55593a21f283e224593f91f2c7ca4e845cf3a5954a040910e4e89b0a17383f64e8552f9829ebd531c3e24e8510f3c8a5f13b8c33a8d9410355293c23c89b764ba955a040919a54f41034fe8f222ed95022a3a26a54b885e823951a23893a22d18b7a2798ab675a9ebe5558b0239581023b8933298da69653994c64d583720c5910d6ddcf224e890960f793554f0d2ea6dd9356552955a4e893c252880e61e39bad4f0d3c26ebdd6a55553c31c094c64f09f1654653c34e883de4fe93324f094e56ddd54a75a95564e8870a6c249172459e9106cc1b20e450af42b91d23bd5b4701f808e5df83466455b433c8a61a6464f436d18b923d38f425559b424e85b6392d9f8d6d1d54a4e883e6245d3a224593fa0299549245d3a224593fa6d19e6e5395b472e48f4e555870a6d0cf226c2c5f252849174e88f422e48f221c2891652858eb6c298ea19899996cce5ca0135b2f09e9e8d6c9cb5e3b55b1b1a986aa28a5b176c484f66b15a5b6968ea6144984261689fe5f45ae30e782dd55cc1ae55c541756694155e5d00a5e55a5b6459b8627f9ba13aaccae30140270098ea9470c02647052730099271083c02608348fb00988f9695c0266d04ceb0098ce91a6c0261a6469f009869d3b6c0263b65a53009a08968fc0266eb5a2f009a10543fc02643f59b7009a3c565fc0268d7595f0099d85387c0263875887009a4ad5fec026a0057ef0099ec95ecc0269f3576f0099dd55d9c0267ea4e0f0098e0d3a0c0263a057570099ffd5d4c026981573b0099e715c1c02675756ef0099e89218c02621856db0099df55aec02696f55e7009a521572c0268d35583009a2b10cfc0260cf557b0099cc955cc0267c0556b0099f85559c0267b955630099d91456c02645655370099e31548c02674d42eb00982e9534c02678654cf0099c7d52ec0267204c070098c05013c02601354b70098b6227aa3d152cda0613f9ac5491d2466e34ccb0098cc951bc27a24f546b6e59a061429b11508c0267ed541788b8d654edc0260d693b5502c78a4e95407154856694b53c71e2943d4dae40e53f952a266954948dd2369bc52934dc800e4f1528f917a4ee4b9445f1da937287a845d4a1c536727526b6859ba6145985d491d9fa1459849200c89220051f308a97e5384e20e71c8e11259d1f2259921b0299211259c96647c51fb0da8a01151c5460e451f349f91f23d091f947cd24649f800e107842248491f248991fa3c891e61e387724a492560e0a08547ed246466921947cd212491927e003804600891f29d6a74275a8f2217c929147cd27e47c91fa49f92124918b56372929299885f147ed2120f791f9486c00e105804600884220c191f2628520780ba14662f4543107841615094211c8c5461c8839147ccbfe2f89d6a37b51ef2bfa0cd19cc67252741fb21e81fa8a74c032e4a4fd19cc0a693f41bf744a31a3648ed505dd76619c40275d58025012cf4297c40432a5a121009d2060098ac647b921a01083fe4a14043778919649a928e05d89c26124027009804a30080421e797f9010c0260108ac606f9de247c52f74bd9b214c5c3ba558530b23c89354c0d07209f4fcf3f385194bfcb368b0522f7d0a6b5487d21e48b52f76e984f66b452a322c88be2a1529b6e99a1613f9ad1377d516263952920fcb66377a74a20f8c3d49ecb668ce5273107a041499d49e1dc94e1497c7861db938923dc1a223da44d496d6125ae84aa56b52536c59c15493db12492db063479b1948bdbe234b9c01487cd2234e9bf1479c0a603951e339591e1470c9ea2d881ae8df51b794b9d161c851ab29f88c5429d302487a54d350c98e4158cc645b8d41187cdba18750730819fc540ec36e8e742cb0b292f64bf930a4c54eab2c48b0681a9ee53a3caae3dba10e8b9a6550b2d56a3a3957226d95790aec2ca0ae8011370cb520b48da299b4d631da845d332ce86732875d2a7c5fa37e8a9d2f7cb362a69d3d2a7e06e1b44a43332a0dd245c77203948e72d99ae1236c6a6905451b23988da68f8519243e49216d85aa318959a630802e99048e7236971a1229739236d75e68f99a5228cbda18b4897363a309201c02e18b46070d591aa04846030c380e517cc78e22544db010802a006803a8fb84d9178e53e9cb8605) (ReplayFast.packedGroup 6 0x7e59fba85c5fdf0979fdd5d3c8165d35fe75598ed17f7dece08b8fe97f1c0ca0a35e4f2bfa405774c4ce16c522f006922d629c2fe1b0522f008801e48b572f124972d32cc7921e194a517cc63a17c40e303898a51d3c74e32c460f1f4860d734d5fe59e850a5925bbb5df97aa3a697ad6edc5f24f65b7f723837a83d5b734e4938e4a99e4e4dc461b55886196d2e2ae0135b2b5d69716142977d511d44625c54bf9d594bd69bc0a64dc44cb3298142132501305280ca013500302c9002513500755e87613e1d11e404911a4038f8631180b230488924018c828c380f9648e5de573578b0e087ad3aacc4e3aa574f2619bcd1ded25e522877a4e0569353080a64e152e74b995e702992a539fc5960a2434f30a834d285c7062b181462599f4a00387b294c8db63ae8dc638e8e226489c3237d8a165a495e66ed974e9ea8e7e6d4574f5e285325d39a6d5e2db7e5e2574f127849a5d35693051896600395e60409692670e42e57356936ee96965a48c626304a171c187b205189666489c3237d8e3a3718eba36d800e28580c256695ce579a42e6ee8101648d56a1fe4a170d681463678e3a1c1a5326d2800e7d28e7e678864a6488492631476753383921d9468705189660c09e4a39486860a98a16774804d669e51664659276fe8d2e7055753380975292c590f1c1970b5c28e4d63cc88604b4757222806e30489121d558db0d4835e733558b448835a1c34ee32e38ee1264d5124b889be2649589478d3aa4e993924e791e24e556374ff93f63ca9401383cf3e383536f4db98da19398f14dbc64a4db55c758d95c563fd92663f58f766298d61989ad51a2dd62362868a99783cd609d9a663d86626ca563719296355b3c39673456677d281465b396655d7d826093975d5b3d60a19396cd5b4c9b253f527749d953959ad66a584864e5b442af051873a0ab86251bac6ea16d520748199c26439b716d3cdf61fe9bc667a864e6d459af3138c5a16b592764999e619499ad649c6621929b4d63fd8fe62a864e6495bff6f199ea19899296d7e68e67fd33248d593b64e99fe66c865262c593b7f19b5e192993964fda026ff866264f590f198990d7f6c00e53094e27d29aa24d4a03e5545fc719386626405fb72c4a4921d95fab7ea92e627095497eac9be26e92e97e9dfa64e55c1f534a4b11f6c7da7075fa70f993ed377cdde7e6cd167e65f877e1952a26a92e57e1c9d226892dd7d9c00e7e19f9a7d7898e7d95f9b8b189a25435f87552a2c65465f6f4fd93ee26893f97dac00e4da5f6700395297d7c00e5455f5b051800e519926d1bac6ea16c5a930b9804d693da9265d864e6935f533809fd97d2c00e0519f4a5275d2f2d09d2d7d2c1467d49f4a02993817d5cf2e268a10a8355f530ec9f510acc2b20135f530518c017d2c1464f65aef32b84e96addb7a6bb84f66ad5f434e98f324e85f3f13a838265f5e83912939d386ce1a7a05f3b0c39f1b4e794e21e0954d7acdeb24e95f0b4cc87ad7c0df163d65ef338d8ed57a2d73a0f25def21f9ee5493cc3a8c8521f487924d499c0a649986010cbde8a0cb9ded7b9d76e6cf5ddf4e193aa4c7938277793897adcb6a24584563dd91ee8af432f7ad89160cb9eca308a0817b2c91624f432f24584160cd832e5085eb77a29eb606882897adc4167a29eb65ce83ca2458c217aee2660a2828e89380be5fb5eb7024a7a17a7cc2e35a5e8b7a289167a781f210598625085eb3029954d7a7de8a7a3dd1678b893d7a2c1e607c841674880a201398623db50ab5a080a642a954d7a0d38a1df93a5066cb8e82a841601397ee0665db701398631a9867676d582f304889232a57d760b97d619498616b9d8f66b986526ca5e738f093e9795d3ea0039e478f09515790d54e52dc0a69d351c32d8a19a23ba0c28678b8653394b6470a39978fcede0405e3b38195663b55b2f1c18c65531d3a248fc0a648f45cf1fa8ed9040d3a217393fa53183e604054c717394c64fe45cf4e880a617344ef13b9b2d72ec4ee72e5e3313ba64d78bc4ee853527313ba1110e4d2720e451b713b91b5271c4ee2715a57695839116ec5ba0e4495b2568391155c5560e445ef17b8391136c4da0e4514b45283913b9c4ee3b946b713b86b542ac4ee42a469f1a78391786e43a0e45e1313b9e8d707dc1e0e45a53694839168fda3e0e45e0b13ba7a5576c4ee5765dff13ba3fd77dc4ee7cf5a2f13b9a2d137c4de0e45def8178391776e3fa0e45dd78dc8391774de3e0e45dc7811839176ce8360e45dafa0c839176ac4ee9065da313ba5c1135c4d60e45d9f9fd8391764c4ee9ed4acb13b8ac9763c4ee8c75ce713b9ce5761c4ee9dc557713b9575757c4ee8855d53900839174fc4ee9e05d3713ba76d604c4ee604581713b9815728c4ee72846b313b86b1748e38a0e45d1f13ba671746c4ee99941cb13b81c9409c4ee4095d0313b9d01745c4ee7685d1398c839173bc4ee77b5ccb13ba15172fc4ee7fe48632188391727e486)) (q (ReplayFast.packedGroup 6 0x179876e245975617a8f526e391761a688ce09897724b54f53179876e17a8f475739ad648d4f17357876e17a85e646a8f163d18e1a3d8990d3d1c76e5d5860e14587e27c84f171798f463d48f16145420f083a0f546ac9167fc9e8e6dd87862339b713c5c60e386476f3c5876e45dcf3e46a478b1b686de16f476f3c587061db975645d85e64a6830e3c5990e1458cf6713870a1e251ab1c1851545dd1760f681521598f1617a85e677d91aa05c85162f5913a7efa4b146ac7063c5518f10a98d545dc3da05484ee17950ab39e98953c5daaa1dbc76e0f6d75617a85e63c58d5a1549246157856242a923657383220f6a0f25ef965e4b980a6463951542acf563c5d1963c5417b46b92a605e93911fbc7ee1794f631bf92351fbc7ee713990e3864f175d585ea179923649a8552573855e1588f164a24cd3012851733490aa14599de2c0a381145c1721458c2e30d90aa3348f562ad9c926a58e4e2c0857a2a097652f8ccfa086897d1a6c08604c81222ac8f61145d0aa7c585e617a8cd20709756154855e15885163579801145d0aa7c585e617a8cd20709756154856215781722f88bd614581329628ab213a9f3e7cc808a46a451742a9f1617985ea33481c25d58552157851615881722f5869a00692c613a469b334855e158947e156856642a9f1617985ea070990e05c8be22f597567cf917600a8e1a743869a5b88a6229f88d542ad0aa6aa51770e087de1e7a3b265f50ab6e08cd22e3990e05c8bda2f4975617a85e60c890aa70f95b21c29ff210a95ea6758d5e38a8e3639199ca6308c3e45d92a26595c3f64385e6502870a7fc57672f8870e618844a5d95b8317a92361798cd26b5c32269acac61c29ca26dd8365677c3220f2857674c59c70df820a0f259670d6837a8075957721955d334d196334590f05c97563d28bd22f88bd65ec528b70f928a33590a95f9c4ea05797e34a295cd109c4264ad578712799555cbc32215b856a0f5570f824855e821478b1e29ff14aad2aa689848e5d052ab12a84925c744ff13f9a6a123978513fc4aa5cb442713f842652c84aa5d1417346581711dbdf166b5430b1db99dd05cc1721c29aa905cd75617a85e67fc84520c2817210a92aa6718786502925e4a9939e92581c264393914aadff25d585ea1799f1607092aa4a9939205e97e54aac78646b97e105cc5ea6e085e617a9f1607097564ae937205c878660d476f659849e5c3430b0c2870e6ef92aaa16975617a830e4b991e64e789a61db93954aadbbe5d585ea4aa9196180939d4dfd19657352ab2e495cd1dbe00e71592a90c2dff2259975617a85e61e1876e74b9d6a4e792a63d289be269830a543937e71a430b75d830a5365d2f50285e55b8d1ae03896e16eacafa99d4c6f1568c6d6b5c5ea07085e56aac5ea48d5a6f0249eb55d5d75617987ae5e28146682d9d29a3870d666c1320389799643c17a26f97e5635da0a65d849e5c657f35fc89ca91957d31eea5621eb575717a99795cadc1a59ddb6e194994d59cdaaa63586526b5564b60a97d158ac79a4bc55f7259976e64355e77ef970956de35a56cda6e50d517745d84aa12497294add972681849e5c552b305481c51e2c78a91851ff164975532bccae1c847771dd878e4e251f73689d2d29ac0ba013479b1e695e629a50eb003870648d479b4ad879a29ac00e2958ede35892b1295d10e60f49d70198f9206282be47f91f63d9482376185350eac7fe01d88229969089066c3aa3db870a27a83aa0669f950ead0ea1a990ea1aa89d60ea8a6a2998a5679e8536234827a07049d759283aa43a814656c9672275841627d8a6629588ca231907e6ea49d743a814610589ea2998a564b888ca59d89d609295b556cc3aa666962a13d95f656c599b29a995956cc3aa10589ea27d999a6ea92e256c8a66295a0296eac10a56055b350c85d254f43ab43a81466ea95b259e83aa5745bab27a95f64e650eb43a999b2958a6623250eb2998a5695488c529acb0e2bd8935066cb162c48b0e29a8af6741923649b90ea0f281f206645ff00385fe1eb53af026a5494abc30e6ea52ab4aa93ae27292ad4aac9be26b92a965ad99a1259969807e7da7fc58a31b098a27fc59e33928a861b8915d60fd2e65734517678983e1459b7921ecd1e759421721e821625d60036e39fff6af84fe67e450761285066af5ffb6b185066145acb6b29b9e13f9a0d759d8566e7851668354b352c9b95228c44e114801e228537f4df8c962af9d6602290d20c2a3e97fcd1967b6c6724e0545f262945d731d68e3595b278139eda9e34d3308881c133cccf29784bff3cd8d31186cbfe186419714081954bfcaaa91f41773cc81753cacf2a4bf59271269cc562ed8ba649582f018982d502c786502474f364874d404c41a4044eab1078ea9506c00e6c941fb04181f9225d41a15246e71b98895362c4223628c052fcce6e3cea5a233996ee3b2872e05186da2fc870d387cb564fc4ad32e18e1d249cad22495fef) (ReplayFast.packedGroup 6 0x1ab8e3e9c3808e14f847e179835a0d4a68e4a4958a5649e5d179c6ae1c3447f25987061f4830279286869438dba374833e11f8765119c17275243af4e7817f0eb910e17993f605f8d166468026373949e3b98786372953a0b48d9a9ea842a19b905a7a6a42243c417f179910e345991a0098dce0eb93f6119910e1798d16646817e0eb93f61e99fda12ce63648d417f1c183ae44385e64fd8d166468026373955205f84674998e7a771417f5308dce5278dca54e8b462798b7a1e994e20dc8e6a7b7906e41d8cbe331910a54a88de119402744385e655483ae4fd8d166468f2205f80261c1870a530949e3b287a6538906e32f8cc654a8726119c21a25e402744385e63c88d1664683ae4fd927e00984b2119953912cc9ea2aaa1a22d99deaa1e84b2027884e3b29fda3b18ee25594467179910e4d4817e1ae8d166468f2227e82c671f830264d417f4438d166468efe44385e63c88d1664689c6538a87a54e802605f81821ae876a7d282d22479032119a7a9247c1822d38fda4309ff684c40273d48d16443991a17995520eb93f63c8891e7449e762c880266749fd9009cf2279d8e722c69d125389f4a051927e2b187060c894c218a906e17e8d2a3469b666b7802614e8c2a6cd491f3d49f4a345910e6468b6a3c8891d1aed10e17995520eb93f6345991a1ae8f527d289264da928e23b9c9a7548a668948ee5249df4a2da8d2649f8f222af89267449e765388b122c68b2247b8dae41b895a20c882e06996927e1973a2b449273c89f4a2da891f9388ee51aec3ae44385e64fd8d166468f2205f89b27ea898e53f952a1c99dc1179c3ae0298d490ebc3e60eb44b32d9a1a29d4970284b8e0a39e9fd90ebd10e0eb83de4d443af4438f22345991a0eb953a1c194c20c695521c194c22d9a60e5278dca9348e7a41894e10ebc36e345910e64689fa0f78f6205f83e655493520eb8d9a373949e0b484b254a85e653f9e9626ca04e43890ee43d906a42f8fde90d87065309ede53887a60c383a624745e752782d21c18b4627e9dce5308b7e0f88fe61799c6e0478a0e204a61112cc3e64438d1664683ae373949e0b483de4d495523d8817e0db8cc60f885e612c8706530906e53887a6133a42e76b44b326388e21e193d10ebc3de44383e64d495523d8817e2d189fa345991a0eb8a362a394fe12c892654a8cc62639d9a1ae90c9249c3de44383e64d483ae2a394fe3d8817e1c194c27738d1664689fa2d1955228d84b22df8fe61aede2a1ae44b30ec8182249952a573820612c4b7f0ec903a57381ce12c49272388cc6263917e76644b3047a28e98480960a043af44383e655483de4d487065308dfa0c69dce2b18f6205f8b46279836e2df83b2345991a0eb90e243b8fe241a90fa42f903a21695ce07386ba060a78e53f811e24984b11aecf221c194c21c2949e7b786ba53843af0f7910e0f993520eb870a52743af3c8910e345991a3d8817e0f983de4d4917655487065308b4627982d28139ec60f894fe20485e60478fca0eba61254a8cc641b94e21e983a60c343af0b48b460db83ae1da8ec93f2cdfa0c68b7e3f29ada43e517755487065308dfa0c68b46279836e2df870a52782d28139ec690d83e253f88123f285e643e811e6b64f630f98d16443991a3d883de55493528068dce5278b6a27e89e60ec8f220c68dfa1f391763f8906a40e9ede57381ce5388e7a74491aa53f8a8e787952a5169fb271151ab259a55e04797fa0a097ee27d8e3a97e88ce29b9d0145dc2d23668b460db83b23f290e2283881224f816a0eb95ce1e19d213d8cd16443991a2da83de3c88f527d283e655493521c194c20c6906293894e13d4cd16443991a3bfcf223b2417f443817e5454d57108802201198a521fcdda2598dba3749ee621f8c05334c5d217941bf71281bd240c416107872113fc9022c9430b13f83091dbd3a24e4898e4e5469b6e39b0614299f9183c04a179d83e14585e517ac51652f45e752f9d6a2e492a629592ee17c870a4b245174b99d6a4b991964a992e617992ee0298a5617c92ca1c085164b345e701292e5145df164b692f24ba92a69d892d23959d4e4b38a564bc92c69a281ce4b79d3a78592090fac4ea90b426388a812105cc3ea09885e61db851660586fe14583ea098856215785ea17981723348bd65f945170fa826215885ea96c851633495cd145c7060fac3ea3349aa90fac5ea098856289c94bd098c5ea0988cf615f857a1458f6218391da0fa460f3d8826233d85163558cee35685e61db8916105975617a869a2338f521838b5e7468efe7f94f630988d5a42582623568d5633d8516179876e5d585ea00d86fe46a47ef67795cd098cf621fb82625d59ba60c387063344f631fb8262179876e245975617a8f526e9830e91e869b245907e1a64f5304c80e25df47ef098876e5d585e61fb85161838eca1aa9d19183c5e65028e1a1839ff1098c76e17a85e609881c255d9f160538f1757399de48d42633c58d5e))) (q (q (ReplayFast.packedGroup 6 0x19497c90b7c9ba5b440f7003a3de4fc40037d280f610a80021eb93324a4400303d80020b78eba7d2800e1eb844e1cb8732850864e14040f700082de192889611987ae00391d67c282de03d8eba7d287ae1cb84720d6835d03dc34208882de192998600088961eb87123909a065fa8eba3afa33e79986b262d8a26019839e1b8971610b92920f6857215b93a23a2986a31e84ca02b95a203d46e308897ea661813e225800e09d811204799aa61a92924c383ba67c93f64f9884a31e89960f6945a4ec46b30d687ae799835f0b7800219288961eb8e4257f96020f692924ad835e63687d638a98c1192c7ae0b78e4268180025fa8eba7d2800e1cd873211c844e088933249b83420d6971613c99724ad80b22b4911d13cc55a596444f5738433799923510bc2221ea9a05000c2de3ac8ebe3ae844e0009f4a68498b657f960211c84321eb9d021cb8a2e67c89fe06edf4a00382ce54e939a799a805000ceba0b79f4a113847210c8eb23af8e4210a800219895d265095d670987ae740873664b905213b81ba5bd40037d28eba0b7844e11c800210b8146259800e1eb923649b872e55c442f7d2847200387ae070926e1cd872e83282728aa40033ae9f4a11396c25af82de11c84323ac8ebe0009d0210b40033af8eb23ae96be0b79f4a113847210c96c22c9800224b9bd910cc73a1eb442f3ae9bda7d296c23909c065af842a3ac8ebe76a807e5ea81bb22488ce50940030d08eba7d28eb25af8ebe5b09c263909c0610b843210a89066fd888a207909a3e280025ea807e06e811e509447311c84f26da864a65244f3198864e641447368498b619499b9113c2de3908eba3af8eb213ca70e7d296627398222763890670987ae023814625986b21c9a1a20c083421b893b610a84721939b661139b5511cdc0611c9bd91c9c1460e0a50e995a3a11b8d9f268182221eb814625990fe2419f4a59889362c7a1a20c083060d0835e4ed97162339a764ad9f7219b46b31eb8ebe9c38eb27d282de3ae8e4213c9662739808e051896676390fe7099d020e0a50e8e89f261ac86e267e46b37d28eba1ac86e33d29f691acdb5a1939bf513cc7ae023a70e051800e71686b273e87361ce872e2849e6674096965738a6e58b96025ac84f259381ca09e95be5a988d656983ba22693e51acc146716a65673e447369d97a9113da765da42df0519d163af8eba39086b278b927211382de7019bd261499420e7a729113c00e0888f450b7c7ae05182de2289d4e1b8800e69a926d0b7c14678b9b761ac9d163ae8e967d2964a3f28fda200844e0b787661c984ae1618aca4ae42df3a58eba1ac814678b9f4a5929d163f6844e15682dd113d8ce6a29ae269242df11986b27d28eba0519d163f69b763f29e2e5928452302844e0148ebe49c8e9600384722df82de3f7c2d249d42df04f90160b74b7f1eb84664cc81461148bd21ac800e633926e2609a690b7c2226fd88920b7a6d2692909a0d1856e3e28b7e6204fdb6f6992e1949b551ead71667e99721ea98b53f2d7aa5bd86525da47d7752870600387d649b4f8767e8d1e6834f631de830d3d4c70a6ef4f2f01294e13c7d31e02993513bfcace3b943770dd83725b543770dd93653b9c2ee6a44ee35319549140da1261685026b34ec330a9cd5374c02a00ba4f213a4d4b09a9295350c6e67ef4d1b5348f1d2dfc0ae03d4ad33fe900d1a0d4364dc95b287a450f7fc94a113ec50e617851213e9ba66b49f4a7479c1a2b4809a1a096752b4c5126e981461134a671b6a1cd283d3ea8f0a4ea5454643190990219599b1190c64218f98b1271c17e039495b279839a05b49473958d41249ccb250293811d9db1e63b86526b747270519d167479f4a1c987669e2982a61080766dd96ea24797fe1258f8673b9851247c6de2284767747980a1c9df4a13e84711aedf4a0038f5a646920511cdace11c86b2634447318e9d166ae86526a99b765d19cee2289ac61b186de9b49a2a4228c46127900a11c46873718e3a38d8db63738966237956a16985e74878101148dd1e761854d117ce36117991a0e585e5117ce3a38d8d750b2d706899419711f8eba00386ae2598db6371956a38e88de04083ae1ab847e372830211787ae2858b8e1af87060d68e3a259956a38f8eba1da91e674381964dc851a8a5858219ba13615241971da86ae11f8dca0c0845e1eb8a16259956a47986be3ae8db63718e3a237835a3b0800e14e972e677852290b8b1e0a89cda25188ce0b29ac21d19a0296d985ea2e8195117c47e3ae9f4a00386ae25987a66c286861ae835e9a3872636d8dc655a8e3a1c1845e23781020eb8a4e48c855a1d948df05c9cc5117e13e1e9800e84d9df69fc810211783af0eb8f2e05f93a9117df4a117925a19b918d1d9d18e1174727372847d1aec47e1aba81d1a1c47e1ab835aa07466f00b89f60a7a32d179df9e169a5a114fc2ca613447f00387b21ee847e90b8bfa48d447f1ec87ba1af9dd61ec87ba38e8e22) (ReplayFast.packedGroup 6 0x2f48be681a95f5189c0021eda76a1c196662b19f4a18992060d4835a2288fce73380021c196662b1a3ba63083ca38083f1228c00e1e6d5b24a44627000a76a1c196660d78ac67d28146003862a3649b2e2f68bea2fd8dfe79d95f667898c2326886a22d851a64f94367e694390d7c0022b181462598bf20d786261e687ae2b583f11e6c00239e9e76051a5621e986260d79f4a1e69da2481873663da78605c98251e6c0021e986260d7817229346270d780021c19f4a0518f7618987a62289dfe13e81726b9462700087ae18943f300087061fe8df67d281466d39b2e6ff435f2b9800200387ae5f48e7a79d83f20d7879a2cd8a7a5734b370038b350d7c00e56c81720d74b3b00395160299e550d7df4a10a80021eb8e7a79d81462598ac62fc87062ce962a070817a171835d2cec0021eb8e7a79d97d2003a68e1e68a7a2cde3d64f9479b795a66a1eb879a06089aea01891b7d2876a0b48816246a04d1e6df4a00393f654e9f5e0db82d2839a4310fcc0022b987ae39e9e7605189662b18bf21c18b3a5c28b360fc435f7d281465f788a277f835d0fccdf25f480026a8939a05c8d6633e93964e493aa4d993860c683f21e6a8523da938d2cedf4a2b981464dc842a00087ae39e9e765f49cee3259c3a2cd938e4e69aa27958b9a20599ed2cde68e1eb4ae700086271898ad70c887b62b583ca05c85a679a4ad700086261ed9d311f1dd0e029969255487c6538462765e80029da87a605189662b18bf279f87067d2a3aa2b58bda27c8eee37f8e7263082ae2909b2e1898ec6934a696007972237d87fa4a48ae66659af219898e12b9cae612280f66999a7227f98c52b9d9e667698aa27f80f52b5c0028ea8d761e980021c1814618a85ee8eaa76a2598ac62fc9e7e38b915a3238af62c08b66301a69637d87fa2b58da65048ae656082912b9df4a05180169e5a54e63f4ad73379e69009c0269554ad36468f222b48e0280c4ad32b48f220129c325559f4e539954a1ec830e1e09f412b4dc322b48f322b593fe02993a52b5cf3259b4ad33c89f4e70c87b20129c323c89f4e7ce4acb5298f325274a6f52d9f4128bde32159a171078c3ba4fe41df077800a0784a131249a39280e80a0a349a712a84ae668499714496e91f5c7d66c7496313d974524dd8d213d98ed23fcdfa3ca489f6ba9b963489b9d1f5dba213d9acd1b0c6c225947ab34e9ae91d9ce86625464b39f8d69000c0021ec864a7d647278d18e6a53a464b00081461da8f2219287b21c9832278391e51cecf028db4727000864a1ee81462598e427d2800e1da8f2257387263d680e68ea8ac61c18b3a0f993de4ff940204d8dfa4fc873a32f9f4647491361d993e6047914a51ea37a749476700395ce1ec8146259a19228e9fa64709e551cec00239087ba0038f5a6fc95cd1c9c00e57380021ee87b239081462e2870638092921cea4b23c184ce38587661ea8726126849650497a11c9ce4200395ce1c980021ee92921ea8f3e0518f4290b9b1231e849e53f811e5d647ab00087b200387ba5738706380814692c8e162e28ac63c184ce1d998c290b9a3a00087b2003872639087ba57387063cf8e020518f4292c8e162e28ac63c184ce1d998c24a49a8631e84ae53f811e5cd47672c59fb51c9c7261cec0021ec8e02a06472719280020f993fe3909f4a0038f223cf9f6e1c980f60b48e111c9c7ba4a4870600395ce1ec81463808b8a27a8ac6259a42e1f88e165d498c27769cb607d81ea3db8ee63ed46e379987b11b5c8fe013464b192800e4e780024e98b361ee920e48587b239081461da8f223cf8e023d08ac61b587064dca81a4e589a21b8938e04787264e488e21cea4b67e391923de90ca4318c1231d90b64699126248a46e3a8a20e01b8e5a35fa0111cecb362168a362348b9e2048ee91c9c11e06ca8627a18c6a48b845aa2e46e32688e022e28a968648c7a217912644b90c6421889e1f8a42e92c84ce2048cbe77ca226073939224381b245a8b025a646d719280021ec92a679b800e57c464b003939e000864a4d986d60fc983d1b5d3aa3c880020038f5a19293661ee87064e187ce4e98e5675b91ca4198dfa0c681468ea93721b584621b8938e047a2e91b8df4a4ea876a4e98e564d9938675b91c646991f64e691d244d800e4e787b20518966863899626b9fa64709391192c32279887b1132c76a05191e6003939e90b8f1e10092e5000c4ca19280021e98f221c18f36140464b00087a64e284ca7d2876a3c8864a0dd8f361c193aa2809385192c4ca1c1800e000864a4b987a61328f223cd86b300396924e2939e7d2876a4ea9d0e2809eea37e836a2b58ae6473a5de43381ce0869396269896228da0d1192c0021e9938a1329f4a003876a3c88f364ea864a5a491fa9a5464b1c184c9140c1461da80e64799f4a0f9a8a24f844cb1328f360008f225ee800e05187a612c9ddd132cf2213283fa3cd8d61132c00e10bcf1e57893250f6c0a64e6435f6039822)) (q (ReplayFast.packedGroup 6 0x121866e0059a510abc7ba000800e0f140cf09580261ee87b200087062b18146003872e7d380ce5c2a6461b982ae0c49e660d483c7646837b8ea8d750d4c0027d2800e6ff89ee1b3993e0f98b964ff94024f9a01626b80f676f93e90c4c37a35042af00987b21cb853e000870605180ce5c2811e35040cf00987b2000872e051870692482ae09587ba00380ce2b4831270882a62f68bea37f8c9a0d4835a74c95ce4a483c656b9612128a42e59543c74a4800e5738ac605189660009eae3b08a86146887214e94221d19e550c4c0261ec80021cb9f4e03381020038ad2051870692482562b19f4a38b831232283c665e832246f9f8664f43c77d2825600080261ec872e6ff9f4e1c187ba799811e5b1a42e1c18fce89f84850c4df4a095800e00987b21cb80ce2b480026ff87367d381461c1a4921ee8ac61319e665b1a42e66b8312152a2020fc431338ba42e66b8fce326a3ba6308bd62e18311033c0261ec872e1ee80ce8ea87b2003844d033cc9600987b21cd870609587ba2b1814615280ce0259f76642892e76f81b224c82e6987937d033c0261ec87363258ac61cb81461c1a4920f18fb67699c222bc8dfe7ab83522a185ae03385a90f1c0261ee87b21cd82561528c9605180021c1a4921cb8ac625983c606981b206d8e2e65e83227cc865266d43c705180261ee87b21cd82561529c5a3258ac60009e7e1cb9f4e1c183c6121a20203483650f1c7ba15280027d2800e0f19bfe14c97c614685ae33e936264f45331ee854a1ec800279996c614683f309b85a90f1df4a003a7325a0a4da40782d263998ca12298ad095c0261ee87b22b180027d281460038f763db8532095872e7d383c6646a7325a09e7e189962a17b893e19983f2954996228aa4da40782d263996f212598c90fcc0261ec8002095872e7d3800e0f183f2646466700087062b18146121a4fa00ba54e99146530338d6d189c22200987b2095872e14fc00e1b895cd131c0261ec872e79999790f1c0261ec8002095872e7d381461c18f6e3dd9e6624f9bc20518f6e3dd80021b387462ce425700987ba14c81463db8f76000870600384c609599625c2835a3818e02040991a0f1962a09fa3ba6f7985e140da8e5eb880270243c7000975e00385d256d425713180261ee85323dd80027d283c6095822200987b20039b4257343c713180261ee85320518f761ec80022b1800e140991a0f18e023c390a63934503140800259d9f49140c00270644c700987ba14a85320518f761ec87120008ac62599f4a3459e7e140853e30b996253396725f59ae67f0813e3018c9e131894a40d85da0009f4a095d7d60959ae5140cac6009862614081463db8f76003996228a893e2db462700981462598ac65bb800e5a0800279f87ba14c87b27d28e8e93682d214f8c2e9538c9653393be7f08c0613786264ee8a4a907462723ca2f914fc026140c0020fcc7ba14c8d750d7d55e1f393fd009c1460fc80021c1853e2908eee140835e2b189660038a4e009453f18985010ebc3ae040450305183f2000870614087a66dd9cee77f95e5140c53e70c81460fc8f6e86880021c1800e290866614ca76a1ed850219487331f18df5194c0027d29bc66d4865264a45032b1800205183524eba79674ca32e37d978e140937114fc1460fc8f6e3dd835e00087062b1800e1cc87b6228835a658809a5c2a57e6bd8e021fea69658a893e14f48a300083f21cc81461c18a4219987b614c835e7d2800e6b98a7a1fe88a256c4a7b05183f200087062908eee2b18966293ce027e88e4e30b9d95228c1021fea69633446670009f4a05186651ccc0027d281461e9872e199ddfe5ca43f30009f4a0fc87121e98a7a228842a199872e1cc92060d6a79e7d2842a000971a662857615e986e686823e68046677d283f21e988a210a8a7a0008706051800e96399ea79989ee19986cf4ea93861f39365199c3e62b583f21e99f4a228842a29e8002051a58e79999ea584960e58187065998ac61da93f250093de2a282d237e98be0d4835a9e58a4e121918e65d8e2e1b286ce2a1866621690fa4134ad70fc800239ea4d129ec3f2189c35e000800e189a5160eb4627000a51604043f3189a7b20fc835e0038025189c3f20d7800e18980270098101189c0029da8ac605189663809fa239ba5123938ec62bd86267e880022b18e023938c4e39b9e760d787060518a7a3268bda18a9f4a9ae9f6664e4a7b29e800239b8ec62bd9fa22b18e023939e7670c859e9da83f20d781462598c92a21a6ba67888b62b58ae634f99f92b9d43a7d9996a5e64ad77d28ad650e84a212297352b5cd3e6fd866264d4a7b0008e6e3b18af67e88ac63808e4e79d835e1c19f4a05199a229e936e18a915e2f6918a46f9f6663a4a7b0008e6e3b18af67e88ac63808e4e0518966944a76a189c3526cba7962a18626324a885189dfa29ae8c5d0fcc6260fc80021ed99dd0fce7b20fc464f0009f4a63597b61939725293cac60008146) (ReplayFast.packedGroup 6 0x6979cb25134533000849614ac586697451b0009e8e76745075899b85140c37a04044ff54d828d13ec00219099110d9c3669f444df24588cd132c3ae37389663c88e6e7e78db63719d95131c0020c39f1a7d083e67d080a64fe8f324ff44bb0008eca0c38e1a0008eca66944830008c2668b8d8a1d6447f38c808d109d92248d40e30008425023c172000847e39080e2321919a058961a3b28e2e32389021c8a31635b81523a68cae1658eaa47f9aee164861a187a1567fc865a19798b60239f3e655447f0008e420388c8646681625868e2e323929a054847e705856632b8eaa6bba3161869ff21969a1511fccbe05c8d6d058c00200d40e305c80025868c961c881520589e126ca847e1c180e111fc0025868722054847e628816274f8c8e78481c27c58c867349c363908eca38b8e4a32598c212e8d6e95c8cae3aa861a1209ff112ec6362fd84e9058c002586847e6288722054890246581621b6873e16484ea74d858e2818bf612ea26618d41630008e42586847e6288eca35b8002390961a1c8815295c8c863239a2e7349c3638b8cae3aa9aee186874a1318002586872270d9cd20588c8e054890238b8e4a39081ae35b85963aa8622013821e0a344c70008b6e13f416338b8c9632181626788dd28b8888112ec0021c887022998df68554483000869a1208fce4f19ba5120d7f2295447f000961a1c88c86323815268b8e2e3908d6e32b8eaa6bb861a7168d95117d53a549898a544444f7e480410fcd73a89343c701f814a29a414709e8465014d166254a6d62f1402716585920f540030098001003d54a02993a1000d7ba000814600396ce01440cf67f926d014c146009870d003c00e0148146009800203387b2372870e1ed99d1033c0520098146519400f01480267d2814600383c60eb82ce0fc80a654e923603394660298146259800200387ae1ec869ea14951653f8a4a9ef95290fcc00e009923600383c60eb9f4a0098052033939a5a082ce0518966000870e17fa7be1a785ee4e59392292938d0f1c1461da805247980260f19f5a77743c7009805200384b10e4cb9201280e50dec17e344817e4e943671dd88424e943532fa8bda559a7390c4ca5e7f542af3909a01095ccb227141bb0038b5e7f9419713e9b21061c5066e340f73ce8ec9033c146009870e0099f5a009800e49b87ae43aa3aa0098002051800e5b383ae13240535ee80271c180f601480262b180027d2814694c869686987361cb801e0c79f4e8b9818637280ce1e98196a0aa33e1b396c610a98b60b481b9065df4a003a7764148fde1b341870098146014a1a6007a2e694c80021cb9f4e0c7802e1cd86962b181861ee8e3a0d9a42e00087ba0de8102152921e09b959a776418765e80f7014868a00940cf051a53286987a61cd846674f8895014c02603380522b1814636786be00389da0d940cf033818603d802638e8146259800278681721528d669cd8cee54887b1033c0ce014800e2fe87b1033c02601480f61c18146259800e1da87a655a80ce0959629061c1860149979061e68e03d853a0148706051800e1da818658a8196095c3ae47986b1065c02638e8002359802605189661ec8dc636d968d061c026051896655a87b103dc0261ee8052119997a5e2a5de1a19d31014c02638e8e221c18ac6051896603d819623e825601487ba051896623e9f4a90b929277581aa06782ae061958e57195dd0abc10655e93b5061d1225648c6a6308a860c78481014c00294582220098e3a1c181463dd8f6e30d84529b78d9e7ca852a01492920d4893a06182ae0c4973e6a788026a643537ca80169b78002505959a1794187000a5161c482220098e3a051800e24e813e12e902a3e681860d49b22117827d0d4c13e12e894a40d85da05f85026f7431312684965d042af5c79a2612b9a21095c0f61ec419703d847e00940f70098e3a05189660008dc636d88de0098ac6051825603d87a6732819600383ae05189660009f4a23e9a1610a929103dc0262b1814625980f61af831103dcac6009870609582ae38e800200383520d680ce0eb80f61f1a2950d4cac605189660c4c8fa03342af05189661fe819623e42570098146259956903dc00e56c40cf00987ae28540270c49292033846203d831209580261ee800200383520d699c214640cf0ab80ce09587060d480027d2966659a9eae693435300987b2000800e66983120ab80ce09580261ec87ba0008ac605189660039e7e5bb8c8e32596825339fc257381462598c06137839200393be533a3aa152816a06c93ba55f880a246a4da5a3894103dc00203382560c482ae00987b22b1a51665e80027d292061ee87b2051896600386ba5a09e7e3238c968ea94ce4ef9fc20e48c0615284de05a81aa06c92fe4ee957e03d880a246431305180260c487b10abcac60008706009825603381465c28e0638082ae1ec800e57383130e09a090abca720009f4a00382ae481835a1e69f4a00092061ee8146259864e)))) (q (q (q (ReplayFast.packedGroup 6 0x15c9a5d03cde2e14d40d700080d209e977e673805e6e380ca6228222035823e69780f26ab85661579b9e6de895287283ba4038fa607740f300080d209e977e01780d608f9a5e032988a02b9b8e088814203c9b7a15ea70a6e740f3050805e02b93160ee8bba0758fa23fd896e3e0843a11a80f218e86c673f423f00080d2032988a09e977e02b9b8e088841a156856a15c9aae6de9b9e05083ba254823e07587163e8878a3e08c6a03c897e6d18eda4f340d700080d26e3827a5df80ca622967a59f848e12a9a5e6e5855a15a85726ab9b9e08f87161e29ead034c00203480d62279b9e0cb9ae911ec0020188e4238e80366e98eca10dc04a140432f34a81e10c4d61a14b41e33909ba506ec9526e340d3000890201880d26978c620cb81e230b859e390800200d9ba63a081ba14041e30009b9600080d26978c626ba80ca62280620c4a2026e3a6361678d3a0789b790cbc0020349a5e1628721034c0d20009aea032988a6e582226499b8d0c4c0ca0a3429770784e9034ce4203440cb00080ca0349b8e0a587aa3909b950a5c0ca035c0d23c880620888ee22e4804a4f040d30009b8e6ba806200d9ba616aa08e2ed8d3e7fb850654f40cb158800209c983a6e382765df8222154841690b857e15b81fe15d89166979b7a6e1893e20089126e58c2e28393ea2bf9baa8408d1a3a4407b39085a901dd23e5524063000806205c9ae9018c00201e977e0349b866e3888e03280621ff80761068d1608885c2035988a0a180ae0cb831235b858a6ab8722103814258685da560903e0a580110cbc0025df9b866e3888e0188d166e584ae11f431300080ae3458d526e78952146847d035c00217080ca01e80761688d6a10da22e16187221c0a7d5032c076032807a035828d0aec00212b84a26e5961a67340d7000807a5df80d26e19b8e2238076032988a03582ba3578d5a2339b9e25f895253d42bb000a3aa01e977e0349b866e3888e01d80ca62280aa1ff832e345822200d85aa4258b928579d92645983a244813a54489e245590da4358bc20ae89d5034c172000847a6e5807a5df80766ba84ae0348d6a566859e16286de1d4871650740d301e847a01d832e08880d603480025df967e0c499ce15287210c4dcae7e58312737447b000807659e967e17988ba22b847a1bba22d11ec32e11e809630a885616a8d5e01e9fc601d451b00084a2673961a14ba5826ab447b01e807605c8437000965a153407b05c800201e8076106832e0889b8e35a8c5a691a2066e186c610d983a85c854e244806e0219e9e41fa55216085869cd8c0611e863a184988a35e82961789b3910dc00201d807a35aa2066e39b9e6ba832e345822209b988a25484361ba85826de83ba1768cce0774437000907e146407b0008076030841a0cb85a2566988a167858a33e9b7a153872202485ce6e383ba4fb93ea26291964fd4077000832e3458222697853e5df80766e19a466e581726ba807a09ba53a622407b000832e697853e5df80766e19a4605c8d6a6e59aea1268c46345822285c854e2459632165988901dc002697853e5df8d1601d9b9610d827a8ea827660e988a6e389122229fe201e839e673846f728991510dc0026e5853e5df832e6ba849a10d988a09b983a6e3891250a44373048d1611b40770009a5e14f977e0cb8d16088807667381726ba872285c848a7828ff210d40770009a5e14f977e102832e345822241fa5528ea9aea16b983a09b852e6229aae05080b600087fe19d86a66ce99160a680763dc959d16bc0029549b8e2448e4216a9512000a6021a9a2326e8453f0008d16088853e125848e1279aea6739b968ea8d5e79e9cba245803660e9b8e6e89b862e48912306915514fc00216b853e22185de6e185e66e5889a6e345e7000832e72b9f7670e85aa357a171177c0022239b8d16bc002018805e0169b86673924e645453f00080b2345822203e8f8a446853e6e5982e9c78caa6e199ce3038f6e1aa9ba116ac002466803514fc002390919600d451b782872111fc5de4cba7110cbc0027c5832e673851a5df853e6ba84a211f937914fc00211f851a5df832e6739f1600d8d5e6e584aa4de447f000832e673851a5df9f1600d847e85c8d5e6e584aa56c447f000832e1469f1600d853e11f454b000805e6e38d166e58d6a2268c1632a854914fc002146977e0cb99ce6e39f1600d8d5a09c8d5e6e7a2d26229b9625484aa51580a64dd447f0009c721c8847e280451b000832e71c99ce6e38d16146853e068827a75789026ba87227ae988a1ca9aee78c85826e78c9e697848a902453f000832e05ca171146c172000832e71c99ce7c59aea49b937a129848a10a9b966979ff21bfa2050cbc32e14f85190cbdf160cb914e7a3453f000832e7c59d2214f85aa6e5a1962d8a60e49b45ab000a3aa6ba81b21538d160888c7235a8596622a1b2152c58a697453f000a3aa6ba81b21539f1600d82225df8286a02800214c8d1635485866e7853b) (ReplayFast.packedGroup 6 0x32f80620159596697849a6e5831209840570148012018974a0008362018805200480920d59aea00d8cbe59e967e0159b961269a5e03086ea8cb405700080620148012024967a59f867d004c00201480565df808600d988a6ba983a08b8062017806a3eaa32218e86766459b3a0e7829a104806608b91ea04e9ce23e58fb200482d602a8342048406b000805200d988a6ba983a08b80565df805e32f80622f48c2e6e5889e86c899e697405f000a60260e80624099ca22459b7669692e237a8179015c00200d988a6ba983a08b854e014806202b84ae12580566e59a5e30b8c5a160a3220178456114801688b86fe17a405f000991600d988a60e813a014841632f84ce9cd8c0601786761b78a41017c0026de806247a9b3a104829a3d98f9e07583b25b78d8670b4037000805201c977e04a80366ba85321534037000805201c977e04a983a018806a119805e1479aae329813e1309022424800230ba322645817238e8c9a6e888863909cea00d9b865209f11017c0020188052119977e15b9a5e02c805e60e8bea15885766ab9b7a329813e130902225b84761b186ca6ce867682fa54d01ac00201c977e6e5849e01a418f975902104ac002018812a6ba818b119853504ac00212b84966e59a5e1a3a7d501cc00201480720349aea05284160f1812a6e5831203c412b0008062021a3020c780ba04a8ac259e967e1269a5e166a32e82e86ee21a932103cc0020148062021a30210583c60c780ba04a8ac232f967a59f8c2e9f588b6230a06a0b88a868478c2247ba2a69338d8e30140d3051853501cc00260e805201c8062119851e6ab813e6e3a1d640a8f9a000a5ba6458066096a1e101cc002018808659e967e6ba854e1619a5e126867e6e5405f0008c4a01a405300080526738cbe0189b8e017977e02e80f2062a5ba03484666459b9670a80723058c427728ffe4468c82221888a04a808a6e1418b0008052017977e03c9aea0009b8e018826a4ae40f300099ce03c9aea1c8848a14a40f300099ce0349b961248069034c002018967a59f8562154807e19f406b15b9a5d017c002673806a01780026e38cbe6e59c2a3059c0d017c00201a805e6ba8052673856e697848e03480f26ab40d3000848e5e58fee034a1b903cc0026e38062149983a09492b901ac00201780d66ba405f0008052170872214a800201a8052170a17267384a26e382660178062400888e6e180966eb406b00085c21c899ce1289b8e34b8266014858614e405300099ce622806a0149aea03c977e1289b8e2548d2e062915240f90363fd91162efa1b9062c0026ba9b8e622895208e8cbe01892c28b481c103cc00201a80521c89aea6228cbe0189b8e092895260c8152018a0a5014c0026e38172000806a03585266ab988a459902e420963a6e5818e000988a1499aae78f8051035c06211940d33078e3a6e8406b00099ce85c806a154407b2218a1901ac002107988a60e8cbe6e3823225480d25df806a6e59c2a1d59b8602280626df81724c4406b00080d25df8062622983a6e3823247a8952107806a04e840632f855a69780b60768fa23e790920048f9201e9b8624f89124c188260629b7e0af8082645407b01ea195034c0026229b8e254983a08c813a32f80d26e581e230a80d6221823e0b6832e77e9a5e12380f10cbc0023579f1600d42db0009b8e0189c3a4be8d5e16a423f30a841e25f897a8b48a5a21d8afa32d9c3a73c8c0636e9db9078c002622983a6e382320189b8624fa64a2449c8e4c140d70009b8e035848e07840d7000988a2548cbe01892bd034cc163108d1e12a889a42340cb0008f227c3830d018c0020348062035855208880ca622983a04e823e6e382da69780f21599b9d0b6c0020348062035855a154423f000847a6e58062035855267380d212481e31569a5d063cd2607840d700080d6645844603440f302da709035c002035806260e839e4dc40d7034a42e00080d65df9b8e018983a032988a41f89166e59b867f8839e11b40d700080ca622806260e813a03480ae01580d66e58c2e03c9aae147855a159891673b84566979b9e6e1801a026840a31287fe6459cba19d9ba26ce8c1a0a68d824448f72327904a18284e903cc0020359b9630b806260e8056032988a02b813a088a322645818e27e8e3a6e889fe6e18f6e7e586762419b3a0a6891610380f1063c18e90b80d1063c0020359b9630ba322645840e018983a01580ca62280ae04e891673b9cba6e1863a19d9ba21ff9b3a0a68f5e3eb908a0b680ee73a40d700080ca62280d21279a5e1569aae035a42d03cc18e3e58f8e004894a2f240d7000891672e9ca26e19ba264589fe0ea829a6ce8676247406300080d2032988a088827a5df9b8e02b80d679e9b9603c80621279a5e19d855a15a85726ab87166069b9d018c002034827a5df80d603c806201686a6645406300080d26e3827a5df80d679e9b9622680ca62280ae018822203e8f7e402928623394524479c2a)) (q (ReplayFast.packedGroup 6 0x30189f21c5807e94d8e4a04b832e087471738e86251bdc17211fa73614446f36ef9ff225991961ae939e5a089ae1288ef222a93991b2ccee35c452b1b28261126c1721268d75121c6de2018485126d19612681722598c8614aa73613385121bbc36605846eb05c8d751b9c0a60f99635126d19605c849a249830e78b8195023c08e10e46e316280ad1b2c65a1959951098da1e098865e62f40133398011188d392029951504ac12a00144cb3d294090eec3ba182895218844c70c99cc1108de8200143af10884c60eb939e3c8830e132a61a53887721a5949d132d3f64e7830e3c8a51653887720f7949e1c29351108c3ae1319ed213284221c28c01108c3ae1319ed249b404739b8422008804610589661c28dce3be98a5125c6ca12584ae69e46cb6c0849e68c46c333f8d0614444c71319919132cf221b084ca0a646c30c386ca18e8f221b0a61a4ff83e67d046c30d9830d131c30e131870a1b086e2553878e4e746e31318a6e1c286c20c386cb1e39f41131c4c63c8a82d1b0caca14346bb6c8892a00142b355e82b10d4c9167289cba17a4227617989e08997ad000c0020d446b300086f11abc00228b469f00087d51a6c0024ab4697000a2411a3c0028c5468b00089011a1c0025a7467f0009cd1061c002061466f000a3e906fc00206f466700098a1194c00232b464f000970d190c00275946370008bfd189c0026ee46230009ac9187c00221e461b0009b29184c00252c460b000a001180c00279345ff000900517bc0021a645eb0009a59179c00277145e30009265177c00278e45db0009ab5175c0029ce45cf0009c7116bc00249a45ab0009405168c00251a459f0008cc9166c00249145430008541155c0024bd45530009299153c00249e454b00091b5151c00215544db00084d914fc002180453b0008ce90c3c0020c345370008fd114cc0027b8452b0009db1146c00282d45170009781135c002135451300097b1141c0027df44eb0009fe9130c00215344bf000a6f9128c002434449b0009d1911fc002151447b000a57911dc002218446f00097c111ac00270a4453000a565056c00205644470009c4910ec00285c44270009d75104c002718440f0009c5d102c0028fb440700096850f1c00221143bb000871d0eac00268d439f000a23d0d8c00270d435700095f90cbc0025854313000a1550c1c00284042ff0009d710b6c00279642d700094b90afc00257b42bb0008ed50a6c0023b2426b0008ed1098c002675424b000991d091c0025d8423f000875d08cc0026e2422f0009991078c00260d41db0008761075c0021d441bb0009ab1063c0026e4418b0009a61050c512001413f24d800504ec9625d6412b6c1851261240f753f80a64e340ab0299529018c00201888ee04a872215480f63738f4e7b880aa453a08229fa161018c0022da80f63738ed67b8812a3d3872215480fa018a00247b809645384660688272820a5de5ce936a9328d5504ac00289080f503ec00245180f7000806202d8f227c59d763d840e300080e25a740d70c7804d02dc0d602d40f30008551035c0620358e7a1de8005035c0022da9ef102dc0024a6806102bc0021c840ab0008722119806101cc0021198721018c00215481b201880b606d80720358eda02a80ad035c4221b040d3551938102dce3602bdf160008cd601c855206d81a606c80ae573973a0f340af000a242259407375a800201c85521c88cd606c85761094073000855201c81b202acf4e5734073000855206c87220008f4e48d8e367b899dd018c002154806202a80022599a5606d830637280729ce40ab00080aa018855206d872202b86ae7b899de55b82fd02cd21a49f40af1c2800215481b248d40ab000855206c9d6a573407339d8b060c19cf62ab883e0c99dee559406375a806101ad382029949d018c00215481b201840670008e3a3908ec9018c0021c895ce017e26615da0b9016e2ae54d40570009b9291c9b0d014c0026e699d500dc0021bd401300080f5001c01200180621834013001806260f4007000801200080066e79b8e091857e622400700d800600080138929ae9001c0d60009b8e001983a0968035001c0026e38012014853614b9aea6ab8d2e001988a0929449001c00201485366ba852e6e38d2e0048cbe001977e03c8d6a50e4007000805214d9aea14b9aae3299b8e34b8092004826680e85d6001800a40f90363e0894a5e580fa12f9a5e226859a4049b961c5a7d6184904100dc01201892b9004c002018801201580366228052034983a08a805a02d9a5e15a851688e9b79016c002004805601880366228052034983a08a84661479aae459902a3e9813a07583b218395cd015c002004805203580561479aad015c002014801200d988a01580d65df983a08980ae06ea581015c0620624013000803662280520189aea00480565df80ae08e84ae0ae91ea6e5852e76c8c2e8c89aae19d991610381424599b3a016818d015c00201480120249aea) (ReplayFast.packedGroup 6 0x10381ba2d386c63d28ee200b8f363c8800e00787be27b87321f381824fb88e23318e2a07685ca0f38d45076ccc688980f639e840a70084da0d587ca2c58386076a20e4fc8efe77a41db0d584ce90b8ac6449a1ae073847e776890e11084c68a841831028f2283680f631e804244c917a35387ca0e181f900bc2de26e898e8369529007cdfa2de9d6a10381ba2d38f4a3b88f220038ac600788e271e8cc67dea28203d8ef685f885a28f81ce04791c64fd90b60dba706440a42e39a827e0ef81aa133847e1c29af5007c1ba0039d6a00793ee0f99529007cdfa75a840e06e8b4e3d28ee23cd8f2200382221c2a4fe836a0ae03d8c7a06083be39e801e4fd922248aa1762a580422b88e623999d7e44a8cbe33090b6206820690b84ce450847e16c8fa24089eaa07795c261d401f259a0da03d8c7a0f9831a14f83a213381da00b801e17f82a63909931076c4ce90b82062598b8637e86c63c88ac607e81da17da49218b8d8e1b48bea41998c2472a63e16c41fb90b82062e18ac62c5838a54d8e2a09f958213181f90efc6a25384183060987a35341bb1b19d6a3d28ee23cd8f22003840e3a58222485920e4e793aa4d986ce2dc8b3226e8dfa0c68412449912a44c8fe24179d7a84290b645e9d6e3bd93962ba8ade2b88ca232fa0da0ef80f631e8a962068d4e43e853a7ba8e6233091422f388664e0938a41e91869608dce133879636a81b914ec31a2a7938a9498462081a42e774441326e8f2284a804228d80f67dea0da4e5400f1c2800e9a58e3614c40ab4ea80a6554400f0c89d6a10381624e78b32003811e74a929e7e293964e888e24e79b5e7b4938a89193a9003dd6a4e787065a480f600393aa03283ae4e8804244990c675e9f367ba80aaa129389103d5161889e71058c16297c853a19886361dc94e21e1829a104a336103453b18d81621dc87860e886622d3a5f225980a60f993e239e853a1bc80760eb89ba1b08a8a883912a71b8a0a36682991bce3aa4528d76953840d14ec0f61bc83ae8ea9c9e2d993f2292853a4fb46f303d8e7a7b086c398a93f1058e5f205846b704780f5198c63697c9e421e3816118dc50e4e08672466949a18d949219892ca2ed80f642593360f79efa4f6a26a52546634e086722e4850e0f880d24f69e927bd83662718bb600446374e0a08e19c45db23380f5128cdf61fe85d910cdd0603d43db72580110f3d1829c1439723b82337f480f503bc99a2619519004c04a003e6eaa0f936a1fd800e00484321c480f603b870a0d9a58e1268e4231e823103bc3965a4a83e02a936a1fd80120eb9eb20038f1e0c58f1e03d849a6668c7a03ba51e07f979a7a8908644b83d60f4a18e29883362c0939e5c482c654e43971fd833a1c083965b39f6239183cd004cf3600443cf2e283d612883cd004cece00443c77a588160f6401339b801201280467e78cbe18d86c202a800e0eb80f60f18622889974e54e40133ce804600440ab02a939510cc6623cb86b601284311add3323cb8663029938a2e49b5d10cc7e610c4503029938905fc77e00140f703d817e75a950505fc17e4d080f61408f2242545031bc8e964e380f605f93422e485f21c2948d05fc0f605f956e53e417f1c594f203d817e4b586624f9a26a53d88e24e386b65418b5227986f25428e564659502140898e05b905642c91a2248839a926417f4e380f61bc86f605f919654046f71bc80f62e4938e1ad86f654147177c580f51bdc5f2523870a46746f301280f51addd6a03d469b01286834658501198c3de4e340f753f80f6762453b3d2a3aa14e9e69128cb161ce449b1a0937219892ba0fd932a2ae84a250e849a2eb943d126d10e4dc932a3a5849a3b78b921a644a34ca86b6741942a2ae84a250b86f24f28322086a86d1bcd372198a009128d37219892ba5dd9372126910e128a6b250f46ef2d7a3811add32a4dc849a93a8b5a50a94263b7910e2e49d6a50f8e5617c940e79490ba50c469b17c870a503466375a9f1650a956e50c91964dc849a50e8ede140943e128942e89a93ca3958ab60f790ba4ca9f0e8369425128ce562d488e2263905620e90b24689432248895a44f449b0129441021c07e02184390cbce3619943274e589aa4e842db10e9e3202b418f13380ad04bc0ca3d585ce48d80ca173817210e81b602b8f5604b82ca573412f03285ce3d595ce032817210e80ae2599a560c98e420098d69032c172259849a1ba8c8e32180ca7c5843a02b815204b86f613386ed04bc0ae7c586ba68b830e0b68925032c17212680ca10e40ff09286621a640cb1ba8c861269ff225980ca46581621e1878e1bd9e41032c6ea3259f7631c849a05c9bbe7fc89664dc93924e380ca46581c210a86ba0c39682128939a768881662b86b619780fd032c96612686ea32186f64e4812e2b18c9605c80ae13383664e3939242580ca4e789ae063412f1ba8c964e393723218c8e31c849a05c89664c780ee1bc86f64e980ae133a7360d9976e))) (q (q (ReplayFast.packedGroup 6 0x23cac203d40170eb801643783ae3d4801700583ae3c886e9005c30e5a080161b99f19005c3ae3218c8e0058f22032817213380ae105832e5338ce232e8b1e19d82d5005c0c60eb8f220328172008801602340c70eb817202b84c20c389165768c361a79ca23ed813e93689fe125408f0eb8f22032870a920808e0c340170eb8f2203284e60cb84ce03182b2005845630d8d667f3a57e1628596036432f1058c2e0cb42b313884e60eb8f2203286ca10595625ae86a619d9fce11282b10cbcc865ae40c70eb8f22133907e35d408f7c683fa5a0403f1298499004c02210e81b206a80ae054868a846870a00f80760eb808e48780c649b973a7a282962c08b22042801212f98ba6c340c700f843a00881b2846868a031914d023c70a10e802202b815206a868a02342a3560829f899926d016c5327a2926d00fc05a1c2843a00880ae06a868a00f8152023c02649b405b1c2843a00880ae05481aa1a28d6a0cb80275ce8025008c0ae10e81521a2808e18680867829d5e784805a0089f163089e8a453405b10e808e18680ae0549e127579e0a1a280760a7921e19486ae7ae805a0a8429f10e808e18680ae7829f160eb8e421ae408f037843a02380ae0548096071854a00880760d1829e30c818214e8e322e9434702b8036162921d0a7c43a02380ae0548096071854a008849a0a789a6168429f3908e4a2e984ba1ae408f0a7850a02383ae1ae8e42037800613685a223381f9023c0de00184da023a47a13b429f0d180760ee829d0d1c0de00184da91e84fd0a7c50a65b868e0378006136867e02b843a05485520a798ee0d189fe4d3429f2ad963e556a3ae8578ba60a78702390a32e00d43470d198ed154c076142996e00180ae10e815286a955a12685ca63b8ea60e8939914ec3ae38c86b9142c0de00184da1428e3a23345370e095cd142c0f62248e3a16844ff03d888e17b44f742a8dce17544f30f9800d13bc0f622485a1136dafe14299f1125dafe13d9ab9110de464fa442b23380f66f8a1fe6f2442701c97a22239bd1038c8ce03880f5104ca7e298891641f88c5008c02217343bf05483bd0f6c92e49843cf23480f50f1dc9603d43bf1d990aa3d643bb17284990e3cb6a42a82b909fc6aa236424309f82410e2c4f2161824309081d90e1c3220a5414b00a814a0a5432f465926d0c4dd0655ba3550bbcab22b0926d0b7ce2a08742bf49ba8423d640c7899819e01f95825ce810a03183ca8b393690a8df1649b42978999b3108ccb6a11141fb22480f5077c86a03d41db183983d072cab203d41bb26c8231066c59615f889502cc0121fd807602ca38e49f819902ccb9201d80b2066dbbe4f58dd6383407704093a20128075057c1023b88b5a0f693fa86a93560f793a1056cb8254b414f02b827a03c40fb3528129038c6b20619ffa01cc88a226979100dd122126402305697be05c815a7c58916008803635a803f3908d6d00dc0ae05380ce6bb40230568072126817224580ae008803616580f900dc172245815a0578072008809602b9ed600f83121268d1635b80e209b858600d84ca143819a0e19071066c6fe37d40fb2c08b2202596da02b814e2c286526bb858a0e1957a54d91228a4808e21f9909038c172245815a01c802205380e20a884fd038cd6e038838613f40e30e3832d00fc0ae2c78b0a2c58b021d09731008c41610780fa1a2802200f841a057815a2c79f1603c8f1a1548d5e35681ca13b897a0ee80e248e415f05c815a2c8868a24580ae066815e33da475066ccda886415f0578cf60a5415b056891605c8439060cabe974415b24c815a01c9caa245818205c80ae68b816333b8161060c91624c9caa30c8c2a20b817203d8b062c480ae17b85361688d761d9874e22686661868e2a391821e8014073245809601c8549058cc8635a40730259c8a01c415b056816205dc9ea0669019058c17219f415b24b89322c9963e7fc9d16126842a0af84ca4978426502402f1c189dd007c6220f180f5003d14e1269366573926e1038162003801e81c400f00b95ce49b8f5205680f60038499056de4200b926e3d494023958d164fd840e2d38f2228e8d361e3870a143402f79093f6573926e1038f223b88f5a2b1802e3808176056a0daa0680f64f88a9699e41771268e02573926e00b93f62d38f2292a80f683681764fb415b10393ee3808b8a79093f6573926e170815a431840e2389e424fd8b4e060892242d90be44a91b284a8b2e28d9b620ef41830e98005056c8e24898b4e42c9126468a70651789228838042204816a0e993f203d8ea22b3811e366827e51e8a2a05682ee013417723893f65738b4e05d90b245b91a29c18d462cba42e32f87da0ef41772388b72431817632fa4b24f887821f0909d05dc17628d9f8d003c18248493660039ed63d641831c18f2206094c24fd870a0079eb217c8069060c40e047870602993de836801e4fb8f5a2628c96a23979a31a8172125401f3cd800e75a81ba8879d6a) (ReplayFast.packedGroup 6 0x1ce5de3c7401b061801a01580e202b809201c81c60e781fa06e81ee37741873d380e2015818615540e300780e2006407301580720089a6e006407300681ae06880561a282ae42a838e719867e0659d5e01c80060fc8779065c05600681ae06882ae0e39c660a0801e42a826a0a3901206542af015801e02b852274591ee0ae428300681ae00789f601581a20e39c660b290aa09a80720a38586065ce3200d4073007826a01c9ff2132800501cc01e015801a06b9c6601c85ee75a81ae1a2936a00190fe1de40737259161006dd6a006805607f8289006c0561308196150801e49b9cba0ae90aa006803a4c0907e047849a01c80f631e81f9065c05610e418775a8015057dbee2249bcd015c17201582826f8815e11981960158282061860a09e84dd0a0c196015818679e860909cc2ae1238e426a041e369b9959065c19615980560078e9601d849a24581e211a9be231e9bca72e9ca21119bf664d925e29141e30078c2e115801a42a826a38c82b9070cdce7324197015859a00780e305490aa038415f03d807631e8499038c26a38d82b9015c15e7c5805603d80e207689ce272817255240e3038815f05c805601d9d6a06e40e305c805623d81c2038838e1598196078851a187815d078c17203d827a09c81ae8b484264da8c320f6419723d80e20e38056007819630d893e4c28c2272f913a1a4864d038c1c2018891669b946e03841c323d81c20189e7a7b241c3007838e42a8e3209a41974068de6745405701581c2065886e3ee8c8a3818916018856631b41c30078e7236d82b9065dd6a015a44611981c205c815e00788f62039a6e001806213d8195070c4161078061065c1961e19496268949d065d396268939d052c5621599c8d015c05611941434e489be4e740fb26a89c254340570079c96007817201d8dde0159f2e7238b1e15e83d24589f2e2c78b1a2c3886a2e182827409a41015c17201d8206377401f2be8b6a2d7801e03e805605c8076377a27a06e40736c4814261440572da801e06580fa2be8b5e01c84c2192828a015807501ccb6a00781e22d99f96065807202180fa1058b5e07181c203d811e104814a49b41c32da8b5e007888606e81f901cc00623380f6070995a01c9b15070c006070888e0a1c9965d641c361081426bf4197078907e30b80fa2d98b6a7e5801e2d78016586845606582860268eb608185ea11740fb2d98b6a078801e2d781da07084660bb907e03e42ef07682ee03d81c27e5846648d8ac2231886a0d489910bbc9ca26d9515078c01e2d78b6a2be81e210e80ae0709e0a0a3805607ec0ca3b841e30078b5e2da8b022be8f1605c807637781ba7f49f2e09c85a906ec0f690489b25454057377859608081ba110401f007816a2d98b6a3a5812a061859a7e580566dd88ea41f863a1268de205c80766f29be26fd8c7a1a98a4664d40572d98b6a007816a1669f965e69bca01988ce07e9be1007cb5e2d98b6a2c081e207080560e7827a820832e2988a7e232801e6f240572d780166fe8b6a07881c2015827a0e740572da81e22d980567ee8e4210a40572da81e22d78b660d180560d782ee054926e55681c65918096390a0c50bbc0ae7e582ee49b9ca2586a3310e7c5ee656839d0d7d162070405707883462da8b5e00580566568555015c01601543472da8b5e2d981c209e80060cb88ce79e9ffe05482ee49b955a7a9432f0019f9602592b27ff41e30cb84660cb85c22d780162d98b6a2ca8afa05c8076078939a4e4939e883912a44c90b645e89229e38d4623880f632f9fd24e541e30cb81e205c80762d78b662da8afa10383a249d9b260d180f60d7a27a54a435f2da8b5e10385c20058b2a238a70642d917289ba7b255443472d78b6a0c3432f60780ca0ee80750c3c0a613c40e74e99e4246595560c3832e03995310cbc32e2ad83460eb844a0d79c51112c86a081859615fa11e13043af9bf832d0d7cafa7254347741832f4e9834654c835e89a93fe439834654c835e89a830e0cb8706655432f0d195320d7a3822be80f655b95422a389e689a93fe0cb830e5578b7a081a2de1c1897632f94ca2168dfa0c690ad0d7d3a6076834654c832e0c3955e66799be8fda68e53294ea82b92010d1d196555830e039432f005830e1a0431352080f50c3d3a60129e41039c0e64e9910e557830e07694ca26a831253a87260dc9eea47390ce0cb8b5a8e097790cbccc646e951e7668a3e05b40e74e9910e2e483120cb8366039432f0c381da1bf97790c4c30e076977a0c381da7bd999d0c3d3a60c394ca98d93fe1c190e50c3c30e4d68aba0c4832207fa86d0c4e1aa5478aba5578dfa44393fe0d7a50a8a09f7a03d81ce216811e0c482810c3d55e4e9830e4cca7450c3d10e53a87260dc9eea2b691c603d9d0655b951e5b995410b5cb7697b8a510acc926001422f663864608b42639cd80ad04fca927509ec503fc016098852a03f40cb3d280c9005c3ae0058f22032c69603240c708895cd)) (q (ReplayFast.packedGroup 6 0x4fd42c70ad82c677a9539132c01a0fd82b112fc01a1e480e512ec17206e8d75055c9ce055420f33e820d128c2b20818289125c2020a34487054a1d1120c21e63c412301f832a0cf812206744770a9835a19ea77d119c6761b798de115cbda2f48485112d21e109cd6a01d440b075813d0fcc1ba01d435f068835d0e0c8ee0ba413f04f94e275583810fac01a06c893d04fc40a2ad813e5378b562ea413f0fa9d6a2ad8456045810a04f80e601294ee04092560fc81fe7c582965358a7e3ef82465368c720a743f30e083f24e2413f75a84260398b421128382204870252b831604f82c64e244571159f16535445775a8102039804a0de8102012845653b445f022824d109c10201294ee0e08426522444b037840a0fa4427039837a0d986690d8c1fe0d887f67bf440b0e083f64e2438310994e20e0804a53b438310994e20408426538840a4cf84265388aba77894d60e0844a0398f26115ce5642e9389110c0c208843834cf8426538844a039838211094da9a7a1aa53544434cf8426538844a0398f262ae838277881de8e094d62bd8afa110897232f845687791ce45e8d461748499115d33e10994e22ae8b8237c8dfa2a1832a52b444b1099d6a53844434cf84265388382270810110acf227518379109d33e4e283fe0e0441f9548439104dbbe01d440b55b94dd0fad38a0e0933e0fa83f30f793e10fac3aa0ac83db07f828d0f4ccfa01d43bf06c81d90e0c38253883be14093e10efc38288443ab09780050e2c3220d843838e08b5e03990963c88b2a2c0804a1c194ee52b83824f88e9e0e243a70ea83a63fa43bb04181120c881fe0a543af07982950e7cc7a040439b0ac81f6090438f3d480750e2c70a52243830c881fe0f243631fd81fe0f5435f05b82450d4c1de25f434705781de03d432f08694710bbc21e04842eb0778975088c222818412308881210b6c2229c642930888465076c292076428b0a281d90a3c28e076411704581d9042c10a07642cb1ad81d906cc1b207642b390b81d909ec27a076420708181d907fc1fe07641f307c81d907dc1f6076420308081d9079c1e6076419f06781d906ac1aa076410704181d9044c11207641eb07a81d909dc276076427309c8c7d0abce966ed402710780250a8c55a0e2425700682550a7cf262514287102859d0a0ce9617c426f00682b109ac01a24942670069c81097c01a38642532218851093c88621240f723580f5091c8c603d423723280f507bc82a03d41e320c80f5045c11603d41c322c80f506ecc9603d41af20d80f5068cc8a03d419732480f5061c8c203d410b04280f5043c10e03d411b04680f505ec87203d416f21b80f5057cabe03d4157057979d053c616180414b4d283de4fb406b029806a1dc853d04ec70a178413326388e22d38e5605b90560e6a699040c04a4658101047c78e0e440e375a80e5024c24e0914087039878e001405b1e4800500ed4c25a48f0900cc0a230e9f965c8827e3db401f022801e00c8c3a7e597227818e8d00cc08a00c9c7630c9dea215403300786ee007808a00c9e06212801a047854614c87ed00cc01e691808a006853200e805a04781da151a0a612680f200c941a047855e15897e100cc53239b8172159855a052810211a80fa00c805667d865a6fa405b016801d00ec01a021801e00e805b2399f1d00ec01e0d688b2006808a151803a0078a262158bda024850e0168471024c1da00e853200684d203ca11a055897603e803213e805b18c862e1b68e7a11d40334e083e267793d9007c08a006801e004803221288be016a58a021c4d2053405b0169eee259810a013808610e826e0a7408709d829d016e81648d40330048966022801a00c8086067826e55b805a780810a0a8405b259808a01640870078032006a42e10e403300494763949de9004c01e02280322139f1e1538e7a022884e2f59f1e929813205383ea55b801100cc01e02288be00c8af62d98b5e19b963e006808500cc8be58f801e022801a00c885619b8de20ae8b1275a808738a860690b8011015cf8600dc49269f403329d904628789ea22f963e007801a00c810a053841e13482e900cce7602280325db860500cc03251d401f0228c3a5c89f9609f8fa9006c05600d809210e801a30e9025006c056024843a00d8086007801aa0382ba30d8455006c056024801a076849a171817a607409300d8056021801a15280923d3801e1418f4a015803600681c20ae84460ef80e21c184a20c89811038c0923d3801a48d409300d80560a6801e09a8e7639ea6020b6403700d8f4e00d801e2ec4037024805600586ba04e8e7a024801a015801e19f80ae0d8803632d85362c94037038809201580ae054813a007844639e80ca006818602b95ce00d83821f785860f4418702b84be38587e214d848104ec09201580060088779024c092038c00600681da015828604a8252099981d024c1e2015800604e801a076825e0788056001813a024801a07682366eb987d) (ReplayFast.packedGroup 6 0xb184ce2e081de04694860ca87d2382a6e22a18b1608f411b077800e0db8e5637e831a1f3a7e693a410700e8e960168105044c01e0188e96016803a047800d041c39200340470468045016c436003403b00e805a041895d016c3e201641070fd8059036cf5612e4093063813d018c062039405b003806203980da024805a0ac819e06a828e07d80061e0813e1338ab62ea868a053804d03bc7e20a14093001800e93a84be01880e61e0813e13380da067810601f800e55b8afe2c0860205384069bd804e0e8a5f2042800e126839e2be82162bd810601a8b822e8801e024821e03b8e2664c4107036807e01880e6003a3820418afe2c0800612f8782067813e1019b49036c2c601880e600382b20a2854207681f607a80da0f1811601380061e0813e133814d036c2b207680de0a281ea07d81ce15084a201a800e55b803a2e080da04d8af62c0813a2ae8112013849a0c783320b881268cb867611b413b003956e04ea7ea387413b04e83de4d183a64d2413b4fb9ece4fa413793a800d036c45e09381aa0764093052803b00e82c600382b207f868a02440ab0ac81fe0a240932ad828aa1b819e06a9739021cbaa2be820225d8a7ea1b403b01a870a0fd93461c0933a00e80660fd800e4d79d6a039a7629a7813e9a29349020c13e09980e501adf160034067012800d018dd6a003405f01783226718eda013879e15a810e05e80d9011c10e013403b007807500cc4ce04f401f465800d004dd4e04f400f004870600e80860038046039801e00586720b4878e13a8e36092400f0118086018800e0f98031018c046039808619c878e0078da225982b61b180120059b5e479813e319a8420e287a217e8082024400f018804603980124fd800e0ff805a08440630078a8e01180e6004801601881ce019820601a952a1c29eda370890a0f090e22b88076431928101ac062019820607f804603980120078b4600583e64fba19244a9c6e3708255019c01e2a38046039801200583fe0f893f66d7813e8ae8255018c012018806a00480660fe8075019c06a019840e01180e6004801602a952a23b9d5a0a0825502ac06a4fd83e201180e602a805a0ac40ab01a93f60f88066103804603980aa01681b209040ab217899a0078a8e01180e6037849a31e88a64289c6e370808619c40a71be813d021c70a004406b01180e6004801e02983e601a940204d825501ac0120ff83e6019840e0e380460398362029801e2d18016760912644a90c6469806a969829501acae2397813e1f89f827d4a46a4fb4067241830e011808600440630c89b5e0f5813e1fd8069011c01201180aa018813a4fd406301980aa0189516011955200480160f880ca01d82c21c182ba530820694295290b0c06602a806254580ca01d89b200780de1268c7a22a83a200142bb01980aa0189516032807626c801a0f882b20ec801e205804655480122d180161c1824253089ee05a8dfa8c9a8aa095c70a19c406702a80625458046554801a004801e27e801602382564fd83e20ac82ca032870601d94c227b8dfa0ae952a3f59f7a04f885a133847e7e580660f342bb081828d095c012011813901ac70a01a406302a801a00482ba08483e24fd9b5e018813d084c2b2095406300480aa49f80460068322671806a0d29d3297799de084858e16e804e61880610aec04602a955200482ba0f893f66d7813e39a806a032955200580760d2a5de67481ce08694c20b095290d2cdce14c42bb006801e27e82b206c843a9c983e902ac01a004801e27e80a60ff84f20ac80a9095c2ca0ef40ab00681b210e83ea30e80a207682520b240477e88f363408d0a0118511027cafa2c682b9004c01210b401f004842e0d2953a108801e94480871c28033021949d007c70a04e93f601d8aae27a927e005949e27182560a08772039813e2d98e7a1c1854e0f882b202a8dca868a62a77a85de027801e00c83720678e423b9849a5629592131413b6d78139108c34a0fec70a52783c300580ca3d48282039439b099813d0d2c0a60f983fe13c93f22d8834a0069e0606c82b23a384390d2c34a04f80e61e080050dcd47a0e6824207a804d0d2c0a613c83fe0d283630b182b10d2c0aa0b1c4be00140ab13381b213040130fe83f60f793f607f801203982c601682b20d896920c5927e0d080ce090813e7c681aa06ca84218880aa9d883490d8c3de4fd834212c42c70b1834203384210b1c3de4fd83f607f8012039a2724b196927c683160b1834b04f83725a481fe0ac8b5200580769ba80aa12d91a292642c70f793f607f92c604fa2725a48012039927e00582c6188a7622cb9552468a83e0d8a842431952a32f9fae04542c70f793f607f82b20a5c1b20a240130f793f60d08016099813e27781fe89c969213680aa01a9eea4728fc20b184ca12680de0c581fe899801a49f83423c4834a045810a2a48eda0a5804e54e83c2134819e059801286844cb0f793f60d089de07f84ca0a344db0f79ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e822103ec05603580fa55b824d03ec056013802e15880c203581720ac802a04b807612680fa060a8ba84680f1060d56e8a2412f01581ca0779445015c04e00b857603582b2031810e3b6402f01382b200b805603141236809a821249bed015c02e013817201d82b2015804e0ac80d6048817204b802e030802a055cb8e005817201d849a277810e0e1805e31e806267d8e46064412f2e38c2a061a19660182da27a8322314412301382b2060802e013817201d82b2015c9ce26a89d20d4952900bd58600a804e0308122126815604b81a2030804e06e852616f87f6126817201d812200a80560ac802e0499be500bcc2a0619a4686582da601a6a600b41bb013849a0488b8203081720ac81ba07481be61c848e124979a070988d074c1725fd848e124979a61181c30d38186691a19638e9e360b641bf013822a0ac41bb01381220ac802a47c9865068c12201381720ac804a03f81260748085064c1925a882dd064c49258782dd059c0566f8415705c80762ad804a10a4123013817201d82b2273835204840c3013856e05c80760ac80c227383520554123273843203e40c3013855a15a841a035817201d82b2059819249080c2110808e06181c2068813e0d581d655e823e2c481ba880812274241bb8269ccd068c46a6ec871a6af4193013856e0ac81839c09891059c04e156802a03c40d7013802a02581be022804e05c80760ac802a0358016126812e27389c227481e254540d775a808a013817201d82b212680d607889cea1940d700a804e0ac8172126808a025807605980d604bc2725e640d705c807627380fa0d4856203c404f0138449028d25235c8075013c216005802a12681f606481a20138fce07d821606481a200a82621a2976e02b84d20608016061a19627a812e3018c86028848208780d631440a301d8e42028412f2d889ea2fa8dba601812e58f8aa6120404f00a82621a280ae134818231685821618c0606e80c2061a19601398f20b98dba76f41bb09081b23b680c5068c19207d8216005802a098885686f89ea06881ba08b841a5db807639089820288ec108bda460858016126802a3f341930858016126802a02281923f3421700a82160258439085c1f6084956e21542132ad8e422e94193025808a064420b08284d216d41f730a844907cc57a16480ad07bc5721b841ab44886860c285661c681a907ac0ca03f8db202741e710e81bf15680f106ad2aa5bf9786660419f1c28139064c2a2225418f0fb8085044c112021417b10e80ae0258485059c04a0de40a35ab965634b96c900acf6e1c2802a30e80a286f8416059817a27780aa49b417b27782b105dc60204f40ab02a81fe067a2660a3810a013405b1f78059059c02a7e58b5609f405b0ac9e6207fa0ba0cd9a3d00ac0a230e802a016818d00ac70a49b81aa147819206c80a2105802a5ce837e079816500ac19206c81be10580a200a963e0288c3a05d84168c89862060a6160138a86094817906fc0a21058a8200a81be07c9db506fc4160288a8200a97be7a2402b00a83ad06ac70a49b819206c80a230e841606a828a079973a05d963e06c80a230e818206f84160eb9db506fc21e07c824106ac1b2135976d064c70a277418f10c8252950a32276f416f27489aa54a416305c8075003c00e10f415b003a1f1050c00e05041570038325053c00e1b3414b003876d04ec00e4e0413700391e104cc00e77741270038969047c00e7f8411b0039d0d044c00e5f3410f0039211041c00e06440ff003939503bc00e4e740d30039385032c00e4e440bf003939902dc00e4c7409f00393a9021c00e4d9407b138813d01ac1ba0d1406705585d9016c1ca2a8825100ece423928ba603f402f09b8bd206d845a00b80ae0008006133836500bc1b206d802e390800e38181b206d802e00e852612680024e08bd211680762fa805a05b815e0d780f607b8dee826a6e285b84720198706043862a03b9f01019cbea2f48002259870e5729f01016cc7a2739be100bc03a12680022f480762fa8e06016802e37b8e4e2ad815e005806100bd19a005806207b802d018cc7a2739bed016ce060688c5627380ea5e682220b680be2b1815a0059bf900ec172058402f05b815e0914003032800200b80620038002126938275a801601d8b6a00681b2174803a17581be47b8f6e02d85266c78006196822d00ec00238d802f00689660bf829a39d8dae47b8dca371952206da13601e8302060976e0c78059000c00e4e09d6a005801a2599dea00082fe0a68e7636b91ee371a33654881a606d81825db845200e82520164003018800e4e0806600681b275a896638d800208c802e18a406738d85d611c8f6e47b40639138e36027405b05ba6e100ec9660aa833e869401f2168245003c06a003956e00e800e00780760188e960168112526949227981060d9806652a81325258ab60469336034803a0038b9202183de0ab411b00e94aa395949a0038b927bd82ae42e800e2ad803a) (ReplayFast.packedGroup 6 0x204888a176a5860208276159989a047985501bc88a304808201b817a149851e61597ea15c97fe124849905ec08a304888a01b981e14b81076688132126858a284406f096891201b881e729810505ccd0e077818601741670778185009c1660094003009800207a416f0008179019c06600941630998025055cf86009414b0a78025050c026000814904ddf5600941334928025049c126009412b4158025048c002809411b0009e09045cfc6009410b2b68025040d1de00940fb849802503ae24600940d75188025032dd8200940c30009c7502ec5d200940b300081c502ac9b2009408b34e8025020cd1e009407726e802501cc9c2009406b31e8025017c1ba0094043000a685009c026010405b39a8e5602040471c180b5009c00200981020504043009804201180fe04081de09480c5011c042009804601d80c5011c00203288e2010806a0278b7a017802601191c647391d2433913601d80ee2cca2f60988a3228d8e6a4409de60da81ce068404701c806a027805e011a3820858b027ba99d2034404701c806a017805a449808a32f8045022c002253809e032813696b8e6a0e6405b03b806a027810e017a20e09880be7ba995e034404701a809e01780460349eea0984047000912a009816202280fa1fa820a098800243180ca03b8b322388072010808e058806a0278b7a043802639a805a0739de6216895608d82460da80468468332107405b1fa947251f836a01191065e695ba08e9641010c002009816202280ca017810203b80c601091264319d7a02c80fe238a25601680a902cc06a027805e0f4821e0869eea83c87ea03440ab000805e032810203b80424499d7a00980c6058807201a809e04380aa02c81ce02f822a7ba80d262194722c08a2102cdfde6be408b0008d3204a40730098102277406b0e3804a2778025017c102005405b32f802d013c0020324027000805e03280d2040801603b8b722cc805a0d0804e03f8026238808a02180b20278dfa07f81c201c806a0468e6a0da91c6814a0d102cc38e016408b01380fe04080ee009805a017838e00083b203288e203b8b322dc8016034809e0538dfa07e80e63959e263ca91ce4748a3228d90ce44283b6779404f000805a04080ee01780d204380ca02281fa093804e039809e05389ae2a588fd022c05a04383ba022405b040805a49b406b7ba81c1016c00204080ee02d8a9a005805a04380ca058806a02c80fe080808a899807e08340b3010912e421912643189ae02a9fae0738cbe0a3931a112406b040816201a800200581fa02c83f204d8cbe109406b016810e080808a0baa26601f810a1b5405b040806a0178162076828a03081ce104805a12880fd016c00203b801603280aa0b2811602e8132016406b058806a04080c300080ee03281da0a2812a00989ae08080b901ac10200080c203b801603f80ca05881da0a281ce02a806a02e40c305881020a2820245340bb0b2926d02ac44e788406306380ed017c1025f68002032810203b805e018801601a804244990c602aa3f603f40ab00080ca7c19e21022c162125406b05883da043811602a406304081fa05f80e5017c10200497d9009c002009404f0b2806900ec4ae1264027032898a03f40037c58192013805e035803a00080ba01880c200a802e0668026159857215e849a7c581baa0f81e205b81aa0228155009c05e03580c200b802a06680ae09084d20228025013c05e035816201340c3017893d018c05e035817201780d6018802e24f4063062803a02e80ea0588572126806204880c20c4816d03ac0d6013805f7c580ba035805e03a819e06981b61a280c65ce85a607c802a30883c9067c0ba03580c6017868a06d8ed903ac05e00e8449017df1605880ba03581b612680c6000818a00e89de043a84201781ba01840c3030839500ec03a02e8212277403b067849a00080e602e8e3a0fc8e4200e80ea189419f126818a02e85d200e8706390826a5ab9b0e5aa979e0729eae09c403b0d6870a38e819e954803909ac0ba27489ce0c480ed072c0ba79e829205c41870728245000dd6a000405f043805e031413f061813d044c712044405b016813d036ceae04f4077036807501ac06a01d420f0838075099cd160af42636d7813d097c7121cc42571c48375033c0ce04f42532f88075052cd16052424f33c807504cc71204c424b179813d08fc71209742339a2813d08be81a04f41273458125046c712046422b96c813d088c7120d9421f01d98fa04f42177bd813d07de68e04f41e311e813d075c71295641d3111813d070d2c604f41bf0c1813d06ecd163d641b31c487f9000c0ba277870a00041a3277a5de031419303180b9062df1600541876d780c5060c91600a4053014818905cc02a24f412f245843902ec0ba035df160ea80ce001870a09a40c315f838102ec1b20ac804f013893d015c15e0d7404f00a843900bc04e0ac817203580c200b805603e843201d802a273956e0948c2a126a8ba)) (q (ReplayFast.packedGroup 5 0x6f881ee00d4003126800200a803a01780061a99b1a02f803e7f2400704e8002001803a0079c06191865e6d999420a9809a8c882fa2f687068c2401f00e80e6001822209b813a000801e02f8fb68c88bda00c8055007c06a04e89fa368801e5ea84ae1279b1e6a2851e119856a102401f04ea16e65282ce0b280426fd4003039800600e849a01989fa000813a3689a1270184aa19597aa85b9949000c04e039849a019806e00a870a02d805e00780ba10080ee0128166000406f01a96f9017c15e391806a702401f1c080d21c280b60c580662a489e6013802a039805e03b804a0278e5637e806e05080fe049810a00782d501bc04e00a820600f9bfa6f2881605c8351017c0e60138b9201b805e035406f00a870a02d870203480660138076883912675e800600e8c3e44a90b601b80fe01c8e0208b40730fb9eea021a83e027406f01380760398b4a04388e20408922027816a029843a08f82b1019c49a039804e043802a00e80be65b8fb603b82b601d80660bc87020bd80b603483162f780de058a181019c0be00e800665b8aaa7698afe09b8222019824a03140670ac8091015c63a00e822202f8aaa3ed9da606f81761b6a309010c072013403f01380aa01d814205980ed00ec02a00e86aa38d8e3a00fa182126403f00f803a3758dda36f86aa38d8e3a388870a58f8e3e010806601f84820bb827a1a280a20158652301406710e85ae014c2b201380726fe403f00e86aa38d8e3a1c2960a00f849a5ad960a1298492594962249081e500fd6b656a84aa126403b014803e00e802a38e8e3604e8066208806e1458499019c05209b803a00a8e3a38d80660ac857e089406709b82b200b8065014c05238d802a00fa602388813a1149d6204880e6020c04e03580ed014ce3600a803e9808e3a04e849a114a4c6115805201bda16195994d00fce3618d8e3638e80061af802a1269a16860863e11d9b6d00ec02a38e8e3600e9b22685803e702403b00a8e3a38da6026c897ae00e9c0900ac69a005400f1629cb5002c0b2002808a01b9afe00a8105002c0b201b852614785660209bd661581560968c16030815a003989a00282762fb97a5030c006195865a65180c270440b301b8082046811e15981526f5809702580b1047c06e020811e19089166f5411f159811b01b808a6bf812e025815202c406f0228c72204888a176806e05e8132165987e047811a607417b31c881222285da020a58605e825a159985505ecc72) (ReplayFast.packedGroup 4 0x3481b237e9eea0c6968a471a362710402b013801a00280ee00980fe00881de2e180762cc8016000810e00380b63b7832200a80d20978dfa8348a8a02f8b66372a1a26cf81ae177402b00380b60c8801a00280ee00980fe00881de0238b860cb8b1699f4023013801a002801603b8b32032912675e9eea00880d1009c04e2cc88e203a401b013800600981f63b78086039801a00c802a02f8b3e002801603b813e01da20e04d8a8a0ac912603f87064178206034814e37e831a75f8cbe16c8462949402b00180e62d98dca074402700380b5008c00e011401f0138d9a3728aee02f400f0009d6a018804e002801603b80762a6a12a4499d7a016800e04a80fd003c0168fd82327ba9691002c0e2001ce96000c002390802a0028006014400b0008c7200a80e63908e4a6c8800a012849a02e804e027814a03f9ebe6fe82062be80aa0ba400b3908081001c00209b80e605f8e42392870a7c380cd000c002039849a060800609b802205f800a01a800e03c860a0518346050400f02c855a1598025002c612146807a025400700081821268006112800a6c481ee6a1848a681400b0008006112818202b849a002800d001c0020ac8182126804205b829200b99fa))) (q (ReplayFast.packedGroup 3 0x80060039ed2027401701380ee01d8016003809e43290c6469912688380fa02f8a9a94480b6039870a088a07d001c00a00180d200680fe077804e03b8b3200580ca44b9086216800e027849a01a811602fa512000401b01380ee01d801621680860c6800e02780029449fa202f8cbe2798a8a85a82d5001c00a003809e006800603680e5006c01a03b8016003809e0008f360078299006c08603b83ee02d8ac6031800e027810e0b280f606580022b1870a7e8956a075a885003c04e2de8ede003801a39a80b6002801603b8b3201d802603f8022077802a02181120958706) (ReplayFast.packedGroup 1 0x80860028005000c04e00280ee000800e02780121fca63a0ce83d60058cbe073a0a2a0f80fd001c3b25f68003))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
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
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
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
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1854:=zu 35 0 [39,43,51] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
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
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2473:=zu 47 1 [45,43,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h16 h32 h54 h78 h84 h87 h92 h96 h104 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31449 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z795 16),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [5,20,23] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [51,53,54] [] 0 0 (by decide)) u54 54) u118 118),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z167,(zb 42 2 (by decide)),Z167,Z167⟩,⟨Z1101,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96),Z1101,Z1101⟩,⟨Z1939,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Z1939,Z1939⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z335,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨Z1267,(R (R (zp false [17,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1267,Z1267⟩,⟨Z2176,(R (zp false [17,39,63] [] 0 0 (by decide)) u104 104),Z2176,Z2176⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨(R Z508 u78 78),(zp true [7,35,55] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [3,17,23] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,39,51] [] 0 0 (by decide)) u104 104),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z926,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z926,Z926⟩,⟨Z1775,(R (R (zp false [5,33,53] [] 0 0 (by decide)) u54 54) u118 118),Z1775,Z1775⟩,bk49.2.1.2.1.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1142,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),Z1142,Z1142⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R (zp false [9,51,53] [] 0 0 (by decide)) u54 54) u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u54 54)⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1313,(R (zp false [23,39] [40] 0 0 (by decide)) u104 104),Z1313,Z1313⟩,⟨bk43.1.2.2.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u124 (R u92 (zu 59 1 [63,51,27] (by decide)) 92) 124)⟩,⟨⟨Z565,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z565,Z565⟩,⟨Z1506,(zp false [3,20,51] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z981 87),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1833,(R (R (zp false [6,24,53] [] 0 0 (by decide)) u54 54) u118 118),Z1833,Z1833⟩,(zl 51 0 [50,49,55,35,19] (by decide))⟩,⟨⟨Z267,(zb 55 4 (by decide)),Z267,Z267⟩,⟨(R u87 Z1185 87),(zp true [37,55,61] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(zp false [17,20,51] [] 0 0 (by decide)),Z2048,Z2048⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1338,(zp false [29,57] [40] 1 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u104 104),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1529,(zp false [3,29,63] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [29,33,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 37 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1065 u23 23),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,(zp false [9,18,29] [] 0 0 (by decide)),Z1879,Z1879⟩,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨(R Z297 u78 78),(m.conC 6 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1201,(zp false [6,63] [46] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2065,(zp false [17,24,63] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨Z471,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z471,Z471⟩,⟨Z1358,(R (R (zp false [53,57] [46] 0 1 (by decide)) u54 54) u118 118),Z1358,Z1358⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u104 104),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z762,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z762,Z762⟩,⟨Z1584,(zp false [5,9,17] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.1,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1731,(zp false [5,23,29] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [53,54,57] [] 0 0 (by decide)) u54 54) u118 118),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z178,(zb 44 1 (by decide)),Z178,Z178⟩,⟨Z1109,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1109,Z1109⟩,⟨Z1956,(R (zp false [9,29,39] [] 0 0 (by decide)) u104 104),Z1956,Z1956⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R u87 Z343 87),(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1283,(zp false [17,63] [46] 0 1 (by decide)),Z1283,Z1283⟩,⟨Z2196,(R (R (zp false [17,53,57] [] 0 0 (by decide)) u54 54) u118 118),Z2196,Z2196⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,38,55] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1466,(zp false [3,17,51] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u54 54) u118 118),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 25 1 (by decide)),Z35,Z35⟩,⟨(R Z931 u84 84),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1781,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u54 54) u118 118),Z1781,Z1781⟩,bk113.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 51 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1146 u118 118),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2006,(zp false [9,57,63] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z366,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨Z1317,(zp false [23,63] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨(R u43 Z2225 43),(zp false [18,29,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1513,(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),Z1513,Z1513⟩,⟨bk45.2.2.1.2.1,(zp false [24,30,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 63 1 [61,55,47] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 33 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z993,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z993,Z993⟩,⟨Z1853,(R (R (R (zp false [6,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),Z1853,Z1853⟩,(R u124 (zu 51 1 [49,59,35] (by decide)) 124)⟩,⟨⟨Z271,(m.conC 2 (by decide)),Z271,Z271⟩,⟨(R u87 Z1189 87),(zp false [3,17] [46] 0 1 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,(zp false [17,23,29] [] 0 0 (by decide)),Z2053,Z2053⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1342,(R (R (zp false [30,53] [40] 1 0 (by decide)) u54 54) u118 118),Z1342,Z1342⟩,⟨bk43.2.1.2.1.1,(zp false [18,57,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨(R u16 Z674 16),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,(R (R (zp false [3,33,53] [] 0 0 (by decide)) u54 54) u118 118),Z1539,Z1539⟩,⟨Z2435,(R (zp false [29,39,63] [] 0 0 (by decide)) u104 104),Z2435,Z2435⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1071 87),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1887,(R (R (zp false [9,20,53] [] 0 0 (by decide)) u54 54) u118 118),Z1887,Z1887⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23)⟩,⟨⟨Z309,(zb 62 4 (by decide)),Z309,Z309⟩,⟨Z1220,(R (R (zp false [9,53] [40] 1 0 (by decide)) u54 54) u118 118),Z1220,Z1220⟩,⟨Z2069,(zp false [17,29,57] [] 0 0 (by decide)),Z2069,Z2069⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨Z478,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z478,Z478⟩,⟨(R Z1383 u28 28),(zp false [57,63] [46] 0 1 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u118 118)⟩,⟨⟨(R Z774 u80 80),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1609 87),(R (R (zp false [5,9,53] [] 0 0 (by decide)) u54 54) u118 118),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [33,51,53] [] 0 0 (by decide)) u54 54) u118 118),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1755,(zp false [5,23,57] [] 0 0 (by decide)),Z1755,Z1755⟩,bk49.1.2.1.1.2.2⟩,⟨⟨(R Z188 u84 84),(m.conC 4 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1967 u54 54),(zp false [9,30,51] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z353,(R (R (zp true [14,31] [16] 0 0 (by decide)) u32 32) u96 96),Z353,Z353⟩,⟨Z1299,(zp false [18,63] [40] 1 0 (by decide)),Z1299,Z1299⟩,⟨Z2203,(zp false [18,20,23] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1477,(zp false [3,18,23] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z936,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z936,Z936⟩,⟨bk43.1.1.2.2.1.2,(zp false [5,57,63] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,bk113.2.1.1.1.2.2⟩,⟨⟨bk65.2.2.1.1.1,(zb 54 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1177 87),(zp true [35,37,38] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(zp false [17,18,29] [] 0 0 (by decide)),Z2018,Z2018⟩,(R (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) u118 118)⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1327,(R (R (zp false [24,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1327,Z1327⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,29,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1517,(zp false [3,24,29] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 35 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1001,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1001,Z1001⟩,⟨Z1859,(zp false [9,17,24] [] 0 0 (by decide)),Z1859,Z1859⟩,bk49.2.2.1.2.2.2⟩,⟨⟨Z277,(zb 61 0 (by decide)),Z277,Z277⟩,⟨(R u87 Z1193 87),(zp false [3,51] [46] 0 1 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2057,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u54 54) u118 118),Z2057,Z2057⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 Z1346 92),(R (zp false [39,51] [40] 1 0 (by decide)) u104 104),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54)⟩,⟨⟨(R u16 Z683 16),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1552,(R (R (zp false [3,51,53] [] 0 0 (by decide)) u54 54) u118 118),Z1552,Z1552⟩,⟨Z2473,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u54 54) u118 118),Z2473,Z2473⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 41 0 (by decide)),Z158,Z158⟩,⟨(R u87 Z1082 87),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk45.1.1.2.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u87 (zu 54 1 [55,52,22] (by decide)) 87)⟩,⟨⟨(R Z325 u23 23),(zp true [7,28] [32] 0 1 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1230 87),(zp false [17,23] [46] 0 1 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2075,(R (R (zp false [17,30,53] [] 0 0 (by decide)) u54 54) u118 118),Z2075,Z2075⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z488,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z488,Z488⟩,⟨(R u92 Z1389 92),(zp false [3,5,29] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 62 0 [63,58,54] (by decide))⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u87 Z1613 87),(zp false [5,17,29] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [39,51,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 21 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z901,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z901,Z901⟩,⟨Z1770,(zp false [5,29,33] [] 0 0 (by decide)),Z1770,Z1770⟩,bk113.2.1.1.1.1⟩,⟨⟨(R Z192 u84 84),(zb 47 3 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1132,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),Z1132,Z1132⟩,⟨Z1987,(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),Z1987,Z1987⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨Z357,(zp true [14,47] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1305,(zp false [20,63] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u124 (zu 59 1 [57,63,51] (by decide)) 124)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1494,(zp false [3,18,51] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk45.2.2.1.1.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 63 0 [61,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 28 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z960,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z960,Z960⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [6,18,39] [] 0 0 (by decide)) u104 104),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z261,(zb 55 1 (by decide)),Z261,Z261⟩,⟨(R u87 Z1181 87),(zp true [35,47,55] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2043 u104 104),(R (R (zp false [17,18,53] [] 0 0 (by decide)) u54 54) u118 118),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104)⟩,⟨⟨Z382,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z382,Z382⟩,⟨(R u92 Z1334 92),(zp false [29,33] [40] 1 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,30,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1525,(zp false [3,29,33] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1015 u28 28),(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1867,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),Z1867,Z1867⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z289,(zb 61 3 (by decide)),Z289,Z289⟩,⟨(R u87 Z1197 87),(R (R (zp false [5,53] [40] 1 0 (by decide)) u54 54) u118 118),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2061,(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),Z2061,Z2061⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60)⟩,⟨⟨Z455,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1350,(R (R (zp false [51,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1350,Z1350⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨Z724,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [3,54,63] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R (zp false [30,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 41 4 (by decide)),Z162,Z162⟩,⟨Z1096,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z1096,Z1096⟩,⟨bk109.1.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z331,(zp true [7,47] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R (R Z1253 u84 84) u96 96),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [17,33,53] [] 0 0 (by decide)) u54 54) u118 118),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z501,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z501,Z501⟩,⟨(R u92 Z1395 92),(zp false [3,9,33] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1617,(zp false [5,18,29] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [39,53,54] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,47,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,20,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(R (R (zp false [51,53,57] [] 0 0 (by decide)) u54 54) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,(zb 42 3 (by decide)),Z172,Z172⟩,⟨Z1103,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1103,Z1103⟩,⟨Z1943,(R (R (zp false [9,24,53] [] 0 0 (by decide)) u54 54) u118 118),Z1943,Z1943⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R u87 Z336 87),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1278,(zp false [17,63] [40] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2177,(R (R (zp false [17,51,53] [] 0 0 (by decide)) u54 54) u118 118),Z2177,Z2177⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨(R Z510 u78 78),(zp true [7,37,38] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [3,17,24] [] 0 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk109.2.1.1.2.2.2,(R (R (R (zp false [23,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z927,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z927,Z927⟩,⟨Z1778,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),Z1778,Z1778⟩,bk49.2.1.1.2.2.2⟩,⟨⟨bk1.2.2.1.1.1,(zb 48 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1143 u118 118),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1994 u118 118),(R (R (zp false [9,53,54] [] 0 0 (by decide)) u54 54) u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R (zl 55 0 [54,53,63,39,23] (by decide)) u54 54)⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1314,(zp false [23,51] [46] 0 1 (by decide)),Z1314,Z1314⟩,⟨bk43.2.1.1.1.2.2,(zp false [18,24,51] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(R u124 (R u92 (zu 59 1 [63,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1507,(R (R (zp false [3,20,53] [] 0 0 (by decide)) u54 54) u118 118),Z1507,Z1507⟩,⟨bk45.2.1.2.1.2.2,(zp false [24,29,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 11 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z986 u84 84),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1837,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z1837,Z1837⟩,(R u124 (zu 51 1 [50,55,59] (by decide)) 124)⟩,⟨⟨Z268,(zb 57 0 (by decide)),Z268,Z268⟩,⟨(R u87 Z1186 87),(zp true [37,55,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R (R (zp false [17,20,53] [] 0 0 (by decide)) u54 54) u118 118),Z2050,Z2050⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z402 u104 104),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1339,(zp false [29,63] [46] 0 1 (by decide)),Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R (R (zp false [18,51,53] [] 0 0 (by decide)) u54 54) u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1536,(zp false [3,30,51] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u54 54) u118 118),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1067,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1067,Z1067⟩,⟨(R Z1884 u104 104),(zp false [9,18,30] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R Z298 u78 78),(zb 62 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1213,(zp false [9,23] [40] 1 0 (by decide)),Z1213,Z1213⟩,⟨Z2066,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),Z2066,Z2066⟩,(R u124 (zu 57 1 [59,61,49] (by decide)) 124)⟩,⟨⟨Z472,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z472,Z472⟩,⟨Z1360,(R (R (zp false [53,63] [46] 0 1 (by decide)) u54 54) u118 118),Z1360,Z1360⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (R (zp false [20,51,53] [] 0 0 (by decide)) u54 54) u118 118),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118)⟩,⟨⟨Z767,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z767,Z767⟩,⟨Z1585,(zp false [5,9,18] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.1,(zp false [30,57,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 19 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1742,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u54 54) u118 118),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 44 2 (by decide)),Z180,Z180⟩,⟨Z1112,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),Z1112,Z1112⟩,⟨(R Z1964 u54 54),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u54 54) u118 118),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R u87 Z345 87),(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,(zp false [18,29] [46] 0 1 (by decide)),Z1286,Z1286⟩,⟨Z2200,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u54 54) u118 118),Z2200,Z2200⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,47,55] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1467,(R (R (zp false [3,17,53] [] 0 0 (by decide)) u54 54) u118 118),Z1467,Z1467⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,51,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 25 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z932 u84 84),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1782,(R (R (zp false [5,53,54] [] 0 0 (by decide)) u54 54) u118 118),Z1782,Z1782⟩,bk113.2.1.2.1.2.1⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 51 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1147 u118 118),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2008,(zp false [17,18,20] [] 0 0 (by decide)),Z2008,Z2008⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1324,(zp false [23,63] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1514,(zp false [3,23,51] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [24,33,53] [] 0 0 (by decide)) u54 54) u118 118),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z995,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z995,Z995⟩,⟨Z1854,(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),Z1854,Z1854⟩,(R u124 (zu 51 1 [55,59,35] (by decide)) 124)⟩,⟨⟨Z272,(m.conC 8 (by decide)),Z272,Z272⟩,⟨(R u87 Z1190 87),(zp false [3,23] [46] 0 1 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(zp false [17,23,30] [] 0 0 (by decide)),Z2054,Z2054⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z406,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z406,Z406⟩,⟨Z1343,(R (R (zp false [30,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1343,Z1343⟩,⟨bk43.2.1.2.2.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z676,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z676,Z676⟩,⟨(R Z1540 u32 32),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u16 Z2453 16),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u54 54) u118 118),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 39 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1072 87),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1888 u104 104),(zp false [9,20,63] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23)⟩,⟨⟨(R Z321 u23 23),(zp true [7,11] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1224 u23 23),(R (R (zp false [9,53] [46] 0 1 (by decide)) u54 54) u118 118),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2072,(zp false [17,29,63] [] 0 0 (by decide)),Z2072,Z2072⟩,(R u124 (zu 57 1 [59,49,25] (by decide)) 124)⟩,⟨⟨Z480,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z480,Z480⟩,⟨(R Z1385 u28 28),(zp false [3,5,6] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,57,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u118 118)⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,(zp false [5,9,63] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [33,53,54] [] 0 0 (by decide)) u54 54) u118 118),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z883,(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z883,Z883⟩,⟨Z1756,(zp false [5,23,63] [] 0 0 (by decide)),Z1756,Z1756⟩,bk113.1.2.2.1.2.1⟩,⟨⟨Z189,(zb 47 0 (by decide)),Z189,Z189⟩,⟨Z1124,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1968 u54 54),(zp false [9,30,57] [] 0 0 (by decide)),(R Z1968 u54 54),(R Z1968 u54 54)⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨Z354,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨Z1301,(zp false [18,63] [46] 0 1 (by decide)),Z1301,Z1301⟩,⟨Z2204,(zp false [18,20,51] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u124 (zu 59 1 [58,63,51] (by decide)) 124)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1489,(zp false [3,18,24] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(zp false [23,54,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z945,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z945,Z945⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [6,17,39] [] 0 0 (by decide)) u104 104),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z244,(m.conC 3 (by decide)),Z244,Z244⟩,⟨(R u87 Z1178 87),(zp true [35,37,47] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,(zp false [17,18,30] [] 0 0 (by decide)),Z2020,Z2020⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u118 118)⟩,⟨⟨Z372,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),Z372,Z372⟩,⟨(R Z1328 u28 28),(zp false [24,63] [40] 1 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,30,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1518,(zp false [3,24,51] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [24,51,53] [] 0 0 (by decide)) u54 54) u118 118),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 35 2 (by decide)),Z87,Z87⟩,⟨Z1002,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1002,Z1002⟩,⟨Z1862,(zp false [9,17,29] [] 0 0 (by decide)),Z1862,Z1862⟩,bk49.2.2.1.2.1⟩,⟨⟨Z283,(zb 61 1 (by decide)),Z283,Z283⟩,⟨(R u87 Z1194 87),(R (R (zp false [3,53] [46] 0 1 (by decide)) u54 54) u118 118),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2058,(zp false [17,23,63] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1347 92),(R (R (R (zp false [39,53] [46] 0 1 (by decide)) u54 54) u104 104) u118 118),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [20,24,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1554,(R (R (zp false [3,53,54] [] 0 0 (by decide)) u54 54) u118 118),Z1554,Z1554⟩,⟨(R Z2482 u104 104),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u54 54) u118 118),(R Z2482 u104 104),(R Z2482 u104 104)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 41 1 (by decide)),Z159,Z159⟩,⟨(R u87 Z1083 87),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk45.1.2.1.1.2.1,(zp false [9,23,33] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z328,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),Z328,Z328⟩,⟨(R u87 Z1231 87),(zp false [17,29] [40] 0 0 (by decide)),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,30,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z489,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z489,Z489⟩,⟨(R u92 Z1390 92),(zp false [3,5,51] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.1.2.1.2.1,(zp false [23,24,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1614,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z1614,Z1614⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [39,51,54] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z906,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z906,Z906⟩,⟨Z1771,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),Z1771,Z1771⟩,bk113.1.2.2.2.2.2⟩,⟨⟨(R Z193 u84 84),(zb 47 4 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1133,Z1133⟩,⟨(R (R Z1990 u104 104) u118 118),(R (R (R (zp false [9,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1306,(zp false [23,24] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,23,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u124 (R u92 (zu 59 1 [57,63,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1497,(R (R (zp false [3,18,53] [] 0 0 (by decide)) u54 54) u118 118),Z1497,Z1497⟩,⟨bk45.2.2.1.1.2.2,(zp false [24,29,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z962 u23 23),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 51 0 [50,55,19] (by decide))⟩,⟨⟨Z262,(zb 55 2 (by decide)),Z262,Z262⟩,⟨(R u87 Z1182 87),(zp true [37,38,55] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2044 u104 104),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104) u118 118)⟩,⟨⟨Z385,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z385,Z385⟩,⟨(R u92 Z1335 92),(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1526,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),Z1526,Z1526⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [29,30,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1042,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1042,Z1042⟩,⟨Z1873,(R (R (zp false [9,17,53] [] 0 0 (by decide)) u54 54) u118 118),Z1873,Z1873⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z292,(zb 61 4 (by decide)),Z292,Z292⟩,⟨(R u87 Z1198 87),(zp false [6,29] [40] 1 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2062,(zp false [17,24,51] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u124 (zu 57 1 [56,59,61] (by decide)) 124)⟩,⟨⟨Z459,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z459,Z459⟩,⟨Z1351,(zp false [51,63] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (R (zp false [20,30,53] [] 0 0 (by decide)) u54 54) u118 118),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u16 Z726 16),(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [3,57,63] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (zp false [30,51,53] [] 0 0 (by decide)) u54 54) u118 118),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 41 5 (by decide)),Z163,Z163⟩,⟨Z1097,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1097,Z1097⟩,⟨bk109.1.1.2.1.2,(zp false [9,23,63] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u87 (zu 54 1 [55,62,22] (by decide)) 87)⟩,⟨⟨(R u87 Z332 87),(R (R (zp true [11,31] [16] 0 0 (by decide)) u32 32) u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1254,(zp false [17,51] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.1.1⟩,⟨⟨Z505,(zp true [7,35,37] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1401,(R (R (zp false [3,9,53] [] 0 0 (by decide)) u54 54) u118 118),Z1401,Z1401⟩,⟨bk109.1.2.2.2.2.1,(zp false [23,30,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u87 Z1618 87),(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.1.1.1,(R (R (R (zp false [39,53,57] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [5,20,53] [] 0 0 (by decide)) u54 54) u118 118),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u54 54) u118 118),Z2522,Z2522⟩⟩,⟨⟨Z174,(zb 42 4 (by decide)),Z174,Z174⟩,⟨Z1106,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1106,Z1106⟩,⟨Z1944,(zp false [9,24,57] [] 0 0 (by decide)),Z1944,Z1944⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨(R u87 Z340 87),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1279,(zp false [17,63] [40] 1 0 (by decide)),Z1279,Z1279⟩,⟨Z2178,(zp false [17,51,63] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨(R Z511 u78 78),(zp true [7,37,47] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [3,17,29] [] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z929,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z929,Z929⟩,⟨Z1779,(R (R (R (zp false [5,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),Z1779,Z1779⟩,bk49.2.1.1.1.2.1⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1144 u118 118),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R (zp false [9,53,57] [] 0 0 (by decide)) u54 54) u118 118),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨Z363,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),Z363,Z363⟩,⟨Z1315,(R (R (zp false [23,53] [40] 1 0 (by decide)) u54 54) u118 118),Z1315,Z1315⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [18,24,53] [] 0 0 (by decide)) u54 54) u118 118),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124)⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1509,(zp false [3,23,29] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [24,30,53] [] 0 0 (by decide)) u54 54) u118 118),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u124 (zu 63 1 [61,59,55] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 33 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z990,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z990,Z990⟩,⟨Z1849,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u54 54) u118 118),Z1849,Z1849⟩,(R u124 (zu 51 1 [50,59,35] (by decide)) 124)⟩,⟨⟨Z269,(zb 57 3 (by decide)),Z269,Z269⟩,⟨(R u87 Z1187 87),(zp true [38,41,47] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(zp false [17,20,63] [] 0 0 (by decide)),Z2051,Z2051⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1340,(R (zp false [30,39] [40] 0 0 (by decide)) u104 104),Z1340,Z1340⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [18,53,57] [] 0 0 (by decide)) u54 54) u118 118),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1537,(R (R (zp false [3,30,53] [] 0 0 (by decide)) u54 54) u118 118),Z1537,Z1537⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1068 u23 23),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1885 u104 104),(zp false [9,18,33] [] 0 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23)⟩,⟨⟨(R Z299 u78 78),(zb 62 2 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1214,(zp false [9,29] [40] 1 0 (by decide)),Z1214,Z1214⟩,⟨Z2067,(zp false [17,29,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(R u124 (zu 57 1 [59,61,41] (by decide)) 124)⟩,⟨⟨Z474,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z474,Z474⟩,⟨Z1371,(zp false [54,63] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [20,53,54] [] 0 0 (by decide)) u54 54) u118 118),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u118 118)⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,(zp false [5,9,23] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.1,(R (R (R (zp false [33,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1743,(zp false [5,23,51] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u54 54) u118 118),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z182,(zb 44 3 (by decide)),Z182,Z182⟩,⟨(R Z1121 u54 54),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1965,(zp false [9,29,57] [] 0 0 (by decide)),Z1965,Z1965⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨(R u87 Z346 87),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1287,(zp false [18,30] [46] 0 1 (by decide)),Z1287,Z1287⟩,⟨Z2201,(zp false [17,54,63] [] 0 0 (by decide)),Z2201,Z2201⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1468,(zp false [3,17,63] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u54 54) u118 118),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z933 u84 84),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1784,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u54 54) u118 118),Z1784,Z1784⟩,bk113.2.1.2.1.1⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1175 87),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2012,(zp false [17,18,23] [] 0 0 (by decide)),Z2012,Z2012⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1325,(zp false [24,29] [40] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1515,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u54 54) u118 118),Z1515,Z1515⟩,⟨bk109.2.1.2.2.2.2,(R (R (R (zp false [24,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z996,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z996,Z996⟩,⟨Z1856,(R (R (zp false [6,53,54] [] 0 0 (by decide)) u54 54) u118 118),Z1856,Z1856⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u84 84)⟩,⟨⟨Z273,(m.conC 0 (by decide)),Z273,Z273⟩,⟨(R u87 Z1191 87),(zp false [3,30] [46] 0 1 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,(R (zp false [17,23,39] [] 0 0 (by decide)) u104 104),Z2055,Z2055⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u92 Z1344 92),(zp false [30,63] [46] 0 1 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,23,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z679,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z679,Z679⟩,⟨(R Z1541 u32 32),(R (R (R (zp false [3,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u16 Z2455 16),(zp false [29,51,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 39 2 (by decide)),Z139,Z139⟩,⟨Z1076,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1889 u104 104),(zp false [9,23,24] [] 0 0 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R Z323 u23 23),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1225 u23 23) u32 32),(zp false [9,63] [46] 0 1 (by decide)),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2073,(zp false [17,30,33] [] 0 0 (by decide)),Z2073,Z2073⟩,(R u124 (zu 57 1 [59,41,25] (by decide)) 124)⟩,⟨⟨Z483,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z483,Z483⟩,⟨(R u92 Z1387 92),(zp false [3,5,18] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.1.2.2.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u118 118)⟩,⟨⟨Z776,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1611,(zp false [5,17,20] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [33,53,57] [] 0 0 (by decide)) u54 54) u118 118),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z894,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z894,Z894⟩,⟨Z1768,(R (R (zp false [5,24,53] [] 0 0 (by decide)) u54 54) u118 118),Z1768,Z1768⟩,bk113.1.2.1.2.2.2⟩,⟨⟨(R Z190 u84 84),(zb 47 1 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z1969 u54 54),(zp false [9,30,63] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [14,31] [32] 0 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1302,(R (R (zp false [20,53] [40] 1 0 (by decide)) u54 54) u118 118),Z1302,Z1302⟩,⟨Z2205,(R (R (zp false [18,20,53] [] 0 0 (by decide)) u54 54) u118 118),Z2205,Z2205⟩,(R u124 (R u92 (zu 59 1 [58,63,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1490,(zp false [3,18,29] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨Z2329,(zp false [23,57,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z957 u23 23),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [6,17,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z247,(zb 54 5 (by decide)),Z247,Z247⟩,⟨(R u87 Z1179 87),(zp true [35,37,55] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z2021,Z2021⟩,(R (R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104) u118 118)⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1330 u28 28),(zp false [24,63] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.2.1.1,(zp false [18,30,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z618,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z618,Z618⟩,⟨Z1519,(R (R (zp false [3,24,53] [] 0 0 (by decide)) u54 54) u118 118),Z1519,Z1519⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [24,53,57] [] 0 0 (by decide)) u54 54) u118 118),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 35 3 (by decide)),Z88,Z88⟩,⟨Z1005,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1005,Z1005⟩,⟨Z1863,(zp false [9,17,30] [] 0 0 (by decide)),Z1863,Z1863⟩,bk49.2.1.2.2.1⟩,⟨⟨Z285,(m.conC 7 (by decide)),Z285,Z285⟩,⟨(R u87 Z1195 87),(zp false [3,63] [40] 1 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2059,(zp false [17,24,29] [] 0 0 (by decide)),Z2059,Z2059⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u60 60)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1348 92),(R (zp false [39,63] [40] 1 0 (by decide)) u104 104),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [20,24,63] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54)⟩,⟨⟨Z688,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z688,Z688⟩,⟨Z1563,(R (R (zp false [3,53,57] [] 0 0 (by decide)) u54 54) u118 118),Z1563,Z1563⟩,⟨(R (R Z2483 u80 80) u104 104),(zp false [29,57,63] [] 0 0 (by decide)),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 41 2 (by decide)),Z160,Z160⟩,⟨Z1093,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1093,Z1093⟩,⟨Z1913,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),Z1913,Z1913⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1237 87),(zp false [17,29] [40] 1 0 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,30,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z495,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z495,Z495⟩,⟨(R u92 Z1391 92),(R (R (zp false [3,5,53] [] 0 0 (by decide)) u54 54) u118 118),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u54 54) u118 118),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u87 Z1615 87),(R (R (zp false [5,17,53] [] 0 0 (by decide)) u54 54) u118 118),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.2.2.1,(R (zp false [39,51,57] [] 0 0 (by decide)) u104 104),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z907,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z907,Z907⟩,⟨Z1772,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u54 54) u118 118),Z1772,Z1772⟩,bk113.1.2.1.2.1⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 10 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1135,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1991 u104 104),(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z359,(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),Z359,Z359⟩,⟨Z1307,(zp false [23,29] [46] 0 1 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u54 54) u118 118),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1498,(zp false [3,18,63] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [24,29,53] [] 0 0 (by decide)) u54 54) u118 118),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 29 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z979 87),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [6,20,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨Z263,(zb 55 3 (by decide)),Z263,Z263⟩,⟨(R u87 Z1183 87),(zp true [37,47,55] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2046 u104 104),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z391,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96),Z391,Z391⟩,⟨(R u92 Z1336 92),(R (R (zp false [29,53] [40] 1 0 (by decide)) u54 54) u118 118),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1527,(zp false [3,29,51] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u54 54) u118 118),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1063 u23 23),(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(zp false [9,17,57] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (zl 52 1 [53,54,60,36,20] (by decide)) u118 118)⟩,⟨⟨(R Z294 u78 78),(zb 61 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1199 87),(R (zp false [6,39] [40] 0 0 (by decide)) u104 104),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2063,(R (R (zp false [17,24,53] [] 0 0 (by decide)) u54 54) u118 118),Z2063,Z2063⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124)⟩,⟨⟨Z463,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z463,Z463⟩,⟨Z1352,(zp false [51,63] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [20,33,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [5,6,23] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(zp false [30,51,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 42 0 (by decide)),Z164,Z164⟩,⟨Z1098,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1098,Z1098⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u87 (zu 54 1 [55,38,22] (by decide)) 87)⟩,⟨⟨Z333,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z333,Z333⟩,⟨Z1255,(zp false [17,51] [46] 0 1 (by decide)),Z1255,Z1255⟩,⟨Z2155,(R (R (R (zp false [17,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),Z2155,Z2155⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z506 u78 78),(zp true [7,35,38] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,(zp false [3,17,18] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1621 u96 96),(zp false [5,18,51] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [39,53,63] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,23,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [51,57,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 44 0 (by decide)),Z176,Z176⟩,⟨Z1107,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1107,Z1107⟩,⟨Z1950,(zp false [9,24,63] [] 0 0 (by decide)),Z1950,Z1950⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R u87 Z342 87),(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1281,(zp false [17,63] [46] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2180,(R (R (zp false [17,53,54] [] 0 0 (by decide)) u54 54) u118 118),Z2180,Z2180⟩,bk107.2.2.2.1.1⟩,⟨⟨Z512,(zp true [7,37,55] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [3,17,30] [] 0 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,39,63] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 25 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1780,(R (zp false [5,39,63] [] 0 0 (by decide)) u104 104),Z1780,Z1780⟩,bk113.2.1.2.1.2.2⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 51 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1145 u118 118),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1996,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u54 54) u118 118),Z1996,Z1996⟩,(R (zl 55 0 [53,51,63,39,23] (by decide)) u54 54)⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1316,(R (R (zp false [23,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1316,Z1316⟩,⟨bk43.2.1.1.2.1.2,(zp false [18,24,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨Z593,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z593,Z593⟩,⟨Z1510,(zp false [3,23,30] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.1.2.1.1,(zp false [24,30,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u124 (zu 63 1 [61,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 33 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z992,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z992,Z992⟩,⟨Z1850,(R (zp false [6,39,51] [] 0 0 (by decide)) u104 104),Z1850,Z1850⟩,(R u124 (zu 51 1 [49,55,59] (by decide)) 124)⟩,⟨⟨Z270,(zb 57 4 (by decide)),Z270,Z270⟩,⟨(R u87 Z1188 87),(zp false [3,17] [40] 1 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(zp false [17,23,24] [] 0 0 (by decide)),Z2052,Z2052⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1341,(zp false [30,51] [46] 0 1 (by decide)),Z1341,Z1341⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1538,(zp false [3,30,63] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (R (zp false [29,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1070 87),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1886 u104 104),(R (R (zp false [9,18,53] [] 0 0 (by decide)) u54 54) u118 118),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23)⟩,⟨⟨Z300,(zb 62 3 (by decide)),Z300,Z300⟩,⟨Z1217,(zp false [9,30] [46] 0 1 (by decide)),Z1217,Z1217⟩,⟨Z2068,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u54 54) u118 118),Z2068,Z2068⟩,(R u124 (zu 57 1 [59,61,25] (by decide)) 124)⟩,⟨⟨Z475,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z475,Z475⟩,⟨Z1377,(zp false [57,63] [40] 1 0 (by decide)),Z1377,Z1377⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [20,53,57] [] 0 0 (by decide)) u54 54) u118 118),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(zp false [5,9,29] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (zp false [33,39,63] [] 0 0 (by decide)) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1754,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u54 54) u118 118),Z1754,Z1754⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z185,(zb 44 4 (by decide)),Z185,Z185⟩,⟨Z1122,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z1966 u54 54),(zp false [9,29,63] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z348,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z348,Z348⟩,⟨Z1293,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),Z1293,Z1293⟩,⟨Z2202,(zp false [17,57,63] [] 0 0 (by decide)),Z2202,Z2202⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1471,(zp false [3,18,20] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u54 54) u118 118),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z934,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z934,Z934⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.1.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1176 87),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(zp false [17,18,24] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1326,(zp false [24,29] [46] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1516,(zp false [3,23,63] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk109.2.2.1.1.2,(R (zp false [24,39,57] [] 0 0 (by decide)) u104 104),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 35 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z999,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z999,Z999⟩,⟨Z1858,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u54 54) u118 118),Z1858,Z1858⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z276,(m.conC 1 (by decide)),Z276,Z276⟩,⟨(R u87 Z1192 87),(zp false [3,51] [40] 1 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2056,(zp false [17,23,51] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u92 Z1345 92),(R (R (zp false [33,53] [40] 1 0 (by decide)) u54 54) u118 118),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54)⟩,⟨⟨(R u16 Z682 16),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,(R (zp false [3,39,63] [] 0 0 (by decide)) u104 104),Z1550,Z1550⟩,⟨Z2456,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u54 54) u118 118),Z2456,Z2456⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 39 5 (by decide)),Z141,Z141⟩,⟨Z1077,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1077,Z1077⟩,⟨Z1890,(zp false [9,23,29] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R Z324 u23 23),(zp true [7,14] [32] 0 1 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1226 u23 23) u32 32),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2074,(zp false [17,30,51] [] 0 0 (by decide)),Z2074,Z2074⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z484,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z484,Z484⟩,⟨(R u92 Z1388 92),(zp false [3,5,23] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u54 54) u118 118),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u87 Z1612 87),(zp false [5,17,23] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u54 54) u118 118),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z900,(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z900,Z900⟩,⟨Z1769,(zp false [5,24,63] [] 0 0 (by decide)),Z1769,Z1769⟩,bk113.1.2.1.2.2.1⟩,⟨⟨(R Z191 u84 84),(zb 47 2 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96),Z1127,Z1127⟩,⟨Z1976,(R (R (zp false [9,33,53] [] 0 0 (by decide)) u54 54) u118 118),Z1976,Z1976⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨Z356,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z356,Z356⟩,⟨Z1304,(R (R (zp false [20,53] [46] 0 1 (by decide)) u54 54) u118 118),Z1304,Z1304⟩,⟨Z2206,(zp false [18,23,29] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1493,(zp false [3,18,30] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 63 0 [62,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 28 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z959 u23 23),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,17,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z255,(zb 55 0 (by decide)),Z255,Z255⟩,⟨(R u87 Z1180 87),(zp true [35,38,55] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,(zp false [17,18,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104) u118 118)⟩,⟨⟨Z380,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z380,Z380⟩,⟨(R Z1333 u28 28),(zp false [29,30] [46] 0 1 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [18,30,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1524,(zp false [3,24,63] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R Z2381 u78 78),(R (R (zp false [24,53,63] [] 0 0 (by decide)) u54 54) u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 36 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1008,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1008,Z1008⟩,⟨Z1866,(zp false [9,17,33] [] 0 0 (by decide)),Z1866,Z1866⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z286,(zb 61 2 (by decide)),Z286,Z286⟩,⟨(R u87 Z1196 87),(zp false [3,63] [46] 0 1 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2060,(zp false [17,24,30] [] 0 0 (by decide)),Z2060,Z2060⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1349 92),(R (zp false [39,63] [46] 0 1 (by decide)) u104 104),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54)⟩,⟨⟨Z696,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (zp false [3,53,63] [] 0 0 (by decide)) u54 54) u118 118),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R Z2484 u80 80),(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 41 3 (by decide)),Z161,Z161⟩,⟨Z1095,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1095,Z1095⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u54 54) u118 118),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u87 (zu 54 1 [55,50,22] (by decide)) 87)⟩,⟨⟨Z330,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),Z330,Z330⟩,⟨Z1243,(zp false [17,29] [46] 0 1 (by decide)),Z1243,Z1243⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z500,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨(R u92 Z1394 92),(zp false [3,6,23] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,30,53] [] 0 0 (by decide)) u54 54) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1616 87),(zp false [5,18,23] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [39,51,63] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z908,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z908,Z908⟩,⟨Z1774,(R (R (zp false [5,30,53] [] 0 0 (by decide)) u54 54) u118 118),Z1774,Z1774⟩,(R (zl 49 1 [51,53,57,33,17] (by decide)) u118 118)⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1138,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96),Z1138,Z1138⟩,⟨(R (R Z1992 u104 104) u118 118),(R (zp false [9,39,63] [] 0 0 (by decide)) u104 104),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨Z360,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨Z1312,(zp false [23,30] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1503,(zp false [3,20,23] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.2.1.2.2.1,(zp false [24,29,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 29 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z980 87),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u54 54) u118 118),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u60 60)⟩,⟨⟨Z264,(m.conC 9 (by decide)),Z264,Z264⟩,⟨(R u87 Z1184 87),(zp true [37,47,61] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2047 u104 104),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,bk49.2.2.2.1.2.2⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1337 92),(R (R (zp false [29,53] [46] 0 1 (by decide)) u54 54) u118 118),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [18,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1528,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u54 54) u118 118),Z1528,Z1528⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 37 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1064 u23 23),(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1878,(zp false [9,17,63] [] 0 0 (by decide)),Z1878,Z1878⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z295 u78 78),(zb 62 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1200 87),(R (R (zp false [6,53] [46] 0 1 (by decide)) u54 54) u118 118),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2064,(zp false [17,24,57] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u124 (zu 57 1 [56,59,25] (by decide)) 124)⟩,⟨⟨Z466,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z466,Z466⟩,⟨Z1353,(R (R (zp false [53,57] [40] 1 0 (by decide)) u54 54) u118 118),Z1353,Z1353⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (R (zp false [20,39,53] [] 0 0 (by decide)) u54 54) u104 104) u118 118),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z750,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1572,(zp false [5,6,29] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.1.2.1,(zp false [30,51,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 42 1 (by decide)),Z166,Z166⟩,⟨Z1100,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R u87 Z334 87),(R (R (zp true [11,31] [32] 0 0 (by decide)) u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1257,(R (R (zp false [17,53] [40] 1 0 (by decide)) u54 54) u118 118),Z1257,Z1257⟩,⟨Z2175,(R (zp false [17,39,57] [] 0 0 (by decide)) u104 104),Z2175,Z2175⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨(R Z507 u78 78),(zp true [7,35,47] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1442 92),(zp false [3,17,20] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u54 54) u118 118),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp false [5,18,53] [] 0 0 (by decide)) u54 54) u118 118),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [39,57,63] [] 0 0 (by decide)) u104 104),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
