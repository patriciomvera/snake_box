import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s28928 : Store4 := (N (N (N (N (N (L 5637 197939 5637 5637) (L 7663276583 17344739735628 7663276583 7663276583) (L 36419 12806295417910 36419 36419) (L 16270021193 16385210637354 16270021193 16270021193)) (N (L 27017945737 211313 27017945737 27017945737) (L 16241060825228 16519555768392 16241060825228 16241060825228) (L 31863442061 33333768246 31863442061 31863442061) (L 29679211 8174200038640648 29679211 29679211)) (N (L 28089589389 12803740038168 28089589389 28089589389) (L 32664022707 8738938850148376 32664022707 32664022707) (L 36375 33875359816 36375 36375) (L 66450165 31998401616 66450165 66450165)) (N (L 81563 32257427056 81563 81563) (L 33470902937 7894514719031326 33470902937 33470902937) (L 17622443339984 15352397864974 17622443339984 17622443339984) (L 34560406257 17624179727422 34560406257 34560406257))) (N (N (L 68101 205117 68101 68101) (L 24874667685 23125368856 24874667685 24874667685) (L 54366919 50419776 54366919 54366919) (L 32407655081 15349991373874 32407655081 32407655081)) (N (L 53287563 219513 53287563 53287563) (L 62750379 6555171302161432 62750379 62750379) (L 7825252091006094 8739493169369146 7825252091006094 7825252091006094) (L 15195755057 67181582 15195755057 15195755057)) (N (L 13380115 13422887981086 13380115 13380115) (L 32797444244 30104666136 32797444244 32797444244) (L 111193 33885845616 111193 111193) (L 127609 6697147352768548 127609 127609)) (N (L 19662099985422 15419383005238 19662099985422 19662099985422) (L 16794286651 30106239006 16794286651 16794286651) (L 124647 58549298 124647 124647) (lf 197891))) (N (N (L 43326085 212301 43326085 43326085) (L 31321318057 12804409029672 31321318057 31321318057) (L 31325523593 17345002141774 31325523593 31325523593) (L 62248619 31733897276 62248619 62248619)) (N (L 45425293 219519 45425293 45425293) (L 40831574568 7892864646271000 40831574568 40831574568) (L 30253883085 8883529193680954 30253883085 30253883085) (L 34557255377 46168112 34557255377 34557255377)) (N (L 14433815 16513910212126 14433815 14433815) (L 8668024526163094 8455815409192990 8668024526163094 8668024526163094) (L 63069 15349980363784 63069 63069) (L 8777846451450040 8319477576945706 8777846451450040 8777846451450040)) (N (L 91811 17343529416762 91811 91811) (L 25954186935 7190141419416616 25954186935 25954186935) (L 30722629 15348377084964 30722629 30722629) (lf 203023))) (N (N (L 6977933276680327 218465 6977933276680327 6977933276680327) (L 49108619 12806288077878 49108619 49108619) (L 20223499 8879268049220662 20223499 20223499) (L 34020383461 34420609107 34020383461 34020383461)) (N (L 21378702983 26222862400 21378702983 21378702983) (L 32392960657 7049401782529048 32392960657 32392960657) (L 32401363601 33873262656 32401363601 32401363601) (L 30729779 49839164 30729779 30729779)) (N (L 9857679021583368 26220255286 9857679021583368 9857679021583368) (L 48590489 24469072926 48590489 48590489) (L 104091 14525347691532 104091 104091) (L 16807942717 8175855748545592 16807942717 16807942717)) (N (L 10351220159693830 15420057501768 10351220159693830 10351220159693830) (L 11263474171670576 7191378370007080 11263474171670576 11263474171670576) (L 27577895 15350793537574 27577895 27577895) (lf 202021)))) (N (N (N (L 4650039322884967428 207155 4650039322884967428 4650039322884967428) (L 14107824679 58820192 14107824679 14107824679) (L 100933 47798326 100933 100933) (L 6489413298765219880 29976721456 6489413298765219880 6489413298765219880)) (N (L 7047339141565572 199029 7047339141565572 7047339141565572) (L 46487183 54075470 46487183 46487183) (L 16245364197516 8881879389356086 16245364197516 16245364197516) (L 12885191691914318 17617723096072 12885191691914318 12885191691914318)) (N (L 23794621065 13770107686936 23794621065 23794621065) (L 64320179 26883428376 64320179 64320179) (L 114393 30118297676 114393 114393) (L 126583 32004693096 126583 126583)) (N (L 41760403 33874073724 41760403 41760403) (L 8471737907 26885001246 8471737907 8471737907) (L 17622443339984 58533908 17622443339984 17622443339984) (L 34560402113 8389851421921360 34560402113 34560402113))) (N (N (L 18092549 215361 18092549 18092549) (L 23800925833 15413601681432 23800925833 23800925833) (L 60657287 15420051472456 60657287 60657287) (L 8460291869348008 29978818616 8460291869348008 8460291869348008)) (N (L 53302923 211325 53302923 53302923) (L 62738063 21246262296 62738063 62738063) (L 107089 8458293068470330 107089 107089) (L 15195218481 31714236436 15195218481 15195218481)) (N (L 7400970914441363 13425303909406 7400970914441363 7400970914441363) (L 8470687271 8459662894612504 8470687271 8470687271) (L 31765065 8883536441438320 31765065 31765065) (L 13237654830239800 8316178236731428 13237654830239800 13237654830239800)) (N (L 15277104901262 13219146793018 15277104901262 15277104901262) (L 42445339194 8459663699918878 42445339194 42445339194) (L 120515 49849918 120515 120515) (lf 206083))) (N (N (L 51726981 215375 51726981 51726981) (L 8174891678910600 15415749165096 8174891678910600 8174891678910600) (L 29178038921 66148476 29178038921 29178038921) (L 8812479994762410 15350799829054 8812479994762410 8812479994762410)) (N (L 53811845 26220194851 53811845 53811845) (L 46488209 12530070088728 46488209 46488209) (L 28105872017 8458018995867712 28105872017 28105872017) (L 34557254353 31721576496 34557254353 34557254353)) (N (L 48050839 17343522076702 48050839 48050839) (L 8739122729 12804949570590 8739122729 8739122729) (L 42523 16385201724424 42523 42523) (L 64123 8177091625394224 64123 64123)) (N (L 10280713976038404 51216448 10280713976038404 10280713976038404) (L 25954184863 8738253802859560 25954184863 25954184863) (L 64344805 15350793013284 64344805 64344805) (lf 211225))) (N (N (L 9293627404848132 200035 9293627404848132 9293627404848132) (L 23801976461 16517139849270 23801976461 23801976461) (L 10891859525 25817546806 10891859525 10891859525) (L 32408705709 34421718636 32408705709 32408705709)) (N (L 27824824975 83600 27824824975 27824824975) (L 32397157009 7893826718952472 32397157009 32397157009) (L 8459670569719952 8742242753765440 8459670569719952 8459670569719952) (L 8813030826419378 62446652 8813030826419378 8813030826419378)) (N (L 24870464137 26894751816 24870464137 24870464137) (L 33470902967 8878989950086174 33470902967 33470902967) (L 32817757 16385202773004 32817757 32817757) (L 34560407277 17618540988472 34560407277 34560407277)) (N (L 24606232199 17069316567112 24606232199 24606232199) (L 21998972465200 8458290652551208 21998972465200 21998972465200) (L 64869095 16385209588774 64869095 64869095) (lf 197927)))) (N (N (N (L 71303 220471 71303 71303) (L 14105727525 66160252 14105727525 14105727525) (L 15695473642178 17341780916278 15695473642178 15695473642178) (L 32407670441 15352406777904 32407670441 32407670441)) (N (L 7048439728771716 207221 7048439728771716 7048439728771716) (L 62743207 66134140 62743207 62743207) (L 14918915599 25818595386 14918915599 14918915599) (L 63299279 25538100236 63299279 63299279)) (N (L 12114126772360 15415080173592 12114126772360 12114126772360) (L 48581269 8880226095370264 48581269 48581269) (L 108183 8881882342146124 108183 108183) (L 61031 67229804 61031 61031)) (N (L 40446092 13426115510326 40446092 40446092) (L 5660817894048289818 8880226900676638 5660817894048289818 5660817894048289818) (L 54887 15348104454164 54887 54887) (L 34559345345 17624190737512 34559345345 34559345345))) (N (N (L 9710085 202053 9710085 9710085) (L 31317118601 12803066852382 31317118601 31317118601) (L 14114132549 14183637752908 14114132549 14114132549) (L 120427 16247775352888 120427 120427)) (N (L 18427023725572 217469 18427023725572 18427023725572) (L 16378902432910 8877339877325848 16378902432910 16378902432910) (L 13040393801 30113579066 13040393801 13040393801) (L 12955629020815408 67192868 12955629020815408 12955629020815408)) (N (L 76435 13770109259806 76435 76435) (L 33201943223 8883524630278168 33201943223 33201943223) (L 65389273 58527752 65389273 65389273) (L 34559356649 6486041387098150 34559356649 34559356649)) (N (L 7824008685366414 14044994508858 7824008685366414 7824008685366414) (L 17071675 8882975679766558 17071675 17071675) (L 8530729332999330 61980268 8530729332999330 8530729332999330) (lf 220075))) (N (N (L 10231303 218455 10231303 10231303) (L 20486199985162 25009659962 20486199985162 20486199985162) (L 31327621769 17350639286392 31327621769 31327621769) (L 16806894157 16385215880254 16806894157 16806894157)) (N (L 73231 26213949470 73231 73231) (L 63267497 14179337542680 63267497 63267497) (L 30253882057 8739768852584512 30253882057 30253882057) (L 34557252273 27963990066 34557252273 34557252273)) (N (L 48053911 13770111881256 48053911 48053911) (L 16255315497 45169694 16255315497 16255315497) (L 12182188888462362 58529804 12182188888462362 12182188888462362) (L 63035 8389847126954032 63035 63035)) (N (L 44386949 17068653080640 44386949 44386949) (L 50165407 25008567336 50165407 50165407) (L 62245573 16797525927972 62245573 62245573) (lf 220441))) (N (N (L 22722974343 199017 22722974343 22722974343) (L 31855040141 48832570 31855040141 31855040141) (L 14649952781 26891292726 14649952781 14649952781) (L 34019318445 27952979976 34019318445 34019318445)) (N (L 54337163 33337188472 54337163 54337163) (L 10774259140674578 7049676660438040 10774259140674578 10774259140674578) (L 124627 27432884296 124627 124627) (L 13097123769017444 31725246526 13097123769017444 13097123769017444)) (N (L 14868143221908 27700058190 14868143221908 14868143221908) (L 50688681 25005945886 50688681 50688681) (L 114335 15346492262414 114335 114335) (L 34426189036 34414305340 34426189036 34426189036)) (N (L 60640903 14183643782220 60640903 60640903) (L 25953923248 30108860456 25953923248 25953923248) (L 62770855 15348378657834 62770855 62770855) (lf 197931)))) (N (N (N (L 83595 219451 83595 83595) (L 7663276553 17347424090208 7663276553 7663276553) (L 15695472854148 48846906 15695472854148 15695472854148) (L 33481411273 16797529073712 33481411273 33481411273)) (N (L 11279883 213369 11279883 11279883) (L 50157223 17350631946360 50157223 50157223) (L 11759150178276366 8879680902955066 11759150178276366 11759150178276366) (L 15195757161 17623361310732 15195757161 15195757161)) (N (L 14317311564936 17337741755928 14317311564936 14317311564936) (L 24742807700 8739763483875352 24742807700 24742807700) (L 126663 8883531878035534 126663 126663) (L 65400503 6485353923890212 65400503 65400503)) (N (L 75916 47793718 75916 75916) (L 17205419664554 8880501778585630 17205419664554 17205419664554) (L 124645 58542116 124645 124645) (lf 17694793515200))) (N (N (L 39129733 216393 39129733 39129733) (L 24874666633 15414406987806 24874666633 24874666633) (L 5911824443228325896 17069855797324 5911824443228325896 5911824443228325896) (L 29152811 29981968444 29152811 29152811)) (N (L 45423243 211867 45423243 45423243) (L 90673 7048439709847576 90673 90673) (L 15187876425 8459667458015290 15187876425 15187876425) (L 32409246417 67193894 32409246417 32409246417)) (N (L 77335 15415081746462 77335 77335) (L 33201942195 7048440515153950 33201942195 33201942195) (L 65385113 15348101308424 65385113 65385113) (L 34559349433 8175441015762982 34559349433 34559349433)) (N (L 26147 15418170064954 26147 26147) (L 8471211551 17065559781416 8471211551 8471211551) (L 27576901 131283 27576901 27576901) (lf 199949))) (N (N (L 43848327 211297 43848327 43848327) (L 49109675 88208 49109675 49109675) (L 8177644761352328 25012237366 8177644761352328 8177644761352328) (L 34020383467 16247781644368 34020383467 34020383467)) (N (L 18564731638790 45162563 18564731638790 18564731638790) (L 25950509737 17065555587096 25950509737 25950509737) (L 30253882001 8880643780942912 30253882001 30253882001) (L 8495820645179568 27965562936 8495820645179568 8495820645179568)) (N (L 7656974857 15419379335208 7656974857 7656974857) (L 16257413657 6556821374921758 16257413657 16257413657) (L 108235 15348102357004 108235 108235) (L 65922747 8316180115779634 65922747 65922747)) (N (L 8033879178167428 52465699 8033879178167428 8033879178167428) (L 8740698681 25813876776 8740698681 8740698681) (L 60132005 15348377609254 60132005 60132005) (lf 218399))) (N (N (L 22720877189 200045 22720877189 22720877189) (L 31855037069 17342310447162 31855037069 31855037069) (L 31863445133 8880504999811126 31863445133 31863445133) (L 8882986311850156 6203737748031496 8882986311850156 8882986311850156)) (N (L 54345359 23128256536 54345359 54345359) (L 63794867 8457051554477080 63794867 63794867) (L 45591 27701320776 45591 45591) (L 34022484723 31726819396 34022484723 34022484723)) (N (L 79387 100012 79387 79387) (L 65368745 8879264827995166 65368745 65368745) (L 47270115416 15349176627214 47270115416 47270115416) (L 51303214142 17618542561342 51303214142 51303214142)) (N (L 6587436581 53577292 6587436581 6587436581) (L 17618139967664 8741140020903976 17618139967664 17618139967664) (L 119401 15350794586154 119401 119401) (lf 207147))))) (N (N (N (N (L 9733 199987 9733 9733) (L 6587436553 54101582 6587436553 6587436553) (L 101059 13768368099382 101059 101059) (L 16270021161 34418283562 16270021161 16270021161)) (N (L 27022140041 215409 27022140041 27022140041) (L 16241464264844 17069311586376 16241464264844 16241464264844) (L 16245767640260 33870641206 16245767640260 16245767640260) (L 29679183 6697143594672136 29679183 29679183)) (N (L 23794622089 13425302336536 23794622089 23794622089) (L 8527424342803602 8879676339552280 8527424342803602 8527424342803602) (L 60951 8882981316911176 60951 60951) (L 65399525 32803711056 65399525 65399525)) (N (L 79507 32263460976 79507 79507) (L 33468797593 8457464676646942 33468797593 33468797593) (L 30257295568 15972886433806 30257295568 30257295568) (L 34560406241 17623375990852 34560406241 34560406241))) (N (N (L 3412485 208189 3412485 3412485) (L 22726658697 12802261546008 22726658697 22726658697) (L 52792967 14045661927496 52792967 52792967) (L 33481396905 15350796683314 33481396905 33481396905)) (N (L 40705675 221561 40705675 40705675) (L 62740111 6766277536267288 62740111 62740111) (L 8389164252632206 8880230658773050 8389164252632206 8389164252632206) (L 15195742769 17614503431182 15195742769 15195742769)) (N (L 39660179 26217626654 39660179 39660179) (L 93751 32252157976 93751 93751) (L 25473609 33887942776 25473609 25473609) (L 16271069753 8174890991509540 16271069753 16271069753)) (N (L 19662099983374 17068650459190 19662099983374 19662099983374) (L 42429610554 32253730846 42429610554 42429610554) (L 118467 58552376 118467 118467) (lf 199555))) (N (N (L 51714693 218445 51714693 51714693) (L 31321313929 14041359620136 31321313929 31321313929) (L 29180138181 58808416 29180138181 29180138181) (L 65920747 32002333756 65920747 65920747)) (N (L 53813901 221567 53813901 53813901) (L 40831582257 8455814603886616 40831582257 40831582257) (L 32401366733 7261750335934528 32401366733 32401366733) (L 34557254377 25547537456 34557254377 34557254377)) (N (L 40185491 16518888349726 40185491 40185491) (L 8668436978551958 8737290388000798 8668436978551958 8668436978551958) (L 47643 15352396292104 47643 47643) (L 9024343482937528 17623369175082 9024343482937528 9024343482937528)) (N (L 84517 13770118172736 84517 84517) (L 50691771 7260510164118568 50691771 50691771) (L 30722597 15349182394404 30722597 30722597) (lf 206095))) (N (N (L 70153 220075 70153 70153) (L 61699755 13768360759350 61699755 61699755) (L 54368971 7050093003833398 54368971 54368971) (L 32408717997 34420670056 32408717997 32408717997)) (N (L 38084231 26886348872 38084231 38084231) (L 25950507665 7190139271932952 25950507665 25950507665) (L 32405562001 8459668263321664 32405562001 32405562001) (L 64349875 51415100 64349875 64349875)) (N (L 20574972553 25009669690 20574972553 20574972553) (L 65368759 7893827524258846 65368759 65368759) (L 128667 15349981412364 128667 128667) (L 13378667733375068 8316593237949496 13378667733375068 13378667733375068)) (N (L 48059047 16519547359267 48059047 48059047) (L 21998972991544 26887622696 21998972991544 21998972991544) (L 29150759 15352404156454 29150759 29150759) (lf 204069)))) (N (N (N (L 69253 210231 69253 69253) (L 14103629321 62998128 14103629321 14103629321) (L 13576213061 15417635553334 13576213061 13576213061) (L 6489131342348980264 15349990849584 6489131342348980264 6489131342348980264)) (N (L 7048438653193348 200053 7048438653193348 7048438653193348) (L 62743211 58794080 62743211 62743211) (L 16245767637132 8882978900992054 16245767637132 16245767637132) (L 63299307 17620139024392 63299307 63299307)) (N (L 28089588361 14044985595928 28089588361 28089588361) (L 47008405 7895063669542936 47008405 47008405) (L 111303 32265789516 111303 111303) (L 62071 67227752 62071 62071)) (N (L 41760395 12806293058614 41760395 41760395) (L 8471737899 7895064474849310 8471737899 8471737899) (L 52837 15346493835284 52837 52837) (L 34560393921 8390126299830352 34560393921 34560393921))) (N (N (L 5511685 219457 5511685 5511685) (L 31319216807 17337747044376 31319216807 31319216807) (L 102985 16519563108424 102985 102985) (L 8741766846058664 15349992946744 8741766846058664 8741766846058664)) (N (L 7118946179815563 212349 7118946179815563 7118946179815563) (L 62750351 7892177451498520 62750351 62750351) (L 10892384841 8880505536682042 10892384841 10892384841) (L 15194169905 8316176089247764 15194169905 15194169905)) (N (L 76309 13216058474526 76309 76309) (L 5588619561984091158 8741137873420312 5588619561984091158 5588619561984091158) (L 23368217 15343269451784 23368217 23368217) (L 13237654830231608 8319476771639332 13237654830231608 13237654830231608)) (N (L 15281266963606 13426116558906 15281266963606 15281266963606) (L 97855 8741138678726686 97855 97855) (L 120483 58555454 120483 120483) (lf 207763))) (N (N (L 69127 216399 69127 69127) (L 8175442375036040 16515260801064 8175442375036040 8175442375036040) (L 31325522569 17347418060896 31325522569 31325522569) (L 121453 15352410447934 121453 121453)) (N (L 27560057477 26221245475 27560057477 27560057477) (L 63267501 12804947997720 63267501 63267501) (L 32405562063 27430787136 32405562063 32405562063) (L 34557254321 31990012976 34557254321 34557254321)) (N (L 41758355 13424769657896 41758355 41758355) (L 8739122713 13767022252062 8739122713 8739122713) (L 63051 16797518587912 63051 63051) (L 32831035 8317829114798128 32831035 32831035)) (N (L 20079518696452 15418975371328 20079518696452 20079518696452) (L 50691743 8878991292263464 50691743 50691743) (L 61196997 15972892200996 61196997 61196997) (lf 214297))) (N (N (L 20573393543 202083 20573393543 20573393543) (L 31856089771 17066895667254 31856089771 31856089771) (L 14649955909 7894517940256822 14649955909 14649955909) (L 34019330765 34422242926 34019330765 34019330765)) (N (L 54338191 99984 54338191 54338191) (L 8457467242565776 8456776676568088 8457467242565776 8457467242565776) (L 8459670569717904 8882980243169344 8459670569717904 8459670569717904) (L 125557 131132 125557 125557)) (N (L 29173822101 27425588812 29173822101 29173822101) (L 24878338713 6768202486936606 24878338713 24878338713) (L 32815693 16797519636492 32815693 32815693) (L 34560404205 8317830188539960 34560404205 34560404205)) (N (L 31052354215 17069324955720 31052354215 31052354215) (L 34544647865 27692932136 34544647865 34544647865) (L 61198023 16797526452262 61198023 61198023) (lf 200999)))) (N (N (N (L 75399 210235 75399 75399) (L 7661177353 16522781974624 7661177353 7661177353) (L 14045668541572 13768904970298 14045668541572 14045668541572) (L 33481412265 15972895346736 33481412265 33481412265)) (N (L 71179 209269 71179 71179) (L 50160271 16522776993888 50160271 50160271) (L 14918913551 7894518477127738 14918913551 14918913551) (L 62770895 27954028556 62770895 62770895)) (N (L 14313150027912 15419375140888 14313150027912 14313150027912) (L 64320165 27420301336 64320165 64320165) (L 114375 30118821966 114375 114375) (L 60983 67230830 60983 60983)) (N (L 78996 13768365740086 78996 78996) (L 5660817893911712794 7262020650440734 5660817893911712794 5660817893911712794) (L 6381115388755739682 29969381396 6381115388755739682 6381115388755739682) (lf 34557248193))) (N (N (L 18098693 206149 18098693 18098693) (L 24876765861 13765139533854 24876765861 24876765861) (L 10890807817 53565516 10890807817 10890807817) (L 29153899 16385214307384 29153899 29153899)) (N (L 38083211 219517 38083211 38083211) (L 16380783056014 6415121007530008 16380783056014 16380783056014) (L 15187877449 32261070906 15187877449 15187877449) (L 12955628752379952 24739606566 12955628752379952 12955628752379952)) (N (L 40184453 14044987168798 40184453 40184453) (L 33200369319 6415121812836382 33200369319 33200369319) (L 59093657 15346490689544 59093657 59093657) (L 34559356601 6697147621204006 34559356601 34559356601)) (N (L 18979 48788515 18979 18979) (L 8740695583 8883525435584542 8740695583 8740695583) (L 117349 62504558 117349 117349) (lf 222127))) (N (N (L 18632199 210267 18632199 18632199) (L 20492646372898 26888708168 20492646372898 20492646372898) (L 8177645701663940 6768205708162102 8177645701663940 8177645701663940) (L 16805841485 16797532743742 16805841485 16805841485)) (N (L 10611334667 26216570920 10611334667 10611334667) (L 50684561 45166616 50684561 50684561) (L 32401365705 27699223616 32401365705 32401365705) (L 32407659185 67200050 32407659185 32407659185)) (N (L 48049799 14044989790248 48049799 48049799) (L 16255315481 15416289706014 16255315481 16255315481) (L 114379 15346491738124 114379 114379) (L 66451187 17623370747952 66451187 66451187)) (N (L 60117669 17343120734272 60117669 60117669) (L 50163359 7894103744345128 50163359 50163359) (L 62245541 34418280484 62245541 62245541) (lf 210207))) (N (N (L 27017941639 201065 27017941639 27017941639) (L 23801973389 15418165084218 23801973389 23801973389) (L 5984586550283113540 8880230121902134 5984586550283113540 5984586550283113540) (L 8882986311862476 31711090696 8882986311862476 8882986311862476)) (N (L 41754247 33874059388 41754247 41754247) (L 10774259677545490 7190414149841944 10774259677545490 10774259677545490) (L 108179 7895344989902920 108179 108179) (L 25579782202468 31993683006 25579782202468 25579782202468)) (N (L 7612489329617032 88099 7612489329617032 7612489329617032) (L 50688665 7894102402167838 50688665 50688665) (L 115297 15346760698894 115297 115297) (L 34022746348 16248963387452 34022746348 34022746348)) (N (L 31052353159 53516323 31052353159 31052353159) (L 17618139967664 32256352296 17618139967664 17618139967664) (L 64868007 15349183967274 64868007 64868007) (lf 199979)))) (N (N (N (L 99979 198973 99979 99979) (L 14107828777 17074693664880 14107828777 14107828777) (L 101959 15418172424250 101959 101959) (L 33481411241 34418286640 33481411241 33481411241)) (N (L 37558923 214393 37558923 37558923) (L 44912271 5921852599843864 44912271 44912271) (L 11759150178274318 26892341306 11759150178274318 11759150178274318) (L 15195757137 17624166620172 15195757137 15195757137)) (N (L 14317311563912 17339225536536 14317311563912 14317311563912) (L 32797451428 8880500973279256 32797451428 32797451428) (L 102039 32271032416 102039 102039) (L 64874167 8174203796737060 64874167 64874167)) (N (L 81439 51211318 81439 81439) (L 17205419664538 27690310686 17205419664538 17205419664538) (L 117443 58543142 117443 117443) (lf 17694791418048))) (N (N (L 43324037 218441 43324037 43324037) (L 31321313957 16513918623774 31321313957 31321313957) (L 5912387943877872648 54089806 5912387943877872648 5912387943877872648) (L 6525512327493358634 27939086396 6525512327493358634 6525512327493358634)) (N (L 53811851 213375 53811851 53811851) (L 15183667753 7189177199251480 15183667753 15183667753) (L 15192072781 8741142436823098 15192072781 15192072781) (L 34557255401 27961892906 34557255401 34557255401)) (N (L 8139287 15419376713758 8139287 8139287) (L 6697699689188502 7259546749259806 6697699689188502 6697699689188502) (L 17072551989400 15348369744904 17072551989400 17072551989400) (L 9024343486091480 17623368126502 9024343486091480 9024343486091480)) (N (L 84643 15419384053818 84643 84643) (L 16545335 6556822717099048 16545335 16545335) (L 27576869 131295 27576869 27576869) (lf 203021))) (N (N (L 52236935 213345 52236935 52236935) (L 45438603 32257417328 45438603 45438603) (L 8177645701663880 7894105623393334 8177645701663880 8177645701663880) (L 32408721069 16248993536104 32408721069 32408721069)) (N (L 21378702987 51206288 21378702987 21378702987) (L 23801975441 17340433496088 23801975441 23801975441) (L 32401365649 30115151936 32401365649 32401365649) (L 9023792653377712 31186800696 9023792653377712 9023792653377712)) (N (L 9857674860046344 16518890971176 9857674860046344 9857674860046344) (L 16255308313 6767927609027614 16255308313 16255308313) (L 128723 15348370793484 128723 128723) (L 65918651 17620150034482 65918651 65918651)) (N (L 85543 52512328 85543 85543) (L 8740698673 7894516061208616 8740698673 8740698673) (L 118375 15349182918694 118375 118375) (lf 220447))) (N (N (L 27015844485 209261 27015844485 27015844485) (L 12117892221068 50405440 12117892221068 12117892221068) (L 31864494789 27696602166 31864494789 31864494789) (L 8882779749193900 8174062599686152 8882779749193900 8882779749193900)) (N (L 7258857692533894 26217623576 7258857692533894 7258857692533894) (L 49112723 8738526533284888 49112723 49112723) (L 61011 30117249096 61011 61011) (L 65399539 67209284 65399539 65399539)) (N (L 8140307 30109909027 8140307 8140307) (L 65368729 7190827272011806 65368729 65368729) (L 47270115408 29967808526 47270115408 47270115408) (L 51303210046 8319480261300286 51303210046 51303210046)) (N (L 7661178405 15420594372684 7661178405 7661178405) (L 34410426544 8881877510307880 34410426544 34410426544) (L 16270021223 15352405205034 16270021223 16270021223) (lf 198961))))) (N (N (N (N (L 5639 202035 5639 5639) (L 14105727527 15420862808142 14105727527 14105727527) (L 102083 14043246008374 102083 102083) (L 15194165801 15348380230704 15194165801 15194165801)) (N (L 27022144137 216433 27022144137 27022144137) (L 46487207 17344189495368 46487207 46487207) (L 14321218848908 8459666921144374 14321218848908 14321218848908) (L 29152847 8174887233413128 29152847 29152847)) (N (L 28089589385 13426107645976 28089589385 28089589385) (L 48588453 7191376222523416 48588453 48588453) (L 12041175985327126 8883531072729160 12041175985327126 12041175985327126) (L 66448101 67215440 66448101 66448101)) (N (L 79499 33337202808 79499 79499) (L 8738943295639704 8738939655454750 8738943295639704 8738943295639704) (L 34418834648 16247764342798 34418834648 34418834648) (L 34560406209 17624986609732 34560406209 34560406209))) (N (N (L 5509637 209815 5509637 5509637) (L 31317118629 13764334227480 31317118629 31317118629) (L 60661447 14183100881992 60661447 60661447) (L 8742248285587656 15972895871026 8742248285587656 8742248285587656)) (N (L 44899979 199555 44899979 44899979) (L 50155151 7047752515075096 50155151 50155151) (L 8389164252630158 27429214266 8389164252630158 8389164252630158) (L 15195230801 17624167144462 15195230801 15195230801)) (N (L 40708755 12528863702046 40708755 40708755) (L 8470687283 33325903896 8470687283 8470687283) (L 31769177 8882984538136672 31769177 31769177) (L 16271061561 17615851380772 16271061561 16271061561)) (N (L 10066995192540174 17341778556982 10066995192540174 10066995192540174) (L 21732014455354 33327476766 21732014455354 21732014455354) (L 118435 42556 118435 118435) (lf 203659))) (N (N (L 43330181 210255 43330181 43330181) (L 6486041818646664 14178798574632 6486041818646664 6486041818646664) (L 31327621829 63002736 31327621829 31327621829) (L 62772907 32807643196 62772907 62772907)) (N (L 27560059533 26213893662 27560059533 27560059533) (L 46488233 8737289582694424 46488233 46488233) (L 28105874065 26893914176 28105874065 28105874065) (L 32408720081 27963465776 32408720081 32408720081)) (N (L 41759383 17068644167710 41759383 41759383) (L 8668436843023510 8878027877404702 8668436843023510 8668436843023510) (L 42571 15972884860936 42571 42571) (L 9024343214502072 6697698719199280 9024343214502072 9024343214502072)) (N (L 20071465632772 14044996081728 20071465632772 20071465632772) (L 25954186911 24471694376 25954186911 25954186911) (L 26511909 29973575716 26511909 26511909) (lf 198933))) (N (N (L 9804452357 221537 9804452357 9804452357) (L 8245948021818506 47783990 8245948021818506 8245948021818506) (L 54367883 7190830493237302 54367883 54367883) (L 34020383437 16386969361516 34020383437 34020383437)) (N (L 27821153927 26894737480 27821153927 27821153927) (L 32397157033 7260508016634904 32397157033 32397157033) (L 8459670569720008 8741143242129472 8459670569720008 8459670569720008) (L 64874163 54566972 64874163 64874163)) (N (L 24870465173 26221303866 24870465173 24870465173) (L 25952612009 8456777481874462 25952612009 25952612009) (L 17209720673434 15350786721804 17209720673434 17209720673434) (L 13378667733366844 17617735679032 13378667733366844 13378667733366844)) (N (L 44387975 16519547359299 44387975 44387975) (L 21998972991536 27424495656 21998972991536 21998972991536) (L 27037223 15972892725286 27037223 27037223) (lf 207141)))) (N (N (N (L 83589 214327 83589 83589) (L 7663276581 63014512 7663276581 7663276581) (L 5840188786643076100 16517147189302 5840188786643076100 5840188786643076100) (L 33483510503 14526162438192 33483510503 33483510503)) (N (L 7048439726935172 202101 7048439726935172 7048439726935172) (L 50160295 62988400 50160295 50160295) (L 106063 8883528656810038 106063 106063) (L 32409243343 8319473013542920 32409243343 32409243343)) (N (L 28097979021 42807320 28097979021 28097979021) (L 64317093 8458013627158552 64317093 64317093) (L 126681 33339535436 126681 126681) (L 31780407 32005741676 31780407 31780407)) (N (L 49102491 13425310200886 49102491 49102491) (L 8202774059 8458014432464926 8202774059 8202774059) (L 54885 15346762271764 54885 54885) (L 34559353569 8390129521055848 34559353569 34559353569))) (N (N (L 9705989 220481 9705989 9705989) (L 24874667657 23126941726 24874667657 24874667657) (L 14114132551 17069318926408 14114132551 14114132551) (L 8742248285573288 15350798256184 8742248285573288 8742248285573288)) (N (L 72205 213919 72205 72205) (L 13080367549582 8455127409114136 13080367549582 13080367549582) (L 13040393805 27697650746 13040393805 13040393805) (L 12955629021876304 27960320036 12955629021876304 12955629021876304)) (N (L 37049607172 13426109218846 37049607172 37049607172) (L 5588619561984085014 8881875362824216 5588619561984085014 5588619561984085014) (L 31765017 15343537888264 31765017 31765017) (L 13237654827085880 17623367602212 13237654827085880 13237654827085880)) (N (L 15281266963598 13768902611002 15281266963598 15281266963598) (L 8740697655 8881876168130590 8740697655 8740697655) (L 124611 58564688 124611 124611) (lf 209815))) (N (N (L 3936775 210263 3936775 3936775) (L 8175442375035016 17339894528040 8175442375035016 8175442375035016) (L 31329723081 17074687635568 31329723081 31329723081) (L 15195231821 15972899016766 15195231821 15195231821)) (N (L 53828237 26212376600 53828237 53828237) (L 50684585 13767020679192 50684585 50684585) (L 30253883025 7895343916161088 30253883025 30253883025) (L 32408707761 67199024 32408707761 32408707761)) (N (L 48049811 13425306530856 48049811 48049811) (L 16257413687 14041900161054 16257413687 16257413687) (L 38427 34418266120 38427 38427) (L 63091 8388197859500080 63091 63091)) (N (L 45437605 15419385626688 45437605 45437605) (L 50165431 6768203829113896 50165431 50165431) (L 61196965 16247770109988 61196965 61196965) (lf 217369))) (N (N (L 22720877191 204131 22720877191 22720877191) (L 23264578189 17341773576246 23264578189 23264578189) (L 10354461197 8738942876680246 10354461197 10354461197) (L 34019330733 34423815796 34019330733 34019330733)) (N (L 41754251 30115962976 41754251 41754251) (L 91699 8738251655375896 91699 91699) (L 8459670569193616 8883529998987328 8459670569193616 8459670569193616) (L 16808995443 26356516926 16808995443 16808995443)) (N (L 12664958429320 27431622732 12664958429320 12664958429320) (L 33468804777 7049677465744414 33468804777 33468804777) (L 115423 34418268172 115423 115423) (L 17626208790764 8319479455993912 17626208790764 17626208790764)) (N (L 48057991 17344194476104 48057991 48057991) (L 34544647857 7895478133890088 34544647857 34544647857) (L 61197991 34418281510 61197991 61197991) (lf 202023)))) (N (N (N (L 83591 212283 83591 83591) (L 14107824677 16522790363232 14107824677 14107824677) (L 8036082504795268 14043782879290 8036082504795268 8036082504795268) (L 33483510501 16247773255728 33483510501 33483510501)) (N (L 3938827 203659 3938827 3938827) (L 62750385 17347410720864 62750385 62750385) (L 11759150178276422 8457468434743354 11759150178276422 11759150178276422) (L 16524813913294 67180556 16524813913294 16524813913294)) (N (L 7330463521249416 16518886776856 7330463521249416 7330463521249416) (L 64320149 7895338547451928 64320149 64320149) (L 126687 32266313806 126687 126687) (L 65400563 67233908 65400563 65400563)) (N (L 78988 13770115551286 78988 78988) (L 25684698795 27421874206 25684698795 25684698795) (L 118501 15350788818964 118501 118501) (lf 17694793523424))) (N (N (L 18106885 211273 18106885 18106885) (L 23800924809 14177456397342 23800924809 23800924809) (L 14112033289 15420588343372 14112033289 14112033289) (L 28628555 16797531170872 28628555 28628555)) (N (L 23257750155 221565 23257750155 23257750155) (L 16380783053966 6555858496933912 16380783053966 16380783053966) (L 15192072783 33334816826 15192072783 15192072783) (L 32409246441 25544916006 32409246441 32409246441)) (N (L 78485 42810398 78485 78485) (L 25683650215 6555859302240286 25683650215 25683650215) (L 65385161 15346759126024 65385161 65385161) (L 34559355625 8174891259944998 34559355625 34559355625)) (N (L 20003 51213370 20003 20003) (L 17071671 13217269055528 17071671 17071671) (L 28627557 64077428 28627557 28627557) (lf 206089))) (N (N (L 37556871 212315 37556871 37556871) (L 20492642436106 27425579084 20492642436106 20492642436106) (L 7614145052117128 7190418176373814 7614145052117128 7614145052117128) (L 12815647716463716 16247778498628 12815647716463716 12815647716463716)) (N (L 10611334663 45162531 10611334663 10611334663) (L 63275697 15416288133144 63275697 63275697) (L 28105347729 7895481355115584 28105347729 28105347729) (L 34557239985 48265272 34557239985 34557239985)) (N (L 6414433838244998 51204136 6414433838244998 6414433838244998) (L 8739115545 16515801341982 8739115545 8739115545) (L 128735 15346760174604 128735 128735) (L 66451179 8390122004863024 66451179 66451179)) (N (L 45435525 14045667956808 45435525 45435525) (L 13219823971486 8879266170172456 13219823971486 13219823971486) (L 64342725 15347303863334 64342725 64342725) (lf 213279))) (N (N (L 27022135943 209257 27022135943 27022135943) (L 31856089765 16517676720186 31856089765 31856089765) (L 5984586550283113484 27428165686 5984586550283113484 5984586550283113484) (L 8882986311862444 67178504 8882986311862444 8882986311862444)) (N (L 27824823943 13421544225816 27824823943 27824823943) (L 49114803 25004373016 49114803 49114803) (L 45639 8458294947518536 45639 45639) (L 25580319073380 67206206 25580319073380 25580319073380)) (N (L 14868143221896 88227 14868143221896 14868143221896) (L 65372857 8457052359783454 65372857 65372857) (L 24202299093072 15347297571854 24202299093072 24202299093072) (L 34426185964 34420609084 34426185964 34426185964)) (N (L 8104935117636742 53560908 8104935117636742 8104935117636742) (L 34410429624 33330098216 34410429624 34410429624) (L 60657319 29975148586 60657319 60657319) (lf 203051)))) (N (N (N (L 99987 199997 99987 99987) (L 14105727497 17349571573872 14105727497 14105727497) (L 20746823 16517684060218 20746823 20746823) (L 33483510473 15349186064434 33483510473 33483510473)) (N (L 40704651 215971 40704651 40704651) (L 62740135 11840996260888 62740135 62740135) (L 32132931215 7895068232945722 32132931215 32132931215) (L 15195757105 27954552846 15195757105 15195757105)) (N (L 75283 17337741772312 75283 75283) (L 32797451412 27688737816 32797451412 32797451412) (L 126615 33344778336 126615 126615) (L 64868023 17614509198372 64868023 64868023)) (N (L 19657937923086 15417615608867 19657937923086 19657937923086) (L 17205419660442 7895476791712798 17205419660442 17205419660442) (L 117411 58545194 117411 117411) (lf 17694254547136))) (N (N (L 51712645 221513 51712645 51712645) (L 31317117577 17063674441758 31317117577 31317117577) (L 31327621831 15420856778830 31327621831 31327621831) (L 62773995 29985120316 62773995 62773995)) (N (L 38083205 215423 38083205 38083205) (L 40818991656 7259545943953432 40818991656 40818991656) (L 15192072777 8881879926227002 15192072777 15192072777) (L 32409244369 67195946 32409244369 32409244369)) (N (L 14430743 16513910195742 14430743 14430743) (L 8668436978558118 22590017566 8668436978558118 8668436978558118) (L 47699 15349175054344 47699 47699) (L 9024343486091448 8316179042037802 9024343486091448 9024343486091448)) (N (L 85667 16518895689786 85667 85667) (L 16545311 6767928951204904 16545311 16545311) (L 30726757 15346766466084 30726757 30726757) (lf 206093))) (N (N (L 39657095 215393 39657095 39657095) (L 61692587 33331159160 61692587 61692587) (L 8177645701662856 8457055581008950 8177645701662856 8177645701662856) (L 34019333805 16386432490600 34019333805 34019333805)) (N (L 38084235 26220240950 38084235 38084235) (L 25950509713 6556820569615384 25950509713 25950509713) (L 32405562057 32262643776 32405562057 32405562057) (L 124531 31723673656 124531 124531)) (N (L 9857679021583380 17343524698152 9857679021583380 9857679021583380) (L 50688695 7049402587835422 50688695 50688695) (L 108187 15349176102924 108187 108187) (L 17351060346042 8319478650687538 17351060346042 17351060346042)) (N (L 10347921624810502 52465731 10347921624810502 10347921624810502) (L 8740696625 8738940997632040 8740696625 8740696625) (L 29151847 29974100006 29151847 29151847) (lf 198949))) (N (N (L 22722974341 201071 22722974341 22722974341) (L 16241464267940 14045654587464 16241464267940 16241464267940) (L 28105345677 30112530486 28105345677 28105345677) (L 8882986310277292 17614233421832 8882986310277292 8882986310277292)) (N (L 19499129481 12528862129176 19499129481 19499129481) (L 63796915 8879264022688792 63796915 63796915) (L 42519 32264740936 42519 42519) (L 66448115 31193092176 66448115 66448115)) (N (L 8140299 30109943392 8140299 8140299) (L 25952604825 7261196016713758 25952604825 25952604825) (L 47270113360 15349981936654 47270113360 47270113360) (L 51302161470 17623374417982 51302161470 51302161470)) (N (L 5513169417 16520106008652 5513169417 5513169417) (L 99907 8882977021943848 99907 99907) (L 16267923017 15972893773866 16267923017 16267923017) (lf 201009))))) (N (N (N (N (L 17927 205107 17927 17927) (L 7661178377 58803808 7661178377 7661178377) (L 104131 14180684962870 104131 104131) (L 16267907625 15349185540144 16267907625 16267907625)) (N (L 5921439234722948 218023 5921439234722948 5921439234722948) (L 50160299 53551180 50160299 50160299) (L 16245767640204 8741141899952182 16245767640204 16245767640204) (L 29150799 17615844040712 29150799 29150799)) (N (L 28097979023 13765812719640 28097979023 28097979023) (L 48588437 7261744967225368 48588437 48588437) (L 111315 27702369356 111315 111315) (L 17350658483428 31736256616 17350658483428 17350658483428)) (N (L 95899 33868039804 95899 95899) (L 95803 8879677144858654 95803 95803) (L 34418834640 16385203297294 34418834640 34418834640) (L 34560402145 8319482677219408 34560402145 34560402145))) (N (N (L 9703941 211265 9703941 9703941) (L 24876765863 39919640 24876765863 24876765863) (L 54365831 52516936 54365831 54365831) (L 8742248285587624 16385212734514 8742248285587624 8742248285587624)) (N (L 44906123 201607 44906123 44906123) (L 62750375 7258858749180952 62750375 62750375) (L 8389164117101710 7895343110854714 8389164117101710 8389164117101710) (L 15195230769 27956125716 15195230769 15195230769)) (N (L 47000211 13424767036446 47000211 47000211) (L 7664854567 33862776856 7664854567 7664854567) (L 25473561 8883534293954656 25473561 25473561) (L 13237654830239832 8175440747327524 13237654830239832 13237654830239832)) (N (L 25677344399 17343528368182 25677344399 25677344399) (L 21732014455354 33864349726 21732014455354 21732014455354) (L 124651 114236 124651 124651) (lf 205711))) (N (N (L 51718789 213327 51718789 51718789) (L 8175442375036068 44113960 8175442375036068 8175442375036068) (L 28104297097 65099896 28104297097 28104297097) (L 65918635 67223100 65918635 65918635)) (N (L 45423237 26216517667 45423237 45423237) (L 50684589 8878027072098328 50684589 50684589) (L 30253883081 7895069038252096 30253883081 30253883081) (L 32408720049 31184703536 32408720049 32408720049)) (N (L 40185479 17339227109406 40185479 40185479) (L 94777 12530071661598 94777 94777) (L 63059 16247762769928 63059 63059) (L 128635 8175442357940272 128635 128635)) (N (L 20079519484450 50415168 20079519484450 20079519484450) (L 50691767 7893828866436136 50691767 50691767) (L 62247653 15349987703844 62247653 62247653) (lf 206101))) (N (N (L 9808654857 197987 9808654857 9808654857) (L 23801976485 15417628213302 23801976485 23801976485) (L 105037 7261199237939254 105037 105037) (L 34020383405 16799286225004 34020383405 34020383405)) (N (L 41755279 27431608396 41755279 41755279) (L 32392958609 24467500056 32392958609 32392958609) (L 8458639374389392 8881880731533376 8458639374389392 8458639374389392) (L 65922739 61921340 65922739 65922739)) (N (L 24870465161 26888717896 24870465161 24870465161) (L 25952611993 8738252460682270 25952611993 25952611993) (L 25475661 15972885909516 25475661 25475661) (L 13378667731269692 8317005554812984 13378667731269692 13378667731269692)) (N (L 60641959 16519569137736 60641959 60641959) (L 21998972989488 7895340694935592 21998972989488 21998972989488) (L 62771943 16247770634278 62771943 62771943) (lf 208165)))) (N (N (N (L 99973 219447 99973 99973) (L 6587435529 65111672 6587435529 6587435529) (L 11406618186253316 17066903007286 11406618186253316 11406618186253316) (L 32407670473 15350796159024 32407670473 32407670473)) (N (L 7048439728771718 205173 7048439728771718 7048439728771718) (L 46485135 65085560 46485135 46485135) (L 14919441935 7190831030108218 14919441935 14919441935) (L 63299303 17623360262152 63299303 63299303)) (N (L 28097979017 51195928 28097979017 28097979017) (L 64317077 8739488605966360 64317077 64317077) (L 111255 33876408396 111255 111255) (L 61043 32811051116 61043 61043)) (N (L 40708749 13218609922102 40708749 40708749) (L 5660817894048293914 8739489411272734 5660817894048293914 5660817894048293914) (L 58981 15347299144724 58981 58981) (L 34559353537 17623922301032 34559353537 34559353537))) (N (N (L 18094597 222127 18094597 18094597) (L 31321313959 12528188943390 31321313959 31321313959) (L 14112034313 17344196835400 14112034313 14112034313) (L 8742248285049000 15972897443896 8742248285049000 8742248285049000)) (N (L 35973764100 215421 35973764100 35973764100) (L 16380783056038 8736602387921944 16380783056038 16380783056038) (L 15187877453 8458430507424826 15187877453 15187877453) (L 12955629021863984 31718430756 12955629021863984 12955629021863984)) (N (L 40184467 13765814292510 40184467 40184467) (L 25684176551 8882974874460184 25684176551 25684176551) (L 59093705 15344343197704 59093705 59093705) (L 13237654558650424 17624172911652 13237654558650424 13237654558650424)) (N (L 15281266961550 13770116599866 15281266961550 15281266961550) (L 8740697631 8742238190362654 8740697631 8740697631) (L 100003 60931688 100003 100003) (lf 218023))) (N (N (L 10228231 214359 10228231 10228231) (L 87595 24472789046 87595 87595) (L 29180138121 17349565544560 29180138121 29180138121) (L 15195228749 16247776925758 15195228749 15195228749)) (N (L 7189451020506244 21918982174 7189451020506244 7189451020506244) (L 46486161 14041898588184 46486161 46486161) (L 32401366673 8458293873776704 32401366673 32401366673) (L 34557252305 25548061746 34557252305 34557252305)) (N (L 41758343 13426111840296 41758343 41758343) (L 7664849433 14179339115550 7664849433 7664849433) (L 63003 15343538936844 63003 63003) (L 63083 8319478382252080 63083 63083)) (N (L 23264053893 16518897262656 23264053893 23264053893) (L 25684700831 7049678807921704 25684700831 25684700831) (L 64346853 16385209064484 64346853 64346853) (lf 218393))) (N (N (L 27015844487 207203 27015844487 27015844487) (L 31855040165 13768897630266 31855040165 31855040165) (L 12502469133 8879680366084150 12502469133 12502469133) (L 31869737645 24731742216 31869737645 31869737645)) (N (L 27824823947 32263446640 27824823947 27824823947) (L 10770410849977362 8878989144779800 10770410849977362 10770410849977362) (L 108227 7262026287585352 108227 108227) (L 16808995429 27967135806 16808995429 16808995429)) (N (L 14863981684872 27694024270 14863981684872 14863981684872) (L 33468804761 7190414955148318 33468804761 33468804761) (L 114383 58530830 114383 114383) (L 34426189044 34409577532 34426189044 34426189044)) (N (L 60649127 17344202864712 60649127 60649127) (L 34544644785 8880640559717416 34544644785 34544644785) (L 64872167 15348110221354 64872167 64872167) (lf 207143)))) (N (N (N (L 99975 215355 99975 99975) (L 14103628297 17072546181216 14103628297 14103628297) (L 15694935983236 14181221833786 15694935983236 15694935983236) (L 32407669417 16385212210224 32407669417 32407669417)) (N (L 11278859 211321 11278859 11278859) (L 62743183 17349558204528 62743183 62743183) (L 11757088458443790 8738943413551162 11757088458443790 11757088458443790) (L 123505 17614502906892 123505 123505)) (N (L 14317311564940 17068642594840 14317311564940 14317311564940) (L 64309909 8458288505067544 64309909 64309909) (L 114327 33340059726 114327 114327) (L 65400551 6203878945082404 65400551 65400551)) (N (L 40446092 14044993460278 40446092 40446092) (L 13081846043802 8458289310373918 13081846043802 13081846043802) (L 120549 15972888006676 120549 120549) (lf 17694793523392))) (N (N (L 37032581 214345 37032581 37032581) (L 31319216805 41492510 31319216805 31319216805) (L 5912387943877872708 16520099979340 5912387943877872708 5912387943877872708) (L 28628523 34418290744 28628523 28628523)) (N (L 27552717451 210303 27552717451 27552717451) (L 16380781481102 6766964731039768 16380781481102 16380781481102) (L 13040392777 33871689786 13040392777 13040392777) (L 34557255405 27960844326 34557255405 34557255405)) (N (L 76421 51199006 76421 76421) (L 25683650199 6766965536346142 25683650199 25683650199) (L 56988313 15347295998984 56988313 56988313) (L 33484559033 17615851905062 33484559033 33484559033)) (N (L 22051 15418152481827 22051 22051) (L 17071647 45174824 17071647 17071647) (L 30724709 131155 30724709 30724709) (lf 198925))) (N (N (L 39654023 207763 39654023 39654023) (L 10492234942923786 27694014542 10492234942923786 10492234942923786) (L 8177095005538440 7260786921075766 8177095005538440 8177095005538440) (L 12815647313021004 16797534316612 12815647313021004 12815647313021004)) (N (L 18558289187846 45172368 18558289187846 18558289187846) (L 63267473 16515799769112 63267473 63267473) (L 32405562061 8458431312731200 32405562061 32405562061) (L 9023792654438576 25549634616 9023792654438576 9023792654438576)) (N (L 78361 15415736553507 78361 78361) (L 16257413673 17065557159966 16257413673 16257413673) (L 114331 15347297047564 114331 114331) (L 66451131 17623907620912 66451131 66451131)) (N (L 60119717 14183106911304 60119717 60119717) (L 98881 7190828614189096 98881 98881) (L 64342693 15348109172774 64342693 64342693) (lf 215327))) (N (N (L 20573393541 216427 20573393541 20573393541) (L 31856089741 17067432538170 31856089741 31856089741) (L 5984586550283110412 7895342573983798 5984586550283110412 5984586550283110412) (L 8460567284127916 5851894024521736 8460567284127916 8460567284127916)) (N (L 54337159 13422886408216 54337159 54337159) (L 48064147 7894101596861464 48064147 48064147) (L 61017 8880507415730248 61017 61017) (L 25580319861348 27968708676 25580319861348 25580319861348)) (N (L 14868143220872 88131 14868143220872 14868143220872) (L 48583321 8738527338591262 48583321 48583321) (L 24202299093072 15348102881294 24202299093072 24202299093072) (L 51303214190 34421659708 51303214190 51303214190)) (N (L 86569 53516355 86569 86569) (L 34410429616 33866971176 34410429616 34410429616) (L 8671741968485542 15349989276714 8671741968485542 8671741968485542) (lf 204075)))) (N (N (N (L 6836920372497540 203069 6836920372497540 6836920372497540) (L 14107824649 10878116183064 14107824649 14107824649) (L 20745735 17342317787194 20745735 20745735) (L 33483510441 29977245746 33483510441 33483510441)) (N (L 44898955 217465 44898955 44898955) (L 50157199 6414433812757528 50157199 50157199) (L 8389164252632262 8458018190561338 8389164252632262 8389164252632262) (L 15195755089 31981100046 15195755089 15195755089)) (N (L 6040083 17343520503832 6040083 6040083) (L 32795871380 8880638412233752 32795871380 32795871380) (L 8670640303869078 33348972656 8670640303869078 8670640303869078) (L 17075645566134 6486041118662692 17075645566134 17075645566134)) (N (L 19662099985430 15417633194038 19662099985430 19662099985430) (L 17205014647962 8880639217540126 17205014647962 17205014647962) (L 120551 58548272 120551 120551) (lf 9059734283993280))) (N (N (L 39131781 211277 39131781 39131781) (L 24876765833 17338552350750 24876765833 24876765833) (L 28104298121 17070124232782 28104298121 28104298121) (L 62248651 31197024316 62248651 62248651)) (N (L 23257750149 217471 23257750149 23257750149) (L 20905770115624 22588444696 20905770115624 20905770115624) (L 28105874121 8882979437862970 28105874121 28105874121) (L 32409244337 24742228016 32409244337 32409244337)) (N (L 8138259 16514593382430 8138259 8138259) (L 8668436978558102 7892865451577374 8668436978558102 8668436978558102) (L 47691 29966235656 47691 47691) (L 9024343486083256 17620147937322 9024343486083256 9024343486083256)) (N (L 87715 17068651507770 87715 87715) (L 16543263 7049403930012712 16543263 16543263) (L 28625445 15348108648484 28625445 28625445) (lf 197903))) (N (N (L 43851399 217441 43851399 43851399) (L 31590275755 33868030076 31590275755 31590275755) (L 20748875 8738530559816758 20748875 20748875) (L 31871310509 16798749354088 31871310509 31871310509)) (N (L 27821153931 26221289530 27821153931 27821153931) (L 32397157037 6767926803721240 32397157037 32397157037) (L 30253879953 33336389696 30253879953 30253879953) (L 31255155 67203128 31255155 31255155)) (N (L 5047131659050690568 24472798774 5047131659050690568 5047131659050690568) (L 48590505 7260508821941278 48590505 48590505) (L 128715 29967284236 128715 128715) (L 129661 16242520913976 129661 129661)) (N (L 10351222039006754 52528712 10351222039006754 10351222039006754) (L 8740172337 8879678487035944 8740172337 8740172337) (L 27577927 15349988228134 27577927 27577927) (lf 199973))) (N (N (L 22722978441 205711 22722978441 22722978441) (L 16241464267916 52502600 16241464267916 16241464267916) (L 31864494733 32260022326 31864494733 31864494733) (L 122479 6203875186985992 122479 122479)) (N (L 23794622093 13424765463576 23794622093 23794622093) (L 25146779283 25809682456 25146779283 25146779283) (L 60999 33338486856 60999 60999) (L 34022484709 31729965136 34022484709 34022484709)) (N (L 15482395 30115977312 15482395 15482395) (L 33470902953 25811255326 33470902953 33470902953) (L 34553049809 15350787246094 34553049809 34553049809) (L 26267245665342 8390123883911230 26267245665342 26267245665342)) (N (L 14103629349 17069861826636 14103629349 14103629349) (L 35395 8883526777761832 35395 35395) (L 16270021221 16247771682858 16270021221 16270021221) (lf 203057))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x45f9097443909586fcd0624a616b1dfa16986ec6e60b661b71b987f586cce1a3a8877686bcef286ae0ce2bc61a72718b0d868c1ce0d6619f3c58b09866ca52865cc0239661932b6a181863c7821f860f30c0a0f12baca4625e8ae982ddf8e1e687361ce860282d618b2f68c5104ec13a00f618701c80d67e1a0a20598329860c2a21e99f3185fc78e1fa617b3068c2a3a98edd84ecada84e6177267894985cc26a0b8616f3a4a0b93b6c9ae2c04c2b30a8b6232c8eaa3b6616b3a4a14b8529f2d843d04e41591724318fa6430a10e0cf616782b8276432833e3edd05e3ed616317a8e321e6867d857c9b22c1615b2b18edd406d13a406615742ea15344e8f95853ce2e38a8b61852c2ee82e606b81a833d851ceae3b76143413905645c90c63e990c20cfa13f2a18af184eca622c260a71daa0a68316063818916d446d12a4465f432b89f4184de0c645b91728305f431e89f41815cae21e8a05584cc27a1dca12d83ee0fa3e9612f29382fe835df5a0cf4fb33eca0d61f2612b0748941849c18626288c624261230a0a095847cad241390b245487ca2bd8d523b35d8776b87be761611b43190c1845c6c639f60df8378af17d6df5a0ae611309da095048c84628f411f047801604851272f38b8e449610f27c8af137dcdf63818b61842c5ea1cb4ecb3a587423b2610717a8735840ca720b860ff0ba813602aa0a183ed17242c60f709d91723e9833d83ccae21e482a20d560ef2bc90b283ad1723e9916e82160e703580ee7e156830a79681838c31606d8351830cf9283082b9408d05e40860df1f1a0db430a0d74319055834ca6a30e8e85824cada298a091833d0b2832d17245b60c7389876a3bc60c3095832582fc26a0c960bb389877e3bc60b71318b6182cc79e0a89f4182bca4e2bc60ab3bca0a745ba08f45c904e1f1605b2b4a05a823915627b915a42d8af1828c266097803d81ccada81c609f2b68b09826d15a45560971d782fe0cf60933c88b09823ce928168ef2455a08b4569175821df760cf6073298a071820c2920b8607f17a867d81ecdf237f8b6181dd0c63ec60733c18b0981bd0c2431914181ac7c6819cfa6818d172413605f1d9869a76b605b3a48ec9815c28a7d0439301a83912fac6b229682c12f9cbea2f98a3d814c4ba2d8604f4508f9f4318f9d812cb8e31341af04c81ad811cb92313600301f803d43fcc8204f84e21324fe715ea0023ef4fd331ca0452c5c0a20d98fd20f08b162c8838e80ea0453f4c3663f48fd6452914e3ee8fe60e38b1a811504343f9041811c13212a604338ca03f29a8c463a0603b3f88fb9419d0ae41960377ff8fb90e5c3660e5603313484c980bcec232a602b211803d3f0c36604c84a23fa912a3f083957e2c1327e25f2b31c9f29809c3662e1838d808c12a057601f3f0912a40f87457e2c366128512735a8c513d6c08e7e24e8b3d6912539ece7a2868e897f9c36e1c587b67f9601b1ef857d3dcd14e3dc4f433d08011805cbba3508c11445d11645390e520cc80624088313e8c2c23d9cf663e860132af890d448cdea0968f56448600f402912a3fa600b015815d801c80620c511f43f911d7f8dfe21d260034538ff943dcf5a43d5fff4528fd13f6cbce39a8c4d3d2cf4a3f65ffb31b84a57fdcfd24528ff50f9cb6200f83e62d8803e38e9ff30a986857fbcff6160500f3f590034538fe53d1d0023d190361d14f4f3d3900d7fac30e1cd5fe704b87461289fe33f890355dac5a216a97697f7cfe23db5fdb20180922ec88293e3c8060248bb220b43bf0da83bd3d5cf563e34fe34528fe1401cfd645390057f5ce321a08a1e3a05fd37e1832d3ded0ae3de506344a90617f3c12e0585fcb44a8fc1435cb7e018839533ecf4a4358b2533cccf22cb8cf97f1d1723e955671ab869a1ac95657f0c6a21ad95bd7efc9723009f0d7eec09e2f083c17edc26e0cc57735dc8c0a6165fb3125848a2e68c497ebc3aa09b8641054c30a0548ac97eacdc62e48e0d7e9c6e21fd56733858e5a41cc7ce44d913a4144f63170818208b4c5f31796725c78c065c64f5f44f91423d78f6241c8f9e21d8a020af5fa344390717e7cada29789be2c156830709f95317cc5e5a18c025a04c5f3028c0e5d74c5b3178b2a3165cf710283f273d5f9b2b68a623c68b097e5c3020d45f632b79f61706dc1e7068a3d6b0dac26b18a3d7e4c73e7e3ceb63ac8b6122ec31600f48af22e8a1622b5f8b2018baa20c5f870c1830a00f5f8329b82e97dfc3160555f7b232894d7ddca063bc5f732b78842231897e2505f6f3ab9f6b12c87397d9cada2639f6321089497d7ceae3b95f5b3e991723e45f570bf8ea20d087333bc82ef3ec90c646042db0bb8a1e0b6472f1cc8ac61cb5f5331b8ca97d3cb923125f4b061818233b5f4732e8cda2d85f430c683557cfca5a1a98e557cec7667cb5f3728e8a1a042826a1bb82e57ccc3020d55f2f0a0833d050ca4e2ba413b04e81422b25f2b0db87161295f270d98391) (packedGroup 6 0x7582318d8ce923b1634f5a08202059817a8d3635f8708ef58d6c17a0cc63572d08e0d8d4c2167f4634f7dea34b0a5803d8d1ce168d0ce923bc633f2938af98ceca1e7de633705e9f858ccc5ee094632f2988b058cacea21dc87318a8c3020c950ab2dd9f25004c01242a61b307589497fcc3c61a14f8b0f49ff13d0cf423e2617b81b8af985ddfc642c8af980cc8be24a5ffb185844a1a05fc30f19fbb17a86757d5d08a24a5cf723189410e9c3c619d43a30e983a2801517302d8a3d456c29a00f5157422907d30acc1a30a514f3c0a1793d7ca563d7514b0bf915544ec2fe8a85137292a1b1443c77a7d550f32b7a1750e4cb8a0e450ef0dfa03143ac6ae7f050df1019cf5436c4167ee50d70db9ff9431c36643543bb0da83b9178c37217845e70dc85e5177c37217743c30da83c112ac36e12a44a30db84a1129c36e12944af0db84ad206c7fe206481f1ff881d0e3c3660e3438b0d98389428d0c642850774319075429d14e429503b45390393efd14e3ef50d345390f131dd10e31d4a0b44e8a0942bd13a44d509f456909d420d15a4204aa345c8aa1409d172409504b41290e93e1d0ae3e14f6b42b8f69433d14a4334f434528f413dfd14a3df4c7743b8c752c9d0da2c950cf4338b2542ad0de2c950a74348b252a8d0a62a8509f42a8aa1282d09e28250a34288a098c9ce16893cea20bfa24d0d5c3020a283557cfce1a7cf615f2b6a15d8adcf0e869619f29ba2b5810cada8674fd30db8fd17e5c6da81056832b896817decae27e550c32b79f79208c806208482f201882d374c9e2374425327982510ecc3760ec43eb0de83e92c3cada2c34b072b68b05209c806209482b2018829250cade2504b132b68b11132c37e13249472b7894524fcade24f494b2b78949253cade25346070e086050d7cae20d743532b883510d5cae20d5479f29790c10d8c79e0d850ff0df90fd8c8c17a059a31f00fa0a20a182dd8c6c1860ca617b380a17a39e61832b8a1817cccae27cc4c3329a8e0239f8e7a3b78e2e30ca2c18c5c2fe1d5a2d58c4cd063bd630f33ca30b3289db98c1cae25a0816607e803e0a59f958c0c1860c862ff0ce8a9a24b61a32b8a1a18beca4e0b0a156050612f09da12d8bdc1ce0c687a20d6cae20d6625f3c08e028978ede8b8a2c18bcc06e04362ef03182bd8bacb923838b4231362e709e86598b8ccc23828ee98b7c3260ca826209ba28f059803d858e1ea3ea60e32b8a0e1220c88228f50c32b689a22c1508743190853b6cada3b64f971bd829285841c382b90c242e90c644e91423e5a28d06dc1b6070803d8a3ca5a1ad80ce303a28d455c27645562db29686b60338c0e813c2c28138e598b5c2760cf62d3258a2858b3ce0239f62cb81887cd3e9c9f23e962c741387c98b0ceaa3a98b618afcac63b9506f44e906d8aeca560b0628f8a382c18adc28a04082dd8acc95661a62173a8a2152c2cada3c38b0945bce5a44b912b45c916e3bc500b44a90098abe06e396611738c8e02845608b3a887763898ef140ae08a40a60ef83ba2ab27c89ee1cc62a738086f639e61a72b6a1a58a8ca4a3a8877a83b612b2b88842264a1298a7c6a28a6ce1a396629705688e9873e1ce44d62932b88a662c24fa71f3904e414917244e8fa644d833e8a3ca06396628b3018c0e615628720e8875441d13644e91058a0cfa645c912e39662531a4a23f15d87cd3d4c76e38586ae09d8a5a894a23d004c01242b8f5189fc2760ae627b16b89c208c62671df9f2d889c79a8895fa328d82dd3e6dfa23e6513f3968d06899913d89dcc5a785508b45c908989cceae3808edd89bc57652d626b3c38b01899cd62442d10e44262632878a3a39f625f38b8c1a39d625b3828ee5799dd0679983fa79062572d1803d894d172413912e3e487ce396843a0b051573a58e16893513344c9155819c75e09d87c6819a095893c77a1cc6233296a231892c26e00f43632b882a20c68361891cf1216a87e5890c30e88961af2b48e9286b623f3e9916e0cfa23b2a78ef188dc6ba1fa62330aea04e3955dd33419dd144cd15a44c622f17a867b1cb850a19dc67628e86791ccc7320cf622b1e0a2273aba10582ccae282c62231d087c5887ca6685c621b095a1c985cc2921b0a171885ce161d8a0a9884c33e81987cd883ce163a88ef1882ce16395620717a86c218e62030409f8187fcada3c9a1a587ec18608d61f703b80d600f61f33c4a1ef17487f5082cae20c083525a081b6082a0a20b761eb4569029405d17240560ff0c08ae20a28a667cc9f962c287d60caa0fe0c961df0aea1de3e461e70c3a146878c62a0c961b709a86e686d82da0848331839e0e60b66123832912d426d1724268a09823c766823a121836e0da1f361df45c8fa645b9f2e876ca9e82e61cf44ea1cd2c0cada26e8a5e2c061d70c387a9874cd4239661cf42e8af1823cfa61d0a08d872c30e0c961370c3a0bd417ce9284d505b4179059871c30282f60df2b4874283761c3)) (q (packedGroup 6 0x10a9b7d98dc41a10d9b950b1c2c694466330169f25400d00212a662f0288bc21609ff60f0662b1e5a1a1989ca66857662320e896224b661f4fc93ea00f661b29982e1985c1f20d8661316987e1677c976677660f257896667959df25a897a677660b31e8ce5346c0ae0b1a5e1212cd1a212893d981c8962e5807a20b660329189622bb4147092814600f65ff2918af997ec19a0cb65f725a8d0697d8eee27b89fe2bba3d224a65f745f9182425a11a24a89ea2bb63bf341a1be389a3bd97cca4625ea49997bc07a2e5889620a65eb7869d963539e11964ce1696465e7181863d970c18633b628b17487ed73fcba22ea8ee973bdcfe108840a10e9ced73fe28a10b83fe73f628b9709cf15dcd76e8a2977262665e301c8119977c642093c24e18165db07f821a25065d750b8c024f065d330092a1973cba60ec65cb502a5ca4f389764ea65cb25e896e4fe540b50a93c22599409921e486313606f81b8e59971c0fa038803d970c41678b62af2928c068ab8af1941ce1694165bf2928af196eca1e1e59f3196dcace2bb65b32b389762bb64c70a08e1a292877e931a47b91e8af13d0c30e0cb4803012a2d60d18a920be82f60268a0a09688023d0617b292897a85ea19596bcfe212965ab29682b9969c30e0ca65a32a58929967d0ae866659b3e4a0ca3bb644322f8d0623aa4423bb659712c84f9964ce568488eed28dca360a78942232803d963c0da0718221962c3020ca41b795781b5961cb8e12441b706d88bb957835e0d6829e22e658306e81c600f61fb26aa1f98c1c22e08c817a8c1657f7c98c164128fcd95ec96a92665773a8a49995cc0da7e1656f2878a3622c656b21381ca25065670608331858e1621c7628f05ea28d958c78a0d6655f0a59f31956cce23b8493b24e89d1955c8be24c655312c872d933c27a933634b0a7a34986fc97222f883a86f654f2668b0d952ca5258465471e187ed950c796073835d428d0a2396653f29789be2c4653b26c8b0d94dcca23a58ecd94cc1f20d6652f20e995994ace268ca652706085057d6c2827d69f2d948dfca3dd651f287a09d946ccce14165171dd877e5bb651309182a9226ca4a226650f33384f9835c276835650b023a005941ce2657665032a08af193fcefa8338aed93ec28209e955d3bfc9263bf489b296964121ec89a21e8a3d2f5cbd62f48a3d93dcd2a15864eb93a894193ce4ee2928a5a294961593bd64a2939a3993ac55624f64e7150894d921cb9292164e325f8909937ccca333819d936ce26926e49a2bb64d709e82b9934dcd23b09cd981be06e2bb64cf09d96cd932c9962c364c72a18a821cc64c31e19f6992fc4b213d64bb12c873d12fc4be2d864b726b8b0d92cca5e82764af848a08992ac86a77d50034008ff9929c7660a0a1421f164a319d8616122649f619896e613649b44a90b1925ccca241649329a8c3a229648f8268fa9052c14a00f648b03a803d921cb8e3ba607f07c894d022c782022444b1c48749022ce321b4a07e17a8e8219d863a18d808a2e6844a0ec647f1aea47d920e1520ad647f1e3a24591ee38a42c62f302ca2f191dc7861cd64732038ac91f9c6ca17287e591bc5aa1e187e53e2cc268b045ff0f18f8a19d85fe00f646b130a4670f6803d19ec6ba19e607f2878a1a1e0a07d918df3e82e912e2a79fc6899645f407901a81da1db45ea1d9916c2fe1de8ea283b64570f1848d88ac30e88a64530f2848919ec78217a867a1f9644f3118e85912c4c61ce63b70bfa3b5911d5a629398850c5c6e25db41df0c581de0d463970a0a395455d15623a6443421918190ad0ae41b8a0a396887609c868e90a50a3428914190fce2690eca0a45e64377e1803e05d832190ce11a2bc642f1bb82d990ac0c60ba6427210893d908d1668468af5907c1020b663ff26da3fd906ce2a37464170218825904ca3a0b8640f2b0890d902c83a80c6407072803d900c18684988c6079c82e2e8890d076c1da079803d8ffc18624363fb3919db98fdcc0e8a763f37e1832543ccd2243c5cf70689cf58fbc3ca03063eb1c1a3e703f82d98f8c28a838968282863df389a34130dcc362d863db2eca0058f5ddfa75b83fe7565fab18c9faa19063d342590bd8f3c95a80c63c709aa3c58f2c7720bf9f2d8c7c28e8c7420b0a282098f1c6f60b663c302c848d8efd09645f8ef98eeccfe3bb63b71dea2d58ecc27a38990a24608eed8ebcd2224f63ab24aa1c23bb63a704d819d8e8c9ba2978b058e7c2a27de639b03188b131fc30e3ab8c7d8e5c2fe8ca41233a48e168e540bb02e812131fcee23b78aca2e78c7e33b63973418eed41ae0ca41a639338d85f2374638f2a58eed8e2dfc6832a1db876a265889c30e88963333858eed82ee0ba8489f3d0a6c29a8cc636f1dfa36e82e63873858ef18a6c6a68a6638321089418dfe2c23b7637b385a1ad8ddc83a24b4c1330490a643963732988f1a2c4515b0a991598dbd18281d83458daca623c18b11251c1d62516367) (packedGroup 6 0x6c2a67a6f340636f2a67a6c1400732ba65e2b78ae2112904a00184e204f806220680d215f8f6a07d853e02a9a821ed9a7d3dae65e32b844a4128006138806220680d215f84b23da911e1ed9b4d034cd3a0349a8d3dacf6a80d8729206c81a1608d3a6a3511f6d585326cd4f6b33f85722b883b62f19caa0ef856a6c2864634e87aa1eb857d1cac3660e4838e2dd8b7e1ca481b0858819034cade2b68d2e34e8d4203489d62289cb52c7c7b61ee9c51219c2620c94063138904a018881b16080d33518d3a72c4063013838a3f28f6a138904a0188856066881a08085820348d3a0269b09206cade2b69a5627440630669a5d001e65e32b844a412857243484fa0018fba3f29ffe3f890663da8b1a0188b8a01a8b1e447881a2199ab623f9a5d6addbf671e8c723f49f2a12a9b02725800a99c854a6f1481b20688ce69785820348d460029bf66a1cc7212a5a5f2b78ada2729a5734b8581447c0c62b78a262b68a1221588aa22c88fe36289d208080d20269add2c7c06201a8b8a4128b1e1608d4644788fe0628ade2b89bf66a18c723f484aa6c08126993511f2b78ada2b88d2e35189ca6fd9a8631c8fd212a9b020498d7f07ea64d2c7c062215881d018c06231c9bf1001c38a001838d2c6cba2225c08620c40636fc9c723f484aa7ca9afe0029c9299c854a6f040072e18b762e28b1e2c68b660108002001804e0188d7e12a8fea402889671c9b2a72b861e711871a1794897240882a2258f5a72fa5ee6a5489769788966cb504b0d98ffe3fd9fca3f883920e2838e000804e0188b662c68b762df872a13884aa35fdbf26c78902942472b6ba9cb5112ccae15ca65e434850613d844a34b85823ff9fca0e28d7e0e3444b6af8a2628a8ada28b8ae2284904a0e3844a3ef8ffa6b6857a1eb87b61ef8f3a6b09aba1b1872a1ea504b2b68b762e19ace6b59ada39a8ed63ca4d7f2dd9ace2e29aca0139a55112c38e3f18fce410911e4129ada6ad9abe2b68d7e6b586363709aae3af8de23908f3a1eb87d61129ac56abcada3ca86ea3cd4d7f2b68ed63ca8e4239aa0166b34caf2898a2a28b8a1235f9aae32b84d21439ac132be65e6ab9af63ee8fe235f8cae80b9ae62c59cca6be852e7285ccb14a85266c35ae77329ae580bdbee14a9c01732c13212a8c6e99184ee80b4caf6bd8fba3f89ffe32b8c723f484aa002a6726b9dcca149851a6b95ccb6be851e6ef5aaf35fa65e4349ab27059cca13e9bde6ab8fba7ff8fe296b9c2e15385566eb8b166bb65af31c8fd212a9aee002854a99c9bad732cd7e7059ab299784e270a8b7e0e38fba7ff853e14c85426bb9bae70b9cab028a671720c0b200f548b256a49935fcaae2aa87567daa65e35f9b3e1349af63ee9ffe522850a1449aaa6a780a20ee548b191858a1dd9489701c77e5305bff1dd877a599548b2b8948a59a4d7f99790d235f9ab270484fa6f787166ab8fba7ff8fe27ca9c2e12984a22c8800a04c83c26bb85526eb5aaf0d98a2628a8a2e28483920e2a026706806270c89023d69b2135fe65e6ab8d7d6bdc3660e4838a0e3804e2dd8b7e99f9aea13b9aca695e6066955aaf2b8858a1638cae6ab8fba0e38b7e720871699997996bada8e9819ca96abcc727ff8fe23f49f2a12a9af6002851e99c9bb932bc59616385922b78ada6ab84ee6ff8b7e319838e3f390f66ba8cae32a88ce34d89d26fd5aeb2b68ebe3cd9c0535fe65e35f9cca96b9bfa2dd838e3ee9ffe14b9aea14894966ea667b02883c196be5ae0688b16148a67a13b9aa999ee67a31b9bcd96be5ae9a0852e6c2668313b852e6a7667f72d84ee6b35c8372084ee6af65af3258c6e148852e99e5ccb6b49c0272e9c8613b8b761c59cca0e38c6e96b4d7f9978d7e6b49c0272184ee1c59cca31b8b7e99f65af96b8fb935fcade2f38d6a35f8d2a162852214b8b2e3188c4e99e9bfe6ea9aea2df80a20e38fba7ff83ba1949be639c9c0599ee67a6c29af62df871699fc4a680e838d99ec1322c584aa6f38fea2df9fca0e34d6b2f38ade31e8d6a34a66773d283c199ccbc60f0500331c900140ed03a3fe666f09aa64999accce3ce64571afa455999c76e59a66634038fd1997d0d26cc54970288bc20f054931ae8685522c77e5dd54872b78ada5229492521896a3349495996c6220cb66572ab832d994caae2aa85ea1cf602f80b9c9d993c0aa07d54872b78ada524948a2569485992caae0c966472898a2a28b8a126ac9ad214a9ac180bdcca1539bcd400c13240085796d8c26a95950d30e683ae2aa9aa213684f21399b3a6d89b4e6cfa6466d187be4349b6680b8d2e3539b5e6dd8bce3138e6a6da8ee63b097ed80bdb3e6d39b461ef8c6e99250d331b8d3a15f8ff63fe8fe243484a61c69b421869b6a2dea02d992c57e3fd8fe212a84a604c87166b785566d566476d39b626ce8aae2aa860a1899b421cf9b6a3b9871a3b097a9990c05a0e2663798d9c5e70384226e1663f299a09d98eca723a1663798d9c26))) (q (q (packedGroup 6 0x6bcc3ee7049c5210d84321009c7e69f9bc26ee5ae71a28fc31e387e139bcaaa2a98d163244b936ca9bdd20cdfe2435468b0018ae21a29c9239b883270587aa1918fc27088b92735861a18b85321539b112e4dc222b887aa0fba6366f58b920f785323139ae613e4fc37248ae21a2883270587aa39b80066bca6366f5866a18d8e6a70d483339b9c921a280066f18fc26bc88313f0df2a001868a7248e6e6f183ee700a6366f583de14c854a19a84fa18c86368128cd23d69b923f09b31700df2a001868a7248e6e6f186467358532153866a6c4862e7005b136d39b126d09b3a6d982421c68c7272d84a57cac68a6d55bc72b887aa6f19ca16bcce6e1ca868a7359af26d55cd739b9c576bd80056bcc3ae0dd8aaa28a8a120f783da14c854a1539af239fa3924e48aaa2a98ada2d88c9232d9f463cd5af30ea83762ab8aaa2a9862e0a6939237d803e32484f2055483339b9c921a2800698d9bd66f19c5614c854a19a84f613e86362e78e6a6e9863201f88326e48fc31068b8a01a9c526f99af270e871a3f05c57715841a6e34e6f724868a39b9cd6700dc026c7cada6c75cd72b886c67ca4e6f6cf9c921a280062b8862673586c639b87aa72684226e35cd71899b3e724868a0018ae273586c27cac7aa6d55cd70fb870a735865e6d55cd76cd83f26cc5c237009c21732c05a04a89d20e55cbf13685616f1c3ee2b887aa7059c5610084326f15cb780385dd72cdcb26ed840a7175cb310084366f25ca371584367265c932aa8aae12c873e72486160c95af76bd9b3d724dca22aa8aae12c873e17e8382994870e00183ee98d84f613e9bd62e39c922f683ea005802e2d88c6220c9b926cc8b8a01a83963ee8fe21299bde1079a6d728caaa2ab84b21cf860e9925c97698841e6cc5c933229c4d723cb460f8803d716db7e69c842e709416b01b80b204383ea05aa255713cd6a2c785622f683e9711ca262848bda36288aa3155c232b68f3270d4b1f02c80aa158468b2ab8aaa1d59f6a2ed9c222c787562b8868a1db87624945c232ed875628a8a2e6fa868a1a1867e0de83da17b8aae992832a09b817200f468b2ab8a2a28ba64a0ca860e09b826205c868a0dea465706c4ba13e5c032aa8ada6fdcede99a8ee56fce05213e5beb2b893561de92596e4ca2628a8a2e2849b92706841a7164bb72b88bb60e28bb62b896b6629c77a62950c77f290c56f5dbd67039b7e0fd9bad6f5dbd66de841a6ed5bd710083f26e15bc76ef9a826f0cbda02c83e96d6cc6e12a5b2b136832d6c7cf326dd5b0f09da04d6c2c43a6995b0701683956c0da661039b796bfc1820ca5afb1f69b756bddb361009b45524ca2a28b94916badc6a1009bd56b9cd8670d5acb6b99aca6a25ae710e84327175adb6b59bae69c83fa6df5ad76b583f21019a656b5da6a1079b796b4cd066d95acb10d843a69e5ac72ab8aaa8415ac36b0843e1099b956b0da8a10a9a656afdbce3b09bd56addcb63b09cbd6a7e4d27235a5f6979a9e6de84226f25a9f10283f26e55a5f6df9c260ff9bad696dc223649c35695caae99659df04b94871c684a21d1cfee4108745447c7d66dd50d3389a3952c7cb1e70487b2703504b1ec9b453f9cd067354f6b3f9a64135fcaae0ca4caf2b4a4592edcae22c8c76e1da87625ac49d3948815d24ecada3b58f35001c0062ab881b05683291cadb4e6cf87be6d1444b00b8b610e2c77e1dd96d5027c09e99c40d31ea851a1a0406319483bd001e65e4348cae15c8006112804e0e28fba3ef9ffe3f88ffa01880d21419ad235a872a6b340d3434a65e32b8006112804e0e28fba7ff8fe23ef8ffa01884e2034457b2aa8ada20640d32aa8ada15e85821eb8d2e0349cd6206cf363ce8e023b9406303185720d984fa13d89d22068b2235a849224e8c7a35a8ade1608d2e34a8bb601890da6cd493b35a80c62b78a262b68a121608d2e24e818a08088b66d699de98397d924ed4862b88ade04d81f60258c7a2b68d2a2ed83c26f188fe24e4b232b89c866f4809e0ee83c21918b22129870e1c59ca21ea87ae15e481b2068552152857a72187b6728481b2b8881a7219b0e7e2857a1c3871a1c587ae7139ca219a87a9274dbea7008d6a6fe90da6ea854e6fb87b615e444b0018cae15ca65e434844a13e84f62749b65322cade2b88d7d274cade2b88d6a2749bfa6a28c8a35f9b05322cd6a71f8b166f2854e2069c9a3fd87163f89f89274cb760e38fba3ef8fe23fe89d269b9a7e3229a5a2c59f8a69a87161539a81322cada3228d2e3559ce223f820224e4c8b15f87b61559a81274cb760e38fbe3fe8ade2b8881a2748c8a35fc13635f49d32b78ada23f8d7208589d1322cb760e38fbe3fe85823559bf66c08b166f1481b31e8ade2f89a5634a444b001a65e11284e26b48d6a6b38b760e38fba7ff872b1ca853a6aa472b2f083c202885466a7444b0018cae997872a3ef8ffa160872a3ee9ffe6d980d334b8ade322853a34a85462ed8bce0188d4e) (packedGroup 6 0xf7837a6dd857a3cd9f466fa9b461ec9b4d015caae2aa9f69011db76001858e1658aae2b68f3a6ab86c67db8bb66d5400700180460158126189816b7259b3d049db3e015868a01186ea1ae80060fb812605a843e141416b2ab81269968045049c16a015868a01186ba2aa8aae93087ae001858608e83760ea83ae1828622136864a10e81261019bb26ee9baa6f3871a6af8831049ca2a2aa8dd21a280461ba86ba00183ee0499c7e2f683ea313802e39b8b61049ca2a2aa8dd205a868a01186ba00183ee0499a9e6ad9aae2f68e6e11283e9049ca2e2ab825205a868a01186ea1ae8aaa93080060fb9b126ce87120499ca61f59cd91c4dc9e1f59cd1049cb7a1eb81261d2871a6d0412731b90364118fe243d90d612a9f521c6812634b9c4a7238c4d192da7e6a59a6e6a39a763b0871a20c423b6b584fa14c823a1079a7e6a09a966b99a8d08edb8a08e9b8d161c0561a280461ba86ba00183ee13c843f6b583862f68b8e0fa8c4e0059c46334a0050e1c3866a2841e6e543871089b0905ac0461a28aaa3b787d63b980561ba80060fb9b3e05a838610f843a698443f01580062e4841e6a243872f6948505ac0461a28aaa3b787d63b980560019ad60e18d6a2e4840a10e9a69015db3e6dd816a3af80060fb868a01186ba01587d66ab864a188a64905ac0060fb868a01186ba0159bc210f816a2aa9b761f585863b98d6a6cc45871a280461ae8aaa2aba4c26c49b55015c056011911e1a2405710f816a1a280461b986ba00183ee2ab8a2e2e4840a1c480566e385866ef47131a280461b986ba00183ee2ab8a2e6e29bba161c3760ea860a18880b209483ea2f384b6723405710f816a1a280461ae8aaa2aba4c200183ee0158c8a08e855a15980b22f883e908ecaaa13684e26e88ee66b99b99015c00605a843e2e4840a1a280461ae87ae0fb8c920df84b635d9a5e6a980b214d853a0fa9ae26e78b4635085863ff8ffa4028f7208e860e1d18056808423b6e8863e6e08072370871200f823a1794d776958045324c68a01186e61ae80060fb8aae28b84f60dd83aa18286220948bce6aa9fe66ea4bcf02c83ea0438be272381ba1594b931a280461ae8aaa2aba4c26e59c7e7268b9213784f22f34b932aa9ab63b99b1110fc0061a280461ae83862a9416b05a8046189868a1ae800610f9b3d2a9c3ee6cc83f21089b366f09b5d1d1c3ee6c583f21089b1a6f09b2d05ac046189868a1ba86ba00183ee1f5816a3c4864a69780b20fa8b2a8d5464b6f08d8635d8506322856905ac0461a287d618a8a2e2ab861209486261b986ba00183ee6ab8e0a3b584fa141837e322816a6978fda15a443f0fb9ba60fc84226f69bc273140472aa8aae1a2a4c200183ee2b78a2a28b8a121d18b920dd83aa0118e823a1861a18b8f1e0948c927049c0e7099c0a104843e6eb9a7202c8aa619f9c160fa87121928be262b98ba3419c2d324ca2e2ab825228a87ae0fb9cb26b280b22a99ca219f83ea2f89c8e12d85663229af232484362f3cbce6fe4c933249ab92a9c0b22ab8aa628b878e14c854a0faa102723816a05540470119c5600183ee1a29a661e38bda6e483e9324dc3a6779be5011dc5600183ee1a29a661e38bda0fa80b200b854a15385326bc8b920eb83761d19a726f79c2e6bb81323f48fea3fc911a3de8c9213c9ab2011815d324ce422aa8aa670a8c9237d8b6270c8dba3b08b7a3784d6b1378d6a1575ae73b09b116b3c8be3a4a5f5699c7e21a24b931a280060fb8b911d1c68a00183ee1d18b9398d9bd62f68b9202c8fc20fa5487361a0492e4cb925219b7e1099a71521c4321069a652e4dc0e6e1841e69e47476d1874613c8b929954bcf7f99acd2e4c0062e4840210c84361d184de6b99af22aa8aae1a2a4c21859aea1ad86a22f3875652187161c49be1521e6125304bcf2aa8aae1a2a4c200183ee5218bce1c6a66e56e5aeb18580062e4840210c84361d184de6b99af22aa8aae1a2a4c20fb8ae26ba98be5b3877a521871a2f35aeb18580062e4840210c84361d184de6b99af22aa8aae1a2a4c22b8a516001869e2aa8aae1a2a4c20fb94862f3871a99b95f52f3dc4269d9c4a2f39bb1521dbee69b9baa6fe8bcf1529c4d2e4c74613c84de0019ae66bc868a1eb9bde6ac812e2e486165219c092e4c74613ca6551d1c0066b99af22ab868a1eb9aea186862e2f39c2a7028b9231b871a1d184a52f3daea2f3862e0eb83aa2aba5fa8014bcf001868a0dd83ae6b99aea18b861a28b8aae0948bce0fb8a2628b8a121f887f60b8853213f816a6b28bda3138c5636788a92f3daea2ab862e00183ae0cb9af672c83ee1368c8a1588bce3138d766f15af76bd84021019a796bddbb610c9a696bac0066b98aaa3b99af26cf9af66ba99066d186a26915af70fb9b920fa9af56f1dc6e1009bd96e4db466bd843202c9a616badaea3b09c6210d84026ad8bda6f35aeb71a9aea10d8bda6ad5b132b89b12630877e5bc5b132b8877a1dd96d1)) (q (packedGroup 6 0x277880a38c829228f457b04f90ed152c6b296a45170e68635120c1be232894111cc4b20eb84f5119cc2630d416b833a089049c3a205a81260119aa26cc8f6a6cf43a30e8800652c44572a08a9e859444f3ed91863bd43a304983a2113800605a976e011845611985321539b3e6b79b3a4009b65119c1260e8800605a976e11384560348786122806e036846604f8b1511bca5a92ba299119c16a0018aae2c588661c444573228549113c3a203481261f844431e190fd0e8c00605a8316034416b034812605a9bd66b686ba3dc416b04983a205a440f608a4c662543a303483a21ae81263dc43a3034812698d8fc210f43873478d162d842530f1868108ec3c61ea41270499afa03441276d5804600198420498756169823a0e19492094877a70142531d5838652485aa16680062b78ae26ce851609496665af96ca1038d061f79bd20e89c65103cade2b896be3f996c90e1c50a6ce423b2ab8aaa1d5873a14285166b185aa16685a60018ade0e1877e08e9b6611097866d19b3610383f61049a626cc85866d7444334194d10e8c40e0fd84126a49b9e1619cb90e1cade2b8838609496bd0e1cae20949ad25b2425308e9b461949b3508ec7de6dd41272ab8aaa1d5849e1ce80d21699b4e1c5800652840d30118006610405720b8909014c26200f40471eb80521ca9b7601180d2014825208e80460fb9b761ca87ae0498056192845614385262c5425335a9b4d08ec0460149b761ca87ae11b823a049864a015423b01180521ca9b761eb80d31688939011c0526dd872a0348d7e1eb8006324804604983a21eb80521ca9b760018d7e0348c9201188320498a2e284823a39b83860b8861e09440472ab8aaa3658046175864a2f3857a2e443a30208de105bc3820df873d014c16e1bc80d235f87ae2ab8aaa2b6805287883266dd807e1838f3a3cc873e3b9813e93740536dd8d7e061816e1bc87ae2b68f323af8442113860a188862611d84720e89c3e6c99c8a71f9a7e71c8dc20908b6e0149121113c4421eb816e1bc8ada3cc8f3a34b8d7e05e81860fb9b8a1138d6e3618ed63648cc27219c7e2259c7a8018bba71c886201aa57d113c7ae05b86f22b68f322ab8aaa28a44431eb816e1bc8ada3cc8ebe3ce8d7e05e8186034844e1c38aaa11984423b99c2a189862a1d49b7e6c890c640f444334b83ee35b8d863b58cc26969c2e7099c328018bba2db9c1e2188c1643890e67ff8fbe1109b7e01a9f25110c44211c9bae69c836b0da90d9119c7ae05b86f22b68f323af8f3a34b80d20fb870e160903a1d4444f05b83ee120847e11384666cd9b326989b5e0da804e2dd90da80d9f25094caae2aa825105bc0d205b8aae2aa83261838253094873515ec51a14287390e1c2128bc416f001976e15e8da22a986121b186f60348d7e1d285f605b838639c9c3505bc37a2898a1201b843e02c811a04383ea0858b2a72388a605ba0052a9c6121b1857a3689b321078aa60e18e726a6461315e8da232480d21d2861217a8e8a3dccaa66cf4e8b1eb83862f69b762aa8ada3cc94863b943870e19c591d2caae2aa8749368c0d22ab8aaa182874b1cd85321cf457b35f800615e806e0209ada5db457b0018c921d2857a3248aae39c9a5e18883252f8e1421f3457b001976e03487ae2aa8ada2f88f3a3cc857a6978d863b9862a872457b182862218985792f8c0065db874b6f69c360fc84061029ba66a6858673147130df84ca2d4803d15ec0062aa8ee618f8cc20ec40d315e8ae21eb874a1ea80d21b186be19780062ab8aaa2b69b763cc8be20c9a1e218887123b94be31eb8ae21d287aa03486c62b69b763cc857a2ab8aaa3658a2b8788ee515ecae21eb874a1ea80d22b686c63ce9b75034cae21eb874a1ea8ada03483ee0f18a2a1ca85261689b7615e8f36192846e2c5dade6cd9b3a2c59b3124ec93a15e4a2b1d2850e1ca40d300180d25db48333688579192ca2a2b68a123658ed619240d31eb874a35f80062aa8a2a284872a034851a20c8e6e02083b21868ba63b98e822f848331d287ae1ca80d21d58d7e0018bce20c4b932e482126ed9b860fe9a7939bce6e3a29b960fd9bc93a2c41210a9b7939bdbb671783fe6e14de32eb83b11d2c74a6d54d77020a5cd1d2c0061d24d6b4129b55324c0065db48972d98b8a2e18b7e72b88967334be31eb9b1d2f3cb9a2edc0820ec4b936f582126c084260fd9a6920ccae26d59b326d187aa0fd866a6cd454b15284891d2cae21db87625a447472bc8ace4fc47133619a5e5db468b3a28fcd19fc2fe8b545872e68585192ce823ce458711e844b01d83b110fc4626f04253143873d034ca2a28b8ae2034423b6b09b8669e842e71741272aa8ee6015ca2a2b68a123cc8f363688e81011cada3658f35001c00601185266b78006011852a1439b3a6d98fd2001858e1659b7615e84ee13a8ada3cd8f3a3808fea7f29aa26da9b322e19b05011db560158046001858e1658a2a2b68a2e2ed868619f85f2) (packedGroup 6 0x8935b8f9059fb62095b8b1d0a06559cc76e6da89f259c4fa70bf875e3e99b796e1e26e5db50fb42990f96d9dfc68329b656e0c30e3aba4b96a4c39a09e8e1a42b901a6a49f3e195825637585da18f5b7f09ea1dd6dec2fe1d7a2116dace161db87ce884904e2a791296d9c76e327e3862a7a2d5326cc9e32690a56d7c7628b29a596d5dfc683283422a7a3856d3c79a7ee5b4729686b23965b0f2969b0d44cd1323b15ab322f883a6ac49972658d222c18a162525b437af9e7a1c69eb16b2c26a6b25b3f0639fb56cecb4a0df8b5693d5b370c281720ca5b331af839a1225b2f20289de28f5b27287a31d448c1c60f691216c8ca0e28882e16c7ca1a9045b1b0a380c1211c1c6211a3ed6c5cac60c84c933248a6e040817a8c88b3a2d2a006313a56d055c30a23281556c4c3820de86816c2cac60ca5b072859fa1448c8460304c9304091223245b0322d88aa2e5a0056bec0aa01b81156bac30a0c1826a1bb82da01b9ae944fde7e7ad871a7b84e5f0c183821818b5a7e149eb3418e5e35889ea7d59101397ce1644f4e5339489ee3975af73858d063bea1c29555af30a480fe1b582e96bbc6ee8f95aeb067839a371c64218c8dc618150c307890c16b9c5765db5ae3492924e00f5adf0a380e60b75adb13084b20675ad72998b0603b80d68d45acb042a42d6b1c26a1bb82e16b0e51e0d75abf0c9826280083296aec1d6264a381553c96e552895225d895a556954e0759ab73489f616acce163a88d068ea5aaf8569afd6a9e1ca969807e6a95aab297898e2c15aa73ab9f6e1ce84c20675aa3341895e3575a9f832909a6a6ca8e8e15a972668b062858a1e2508ac20d442470a7824600f5a9309e8e1a29690ae854901a69a82be1968bf203183b60e684916a3c1826bfa5666a0826e7e15a8b3018c0255c5a83167a58d69fc40a98b5a7b291a19569dc2828db5a730de9c8d0e2c76a0e25a6f226a4ed69aca5a8a65a672ea882d698ce9283142c702b82c50e4ca5a95243670d98391697ca668105a5b3a887628e151473e4a1523d9a0ca41491463bea1d21f350333a4876e83b4c8b1c7903287aa07645d8c892bacaea25e90be4428d6524ac96220e89292a8dfc63a5a0960bf89fa2a85a5719086323718e0d677c8be9884cf716e8cf562bc74294d500b76187b21ed9d7d400c3028684d6b0c0a62933dc18213f43a3175a1f23f683a20caa58a0bc8ac640299de3c298ae6778f0a0e8832a2b1900a0bca58a17588062039002849890a33889aa49ba4f287c941a2cd8b46312895216987e21d59a5635a8cf63475a572d18b5234a904a78459df0e8832a2b1a1f2201880e2d48b462cd8aa61fd8ede3b885c63808cee921890a26a9772785500b87c8b522cd8f162a9a53a33b8ee133de1768b5474707589c90e8c3a23c58b0e08687f50e8e1f237899de0e88e8e06181823f685d62018b462cd8cf60cd900a2549a5697292ca0bf87461f885c60848c4e22b5a57203880a976893e25085561f8500b0cda1f239b9666203880a695a5da1f887561d18a860bf937e4029375695c33687c9a5608687e21d182fe4b25a572d18b5234a904a78059df3c28f6b3808ee933dccf60e88ac687c81860608fda17599de1f8875698a8f69677c7da07f835a49143a387c8de20618fda1758ee63b88e023c583a20bc830262be6121d1c7563da8e6e8b59fc659990b21e387464dd97874349341599ca4e5044f6b49992864a2927649491ea2b389762968f690e8c80e27783260e88ac93f6c5a64f843a318b83a133dc5a61fd45d733da1f22d48b3609aa1b60cc8f163c285d63f64cf7007880e2d48b5a2028b462cd826a0cc82da907a3e6959818608481fa08583b233d87f62508642383a0923c7a5ca34a93ae4129f15524c5ba949548717193e31e187e14ebd11a4c451232d18b363158d16313511f201880e06189b62424a972b58ec62a588ea0568331446d2da328930543bc95e91050df1d587e1436c80e202899a0758941431c8062028b462cd8a5e26f88a622a8106313504b4b88d064c1504726c890940eceba2b2500b385a49939bd2063a88e6d400c80620381862444fe72b788953f6cfea3f68fe53fac26a0cc4fe706092fd3f6c80e2d4880a2d18b3609a86e60cca41e0b6a3e60618c4a08581fa084894234a941e1d2941a3dc8c069744f737c39e9234e9f113dace1695d4e8b26a890939bd22e489922a48192162928ace25d8e161dea499378cb522cd9f49368ca2a3b74d7f2b18ee135ad22e3009211347e5d650a4d172708711189dcee18990de78d841e7404c93201880a29b88b1322c2fe30dc77a8214b93281833d2c5cc3e1254aa716e87f528acac60c94a2787c833224ec32a18aa159225c80e277830e219ceae2b24863261872920cc952184872a1d2c74a256896e4eb474b4f889624ea472b201880e9254713201880a0408a6e22a464b3338ee9189dcee7429e460fe9e69184c806202a49117dca7284545d7959a5c1160ca72)))) (q (q (q (packedGroup 6 0x9b862a3b78e8e707a4990c7c31e289947e88a945d289c5d27119c125b4431f0c7947e5178a4a2b386ba2bc90b2832a2461d5a3863a896e10c7c26e09885d25d38f1287ca2e228986ba18a831e059924a4938ede3ba9abe3a9a2c243f81c60e19a72158448312095524ae8e1a2928ace09586a609e8e92098826e51b85d27078aee92690b242e875683290ae85490c269a82be18386221b890de031872e59e89c208c853673b5c1f49b926a254896e256971270797354aed55251b8e1a09586a609e8e922928ace17496e21dda08a926917a254a1520af96a203192b9120d6c251b8e923858a4a2b3826209b86ba4308756926895225b895a49a926e5c4973621096a23d884829015c538bb82356f2cc0e3d752ab4aa9bca7145c5b256a5b5707c8421209c1e00f5c570a09bb21a9a15696a5c5359092aa1a98a5a1f982566f95c0769a82be10586596f9c77e6df52ab1f9867a6f99c064aa5c473c49bf94aad2aa5735c0719e87e66f992aa70186ba711513344c8e55711c782098826e17a872e19d837e487a46970ac13e0675c1f07280de08c5c074aa9c29642c1be90152bb06082354aaca4a0959bb242c90ba832a15289f868e64292aa4ae8e166ed87564309c054aeca4a0959bb242ea15289f86b61a38782098826e17aa22a1cb86767f0837e4aea4694aad90a29282566ec90ba854a27e1a392aa385a1ae1d5a61253252ab6ec8a4a09590ba854a27e1ad868e1e0826209b85ea1cb86767f0837e4aaa469642cace7079bb2292825609d90ba85482b6031a27e1ad868e42ca0ca3859bb68c987565e885aa6425be759087e619e826e0989c466f998fa17a87821cb86760df941291a5bdf88c8dd66f75c4f85482bd711dc4670d98b691f9979712c78e3c4a289711d14a6585be71ae98f9514cd9208b4c1f3e7a27d1f9dbe630787e66f9a1ca5145bfb1e1a2896fccb9e38355273eba1d9533c6a638690ae4069f3e1958dd6176863951cc84e253545343499611f9dbe61f98c1f51ca5665a9456712c85651f9dbe61f98c1d430c5d21f84c1f56aa56651449472678d2225147e76f9867a30787e663e86ba57582762339bfa8c9827665e993a3c48e168b695265e947e743086ba575914a2339bfa09d993a1f98e168b647e71ae88ce6fe93764dc97a6172878e0f187e619d85f260d839a9158c2e3088d866fc50c3533a5666054c1f6f9867a4308c1e1ae95d62339bfa710d4e670dc2768c955271e387e5307d3424cf99123c4a2e253389c228a9c3628983263b88dfa05e9f8632c80de2d88c1e54950c36f990c295998ba60550c36f990c245294e5430c8ce6fe94cd07bd0c225281ee00f50df5c48c0e8f790de59e5be76f9a4c6710554f3a8954e9265c4351ba5665a85c3f2b3a1cd70ecace2bc5c373c48da170cd0b270be0ca85b5c23708849970acace44e95e96f9dbe619e5c270ea850532dccb62d85c238f081110a6c3060a65c1f44e98b1705c1ee2535c131aea18d701e2465365be77019be5703ce168e1a3466ed8ea257e5c071ae9c05702c77a8835c071e385aa1f85c0325695116fec6ba1e09b2a1ae87826fa5bef0e6a4556cac30e17a872e6ca86316fac30e17a872e18c832e04f80820675be7532a5666045be316a87ed437c6e24375bdf3c4a1456f6e3e28675bcf959984119edbce19e5bd7020839a0675bcf0c094165069bce5465bd30c09f320d681360915bcf5a0a2dd6f2ca4a2b3a479549cb1a22b467b66e867a54997456f1c1026f0c26a86e5baf29b84516b7cba29425a4b210848165cce165b2445301b87e21a1821211480b2045467b19e974549fc7561fa467b19e9a3544de0ca8d1467b49f867a44d590b0f1a4a119ec67a62ec6ba57556531ad9db919ecad63af8e423ca867a91694e949fd1362b58a4a2bc90ba85496525d4825649f5753959988949fd64663f86a689f513744d9762692a4c664586ba575952d44dd27e44d56cb25ba499324ca6e0409ade32482dd51dc30a0c1826a035a1f639794270dd863149fd42654986ce4a1927e09a947682f552784d9a362b3a45a6595427509928649f826a82f86e651dc2da0c1830a87d9475509d6ca509942a09aa0be1b982da0c1830a87d95255b2cace84d98b9575c78e984555b7e1a2dd44dd5d655697522b38a5a2bc90ba854990a5ba91365b28e1642ca0ca3a88ef21d586ba9849475642d90a88a96c9642c27a1a995f3886a5a9575d5f257595f265c8eae0c382763859bae64286a6917877e19585da91d5baf3859bb293190b28329bb61d5830e3ab873a12c981957ce22a57c82766eb8ace6ec90b283286ba385913a6ed875698494e96efca5a0b08e5a0318bf212555f388a95f16eec0de22d59736ee997243499096eecace62ed13a93198b96edc4563bc5bb32b3a0ad594e4c653455d7594a4c65755baf8c999716eac77a95d46cb1b285c68635ba789f9ba3855a0ad57cd65257c8ace44e5b9f15d94996e6db3e8fc5b970c39afd6e4c276) (packedGroup 6 0x33c9b360939f9e16e81821c9868e18884f60df8c823398b2a2cd803e071822e088899a02c839234b8d2a15a8f5b1d58531392dbca8664727060832a0bc85ba7e787e21d5872639295d63154e4b8d1918281d9f9e09d86b60d297a25f181a225c9ab208b899a5f547270e48533385a34645e90ae8668e5a30197c5093cdd60ac8ca209586e20938f5a16c839a1f8863613e8756176849e14c848a0319dba39295ea1c9902a8d14e4b39287561a9902e1c9878e62c47270bf8e961c9502f09da48240b5067848a1993d6d5a64529831394df9e39495a61a995d66044e53328984e25c9ed6266983225c9ab261d424f1b88dd60ac8d2e3af88ce3908cf22d385b26cd824e1f84c1f01982b234b8ebe390889a30797e25458c0639486ba63e90de8a74e531698b3d307c0660ac86e234b8ebe390988616c8b3f3ca87f5289cc063968c1e450466b01982b23288ad6233906619a8a262cf9e1e0c3832a1a38d2e3af8cf21388f5a3a38ec64578e1642b91323948a5a301957d3d6c60e1cf4b3f2b582b23288a261a38e163a492ba1de913229695e9289c66a0ac8ca278782b234b88ce3af8cf23288ad650f919d19ad0660ac8d2e3af88ce3908f5a517a2ea18b8ca277c9d5e7838c023018a25093c26209b839a18d8382093866a122848e2e38ce62cf8b529228c49419c2b241987562b58ca24ae50671b88b4136ec77a5284b4316687e1289c06a2e2881e4198fca7c9457b3208ce50c7cb3e33942b309582b21a386e20c7857a5f986ba59198fe386827685b877e45e8a2642b901a701431f0ac868e1eb83360c782563c9a3a287f8b4216f87ee1ae87561e1839251382768c99b7e62c4b431eb83360c7a1fe52c42b31eb83360c782b2534857a0958dba2d0924a5919be663f4b4336e87ae0cd831e0ac94d24928b4136ec7ae0cd831e0ac8dba534cf2616f87f50acc2b2622524b1e0a22e8634c5755f86a25734b4359186a663f4b331638fc1289d1363e442b31eb83360c78f262894067212806653488ce3af8c5687283320c983060ac86ba2b58ca22cc8b421b8868e0bc815a3908e164928bf23168a5e6aa8b06254956258e8e9291055633858ca22b58a5a3968e92910912e70b98f5492c6ba1b8a1ca78887d649295ce55f877e3019ef5492d14a85a98b12d0cb4e13ca5e52cccebe33c86ba1b883260c283060bc83328728e42558819e005808201b863e1818b322d08c4e0fa9e221f786264929789558c6ba1b8a1ca7e79e22553c7d63908672550c77e1de98b119ccc5a5dc9ef519bc0aa04342b30cc8ca219080822338ebe315867218e83262aea1ca550a566139839a1f8944e2b69dba0ac86b6047810e02d9562297866d550c642328954276e8e4656982b21619e0d550cca278754d3315a1ca36ed646452996519cc4f233c40673158ad63af88ce3908dd651780661a386e21aea2ea19c8ca236e8f473019e0d36ece163a49132296957d19cce9263fa0ba591457b2969645019c84a3908ebe0c9830623383325348c56517a1ca19c859a8ba8bb6695863236e8b2e2cc8b661818ca257580661f69e21019c332872857a32883260c287ae2338066163819e01b976e3019e561099d19019dec67559ebe7b39eda79e9e520198c061c5a01e7c94bb72eb84e62ed4dbb8728672315858e36e42b375482b27394dbb60e914a56b46733908ebe0c983060cc88ce315945e87287ae1f8867232895428ba954e1868bae02083b238384da36e8f461e3975230186b61a89eba7b99e821c695b95d4d57e558c6a645297753d1dd567af9eb26d082423d185e5553cebe390978d550c30a0c195625d480827e7954119ccc56375954e3a487e21e38672591578f69586322cc878e18157536f595636959faa18c848e2cc866a181554f3159751550d5420dd8bae3838b422d69f4e7e180da0f28495550da567ea849a2cd8b3a95c484b212951554fc4d270a54d32ea946b021a005517cb4e6fc467382e94d119bc67219b8a3d50fc7564aed136454a361493c4ee33c4b4f2cc8b4e339519f16387e1330c6a61ad978d315c7ae0cd8d2e0c78f268e8a1fe0e48a261b8811e330944e3c986e20c982f2872a3a231585be1fb875683d912e69a924a30390d264d4c570cc88ce0c9830a87f819e02080161b886ba1a383060bca1ca8e88e424678dd618f86062cc8b4231583ea49285aa189524b0a08e1a8ca97a1467ce1a39590df70b912d330c7ae0cd8d2e0c78f2628986ba57387ae0cd8d2e0c78f26872a1fe28986ba45294c1289c5aa1fd484b95998851f9ca5267d44836c4a1f50c7c67a1f992aa5d084820c795623c4884a3ab8ee23339539212d43e55095623c48a4a2b3a28a1d5884a386954d212d5623c4a28a1e3953d0c7c482095831e38686a609e884a2899bde51f4a27711974d212ca4a3868ace289946251f919e4688f1270f9f3e3758eea3b78cc23a38abe8b087769268952256884a51a4a273868a4a2b385d25d38f1287ca28a1d58262)) (q (packedGroup 6 0x1528bea195865a37082420da52f74ab953e14c86b209d92f615c9b694bdcbe61ac9c3662d8f525499a925e94be71d78be54abc2b254fa22614ca2261ac82766da827615ca3261ac8e163d491325e9436f0f19b310acd53e0ac876e0db92ae1c3991238686b209d8a5a19c8c9e493a45e6df912e3e48dc2090865a69a8bea0dac5e640183694abc2b20db991254f86b21db82760198e42553956265e9b7a82585723eb95aa1c294cd0dbd53e0198e424ab92f612c8f3275e836e20052af54f86b26e282b21db8066553956253986b26e298b609d8e4216481825d4870a53392ad5d4c6b26e298b66a492af3eb9f3a0bc832d0acd53e1ac806639097520ac879a3cc92ae1af9ec90acc2b254f977e17a879a1cb84b24bdd2f6200577f54f86b26e2936e20057531db953d594c5ea95455ab1ac82766e2a0966449a923eb55636259b8a60d52af3d497f64ab8801553c276095a5aa3e49fc619f996154fc06666d549b854a5a9200c6b209d8a5a385876e3a48ef2327917a4608f9281d8bea20082b951dc79a15a4c9f7f1a0ca327543f1de876e6494be71d998b5172c6b26e2406739080661729a5e299a21e09a86e66f0a1360b883260cc806e0a38e5e18e86320dd8bae7e18b5a3834a973288a952cacbe60fa431f2ca831d40ecb462d68e3e6cb4e530de9b39330cb5a2d4880e40e4bb72cd8b4631248cb20388ca828456f54f858e8e9856d2d2c26a0cc9bc201b86e61759475212c26a6bb9ae9208cb3a2d2837a0dd8c4a123446b11a8bb5172c066166c26a21240670198cc217288223948f168108a5e34b8e421669a8a89d459b1b8859a50f4f5b1b885b21fd4e530198cc2593882317288223d6a042297949a1a38e522969445526cd2e8108a5e3c58276390943e1668c5a7858c023019dbe1a9977e88aa3265e7544753f94e2428cc024f84f5b2089521366c0928f648231699f9e17288223c5943e953868e1b88e523908d2e3168a5a36699365f18c064f84d9b3009cc209d8a5a38593e294b90a1208df9e36688221a38a5a5fb9a0230180ce25c8e164f88e5a6f2a21a65b48237e788226804d9b7e79a021b888212e5da827e148231f888221e1996d208cc0229693e21a995d6641472720988227f6807a2e58499172c7263d6944651596463c5a0422978b0e29085ca3668eea3b88dd63a38ac60c98e1618a87ea1d5957e8e1917a42b8e4e3039611511c5d25914f5b1c98f5a8108f16297859a169951a2c38a5a3668ee23ab8e1656a86b65944f5b1c98f5a511952e3c9a3a22c3811e369949a5539509511c5d26904f5b16687271c98f5a515a04250f8a42297868e1b88e5255f944655094493d6e1fe59147271c98f5a558a0423948a5e1b8868e3858a5a56a9653538954253f55ab09da24e5e855633d6952e3c9a5463858276893996d553cc0e0339d1d3d6c7261b8868e296a1fe7e78f5a39497e665999fa550cc0e4f8548773f88213d6e1fe6904727296943e3d6a18e87287e21fd82561d58f261c999153d6d43e3d68f261fd543f3c587f54f8ce163a8877a45b4cc3330806650f93e2394952950fc06633093e23949b966254e530c3a1ca969860e39453e333086e21a3889a1eb83364aa8e164f897a63018e5a1ae90ae54998b54f8ce161b8868e3a8877a8e1917a42b8e5a30197e140ac62a6ab4023008830a8b74cc34f88cc240a88ce16385320c387866a953e31698cc14aed0d25744cc33309641493e45e1df8655457ce5644b9fc6832a23a8b54cc34f88cc271051330f1839a6cca4560318bf26c348a32288c59330c7e21e1902a1f887560e8889a44ca5666bf82560bc95d63309c367d698b5330c6a6330933e6a3513370d983540ac7ae0cd92aa019902a54a50df0e6864140be5de18d502b1698d2e3908b3d38dce3a38d9f4503adc2203a84993d6d65e70d997d394ceae1cf873611087d63b84e4b29682760af43d303683d21224c1f0dd837e13d4673596a462644466b0e684f514cd83670d95a90acdc3665e424f2868a1e1a04067019866a3078e4a19c824e0c3832a01f82b2233860e14c9ada1cb45331b8868e1d587d6827a4b22908531392c24e0ac8e52392924a8c28c5731586b61a99789394c24e1e18b41392c24e0c3832a0ac8d2e3af88ce49393e11c9c6a66df467309382b20959f9e6e587263d686ba1a38d2e2338ebe33c83923288e423948e1619c877e5e295ce63889720338e493d6ce427e78d2e1c98c5a2338ebe6e58cf20c3832a32893e20869fbe5f1965258447271b89485093c2b2095824e40a872640b8ca24379dba16395a61ad914a5e8472740a824e0ac8ca234b8e427e78c5a1c986221ae949255391327c74e531a38f591c9c7263945133300984d40ac25640a913240bc68e1ae944e550902d44cd02a0ac824e0958d2e2338ebe33c858e437502f8d1917a854902d437c7e21d590de8d1918281d944e1ada3b65e850df8d1917a854944e40bca5a89f502b09b82620ac8d2e2338ebe) (packedGroup 6 0x5fd9bde5634ddb3d49b9d305c79e06189b28c682362b080f2079c1e624245e71798dda5638c1656a4ddb15d965e54b8c17296a0d6200c25695945ef4339111179dae6627437303e87ae63095fa44c995603e871e3eb9f3a0bc832a066983d094cdea4458c1503ec7ae3908336094876e41d8f3277a91828469bca03e87aa1c3837284d96410dcd076460a11a6f2917a1db8e1609d88020da933903ec37209aa13641d91828469bca0dc86c276f86ae5f883c60a49b1e0b69b1203e80e21a085ee775874227a85e50dcd076460a11a6f28dda17a9da60dc88025904ddb41d91828469bca2a8936e20095ed179d37690d994d090c2422929aea432905a42e90ae42c90167f18e1a1a687660a0901e4ab9f3a1968e5a1f3834637682f60288bc210285e640183c1090db420904ecb95998691c7c27664942432929aea42da09a42c90267f18ad20bf875e1d0871d08fc23e0909bed359c8c6262890d31ac19a52c4aa31d09dd5094c2522998aa257ca21e2b9806684d98ea43499492a8dc12094a21e2a88c6a6d094c931ac252704a21e5388aa32998b069898ae62a89b4227a99492a8e6263598ad663a471f3a58eca2a8a0961c883421c78ece3768c6a09f81326a485e1359c9be26698b263a98fe6388d6663d5c1384d825157cc9ae2c153671b0a081094d5f24d995f23a4876e3859c1e70895ea70489ae0bf8742885a24e3228b061a386ae09c85da286825255f55f341d917a8549c2a1ac827657c5c2b707830e0ca819a5695c2339087ae3cba53a5135c1f2b989ea5895c135739b4257a5c072e283953eccfb20cf5bf3255a4096fbe1628255bdf292876e38582766d984566f5d0b284f87316f2ca4a6ba5b9f1e695f95f4e63e2c189ae3cb57c35f099ea30397d15f0cc0630097c16dfc19a0cc5b431a6a08d6c3c48677e501f3868282195901e846a0766c35b3b0c3a3194abd2ae44b91427f1a11a6c3e13e7ce5b0306683296bacad22bc5a9380384a969fce1a1a687660a0865a39687ce69f83456a3dd9a73a841e7585a571e69de91f4c5761f4592738687660da57731a686b257754471d587cd0acca4a1a6a4a5019c06627a82b209a9bce53d49eb0ac859a84da21e09a8a662c18e4227a89be271a5666bb9a566138a5260c97724f849eb0ac859a84da21e09a8a662c1895223399260c98b0a0cc884a27a898e5119a571ab869a5e25447511951927ad4ca1a6951a54489ea52359270ac859a887a136649869a5325927532952282394e1359cca22948c0235959170869d8d511d4fe2949445359cd6662b58a71df98a527ac8be15d8c0627a51634588ee541cc76e41c59131bb90dd5e7d79e301993d625c79a0f185a215a50733859b6a27c907160dc26a88157c709aa3e55e8c8422649b01324cc922709b01583c76e1ea9de9166c59a0ac50870a486c20b9494b3828dfa2d842b301982b25e89132252944e7e7899644c97c6421960e385876e2578d063be917e425a032280a3265789b96566508744c89965f1908657a89726ac96395fec3c6124494b44c944e60d89495f9e226573494b44c89965f1899a2c18a1e2868a164369f9e0cd95ea1d797fa1a397e677787aa93a9b120758ac22529afe14a9d8a8d99ae6036a2dd60ddb9644c95a55fed13226597c67e796127e7839242857e725c96115f1e2b659157a301997a20ac5163325a295265c99644c964d41cd07239549972659f9e44c944d41dc76e8d1451717a8515265d7a244c907651389965848392458908657a51633008ca22b598ae3599639265c9963908f2e9535077265913259149975e89132265944e2719076421db96569507757a8ad60bf87423a59a5a584963a45d88be2559c76427499744c89965134d6720e88be25c91524599162422908641d910a24b88ea8a18d66068815a031857208857a344c95fd5e3cca252f56531e696515dfc80a80a51472178a0944cd14644c830e1ac82765d4ca5a6d9a0c1530c6a688998d1451d14644c54875ec94831af83c66d3514753d9b96610513353c953e70d94865d49f9e1ac82762968e161db8f526da915e451948215c8dd696a94a2095839a44c863e53085da493575352186b25d48e161db8c9e44ba19a537575352186b209d8a5a385876e4518c9e96a912e095a19a959982553ad12e86654875219f9e89a94e9521d77e1ac82760cd88ce385876e3d48c9e44b8f926d18bea53a94de5208f0e21a94867b497527bc577f8ad99655d4c6be1ea55ab6e797f953cd5aa54f86b209d9c361db8c9e3e4a5aa09594f2959983d56ad36654f505341487cd4d9c6b26e29366200515f1ac8a5a385876e4574997075899507bc84207b55631629bed553c58a0db553f09da32664854e74278fa9533c99a95a52f73339f5d4abce1a1a68e553e9c5763018fa50f4c6be0e685b60f442b3590806639082b24bd92ae6e0a1ca1879f5e99aa1454abd53e4bd870e4ab876e3858276605854b549836b1ac90ae854901a69a9f3e))) (q (q (packedGroup 6 0x5e08ad282b85c642c87e21d58c9d02edb3a03e80ba63245a3026804a1a380fa390833616892aa0ce8d2e2cf85c631545a31ad86a603e98d202ec0fa521409b01286a602694f202e98fa0dcc68e57540bb1a9868e2b4a0ae42c9fc657580ba8c682f207087560dc8c5502ec0ba19f98a90dcc5c61f841c32b4a16502ec756984409b01286b61a9868e03e8e420cd859a6ec90b27f180ba4aa8d2e070809a1f8a31662c41c316e85c65db40bb1669bb242c9fc603ea3b6648404b01280ba6ce962602e889a01280fa3908ad657f833a22440bb03e85a201281c257f889a589a31a0c1830a2b08aae2ae81867ed95ea487921a7e19a824868186390957e550961226a977e037890e22da1fa08985d202e8bd281241c301280fa39083362b5859a29295fe4aa8d2e25d8aee42c90ba7f190ae57a95a60bf85ba060809a5738e1a0a087723969a7a0d28c0658481a255f8106088409b1ae8b3d012c09a6ce804a0709a110cec7821ae90c23ca87e9070ca5a886865d026c5a203e804a02681c20ce8e9e095826209b9a12061a31a0c299620bf827663e87720dc912e4509fc63e7834a39281a203185a60884373504940e00f98fa69a8bf26a097e20dc89aa5df9bb90ceca5a19c41c3012809a2968dd9026c0fa02698ba66d409b29680fa197825662e9bcd012ca5a09d80fa0cd88ce2b5859a6ec865e42c90b642e82567f19082826a15295982c201285de61092aa0cc8d2e25d8ca20568cf22a588ee23a9dba3778a9a23088be1b8833a02681b23e0906220781c285e8e1a5e245df29685dd168c0fa1c785a221e9b3a589871e1688a422b5889316680fa390833657f95ce4aa8e1a34b89762bb90ba42b8e5a301957e1b885c62cf487b3908a7621e889257f450f959850d224d626487921a061a31a7ed9f86037891d21ece4229d8a420cd8ad616695fe4aa89762bb90b257a95ce7f182fe0a08772569834a16e8182068822e2278221168c71e2249b3a1689a126cea4c663a45a32249b3a3908a762908a1e2868a1228380fa0cd8ad61669bb219790b60959082959833205685a24aa8d2e25d8ca233c88ea76e9dfe22f86e221e89923d197d5224c71e3908a7629080fa2ee86723769a1206189aa8c68ac22428892169a1f93a7e5660cc8e9b0619869376cad282b865e42c82567f1a5660cc8186652a3ca6024bbb1c78e4229d8a4203e83362338ad61669bb219790b242d82567f1908295998424aa833234b8976328815a33c88ea77f8a9a22f89928b598f61dc99591c7c71e03e8bba3908a7657f962606189aa8c68ac22428892247c91e87e4bbb1c78e4203e833657f86ba265d2aa34b8b3e247c5ba569471f29080fa62e86736f3825666d865f2b49ba5177c0fa0cd88ce1669bb242ea15289f825695998421ae92aa34ba30d168c0fa610450f0cc8186567440f15d986d0f4ca528fd43731f998fa8fd99f509fc1826cf832a2b0890e2428cde20b40fb09fa13603e83d2129977209f840e1eb89960c3832a5d4963606695b509fc40e2b983d209f80fa1eb8e420cd87aa0dc86ee168a05e24743730f480fa10383724349c36577440f0f4827e03e87ae3908f321039d9a16785dd103ce421eb8f3209f840e1bb8dea76f44a709d8282577440f03e83d214387ae0cd876e3908f3277a87aa1c3827e0fb840e0e684b27589d7a809a03a129450f457867293195dd129c4a67e28c72750855678943d30f4a21e14345a329997d1143c76e39087ae3cc9dea09f83ee0f19d721689d9a143852a1499d7a7899d429989ca9168ce421eb8f3237a85a10f4c65e16886b203e923648f827e1eb95b62659b3e6cd96366df826200f83d2515465f16886b209f80fa1eb8e423cc865e766858a56d465f03e85a21ac965a09f876e52085722928e1670395fa460910e44ea11a0688ace2be96362549456179c18608b45a309f86be1eb8e4276f8f2e19785e61689d7d197ce421eb827e1af865d179c57209f86be03e83c65938e1609d9b6644b8f926ef427f09f80fa179979643497aa84d80fa09f979654990d21c7958d179cf5203e964e84d85e61eb80fa1db827e3d4964e2998ae639083361ea9dea3cb95f265b90d2247c9ea63c45e709f80fa24786ae1794b27940a385247d79693197f5179c27e1eb8e423cc9dbe1c280fa17780fa6d8840d177d52a93194d909fc0fa09f86ae5fb427f179876e38580fa1eb8e421f39b5e6da907259c904e41589f209d827e2dba0ca6d5a11a8e18efa2a08e9e3a68af217786c2197ddbe8878f31177cbba33f81a2191965a56395fa48c923a3018c0e17a8b2659796223d389ba7d985de768891e58f45e703e865e17986ae1aca21e56345e7197a21e197876e03e8dda0bfa32627c827617993e2563a3a23039621376c0fa3768a5a3d49b665ea8f92886a27d376d58e57e8dda17aa55256d465f1eb8e423cc865e37ac7be775465f1db8e421eb8f3277a80fa76f86c21979d7237a8f521028dda5968a4a4f84deb) (packedGroup 6 0x8e99951efdf9e1ef45cf17389aa2654c1775883f275c4beb2df9f252c9c59a76f49eb266a1b1217c3c651d48232df838d103c0c612540c310388c203047bf06189b28c68ac207945cf0619afe9598ce22b08ee6244848b0239a650a9cf3a775423b6ec8065030c04a030823a1a686b25f9423b030848a0a99b966ce8c7e591823a019959d08ece1685e40c312285ce1ac876e1a6868e10382a62158e420cd87be3ce8ae601988461678c1620889b648595c608e8022284915a03681c67ec885203045cf122840e0a9804a39085ce3ce8ae621588460198c7e217818626ca31a2b0890e2428cd620b485f29495e6428962d173c33676f86be583453325e8af9122c40e14c868e5f1840e17385321a686b21a387b2166804a5f9840e17389b60cd87aa12280da486921e284448b3858489166cdea766448b17383c6125848a367837608c81a2071910e4818a1114cc53284d8599200d12e2c99141166c40e14c80fe17383361bb9aee75f8c5676b87aa0a49af20f18a1a1259ffa1224533012a2b60a98a5214c8dda1db880238582766d98a9644b8f922a48a9e6d18bea8e1885e90e453314c804a8ad82a629483361db87aa77a8dda37782766d9a3263e489ea166994d377d2ba57b4c7f09d8c7d376c5326f7a4c65734533103948214c4bfb835a27e2a19ba114cc2a614c8bfa10385ce34b86460fb86be75f83c675983be7ff9fed315c7b676a4533012a2b60a98a523159bde50f85311eec2921ea440f1ee840e6d8976d359c83a97f90b2422a3cd324c0665f345671e68565103cd660a988563908c923168c0e1ee9e163cea6262998b062b99b9696980661039915359c2a62158e423248c5a1ee82a63038a523909e163ce8ae698980661ab96724f885766544c9301282a61ee876e35986ae3038a523244d678ad806609a8fea9598e99358e4324154c933858bd23968a828734bd3385916d062c18a3388d651eec2a601287ba3248bd238588568ad95866a28e423168ae60199576857818626c8a169699dfa55a89664439cf655e4bd339082a6215804a1eea2b631686ae3039db61c28c9288986ae8ad8bd1324c6b209d82a631fca526d98a960bca0c12a5c6b209d8a523859b661db873244b8f928b58a8e3968bea4518fad1eec7ba1ab86b255f47bb0a9804a2a5957e2948c0e31588026e5a2261ee4c574f895e92a5c2763d48a9609d9bde8c997a52f9c98a9004bd357a8fa6591448383e867d0a9c4820a99f9e9898ae601999e11efddd61ef859e7664bbb3848a3d2e5c59292f4b27832a11a2c949970619afe338a40d120ce420a9848223bca6e040826a2118fea6b29b060618c91120c2a609aa5660cc818623b84829319805120e0be0c1830a09aa5664b4848123bc06667942a726582a623b80492cfc06658248ef7e78ae623b80666ce960923bdf9e5789f9e48392122b980668ad8a12582961a0e481866a088ee6a293e12a5c30e5d449970a9876e1ac8a5a26581868c68b3e0cc49971ac8a5a7e78ae60198b966114803019a5a606196290a9c8022a582a6200899648892260198a1258a80de07189aa0618225265c6b2296899614cc5322e5e5666bf8b3f09582f283549971d78be64dd93722658a111eee4c656442a70a98a9620047b31ec87ba7604a97012804639088963ab830e05ba2de0379b3a6e581c689e8f3a6dc8c7d0a9c8026f782a5284d55a211c17a7ed45e7301857635842a729282a61ab85e642c8af255f8ace041859e87e9625179c76e8328a1209c9a5a481920255a9b5606888450a9ca4a0a98af22be95ea2b38952385910e6d79626068857217942a742ca0ca69682a5284e0ca7f1876e8e18a9e0cf49b74029dc1211c1061678846088a3368b742a742c9fc6481920200889b6098826e00f80de0a995ba7ce82f26bf959526dd20648080220c983320bc830605e9f3a00f95ba265c0de0a9c2a6448491f0e0837e1cb480324789b658586b2200899664e49b76f79611265c0666ce99e5200c2fe1d7a0d62009851247ca4a296961523bc6ae1ac9571012c0fa01299c1230c26a6bb489b07590f1012c0fa226804a26c879e09f9841226c0fa226999522dca662718b05226c04a224cae6019487b0af8f9a8a145b7060839a16d8505207c39a965459b26d81860ae82c209580c68c082362b08d9624342131dc81c1012c04a1c78212166804a09a8ec9084c04a084871f0618fe9177c5de25e896268a45df67e896a67c4057061a3020b685de2b080ee2ce8055177e0e68c04213012826a177804a6f185de084804919cc29a120421395986e66f0833208487e21d58ad2292a49e2bb913642c44831b082920b69b1e12045df01280fa09a9bcd168e11a6f2450f2b0a3fd0dccac20ca433b03180bb9608221026c0de088404b012809a02e833a143826e589921e8c681864868b96315433b03e804a026837257f40bb026804a1a380fa390833626595fd026c04a1a38e421a986b60269b3a16880ba0ce98ee)) (q (packedGroup 4 0x2a18d568a09f39216ce1a0a090b242e9fc640590ae8f283461968e5a1d480a22f0a67640f425329292ae1a687664078dc20a0a1421f382423868e9e2bc8afa2a18a7a7ce8fae42b901a2828e5a196885a2db8bbe10282513a7d0b242e9fc640590ae69f49e727989e218143cb0f29b19143ccd21434c436ca9be9229cc422294e9b130a24923cc8fe23c893d327cc9e6f54e4b2a1873137ac3de15a4ddf4568685376c6b68ab429b0988299315c19a33785062ec8911231c8c625fa425210c84222646731b385d63fa826a0598671289ca4a1ad8a25230c97a315471f8f4a601012c04a1c788c1335c96a66148c303088c2665413b288828e04e48c3230806523bc59215948c323b804a23080c203593924e38a11230ca5201280c22308cd6632877e09a9aee0b6a1365eb868e6478c0e3a88bd1230ca5201280c225b8ace2bb90ba42b8dda38683d22309baa84d9799376c04a03098d2335c6c209a82d931fcc068a748ef0308e4201288ee66245cf25ca1be34188be20e90928ea8a8e282423b21187bd012c23a01280c2173423b03095fe0308a5a012953e87282565308239315c96266b49972e8a00505bc30e05b45cf8c68ac6173984108ee27e85490ba) (packedGroup 1 0x2b30e09425094cce23b94243094869a29282821d9a1421f382b20908e1a15d885a2bc8afa)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114349),(4,276136600307031751799606276),(8,26080780939),(17,114241),(18,25807876639),(20,6836920775150724),(21,1922161385590969673873),(24,10351223251423271),(25,16265550367),(34,8777702155579052),(38,7084172916627591),(39,20218434833929),(46,1792510419208315670660),(48,13213632856607),(52,114368),(58,1097289300972125953265284),(62,33854620191),(71,13766483845257),(72,26267649106511),(73,114340),(78,1182642709813306566711940),(80,24202299088921),(81,3500503850672786564),(82,3500820990655270020),(84,17209720657547),(85,14247785994379),(90,92567095),(91,65631907),(98,17413864512145),(107,18560037953030),(109,6838846670840452),(112,4404720629986329),(118,6836922119429764),(119,27824827531),(121,7332464051689604),(123,2198916836665126888580),(130,3898476965178192529),(132,2255216759617106969),(142,59087505),(143,576729349100320806414867),(144,8328092872223),(145,3500504125820703876),(147,14936870577318),(148,17419646114477),(159,14321218312849),(166,93843),(169,17074701303868),(172,48318100),(177,12528190827145),(182,24736245896),(187,196383),(197,25952606248),(199,17349582638796),(206,1792510419208315668489),(212,21381065870),(213,49888921),(214,25543128206),(215,25543126158),(216,25146769038),(217,39209685029),(218,1989234445294856774103574),(219,12599332000392),(220,104076),(225,8531211577296034),(226,13219145481783),(227,39217811493),(228,26883453529),(229,39217809924),(232,17412250759313),(233,13081444705449),(236,15691170269828),(238,20210784423430),(239,20217230544935),(240,20217226874374),(242,6978139837763719),(244,25854782762537),(249,300148345282963164646997562500),(250,15829951401606),(259,8175442375035913),(271,31320526473),(272,16312470165133),(274,15691170269833),(275,38552525886),(276,1163550312669915689589385),(277,8465531026969),(281,4494115958587740834),(282,16860071664265),(283,8329030823449),(284,15761905113740),(288,24266312269337),(290,32935873173),(296,40012109322),(297,8878989144768023),(298,40024692234),(299,20492646372874),(303,2236207379969595496098),(306,16105367230090),(323,16588953958033),(325,8597862075947689),(332,24204447887433),(338,572495875448903240004118),(345,8386755707361934),(347,1125808274294622627371652),(350,8882986310277291),(352,17140997254809),(353,31317904009),(358,34405909049),(360,57612235361),(365,31720821393),(370,4406370307423769),(371,2129680916102287894),(373,13426250298001),(375,16520375747153),(376,21043474884114),(377,6633563740597944873),(379,6723388960435897378),(381,17626208497305),(383,595709398163940311661352068),(385,16655125669522),(388,17143550808771),(393,8174891275718697),(402,17626207216301),(407,2255218752616149524),(410,12117892223628),(411,5921439236297348),(412,25952072337),(413,13081444705446),(414,8459658733853248),(415,19662107328025),(418,191269),(434,13288005784209),(452,14320680120977),(455,23034067983945),(457,7191382290686121),(458,17418428717763),(459,25550480554),(460,4300610622731286),(465,4331351331427132047),(466,7262026318266961),(487,59087561),(492,23639391801),(494,6768549867106967),(495,30252802692),(500,11266773109207081),(505,15420038103129),(512,25923508547646),(518,78861),(519,16242941450921),(520,39220170789),(521,27432946308),(522,15695473642116),(523,30654171780),(524,4566420320642974289),(528,32400839313),(529,74373),(530,3681494118811120269),(535,8386755707359886),(536,17418428455619),(537,8916930101081754),(542,251872878025808138563233800),(544,2273154701721233337481),(548,30230747679),(549,34015381179),(550,32400837777),(552,8742248280051849),(553,4349084185837275305),(555,15970888681608),(557,32405533329),(558,6838846670838916),(560,4330716830105899584),(561,31998188233),(562,7297136859622022),(571,8386755706561166),(572,8390194910039181),(583,49903267),(586,11759152459977801),(590,17626191702668),(591,16383207118022),(592,14321487285390),(593,32400839825),(594,8918513877615778),(595,16383071587470),(613,31863179908),(621,13081442812478),(628,39329207300),(633,28368792755),(634,16385488817297),(642,14820741380344854),(644,26080780934),(649,1118157697988893094420),(650,128660),(653,984164966952640962960516),(677,4262334276842521),(680,34392539707),(681,17618138389137),(698,2039434103625912880),(704,34423030473),(705,59093200),(706,34020377304),(707,67224272),(708,34418831568),(709,4494077330584849544),(710,62229133),(711,16378902418055),(712,12806291751487),(713,34408063041),(714,2051487103507484191878),(716,25952349869),(719,1885176131572788641304),(720,25953923241),(722,6803390104154769),(723,17349986081484),(740,19669758524954),(741,12873804882572),(749,17074703667395),(750,7825802248399991),(755,16034767653517),(756,4300822433266744),(757,8213862748890262),(760,896254645896069791254),(761,14252498821764),(762,20080727443972),(766,1750497148295459348),(772,290681581417453893118873634),(773,17614509204009),(775,23667754636),(778,1211263826926831604696226),(780,4620604802744283298),(781,13460100298325530),(784,3681635201917462672),(789,15764327850157),(790,17074703667368),(791,4476028846138249758),(794,53813389),(797,7660419433590723626),(799,13237654151786025),(802,2199942180326882842),(804,4042414439167709215),(806,3626842835252187268130),(807,577246868044519999025686),(811,16802674207),(813,2236405857491958192802),(816,8881745727157402),(821,1903624282471762530368),(828,17349582624940),(829,16243745969297),(830,7155734524663464994),(837,16588422853265),(838,13766483585673),(839,4476030499710358112),(856,43109365848),(857,3876957477182025),(858,50675345),(861,16309645560461),(863,34426181787),(870,53578405),(872,34426185876),(878,12804945903135),(881,6556962062936210),(884,17212950832818),(886,2183901753897931289),(887,1163494918183321801921668),(888,16524535210637),(890,8389780305698958),(893,8777776389260450),(909,4566349675407170210),(914,4300614791609878),(916,16520369489550),(919,6556824218963076),(923,1173364539456820491599384),(926,17625670340792),(930,7226704641729164),(934,3501384561233044614),(950,17624591610061),(959,6885800843537054735),(976,49096844),(978,203559),(979,204595),(980,8323791601177),(981,207637),(982,34410420905),(983,3479087575113048270856),(984,16589356606094),(985,221977),(986,34426188524),(988,2199422119911302156368),(990,207629),(991,199439),(993,207631),(994,2338043516301079040674),(995,52529829),(997,33469329049),(1000,15240887951174664),(1004,1173121463805031446),(1005,221983),(1007,201509),(1008,25952349872),(1012,40026002959),(1014,25953136785),(1016,199467),(1017,34011449019),(1018,78476),(1024,49888913),(1026,13081442812477),(1027,153383),(1029,211767),(1030,215863),(1032,222007),(1034,9024610158062225),(1035,8601641915870372),(1036,4404724665433626),(1038,8741009044106390),(1040,204605),(1041,7930598376153740),(1042,16520374474863),(1044,28870920663088),(1046,222017),(1047,1422654194188361150998),(1049,13483945434059320),(1050,196425),(1051,215881),(1053,26267649081887),(1056,213837),(1057,14868009003144),(1058,211791),(1061,217935),(1062,14539266403634198),(1063,14680279306769434),(1065,7083676930625537058),(1066,20080190573060),(1067,215929),(1072,16587347816593),(1073,8742247204226705),(1076,15494687),(1077,40025486379),(1078,30253352593),(1079,16792293823124),(1082,6767926818665001),(1083,1127381070788519827980),(1085,208749),(1086,6615302569379005474),(1087,31858448013),(1089,193393),(1090,217969),(1094,8458294292183661),(1095,32400311953),(1097,16455825723560),(1098,55463963710),(1100,7929694120066585),(1103,9021516841263163),(1106,8606190419481),(1107,8918789685604514),(1109,6038629745811559436),(1110,6838365632402564),(1112,1570163697632362444659274),(1116,4439367835568378503),(1127,25953923245),(1170,25953136823),(1171,4155611592277526),(1183,34410426431),(1213,17418840012461),(1241,29039080084),(1259,8882981872425069),(1272,4264467674984479),(1282,4331351124730495057),(1297,22015885209648),(1300,4638196160786668684),(1303,8883537142995660),(1306,30655220365),(1308,16383071558791),(1312,49114793),(1314,1127380506738517908030),(1316,16243745966225),(1317,20217629527567),(1318,14820943228840980),(1331,15489718362759),(1332,16591643570349),(1337,10106310935221274),(1338,14504292224635448),(1363,24607281800),(1368,31186573993),(1369,6415121025106489),(1397,25952349841),(1404,32405565645),(1428,49114797),(1433,30115934745),(1440,41755271),(1458,1127380506738517381694),(1498,16585195552808),(1505,7894724098684447),(1507,8878300873415245),(1511,2217218724401391112250),(1512,3898407288859594884),(1520,4330647020657496652),(1534,8175373655558280),(1549,32798240409),(1573,8495814055645838),(1577,6768205708164639),(1579,6849877257783378491),(1582,50687633),(1602,3735817411837107844),(1604,16790816371348),(1628,1127434549934045827646),(1655,11758256690336270),(1682,14321486996107),(1685,34408853054),(1686,51302924859),(1687,34016166553),(1688,51303973431),(1690,25854790888985),(1691,33344794713),(1692,15896651830404),(1693,16388996622),(1696,22720878727),(1697,40026002954),(1698,3608801138037805592),(1699,17615851425833),(1701,15489707090574),(1702,51302934078),(1703,7444212014166604822),(1704,12955628745824816),(1705,8915690462196880),(1706,59088585),(1707,17626207181457),(1708,2183723561874919995),(1709,16589365547662),(1710,27836125841),(1711,13353362199686),(1712,17622434922126),(1713,29035410070),(1715,4405824855252557),(1716,32002335311),(1717,4060076585948095113),(1718,7190485437323908),(1719,31863179925),(1720,1681505132091699915806),(1721,11842328232497),(1722,47277458008),(1724,14868013200017),(1725,2183723561874914318),(1726,7048438654769801),(1727,45429905),(1728,53828250),(1730,128652),(1731,7331085216436304),(1732,16929735394966),(1733,65874060),(1735,33200091796),(1736,28368253588),(1737,3500503713500958852),(1739,16934844335766),(1740,6450857984216200),(1741,88715),(1742,53835409),(1743,88709),(1745,13237654827074073),(1747,25147043494),(1750,40025478666),(1752,45429393),(1758,2291046163693078),(1759,53828244),(1760,34006197421),(1761,8456091637678641),(1762,4402521210633753),(1763,53579973),(1764,15853174297),(1765,49109649),(1766,13354840696966),(1768,37740656665),(1770,2129118242235512351),(1771,595818040317205617443412617),(1772,47270107673),(1773,13448552071577113),(1776,50672264),(1778,47277470305),(1780,3501489495471364740),(1782,7085412153373329),(1783,8328092859929),(1784,34423014078),(1785,3100080424628756),(1788,22967089928777),(1789,4566455991159324845),(1790,17624583206545),(1791,6415121815205416),(1792,14175565029965),(1793,39209683460),(1794,51302921759),(1797,16383071587463),(1798,16249383901860),(1801,16241464252549),(1804,47411654175),(1805,16255827481),(1806,47270113357),(1809,17418424776337),(1810,17418424774289),(1811,7587161848887650312),(1812,677982337143127361284484116),(1813,2183160402529759764),(1814,24202298039885),(1824,3500680253165605508),(1834,20218434833935),(1839,4293631205537291405),(1842,13431479821),(1908,31973482044),(1945,1755617073034107052073),(1993,20079519484420),(1995,19662106279450),(1996,49888918),(1997,33204556441),(2000,49102486),(2001,4566173758381447842),(2007,34021169339),(2011,17411578092186),(2012,27836912270),(2013,51303185431),(2014,41757838),(2015,7118946850904203),(2016,13837351070856),(2017,13353362459780),(2019,8847113526539938),(2020,2125489689979423114394),(2021,17143951617705),(2022,65397473),(2023,59085457),(2025,34410422441),(2026,8883535517665428),(2027,32797448837),(2030,13081847623334),(2033,211743),(2034,203557),(2035,18427031591428),(2036,6836920641457284),(2037,4494186183313417382),(2039,153357),(2042,33604335282),(2044,8668436978553494),(2045,156455),(2046,2273153362441838865557),(2047,199463),(2050,35975862794),(2052,17280318675596),(2053,6489413230045192744),(2054,10703753898648104),(2057,39222267941),(2060,11759150178277958),(2063,8777846443307177),(2064,34016178369),(2065,8742592823282856),(2066,8742248823245992),(2068,4367592538999445154),(2069,49102489),(2070,8605529308220),(2072,196417),(2073,2291115287920153),(2074,1173121464878773270),(2075,1118157381336404369464),(2076,66450145),(2077,219935),(2078,4566420599288202402),(2079,16383071587487),(2081,13460100299111962),(2082,100169271),(2084,65389249),(2085,19662509981206),(2086,213885),(2087,67224280),(2088,6836921314907270),(2089,8392516071479),(2090,4300611033528376),(2091,47270115353),(2092,49114783),(2093,4151347050742367386),(2095,79001),(2097,51303186999),(2098,211839),(2099,196449),(2100,9024343485289144),(2101,1587452352362197524),(2102,24266715721776),(2103,2255218753832252984),(2104,21380014731),(2106,28397534723610),(2107,4299171548380698),(2108,50687647),(2111,7929841245044377),(2112,17135885954196),(2114,25550483114),(2115,11300861594058266),(2116,19662509981209),(2117,17626208514231),(2118,220001),(2119,3802285379269584780348),(2121,27836909713),(2122,14252096437905),(2123,1749582148462719508),(2124,1749476389053805076),(2125,95897),(2126,67236577),(2128,11300861057187350),(2129,34426185915),(2130,8392112094746),(2131,8777913827689634),(2132,215833),(2133,181017),(2134,34426185883),(2135,30255717009),(2138,16791649818),(2139,51303968287),(2140,56716953),(2141,38545961040),(2143,34410426551),(2144,93855),(2145,6836921314910857),(2146,8460291593556135),(2147,13288006053552),(2148,59076255),(2150,13237654829437496),(2153,34423030417),(2154,51430864984),(2155,8605797756990),(2159,22967492581961),(2160,196431),(2161,81561),(2162,95892),(2165,13219822910619),(2168,64320154),(2169,34426156729),(2170,213819),(2171,17624583205009),(2172,17418424774801),(2173,3500503712831706249),(2175,32405553809),(2176,13837351070865),(2178,25854794051640),(2181,8323796596280),(2182,95765),(2183,59076249),(2184,11267597743453752),(2185,66418359),(2186,34007774903),(2189,34410429623),(2190,51302136859),(2191,11266773109731369),(2192,34006988471),(2196,11266773109730857),(2198,34022742245),(2199,8918789691376802),(2200,17625670316183),(2201,38400704026),(2202,34020377289),(2204,34426188475),(2205,9024273949741160),(2207,9857679023157780),(2209,5912387943879447048),(2210,17624583208081),(2211,6836920374336134),(2212,34418802329),(2215,13237652943826473),(2216,81556),(2217,17626208522393),(2218,8395737808410),(2220,4042414710686260809),(2221,34020377233),(2222,9856648229432328),(2223,34021169307),(2224,8918925657080994),(2225,28321164851248),(2226,26328300023856),(2227,9024618767167672),(2228,5912388563428479496),(2229,19662099985433),(2230,4265427729658390),(2232,34426184421),(2233,5588619561984085017),(2237,49102481),(2238,1750639122732821512),(2239,3085761198471216114702),(2241,3753832774570418830),(2244,26267244338750),(2246,53818513),(2249,16255827478),(2251,65389264),(2252,51303215726),(2254,56966798),(2255,47270109209),(2256,51304000574),(2258,6836922120737924),(2259,7366887130079885),(2262,38871685),(2263,44994976830),(2266,34022474448),(2268,33483506384),(2269,11757088458445326),(2270,8606200410174),(2271,4620604463048131746),(2273,51303215678),(2274,108293663),(2275,51302161483),(2276,33618519735),(2278,8177644761352201),(2279,48053902),(2280,63292105),(2282,2201915943963890758),(2283,16589365548230),(2284,2201632957424758297),(2285,38401752601),(2286,51333887094),(2287,3981273238633527),(2289,65352328),(2290,38401764895),(2293,8177090298945577),(2295,51303971895),(2296,6836922121267857),(2297,12667106699409),(2298,17133872687249),(2302,8316172467755113),(2307,16245767616140),(2310,17213353486002),(2311,13837351069841),(2312,51162429520),(2314,521695736133447875308306862662),(2316,57604880472),(2319,13481672848207382),(2321,30109937753),(2322,17211460253338),(2323,4620463861112598697),(2324,6486041818108039),(2326,13043267103),(2331,17624583206584),(2332,17209720669850),(2334,6678160371231),(2339,195359),(2342,2201915052223668286),(2346,17618520281609),(2348,67224265),(2349,34423030477),(2352,17205822315162),(2353,16265801247),(2354,34423030479),(2355,8738252460667415),(2357,9857679029449236),(2358,2201175836273441847),(2359,4566138562452722820),(2360,7297279679891596),(2361,7297072981956238),(2362,14321487285439),(2366,8736602387934743),(2367,2129575983209029694),(2368,47276933720),(2369,17066897763864),(2371,8918231200126116),(2372,6414433838246534),(2374,8918231200123020),(2376,150285),(2378,4061839242262),(2380,27832958618),(2382,34418825873),(2383,34418823825),(2384,25945779345),(2387,34418826897),(2389,11759150178277902),(2390,17626208770733),(2391,49888915),(2392,13287999485070),(2393,45426833),(2395,15969947823752),(2397,2129118242235513915),(2398,1127381070032607944254),(2400,6836920374337156),(2401,4277481785309874312),(2402,81548),(2404,4300824049659960),(2406,37747223662),(2407,14820951573434936),(2408,11760047558270534),(2409,95884),(2412,24204447887437),(2413,24202298040397),(2414,56984223),(2415,47276409436),(2417,3500750622851404937),(2424,7048439730082438),(2426,8390129538359918),(2427,31326309001),(2428,2201916152407429694),(2430,27560064148),(2431,47270109257),(2432,24202299088457),(2434,8882986581084364),(2436,25953923217),(2437,27832184479),(2438,15486618512532),(2439,7187663506966604),(2441,30252806801),(2442,25945781393),(2444,20079519484429),(2446,9024343482921113),(2447,67224217),(2448,39202081293),(2460,20218434833926),(2462,20217226874383)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28928,get4 s28928 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28928 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x4048f4e3d58fee096800212a4893091946e53888925d494e22249522091946e55694ca85b9186416917a406a15238982820c38e921db91d64749a76068a13651386961f3938e19585720ed85da52c84b21cf85623218eb2561948e894840654682c23c68b0229594fd561c6f20e68466123555b53892ab59494b1224c8925478f0689c489322489a7221950d224c246224946d0a7c7a27db424709192aa53f4247091951e269951a0c0a19253291d6474879e6aa950e544876a54f81a20d4829e52c9b366af52ab091951e269951a86494ca386869a866912e83283021daa3de696952253887a22219aa5269c30286491d647489a6548810a538a1ca09b832a1e89bd1269c246547a3a253f8a5286494ca38688862c2955a5438a1e29995122559f327de944e20e88be1d581a209e892e4249096282917e6a6424726994e2091a0b2532424729892aa389a0725488e9226994e20c691d647494b20c99b360ca9b3e098815a066803e091950e7de8ad632881ea43b9511269ca6226995223c1a09d4aad51a311cf1a82749a7864810b532875a8f79186416810a53292aa5618692513948e29990d251b849b0a29ac5042d4ca1d687425458ad2358944e5dc89a64aa87ca1a68692547948e04294fe291816a2bc410b15c8c46042849a0e694b1358cad22938d62561577354594ca1a392aa415a11a6ba9bca293951e1bd944d59cca662c1512b0a2836309a86f6840435f548835e532876a44a435f548836253887620d7436354595222b487ae59c876e51b836298581a25448eca341896a24c90b15d4c0fa547512b5458ad23a494ca8f78e26460a0ca846a1ae8478af6293874225d94b251394e244a950d59ccd2e3cd9a550d7d5162b48e92916874251b835e847565f545965e5478ea22219636543967254689762bd835e42c567347591d2453c6c6453565f292a1aa696565b8899635444d04e444a10e83289ee88e563f3c0a27158dd516221950e2b394ca389963e5138a4e09e86963928af251b90b20c0901683286568228ef217694e23a3963558fc8865438ace84d94e2916a1c651b488722194b158dc7a21cd561b29896173c1a1150d7e0ca0d78ef5583c7960d540e70a380e67e055ef83c946d579c27a1a982b956de0ca30da08a51ba0f253255ab1a5a0a5269e062822497f38586b282a4887338819a22183320ca8ac22b189122438252122c9a6122488754695aa547819a33891d647483320caa5a62b08ac60c094e2244890e094946e3a8848a2688dd61de9c0a223888625f951646095122929062341a592513868e28855ab56a8e0209455ab0669b090d7cd061e9835e544523348c8c3642c500b434946d26dce062e38e791ecc9b640287b276a44cb1e184c9565d44e52380ce53f4c6f31b84ad363cd8e812558f1328561002c3c200284a9561c6964aa557b1a5a4d5051c23608b832a0cc80f6037814555dc79694c55731dfa3bd2c4c9c63c98b110c4c3120d4435f0a881f20d7555b3c3a4c9550c7a60d5524f389924d067c036007819d54fc95e6bd552f0c7a04954ac7864675527292a06d323c7961fc493787089350d2c2fe0a087720d249f327c8a0221d406310080612dbcc8e1324a230b682ea0998a2228b828e2db54f32b883022f054db099a35951dd476530e0ce6965487281911551dca4a2be4933422a0ca24c54571db8e923bd82ee8b5543f29686b239547931e4a23539fca7239f542778f9e4e1029e310d6c3020d6538f38986594dcc3026bf4daf165838636b536f1eb804924cc93624c89fe8e3533b0749a954aec6ce880436b42ca0ca69690ba385827a1da83694abc70298e52ab1d6a22148ec9c68dc4b4b82fa1362d252038ea8a8a48052371db8341154df722318552155868548cc2fe3a8a2aa2be43438329fc60d052233c0a0d1486e17619f4e5f0c38e5d1f9ca4a1f941fb07e9af9480ca5290a45ff1e685fd30acf0230a50332b4903128dc29628d516f2b598ad457c83627fa3ba2534c370bfa0ca7f18ea230d51471db8d062e44ecb3b28af5125e38a125513b334891144ac26a44a51371dba0e90d0c3420d18a9e7dd512b0c3a5f9448c19a33484b216584fd349cd262534e8730f8e85445d12a4134b937f1a0ca3bd8efa2a78b91444c76e4139056850a0ca846a5027dd449742c8af50f3c3ce125510f85582b543cc4b216484fd433c80e20189113b3ce923b350a33929919407c6c640750778469ae9409c2b6335cf928549fc642e9025230ccd62309991335c97a33550732b49a45418e11a81d902782b8a868b54e4b29382761df8e2691e8456392501f38c863639e8e7e2e68a1e29a86827fea189401ca4e1974faf3c786d291b4fa709d83453e7ca4e6ba44831209bb1200ca4a2004deb1e68dea82d4c9f11582762928e163274f9b09b832d3e0c9926924f470608f412efca4a2ef9ae93b2c96a5444e9f33885012f0c9de91c4bbf42ca0ca41d4b6f7e18ac929ecc02356485b0f69b4d) (packedGroup 6 0x54f81a25e9c7960d657970c097964c09306114579782494ba61d97833858e923288ad643b815a962577f5a8879e5df9f9e52a577f2b9a0927e7977301994b9566cae6567a09201995b1492c6ba492514b45295995d4ca1e950514b2b9a09261694a635a9696019984694e9b3a3c59826452985d5a9d6aa5ab8c025a5565f5aaa26a5a54c8f16a8c8d596c02e00e82aa6cb563779c8422798561b09a82b157bc0ce8ae4e77608877660f4b2b2ca89628ac4b2b614895a611466728f86662ca42cf02b82ce0434a3328c8e7556dde1e8fe9e0d391de2a7858e4676f55775a0a28d556ce327fc55233cba09d51bca1e51b4b931db8b9127ec9fa27d873145dd1763ea8ea27dda095547c1ce8e7551b1db8c361d0a2c53ecc2fe1d08fb1545c5c603fc0fe08855133a88ef5543ce2695d54ff0a2946d53dcae28609039538cea68e454cb16e87e152cdf463da42e729c86f60b9549b33f8ef5523cbd6314546f0739f793e2ce023ba8ede26d8f8a39e544f2988f2d414e15241452ab1d59001488cf2e98f51d716987ed474c2fe07044531e584510a1ca72059817a47480d687da0a20a1a101474db260ba519f06183028f88321244c37224451230e0837a19d400b2f18c7200250133858ef9402cb8e3394fef076853e9574fc33c5a17d3d6c7565a98f5a5a3a2425a4876261086ba3c587e93d6c76a1d598423c587ea1dda1e65a441630589fde12a4f5709a82dd3d3c28a7de4ecb0c39b013acc30249692567e14de70a39171321c37a0df856104ec28604e4c6b2999af1286c2921b9a1726f08fea2869bad2c0c28618149ff09a8fea6f0846a18c493728e836111fca721c1a44d081c2d201c847e081866d048cd0624d8121221d682284478b422a0ca80c89fe3bb45ef293a1ad042c07604294f61e1810a53d85a217b87ed168c07684d85b25478b025328e1a5138a5a1a98886548878a3968c8645085a2545478b16c951e04294f61e295163c9951a30094fe221952204294f63c9951a31a85b25478b02532944e1a9827a6aa9512048949a45e478b01d810a53d88865488c6a16c951e2c094ca51386a629691d6474865e1e24c8b0c6826e6f48329221cc6a16c951e2c094ca513807604294f647591d23c59516221950e715878b51b84171e284168a84c8704294f63a48f2654685b25478b0253286a62968e1a01d8e5a2f4912e1dfa0ca51b81220c695765444c6b88680752c0d2aa01d45b304294f61ba807654a94b103ac9762bd407716c951e2c08c6a45e90ae38594b204294f647591d201d8e5a2968a5251394fe1b9826a0399b9901dc0ea523807654586a21ad94ca887944d2c0c0ea5238076545810a53d8c0e30194fe5468f262c04c6b16c951e38594e23a8810a53d94b28228ef253287561ae919d16cc10a53d94b201d95161ba8f2208f40eb03a94ca52c810a53d85b21b88fc103ad4e204294f652c8f5a822917a42b80765458f2254786e2534951a38980ea51b80665439b7e1e7826a53f944e1a9a19903ac076545810a53d94b26cd9b3e5388f5a822917a42b8f22547839a16c86e247591d20c0a0fe0c9944e0989a6a00f8bf203a49a71e59be1224cf2692d45ef16394b1114c326105e58a0dbc26e6f4407701d951a538836e532a08a460a11a4028416543a5b22928a4e547912a513441731aa58901dd4e20db94ca822917a40690ae38987762b9810a53d85ee1a386e21b986ea523944e5479a6e8a7827a114865a51b84160ff840a1e585aa7909d060d6807619b45ef04294f616a94e20db94ca40285531e587e1114c2fe1dea45a0708ace26995210dbc36e0a4810a53d86ba09a8fea6f0a1726c78a6e1e384510dbd4e204294f615495222b4836d154d4e2513810a53d888656d950e42c9bb10dbe45a57b423f16387f5042c36e042823e532876a58d429f0c6829d0dbc55242c810a0db87561d8a24253845e33338f023da436f0db810a08f965a5388c36597946d154c36e042823e5458af62bc8a4a2938a46547944e53f8e321b78292488951a3b28976154950d0dbc10a08f95162b389a50d7ca4a8de425b27ba431091c5ee379410b08f835e54695223a495162b4810a51ba45a53892aa52c94ca448a38a69da47a54390b20688a462bd94fe2549ab6700410b08f95165488ad2042944e2938af2432905a096868e091425b548823e5458ad2042944e2938af242ca0ca69894ca096951e6969559096d52208f95162b4810a5138a4e2bc90b28329a6253282a21e990ca4168e321a183c652386aa091c24653887421d887c5091c10a513952208f95162b48a4e2bc90b28329a624aa94c9042d5220d5a1821e8810a538423f08f9522224824651b8ae643494ca221950e019961a547423f2248742091946e1d78c3641387c61f285723e4810a3a582fe887944e09d86aa1cc948e27b823e0ad80c60db94b108fc24651b88921d78e960428646887944e19f87420bf8faa87a87225158c8a31c82761cc8e1e08f85e2)) (q (packedGroup 6 0x3f58d0659696162988c4650e4fd738487623bc42ab0ab801e00e803600b82aa3f590a66b88d6249d50a71d0875e0bfa06607086964d05067201880e24147d31aa87d1417ce323f54bc33ab8bc11cac9ae1ca50530d590131d5835d011c0461604bc32b8831a2f04fdf2b688953f5cada2989b2d3f0ce322b882a26cb4f871c085d5331ca468b44cb73318cb53d6ce323ce4dbb846a5bd33cdaea27ba341326cd0678949eb30189e928dc5a60df837a073879615649eb25a95250c8d2aa0c8a2f62108c9a53f951e28d8ea227a8ace25d8cf20c5a446936478b3418789326c3163e143230c888430c0a3190c8c84236e832232683163e18f5a3f58fc253f959d3f5d4fe5684fc32b3a08a460a11a2568af53d6e08a460a11a2938f5a71689e93d6d2de4b88885326e2f628dd2ca4b188850c8cdba8bd96820c08c9a07482963d692ca4b1983a8a3899e0c8822601c8a353d6c3166248f5a3e1d2fa4bf88853d6cf5a2b398653d6e08a460a11a326828a287a0ae56c91f647ca25e56b4dbb5478cf34b092be2214843210a2f633c951e6004cf34aa831633c951e6054cf33a8a386460a11a2929c3a27ad2d64b68885210ce1a0c5a2f627a8842221880e4bf94f24b292d24b6a12a2928e8e1dd8ace52292e1210ce1a4be93024b392c64b58a4a3a887762b3a49a25688424b749eb0c58e1a8bd8a5227a8cf222149eb4bf94f24b292da3a389e933cd2fa4b192d63a889eb1dd8ace5b24317624831627a810a8ad8cf24c093062214cf333c946e8574cf381c8e2603f933a8ad8e863c5984236e876a33c4dbb1a6a2f6400875636e4e8751ba09d36eca528668c0244b8bd2422a0ca3a88dc260b4cf3626987e8ef98712fdcc022f449eb0c58dba62489ea610a07260780fe527a2b64ce981a6038966341a2f660087626ac8d5e602a62656449eb0c58dba624949e5d4a041152ce1a1d98282434854920dd0520b0431736e989203fa0722fda2b60c596ae5a396aa2948e1a27a969a3a18f16610869a20da19a54e8cf244b4e8703fa63e2c3953a266827a173969d27ae2b65aaa0725ab80fe94ea6263c5953a20d98410c5cf868ad80fe2b98a520128f16697a54e94e89ea0a08e1a0c595ae56885ce567431738686a68b6831676f49eb019980920dc27a386869a866912e832908a294876a3578dc26a78cfe5a7883627a4cf3832908a8ad96aa81c96ae03f8a662c18dc2266969d2fdd89236e8bf62998b0a697984281c80fe52e945a5278e1652d869a33c4bf76248dba81c80fe2b994ba51694422fd949e29486a63a18b0e3c58f0e61094b62a5876e3008fc13a1e07252e86a638680fe26b8cf252d4dbb36e9891370c83a2598d06968a33136ee21e3a18dba37098423c5959a94e9441370e21e36e8e86510a0724db95b136ecf5a08e8e8636e98421db8dc203f8a5681c94ba52d8c022a586b23f0ca9e2f44dbb3d68e863c5878e94ea22a36e9de93e1e0726234f5b81c8e8609d8ae68898f5a6234dc381c83363704f5b019a32660a4e87860a0723a18dc334b8f0e8ad8dc13a1e182887a2265a48ea281c96ae54e80fe29588562b996a63d68bd21a386b23f0984139dc3f67a34dfb37e94e1370cae65168bf692d94b5280ce321b68a01357ce161ac90664044cf38e294e9326c1d27de4a032988f1a3a1483f1b495d5195d4825db40ff06b80fe326984284d9aaa7e7a3a21e7883e2808656626912a5aa4a037e7a3a298f8a023cb912a516483f52a94b62b994a220f8c3681c915245b94bd326df9e1e78c778248ae646d91ae2fda0fe5164bff2578ca23a48ece341878a4544bf75dc94a9280cae61e7984281c9aaa20fd4aa52894ba52b80661d8953e51681a23d3465703f879e06b86568e88ae661b989e019a1c659746573908ebe082e3a248840ff03f985a4b392d206b8ae6082984283f9696019984698994a5082c1ae082a1c65a5420b1eb80fe61680c252940ff52981ae98f8f1a615a0726178e9259c895282498424b392d2299a626082899a61196966128ad6328876e22f8d063bd878a45f907e440909623a8d5e955815a15c9ae606880fd06bc1ae61345e71d0a2150d6c27a41741af06b9f9e51041af452879e2978e762b99f9e6aa8b062548cf281c94aa52b94ba0198e16341945a06ba0ca24c8efa06887560d641af38598421ac88be44b907e4409b4650f8dd606b8a823a38ea2528916296941af2ff8bf66108d06179945a38588be46c91aa8cca3aa45e917e280883e406909695581a27de835a0a88756527865a1958dc206b8c9a3f583c106bcd0622fa67a3f58fde4298f8606b8c7533cca5e2c189526aaa4b27e78d2e1e78cf252a94ae5e38d2e610930e6e1977e860949e1a59dba1bc8f2d5dfc8be52f8ad65e3945a3419146515907e0bc881a23a530f5e398427648d066a89e1a440852e14a91460d69459452e3a27e794b539dd14a1e798665df8a5e810a0928e89f9e83c9aaa5e5930e4c498a262798821058e76) (packedGroup 6 0x4986124a19436696806646093fa81da3b648aa62647746134e4812650186124f5928a1c4917e460909681da1be8ed93fe48ba62647846132d480c22d18d2a0498bb6501861249889663008d066ac9f1249989b246846134e48b520308b4634a81262ed86125018c023419e11184cae601993aa696918281da3b6484a62647241af201880e2d48b363398de241140c34e481261f281ae03081261848f0e4788b5a1c38b523ae94f203e926d184e4b6184a63e4664613049861247891ce2b9806646846130499406860a09e2c38a1e2549f7a06891e2295883a229892e2a288be18440c32b6870e277a2b6330830250780c249b45cb0a294f506bc7ca4e481264f58ae606b926201993aa1ca89ae4f79672172921106bc1264f5a1824ca869a0c08ada1c389de3308f0e8a49dbe06ba1e219247cb4e4812650188aa4f593c22929a5a460a11a71693aa1f292d122ad41222a94062919c5a42c908a67781a28328ace4e4812628e8c3e822934530fe45a8e7928928eca465309c5922ad406504939204988aa4739406049939250488aa1f291b527fcdaa365906522ac96244794764ff48a7425917e696483304388a91f2c806203819a44e446b201880a29789ba22944335068ef24ef42ab201880e3a2412704984320aa8ea211a939a48291c229387ca496a1824c88e261dd939a501801e00b8eb28c6938a2b3a57a4e78ef21d2883124dd0b271647cb04982aa11a920a10c87ca4e6446b007803a00d802e11a893627f8d6a20f9ae127fd1ba83c91a124dc46a24d91a227f8f1e1ba8c8d27fc46a24d91a21e587765018b522d18d2a4778d061689f0124dcd6a49b48332b3a49911ac46a0bf827620ca52a10c87ca4d048331b4846a10c87ca57591d91f2c77a0bf8a4e070a2d67f18fb642c918650190a6458446b487812720c81261f2826a1c0870e00e8b5a19186060cc82da18c863a11a8e6a1fd47cb20c87021c3803a2d6812619186061f28a720078b5200d8b462cd802e24d8d2a0d88a3a0a28e8207d9bc209a8fea18c89fe30f83ea72f83b130fcb5200d839a111958d24dcf1e24d92ad20cc7ca0aa91c1049c7ca0aa91c21f288320494c3b502896225a9501049c1261f291ba1c0829255641271f291ba0078b3616080060ec812520cc78e46e47cb0aa8f864e4461330e932d10cc2aa82493910aac2aa1848a6210c87ca20c923e58591fd20cc7ca10c86122b6858281c934d1f2c7ca434883110cc6121f288320bf82aa5018c3e10ca16a47f44332988432485a15e46644331d08ad610c8bfe48a4433466875e0bf905e09c8742007802e3c6863e28089c648491ee04689563eca06a10c9d1530fc61230f8ada160933530fc7ca20c82fe85a461318482aa48987ca20c80465e14a072b889de0c0a0723304833501861249d82aa47a88324a1802e00d801e00e8ada1609ae21d687ae1c38b522d18d2a1ea89fb3419de520ccf1a98f46131f2861249b47131d890a5184c75e50187ca184871248c896a45247133a58ad21c4875e0bfa0ed1c4c01e00e803600b871242ca0ca82280466b847132b4a6022bd9262254871246846131f282aa47a82fe40c82aa1f291ea1d7861248c47cb0aa912a4874613501896a48a9406258895220c86124f7463f26e86110aad40618f8cc61d887423a595aa0aa89fa1f282fe07094111f2cf661aa868e3a5874256a82aa1d88e421fe918a49d92422939aea86ba05a42c90ba4328a063888e1e375a0ca41ba1524169f963bd90a61f29262342928615c88720f18c3e1034f671d887423a59b8a1f1a0aa49d905627b907527ec9de18f8ebe1c38ada5018cc20bc8a6233187423a58f6622f8ad62ff89fa311928527ec76245d89fa4274f67277863e3af870e2b6940633082f233187422d48b463d992663b68d2a77492853d9db8a51586aa341941a2808eda4a942ab007803a00d802e0aa9ae23849b913b6ca623c68ed9331cb5a1c38b5218f8ebe3314ef3270861118fc70e2d48b5a3f5863e4a48cc73ae94f118fcfd649b8762501a072599863e46190ca82290a63318ef24d093c229a8fc13bcd12e2be4cc781c96665018cc62588af9331e072408463f3d9863e46b93be501a182331487320e896221c4cc71d88ea281c96662588afa42ca0ca3bc8e1e3bd8d0a3439f76429a08a42e906e20e8e421fe91aa4648f0247c887333182c221c8b721aa8c1147cc806033929630f91b392a9e1546be0725045023860934130ec27a90fa08918fd0223d9905a81c96661d8870e2d6803a29a8fc21818c3a4d0827a1a5957a1f382c24e382561018e0218f92fe0e692b130ec7623a8940630e91aa460a11a2be896a50651ab82290a663f4c3b29a88062028f0220c8c3a2be88b242c80c68328ef27dd8e120b0868e8344fd7501875e8448fb64618fd6429cea28c44fd78449fc642c8fd659990a6458cafa452d42244bc83250650a750c942a17892fd3f5d4062988ada8448fb6461875e0cd82ae3a88ef6))) (q (q (packedGroup 6 0xd0c1a247685a615992fd0bdc01206a939a172801250c8f0a01da2724dd41ab004804601d937606a96524bf41ab49d93428e28f9247692fe3d19b6209592265999579011c01206a804647641ab01185ca81c8a623f0807650191be46e91e60c681aa7e691dd06ac1aa4738eca46d41ab3288ad63898e9220690ed050d3ae78640cb3289efd011c5ca011a2f6281404701d80128bd9375004c72a16ca2f61f293f217285b2004940649b80762d48b4634a80ca4de80464e781423e19229050c0464e7895a2b38a4e09d814242c9fc6832883e63f877e8998e260d18a922a78efe42640472568ace1db8af644490b248da38a06898fe011922a06a92b6167885d06ac6aa1f385721599305032cb522d18d2a501926e01d80ca06a895a2b38af642c91462568ace2bd90b2422a55606893568e2932223b984106acd0650141a706090f1032cb522d18d2a49b94062568ace01d883234180ca2bd90b216989328e281a24d393821599311032cf0a789401349b940601d85ca1f285b23bc874a10c86121bf892a00487ca17285b23bc874a03293aa4ca8ace12540cb3bc874a97f90b28e29335004cef234b834229385ae0048afa42c92360689895004c27629387fa3438d0a1db84562bea1424188cd642c90b642e918248d9136420906e6ed81a206a81a624989222a182f638789364a992a246388a621c80ca004881621b49371aa82c21f380ce15c85664b445af09d8a4e0ab801e2cd802e4e1938a20e8ace71690b242e9fc6422906e16ba2fe0689896159929e04683b2033a2868be843610a9cf10d0c3423e592090d0cef2011921297f876e42c834216b81a215991f524acef24d8935e4d58ace2919c5a42c90ba832906e85485ae3438d0a91e931a24a8046481492b1db8a464658d2e1fe82766ed8e1e21c80c6033929a0f186da2c546ff3c78ef21bf9bfa4d746ff3c7883a29189364d89c5a42c9fc63e1920609da28a1d5878e8b5931a2a48e2642646133bc892a26e89621748f1e269883a2918d661e1861248586fe6ba9c4650046ff09d878642c9fc642286fe8bf49a73c785d23bc93aa2b38786184921205090b2422a5561bfc1a21bf496326993aa4e18ace2588af5269cd66269938926ecef226e44333bc874a01d940633f892a10c89bb4998d6649844333bc84324ea8cfe1d289a624d9389269e5fe258cb9242c443310c940524dcf1e6fe443334b893642290b27168a4610c493733f8d2e6fc843124ad3624d78a466fc908a24d45b316c85c9229cc122dc8b6a23946ff15a83eb3c78b4600ba46e3eb86fe0fa48332b39acd1f2c5ca16c9b3a1cac0764da4627302a285184c7021fc45cb01d937e17291e1175c0d222545cb6e5930901dc07617245a38698109043c6e20438c0230392b5043d3ce30192a101dc10e01d8e166e4921d15bcb5a2cd8e0e007802e92c8bb63919e161b8811a5f09cea94e959501dc0760d3810e01d87ca11ac78e286434f1b985d5043d26e043856e01d8f12269410f01d870e277810e2b6926e0c08127330a5ba810410f501810e49d928625a8a4a3a88d068cc917e46090968469c5a2bb926629f91a20aa892a498410f11a85a21c3803a2d6807683c86060c08ae204994062d48b462cd802e34a903a1848c4e0fa834e15b8ebe8a894f2878a58a188872a3b487de04393720c8410f007802e04386264ad8d0697a472b0498b362d18c4e1c39406201801e00b8eea37890fe043a56e2758c3a44f456f1c383022b889de330434f2d186120498b363138b5a0d38f2a3838e450d3c07683c81262b885a240e856e1f8834e5e9456f01d83a2201a0f20498ae2168903a2cd8b461848c4e00b801e043a56e275a58a53c83ea2d48d2a203872a0d387ea15b8ed2241472b5e98075184c0761b8a0f20498ae2168903a5e9834e2d045a396e807511ad60e01d40c38e682bd01dc5a211a807617280c204994062d48b46184872a20c8d2a3ce8c9920cd0c686491a11cac0661ca90c61e791cd168c46a01d85ca030812616880661ca90c61f2d0d246e472b47682aa4fd45a304980c201d846a168927643191a1184d1de4319429168c6124768a5e168a09d184c3024319afe4bf446b11a85ca4e4940601d947625a91dd11ac5ca4e480c250186120aac1860aa4077030807611aa3a234591d911ad4127e7846901dc5ca4e4940601d911e184ca4a007803a00d802e5309c5a98740771c3807511ac806007880a00b8a5e11a89ba20c45cb049941d030d392049940603085ca1f2872a50b93d6291861214c472b4e480c217288a604980c22ed85ca347872924bd27622ac0664fd48a750181261f28a4a25a94c22be47cb4f3943650a896251d472b2d48b4650a940634a8f3a3419f21184d0b28328711172cada03093921c389de1848302506872a1728cc11cac30204994064f5871245f909686f93fe8c691e1172d41a049940619285ca1d8919a3418d5e472464b3af93720c545cb29985c9184cae60309392) (packedGroup 6 0x4899e8eb413f2078f12711814e35f8ee204f8329110ca1628c414f3c485d21fb881e32c8442132814e0ca481f3c48cce206cd7e6bf48172ca987a618896e61247fb200a2090e1cd2200483851fada8e5db47cb3059d99076c1da22e47c72928aed1e8d8321de96a11a2c68a37b413f04f8b6d1e7cc1a81e474b1939d9d1cec30e1ce472b45788751bfc63237183260098e5d1b4db021a4cac695640ef03b82d919dc5ea0f686751a1cb065138b0d197cad245b8976908463f1bea5c60b646131daa4d9175e0ca8468cf1172cd363519d9116cc56655985af1aa869257645ab0bf875e84387c5167c94a8df456f29c86f68b34567159956e5599589159c5665de86a65ee45671a595665e4409f04b83fa027453337c8dd110cc96a78242130bf821110ac2924ae41ab30281a9106cba696144133f98011096cea21d887c682a825a41544036228d0661d43eb2e18395058cc72058407b01e89950f9c7ce8188ef5027cc72027900e12a43cb1db91110efc6722d240e31d7923100dc0e20f2402300d80210d3c6e658640fb3af80f90d1d0da004434313c8d750c6c86200442f73218de907dd1220f941ab2958879067ca4e2fe40330a0924d008c03200841432918531049ca4e89f41231db98a5044c3de1a1410f044810e50984021049e45044c11258d841a10a9e69044de3278b843678d410f0fc83fe39d40c315f9ff60ef4077162881d011c39a7ea401303080761ca8046004810e04481226ce91da6ce91e64879bca42ea15287282562928e4219795e61a3933686387821fa89fe3ca41230048046048872a492a4c64cd4123043804622a8011044c34e042410f1caa13601d8b5a0048e422cd8e0e1ca8ada01183362d1924a38f965a297811287f9b966ce81ae2ed93ae783810e56d411301180122b9806601180121ca807647383363908b5a2d18b364928e3e2b6965a201880e2d488923b28cea2418afe15b40c30118012030804a47040c301d804603e801101dc72a01d80c204498426e591c1044cf126dd8895030c7ae175872901dc076011801239094062d48b4634a80c21eb8f3a0128c9a47740c301d80c204480121ca867a6ce93f9044d1de030cb522d18d2a1ca94066b4889501dcfde1ca4047004811201d812248181264d586b249b80464dd94f23a383022968ae25018806277880a330814228782720a88b0a4c68a2a4de876a83182563418bd245e8d5e2fca152030935d050c07604881264d5801238589de49b8ae20c080464dd8cc204492061ac94f23a394067cc83521d581a28e1917a42b81423c3937a866953e4d7879e4d8414349b830201d804604893762778ae23308012044920604993561ac94f23a39f321d5a38645e90ae2968e163958dd60ca8bd20d4801e00da4b22c38eea4d782029378c02477412749b807601181224dd83022b889de0494123011941249ba0b249b831a07d801239094060508a1e067a09e2c189523cba562068942250681225e0883a4fc879e4ef419f0678142287a09e3c99391067c01249b81120508a1e0c68e4206a95f28278b062718daa364832a06787ae1e887b2207870906ac01249b831a07d87ae0508a1e3909521050df4249b411349ba05649b804601d93762d18012390828a2b88a666cb8b5a5508e3d032d09245e8dc1011d26e011872a0c6a62a042404749b872a2f0804603287a240091e5032c0120d7876a4cd96524bc40471e8900247040130118076004925216c9b9649140130329392172a09200440cb17280122b681aa01d80ca04481427e6889650e414329896164e04113032801217281aa2b6858201d9406007802e04492064de8eda18f8a024d8935e4a6811a25580ce46f89c67384113172801206a81121db879a2988c463af8a6206ba15e6e5911a7784113032801217281aa1db8ada160801e00b91de4668f1a18f8a0204491ca46980ce1e69d11032c1aa01d80ca46f965246d40cb2d48b4634b8d2a5018d0600485ca298807681c81ae85780ca4e09b9605040cb00485ca501807606a8ada1608d0603294564819b9647d40cb00485ca81c8ada27782f20328cc107dcada20389de21941ab01d81aa4c691ba6e592c106ac7ae004804617280761d981aa1ea81f64e0a36a0bd89c646f42f701d94062d48b464de8d2a27e41f71d98ada2778ebe698918281d8cc20bc9f2d06ac01201185ca06aa1362988ada5968fde48f86964799b96857a09e48e81ae4eb8e6676e41ab04280cb3af85ca0048a622d48b462cd9b962c1a15e2718cea4eb8d2a4129e19004c012011927601d93761728b5200d8b462cd802e06a939a0bd8ebe0d183ea50a8d2a10c80ca74f81f66cea6124fd8ce61b48ca24d0877e7bf40cb50a8ebe2d48b360d091da4d09b3a1df93f633980c910cc01206a939a01d87864dd43eb00481aa4e680764dd8786172801206a939a3c7a28a476434700481aa4e680764dd8046172940600d802e33f8d0650a8f1e1e183ea16aa28a07d8569)) (q (packedGroup 6 0x1db877a64a47f31db877a64747ef0bf94e51fad62a555806659547db676804a5c3411338e81111e9d90a08b47931dfa1491e3c796532443b2598a563898d0620e84391e0ced670689491c9c7267b4471f2e9a6091abcad62ff45af1ab85ad16cc7ae16c42eb20282e914cce2a14c47072478c891b2c6f23e2413b28b813919ac30e212465b1de9175189c37e3fb42ef0bb842d17ec71e22f85f90bacb362d682e90d5c80a203835517ec9568dd45d303386aa73740bb87d80b9171c76a189456338c86c63a0455f2508011153c01296045171af8515152cac66fd44cb38b8e2a32d449b1da876262d42eb0e1880e81f8011035c28e03582e9123ceae38a85fa14c447f0ea864111dc58a19a445341aa285108c3d612341eb2598421077c1de07a803d0e9c3c616586be55883a63088c2e17c8b6212e84c9103c4220338fa241e410329b81025e843d33539df90efcd92141431b2af8edd091c7621d0824507bc6c638c831a3c0a11637e8e022879b1207b41970659c250d6cb9a2eb8e810d5c94e00441ef3c08c2a39e41c323e8505032c0ca11f9995032c0ca5ca83024fc93ea11440cb04283be58980ca684883e652877a3279a1a0bf81c26878f0a3929dea1e398e9032c47607b972a4fc93ea03299963c88f266869a16385830283fa0f2105962663a994a29686a609ea08a1dd846e45e8bf2301a15240697ca19686e296283260ed82560db82be1f6840d032c0ca6878356686835a1fa96250d6c4763c681ee5ca80ca1579a1d0d5c0ca68781ee5ca835663a9a6245e90ae1eb8476390869a3cba3a26788a520f497ca0d6962629984990d6c1ee5ca83020329a1e0d5835a63a44770329a1e1689a1698f962611d999684e9a1a29686b23a4835663aa4b21da8bf667844772c385a207b972a1e59ac207381f292c89cd07bc1ee1e9999611d96264fc93ea1b9826a986828e6e641ef1e9999607b847631d962507bc7a666584765898a662c49a1607b9a1a11d962629980ca6878e923859f9e59c99e2254899a300854e68344771e9999615887a6665810a87f810a152a53e67884765f28c0e390a275152c4765f287a666580ca6878f223c99a1a6858e9229686b63018bd24f8877e652924a63a447704287a666585c61b884761fc87a66659dbe15882761a998ea1e0a326652447709d87a66658f22686a3266528a5a04286ca87298ea09586a66f941ef1e9a09266540cb152972a1e999960329a160208109032c54a5ca87a66658f1607b962609d810a953a09294f9a0e8279a1a6788d06259883a2908e160328a0a2a38475158e092686454b15885d21529a168ad8109174c1ee58986b21a9999663a8f161e4454b385854a04241ef0429a5e66587ee63a81ee5caa2923c19a1a1a68f0e6858e26152d33a7e79a0e678a59e032447f04281ee174972907bc1ee5899866115db6204241ef1c19a1e2079a1611f98ea1e99a121db93f24fa854a418845668691823bd8cfe3419a0e217994a0389866254897a0a686c638099e27eb81ed217c706687847e88998e9207c47e63a93f24fa8706687914e2079a191c1c47e0d598e911fc7a6684876e4fc93ea392a4c638996266868a7211fa25e09a86f6687a1ae29199e2907810911fc7a6684a38a42c904e9319a1a39296261db87ae685a25205097ca67887067cda03e11f8e023cd47a71e998ea434994a20fd8666e581091e9c7ee0d59a1d152c7a615298e9207c7ae01281091fbe21e589856204287a654797291e9cf5209d97ca8c99482652456381c9a190d5c7ae1fb994a1d885620d59626042972a54687a66848c6a01297ca686857648e9a151e9cad2207972a91687a5207c3561e9c7ee65243571e987621588356589456304293ee4f987420919a123a8897e686951e5ca951a81991760bf85721aaa1ea51587225f28cfe1278a020f1856268581d63419a0d19dc79a1b1829a19d8c423a6a1091fbd65261947eb7e69a162988b062548e9204287ea7e7899a63a99e2683a0c6389827a2958d0620e917a11d8a091faca6248e8b06685899a6839866341951e6e5972a65282fe51542473a4897e2b48a4e8169aea86b90b242d8e1e388a0ca8268ef63b38b7a3198245189e0c61a5a2c9174c3020ca8182619455f1eb8ebe44a9221153c0ca341883a48044772a2a3a910ee3aa2a2a3b110bc77a429442329580ce189441f08c806e08b440b30383ff386952504fc6fa8f9408320785d23c4847604f80828b89fa60ec413f3c4813e11d855e174976e102841e7a983fe10b9e6e1539d0d107c5d2108841e0fc9d1e1539e75102c5d27969e4a10e840a73e9e3a153c2161fb854e36d455f3c486e287b44770cc8f1224ea1f110fceae1cf413f3c485d204f843e16187f611d8235132c386157443f87c8f1271285d21b8976e1f2843e6a3445f202880e24f801104fc5d23c484ca08587f611d87ea13285d23c487f60808d7a04f845e158447711d8bcd132cd8a3c48d7e0ca414f202880e) (packedGroup 6 0x5c8155154c3da3774407026858e154423f0268f2a08f434b026823d0cec5f65d942d71fb867d07ec1fa15a42cb0268b3106bc64e523412754a809b1ba86e204281ae959902a042a56606b809a3b5862e524409b06b8f161f5810a1dc9afe0c18aae959825616e81823079b364dc860e18882ca02683fe1ae87ea21b868e1e9827a69b89a6822917a854901a0af938e03183b61019e65026c10a16e818295981ae6cd8c1e6bf8aae0c18aba183a2be0b28c961dc8ac24dc86ba3c587d6020868e1eb88460b5812629d9aba0048a129608099049c12600ba51240e412769b8256284a582088822e03182c603780b202d895215a8a3e33f8e120ce81260d29bfe3a88c9e3178bd10d2c34a59a433b281a4ce3a8a59a0af412769b833a3a88eee45e90ae8548e5a0498c5d0cec33a15b8a265498ace5b742d71cba5820b5822208b889e29d472f39b91e90b5da6e284a582088822e0b180de02c80b6254856a28f8cfe384872e22082d66a2956a4f895351cbd55e28196322b39ba90b5c882301872e35642cb1b394da0b582ca40e80b91f7cace032477306b8ce206686d26c083321f787711e9c8665b147738af85bf18b850506bc99606b434b5dd8e4a55a41af1ae81ae04286e61ba834a959825616f860e1a38a1a5d3a1fe1dc8a02593a13226e477357e997a39298c10d2c6ba042a566095818206ba1fe16f860e1a386e62869a6e24a834a5b8974255496c23a5827a1dd8e268f7a49a45e89528549c510d2c1ae04286e695985be286892a87f9a6e095860e1a38a0a0d2894268e434b1e98772389a3de6ea9182254a0763d881a20d24a0b28283fd286c19a6df8cd227ac62214143ff65d83fe5b941af1ba81ae265cd6a04241af1ae81ad181d75a0199a210ffc066653433b19e995106bc6e61a386e20ce83fe04285ba95988461889492592860693381ae6434607592a4fa68e81af09882560608c1e7e781ae6cd832a0148ac2533a582088822e03189525fa81ab68f99fe06a9a2d051c9aa05143ff04288460ce83fe63e87be03280665b043ff04286e69598256211833a1b8868e18183fe59e8a5a5d097467e787be3018c7e5c480ca03389723d743ff1b8833a042884626580660ff97e1265c6e60ce810a2118606183806603287be658899668d4607554964201983ff1ef80c90cec6e6183868e0ff89ea16ea56621182560ce95da64690065b3433b0958a1a09889ea0608c1e41c8ae669ba4fa287928a557860642ea1520ce82bd181d28a2bb89520518605287c25684c9649286d5f666090065bb49eb41c8ae669b8af242c9fc653b94d68f294790ffc6e61b8860e1a3810a16e81829598846307825609883fe5b099061e9d00657343ff2868a1e84c974e3868ad25d1967a49b8c0627a83fe1e99735287d64e3868ad2591957e4878c0627a83fe58e87a725487a5286d6e23868a0a5ea997e28995f9282d00657a4a075bb95f639298bd15bc3ee15b478793198fd1cbd10639641c323d81c1183c78612c860e1cb4a035d69a220199a4d21bc86e59f460f183a1c927fdba2049488319e962d181d75e25e971d131c30e13145f74289661161ca4e09d910e82b456f303979d14ecc7a34a44c73aba4c10f7c50613f83ae81442e717d8e0215b8e2a40b8e2e898879618e82e6181858600e94b1022c7861ba9fba594a10a0f7853a0228536131835637d403721380351e5c3820dd8635193ce6222041db1e581d9107ddbe769864e75c43bf34c9e9905fca360ba879616f89fe07681ce05f83aa0ef841d27fc796475478b25787890b3c45a0b3455f157a3050a8c6a60a849631aa89610bacb5e0ba45333a9853127ec60e0cc46ff87286fd103ca5610342f70d582f5015e41e01549df3ada449107c55e10781b5267cea226743cb1db83c926ed6d270d9919269c7761de96c5175d15217591650f2d04e0f29fc68328a862a0a085267c9529264997301846d048cb2204848976c49c82225497f7a29ec63539ec11c8cea21c8415712d81551b5c2921b582e1258c2ae43a869e63649575ee804a59b494b551804a580494301980c924fd66e1de97990e2c21a3944123048838924eca522fd41db95781d90bbc2ee8ed438b0e296b50a8ce1a8b941df0a89b12077835124dc1a23e9493351b8b0524acad6032492743a8565248e33a2c149073e681e523fc8fe27643130ac8df50a5c2960c448fb0c0a1d5157c80a203855d23bc0b6253466715f8ffe3fd9fca3f8866522ec0ae45c48ab18b8e79229e34a7de4897456868121dc28e37982e5002cfe200243db0f688750b3c0b201b82160b3482b215882921fc87a948a63121ec05a7f3416304b81610b4c2d297846676a180027c942cf0b3811621f889e19948770a6803d21cc76a63f43c321c9549029cbca02983c110ecea210e4053211805121ccb3e587486f32497f1219d8ee019990d218d16e923a11120fc76e20f485f2b58ecd212c8d6427483f1d89461207c81e5c187625ba481f)))) (q (q (q (packedGroup 6 0xbd40d702080366238e3229c82921b785ea09a98361a0908618c8e061118449020c0366238e3202086de0358e7e03b8e0262440ef32b9831035c03662380821b7829260c80d632b9891035c0366238f0a3c0984262280e225e810a880984d020d8323a883361e8803662395a691691d24188c361f7989246090b23bd8cfe0208f02622840205088c661340835698a4e30d90b22be895233fa45a1f7803662392f24ba8e0207b86c68458c32856831a3ba840228588f22414037042833601280361df87a2492981100dc04a32795a600d98120358fe900dcc9e5698e162928ae603b842a00d87de205808103bdb3a061983270d8fea56940e7621a09208e894262340371b38035035cd6a5a881861f780ca4bc92ea392877e38995a603598762568082292988e1c08285020e49a93f8e92100808262440d706187de032817a00d81021a387021be984e623976e25b8409015c1da56940374bc92ea00d988e29c8286035805603b9fd1015d2ea4bc80e66138036623a0926218a4601580ca25ba5b642e906e42ca0ca0a18a7203581be5db826609788ca642a0926218a461698fda251822260c988a0318c0a3a8872900dd2f24ba82ca5db813e099825e642951600da28d0b2c26a4ba92f2039984e3038a5201580ca0b69ad6621896e96d90ba42ba29e19c9811039c0e69078f8282841bf8fa951606fa0a1015c98a2f9a1260238055076c1da5a88e4a62e9811076c8464bc92ea076409b15c809a02e42c70668e9d09fc37e12f41ab7969ea60fc9e7505fc17e7a49e9e34d9ea105fc17e3528d3e7aa417f0ef9e9502ecf723518d527c6409b3508d567c54007026810a57581aa0428006051809a16e87f63c780ba020817e6938406181417f06a8006042809a43087566d880ba16e87f63c7a56669b82560608c1e051826221180821f7964e0e4817e3f6823e0ce96f23d88e1626741ab042809a5758006042809a02e85ba1fd8f1e05181aa05f824b68e89425d041ab0428006051a56624a809a43087566d880ba16e87f63c79a6e09581823078262211817e08f8f622548aee42ca0ca092839206aa3de5b3424b941a34106ac92a3a48e1692680ca49b89522568f626429735051c1821438329049cad23a485d63b140bb001809a5344007049810a026814606a81260d2810a16e809a0e8818295980ba6cd88460988c1e0149a6e575810a04993720d2800602e809a16e856e1fa83fe95982560608c1e0e887a69609a82822827a088886e45e80c61a79c4d051cf0a2a940070b2814606a8ae6049810a16e809a00180ba0e887f6060a5664dc9b360ca88460988f0a1f88c1e28180522ae9a6e960875615b822e08887de25482c603780b695d8a762ee4147042809a57580ba0018a4a3908ae6049810a16e809a0e881829599372984856e0519b360ca8c1e1d587de33f85560148aba08b822202d89520b180de2bb8a7642c8a3e8328e123be41ab131812502ec10a04981820ca830616e8c1e6cd809a0e894da02e4127042809a1e381aa8248126092814704281820dc85ba307a566211826208f822e0889b360d5814601488ee272424b049810a16e809a1f881821508cf61c784f5051c99203780120144127049843a04285ba02687e21d5a5660608c1e06aa092051832a193827e6cd8aba2ab8ac20928846254898a0148c5620b891232fa14e575823e6a0822203182c602d8a3e290996268d97e267d9a263028452429443b10e8126115854e04285ba02687e21d5a56609581821f795d65938a4e0e497325bc97625b48976543443b0498456153810a16e809a1f8875695982560608c1e06a81460ca864e09f9b362ae8aae2b0824a211898a0148c5620b891232fa14e575823e08880c60b180b628f8a4259384a65bc97625b4972210e973d129c4a6409454f04285ba02687e21d5a566095818230781aa2b48456211826215395d608f822e254867e29383922bb90b2832a3de5b0467f08b80ca5918e922b4883258e95ce2648e2697c9611153c10a959826221180062b485ba02687e21d582560608c1e051832a193827e2f99b362ae8ac200f8952315882e2448cbe85395d608f9a820888d1a02d8a3e2908aee42ca0ca15383923a4a3de3bd98fe34196bd153ce928f78ef663f8d0657243932938cd682b82760ad90b20319fc624d82210aac95e1e28d064408d5908fc1d615341ab04285ba02681829598c1e0aa823e7e783466cd832a6d8884609880520bc8ac253395d60d182569609a82088822e0318952592990293381aa5ffa16a5a141ab1a781a90aac10a16e8182307a56608f83466cd80526a0810a08f8846060832a2b0809a16e83469598c1e2b182aa1f895d67e787be0e48ae61d580ca01996c259e8c5e1a88bd23a4974d0aaca668618a21051c2aa051464f201a12600443cf30983cd183c69297e45f73baa15a13b832916fcab62aa8bd68b0458f2a0879115bc19a3389b0a0cc85be3b9434b3c58349154d1221544157) (packedGroup 6 0xd44bb12e803512dc4b600d417305c80350e6c39a00d45c31708035165c59600d45fb3348035141c50600d45e3337803516accda00d43af0eb803513dc4f600d42530948035164cce200d433f0b29a3616a859266e9646042833e040a58a5d1433f2988b06266a0727e7823a211882669085be24a8e9209d876e0bc830e0cf87323ea89f6826909e17887427718ece23580c9178d95e22f9951175cea20b545bf0408329164da360b2a07216485b70e0837609a86f618c4593164a63d16ac10a16a9a360b285b50f7c3de00d45b716d9a3d16ee22663f45b719285b5039c17a03945b7012974516ac2ca68d8f2e0429a3e01297465058b0e104c412962429f0a78035004c30e00442873fa86f60a142c70b18035169c2ca5c1459f6d88035164cfea09a8f3648883260d8a3c62b1806e04e442b10a84fa3a040ef09a8e02644400b7ff8009004c01203b458b0049575160c01216f427f004827d154c01215443df00483dd15bc01222541df00481dd0c4c0120c443db00483d9014c012014455700488a5153c0121e044cb00484c90e9c0120e9450f004879d140c01219d44ff004859d13ec01285344c70048cb512fc0121b244b3004a349129c0121894287004828504ec01204e446f0048885119c012561445f0048705115c01236b44530048a11113c01238d436f004836d112c0126c944470049b9910ec012456442b004846506dc01206d441700485fd104c0128d3440b004a2c1101c01237d41f700481f5100c0127f443ff0049f850ecc0127e343930049f910e2c0127d1435b0048b6100fc01200f435712c80350d3c8563144347230998e66a8966671433b14d82210c6ccce00d42f7292876e1fe42eb943803507fceca00d41ef96281fe0868921060cb560068b3a06087be33b41e73078035069c4fa00d414f3ab816d052db3600d4103060803501dc0120df814900be56600d401f29382761d9869633582c1001c0121b980063faa0be6f0826a0d38ac60c2830601b86fe18f83b20d0a259004c012007802e953810900bc38a1eb810200b835a3cb401f0b29392504814e00782ea01d8bbe49b4077004880a2268339007d41a066803600b82ca0408f3e2cd801e2d48ce605380ca3289eae7bb85761d081a616d807646f41a746981a64a6419b00d859204241631628035053c102508401f07b8b522cd81020c68cea32588ce0048806007880e849819a0bd81e62548b362d1802e31282ca0408f3e5048346201941a0ce8a4a05393be7ba9f0674c805e2bb8aea42f910a29e8cfe05883567a1853e7be87b64e443470408ad2508433b00b91e10c6c31a00d414f30093bd040c33a0538ae60b2841200b801204093a24d58e160199b924e2920a2609671040c10210491be0ce814e0408ae600b80124789c0a0199182473a076260a11259c91990cec1020fc91a1053c3f249b814e0fc83921f784129169369053c33a00d41030b2864e10483f200b801200783fe040814e98f83921f78346012a45a4df43471f783f200b928a496925249992621f98ea21d89971053c02e05383463ce43ff004880e251864e10483f200b8b522cd83461cb8f3a0ff8cee9599aae18a9dbe50786b24e443ff20680350fcc10a0e8d37200d439300b892e50b402f042802e00ec59200d402f2d7801e042803a08f880e0049aba0e4838a0d68de200b833208883f20e887b21bc82d10fcc10a0d683923788b5e007803a08f82220cc880e0049aba0e2864e2d48b3633b8ce64dc84120b28ade00b84f618887b21ea858211d81190efcea25264393042803606084fe0e4838a1ec83a3004801e203803a2d7880a08fa4e50e4c10a00d818227a83310e2c2ca4e4435b05381090d2c5e200d433b33883190c8ce92113431b06690cd0c5d65200d42f70048806203819a93842cb00180350afc4fe00d42670668035097c6f609a8e0218e41ef0048986348845d076cac22688909074c50200d41bf08f8221061ce060d6864104fc79a8424113061891103fcf3677540ef1e6811282d40e70c0832a4ce81ce059801224888a62718389035c7de916408b3c08cca3da40572b4874216a403704280561eb803662183163af808a5a880fa6239f9a1a180fe1db8e9208e899a0329876100a35e6fc408b0c083264bc92ea0ca826255d8109015c03662183163a492f24ba984282480fe623885629480565a8841683f830283c98325698326604a08a1dd825609e86a611b917a2fd8c0e854988a5db82be3c988925da86e221a8725015c036039810900dc05600d96a2020e2f6042405760c80365a8810a02095a64b992ee0c880560919841015c10a015808304280365a88f4e06892f24ba9bda46781d261380ca1f785fa61d403700d981239295a6434a13660c403700d9892889808100dc08200d988e4ba80d60229841035c0d65698a4e6ba90b209d808200d988e1db903248d8b920bc81a233f86c619585ea432905a42ea1521aa82ba1f3825615c863218e8bae)) (q (packedGroup 6 0x6848a00996c24db9901009c2ca8cb821e08587b223e8329006c02a00980161679f9e006810200e402b1679f9e006802a21183fd00adf9e167801a0ca83260598421006c2ca5e2802a006931e47e932604685d1022d33211b403700d83a25b040370b2803602298d681c84bd022c2ca18f80360a198b65e2804a643808a1aa82766de834a15d9a350a1c2ca18f833604887aa5e2802281c85ae1c29dad022c28657440375e28036122808a0a18456142876e0f287ce1aa95cd142c57658f98fd115c2ca0cd931656e81221aa8a4e09da14211587cd00dc2ca00d84bf01298d900dc08a5e282ca1db804a62f830e82f82ca01295da16b8036067408b0b2804a64082ca1c38336048848a0f2a45a0a1978a1f795ce02286aa88f98fd122c2ca634445715d845663f41f3055a58a07c818e15543db0b282661a4867e164833224483da903848a3ce43532728ac20d4894d125c6f212f444b2f78d290d1d79a59b956e5ed83460cb42cf24f876e0b344470b28f2d10ac0225914383668804a5bd428716d8285084d92266d98d267095fe08496fd04ac12a01683810dfc6c610185f218d41fb2ce8b5633981f90ddc83652187cd06dc84606d4363581970e6378e4a673433b55b966e5ed8e4a5de42e36a084510b7c50a0ce42cf1d896690a3c4962a1858d0a2c28a1ee420b3d68681060ce9232882a9045c8be341895e455a03100ec03a06f40233fa8a6604281160088b0a59c821605e821a060844a3d5418306081f9045c13a98f967248885b236481fa045826a2998ada0cc83266c89b1e0b6806e15941fb0dd837e069411707e967204e9222271820a2998ada09aa0be0458fe907ec13a488842a082967298f8d8216c8a662b6826a82f8fea0b88aba0a382de0b381f90a3c26a0a3844504ec26a82f8fea1bd83620ac8ac601b81390b8e0be3faa21e19a41931bc867505dc19205d82e116cd67236aa63d168db167fa436f0c0a58a0db8325160c16211f41371b0813601b82da02a803d159c8ba0ff44bf380879612f443710da0190f8c3e22fb454b0378a7622e450f194874913cc3320ca80720ff406f01b807e0b644c73698d8a14144573c0831a3ba8ee237f8df23aa850e11544b31aa95ed127cca23198ca643e8d1103acace03a40bb1e580b9102cc2610241e301a9c05055c1e2055440f1e6891e0ec873627786020d643df0ff8ac90f6c2ca15242ff259840d0b8c37a0f640e71688053042863e03982e201482fd0d0c25600b40532b984b201989c649a802e181834205280aa01442ff3c6974a3c38f1a6918f1a12c82e22719f9e10a9b8e65a87422b582fe3a8865a7719b4a77288d242742e30b884b23c38f1a0f794ee131842a3c384b20b8883e0f78ea230d865a0bf915287a84f22b58742546885e1c88572325849e0698d9a7719b4a21244f33c38f1a54c44c73c68f0e12c82e251e83df2b980665548ae601986b20f785e651f43df2b980665b842e322d81090a4c4c616583dd045caba23e82921b582de0b8806e045866237940e796280e604244b310a80c911fc39a141446b24985b21598962580442b26b95f2297842a3e3826617e891510ac26617e8596141407702a80750e7c18e0e78505108c26e098803d102c6da10843832749f250d4c746276434304085c208d432f29392190bdceae1ce417f12c835102eca0e2788429026c17e0268d4e02e403300c85da19242e700498fd06bc3021a441873809f5d004c33e06b964600495425d140136908ae60048f2a68f8bbe66e86ce49f835d004da422b48e321b78a720a4941609a81869168012659425f0b2804906bc00659140370958671001c036001846a00dc03603bcae60cf403703b8f3a00d838209740370b980ee3ce8a72034825e09a8e021bd8036190847e0eb81ae27982f63a0832e3b9834221d84010cbcdce2c085810bdce2a38b840a0e28ee506bce0209a86f61908a720a49086158858206b8ee62ae83420cb42e709a80ee3ce86f60c3832e3809f5e13c864103be63e03b9a360b9860e19ea14668fa22663f869a292a05637582f6882972e4508ace36e467b871881e77a87aa3faa0be1b08d7e76f84ee166460f667867a67442e709a860d03be27209aa2a61bd82e500dc0ee00d41570558035183c60e00d45f717d8035051c14600d427f09f8035065c19600d41c30708035153c54e00d454b15280351a7d2f600d447711d8035132c4ca00d4517145803511fc47e00d43a70e980351a4db0200d467f1b48035062c18a00d46774378035011c04600d44c71318035119c46600d4457115803519ccf4600d46572e58035193d54e00d444f1138035192db8200d463f6e5803518edb3200d46336cf8035111c44600d447311c8035189e51a00d46073d880350e2c38a00d45ff32e803513cc4f200d44eb13a80350e7c39e00d43ab0ea8035136c4da00d44e7139803513bc4ee00d44e31388035063c18e00d44df1378035133c4ce00d44d71358035134c4d2) (packedGroup 6 0x10ac2ca4e944130b29255101c2ca4e543e30b298dd0f3c2ca66643cb0b299a50f0c2ca5be43a30b298cd0e1c2ca66a436b0b299210d6c2ca57f434b0b299b50d0c2ca66f432f0b28f3d0c9c2ca66c43230b299d50c4c2ca67042ff0b299d90b8c2ca5ec42db0b297bd0b4c2ca64b42bb0b297990acc2ca64742ab0b293510a7c2ca3cc429b0b28f350a5c2ca3ce428b0b297090a1c2ca5c042730b296fd096c2ca5b5421b0b2970d07bc2ca1c241df0b287a9073c2ca63641b70b299d106bc2ca672418b0b299b905ec2ca64c40d30b280d105dc40615840530b28051046d45214140ff0af84f62e98ce501fc6f20e684760f3864212e831101bcca2773404b1d7832d00fc2ca042807e00f99f681c806e03f935a650804a11b96d903fc2ca01f99f6042823a00881ee00fa2b681c80fe385804a696917a42b83f20f0925e6d18c5e04082e103fc07e67d810a00fa0724f480fe06d971d03fc2ca00f807e67da072008961e4f4810a8ad833e0bb845267c8176533407f04680fe01f971105dcac216f40ff4ed80fd04dc96a1c4a0ce8cf411b0468ae609c411b67e834a00f40ff11b810901fc1ee34b806e00f8ebe64da45a03885de062810900fc03e01bc63e042403f0b2806e00f80fe3cb811a3a1807d046c2ca01b803e3cb80fe04d823a046950904dc03e03f8ae604d9a0a5c8806667b41370b2803e01b8f2e046d71207b80fa05d9dd500fc2ca01b80fe1a181ee298803e046817a06b81ce273891a07793c64f2993e5c699ea30d874204d9b924548e22387849e21741df298817a06b81ce51981ee537886253e41cf2b981ee073833e67c971234194560bc85bd06bc2ca00881ee09695e258287421ab99f2266944905ec23a042411b0b2806e03f8686046807f03fa58a01b82660b291c601f8685046e58a046884208681f900fd94603f806e05e803e639417b4f690d25c8811a542403f0b286c60a68e3207b876200896224f69a0629886862b68632052843a00f817a5c8a1120bb8fb667c9186213951228f8cfe2ac9c1505ece320c0811a07781ad03fda0207b80fe1d0993505dc1ee682874265040ff0b280fe01bc1760b281ee039806e3cc9a0a2a8994105dc1ee03999f664d93ba4ec9a022b48246916961244a971104fc79a247813e05e86c66d38176140418b680818a1f742830df835909cc1ee01b99fd096c2ca039842907fc31663f41ef0b2998905ece321e6a10a1b1813e130817a15441cf2668b0504de3b61de832101fc1f2273406f073806e4db94fe5c4406f67d81fe5198bbe54282ca390806e34b8f3a07f946607b876e77a81ce84d826a3faa0be1ea93662b08d7e28588fe93a406f67d806e5428bbe04d406f07f9712073800601f81fe67d876e200a4c63858a4a3faa0be0c2827201ba4de8af8dd63938bf20b2a0be8af8e0a0c2830609a82b23fa806e00f9b1e0b6859609687b20a287aa15b8dfa1868386015854d09cc6c2531425b0c68d7d07fe1c607341ef34b99f667c89d610c41cf04282ca01281ce483846e55241cf67d9bde040a58a5c4413707399f6292828264d82724ed876204d81ed073c07e5c6807e8bd950101fc1ce390829e01f41cf07f81ce390828654241ff39081fd01fc28609699f607f828201f972107fc2ca0a1825a67d8bbe931876e01f8f3269598e501fc1fe969a1ca01f830e6b6843e187869d0a1c25a8bd82ca0129711096c63e54141370a68f4e3fa826a04d413f17a86c61e6813e21685a2130842106bc1ae27341cf073825a5c582830d787621da96da0c596b9096c1ce67d81ce096827358493ba4ec8e163e7824617b836a64d87566388356842425b41499f507bd8e264d869a83741cf5c482ca3908ebe0398f2e3a18109014c0523cb41b71048931059c28229386962f8408b1018e7900bc17200b405721483e100dcb7680590e24398fe23ef9a8600090a900bc4b613d402b12d9f7d009d64e5d3a11265b401b00d99060b2978a00d859e006870a009802e1a3805600a8342401402b0b298d61a39b8a00a98b5015c68e7e6a32e63f899a63d82ca7e7805663185763a4876e34183e5015c2760bf402f577802e5749f9e08e9f9a8cb95c257198fe2668c0a3a48ca20aa95c900bc2ca57795be1a3805656e802b0408029009c59e57382ca00d8026022802e5ad80e65b1402f0b2859e006870a48e88464cf802d022c08a5b0411b104a32d022c46e210933e07b81f9009c01a00d80265e2402f5a081ce1658296157858a06f89c20b48331009c2ca293868e00998fe5b088421f78af242e90ca854905a00b934a63781b615d944500bc11a15d87d21f3802e1d0875606d845e4c54027293868e00988421f78af242ea1522119682040802e170825609881e60ae808a00f411b0b296824c7802e09584220ae808b09ca0e1009c68e5b4810200996b200ac6561888f41009c2ca2b496b61d08259006c2ca634801a022859e00d978a5b098fa64195ce2b486aa0d089fd006c08a))) (q (q (packedGroup 6 0x9cd621d686960ab87ce4139fc600940070fc8005042c226042422308c8109040c10204240f703d810903bc0ee04240df0378109035c0d6042421f26c8109085c98a042420f2668109080c20204241ff0838109075c21e04241cb085810903cc0f204241bb0758109036c0da04241b70728109067c1ba0424027009831101fc16201f41671d98165014c0520a7418b215882d04fc856316403f222803d041c88e00f410326a803d03dc99200f40ef03d803d037c10600f40d7037803d00cca6a00f40131de85d5001c0ee68d80060048a4e6ba90b2832818a00c927a4a0824669881fe5ba4033062800668d80320404013001803268d80d604f975e00488720d7413f68d81032ef9a3d035c03268d85a606d80121e1400700c800668d832269497629319bde0b940335d19a3604e964600c8e4a63f403304e964668d800604f845669091d2659400706280d6001819e5d1810268d8f0608898fe08b8031088c316035410300196465d18e4a16e40d75d18006591819e04281020cf8ae60a58e02659804a03589520888251067c33e0938006591a146115974636885f6095859a067424f04297460978e0268f423f00f89be042423b268803d08dc59e042422b08a810908bd8fe59186961a981b5088ced2804420b22b855107bc6be2c941ab0f181620e68146119840a0df414712e810d046c4f6182873d044d1b273a40377629e0277e9d7600d9d59043c05613d40b72f6837a13d85063208b8e0a040b377f9e0234e9d89025c39a006408b108840101dc8b200f4057040810900ac5062e78509006c3320b78072079826209a801a08f866d006c10a00a80760cc82de01c80ae02581e60dc822e0ca83fe015801a0cb8b26022898a02d84bd022c32a00a809602b8056006832e01d82de0cc807207983fe02c822e228823a0378f8e09a8aba034854a0c389ca04484de15681de2c78e3a14e401b01582de0cc8072079832a0ff80b208b802a01d808a043862e185901e1078019043c0762c982de0cc807207983fe03780b20c3826a02b809614189b6142898a1f282ce0d1408b01580ae0258299015c2de0cc8072079832a0ff80b20c3822e00a807605180560468d9e18b86167f5845e006812206a40570cc807608b8146043832a0b7807207983fe07b85061318d7232084ca0158089051c1460b7833200a826a01d80c602b809609582222c9845224a8209088c09602b829d082c46e09c825e16181ad07bc33201d9b0a079862e1858e7a9068c1a0a440b70cb8b2611482ca328849e22880b202d80de08e803e27283ae302894e9829f1d00ac3320b78072079837200a8555076c22e04240770cc862213d82de01c826201d81ee18a820a04282de0cc8072098862213d807614180ae02581da08b420b7509d2a04280de7589cca2d98b862e2882e7c241ef0cc862213d81e612d8421071c1c604241db364829906fc53e13d417708d8109043c2be13d8d9236288a902bc32a0c1810e0ea812a025a5a60cc810e185832a07983aa0ff80b22b1862e3b78ee60c6862202b820a02a84de962817506addae1439d6905dc1de156410f025832a0c1830a96281e60dc833214184f6189854e32085aa18c842209a812a02c80aa02d810a08b80de0d489ca4498542349838a13f829614c8dfa27e87b2043833904ac1e606f8109047c222042409707b832a11285060b78022079833201c83fe02a824e076844e02c84f6320831e402809692c898e297844634a81761178569025c3720ca81e60cc82de01c83fe008811e533803e112850602a824e11381da1428b9e2d984f6320900a0c780b2025830e9628ae60cf8d2a15a81de04aa09e158844504acafe04a8c0a06a412b11a9d620e38fba7ff812a99c9d4504adcaa04a9d2d11add36752812a797423b0438b2612741db00888f6076823a047444f008a3a2271811d07bc0220b7832a079833201c83fe02a81ee093c22e2c18a5e04741ef81c832a11286260cc82de07980720ff80b21418aba0c38ac600888a207b8ed618a861e827810e093845e1ec82e107bcada3b78afe22e844e07b8636372902d0b7c32a0c281e60cc8016108403b0b78109005c32a0c181e60058039112c55e0cc832a18b83ae18881e60ea83fe0c38616008a58a2b980b202a844a2988a5e093846a047823a08b89c62bf8c5a85684fa137833e077812225f44fb0afa60a2c7444b0ca833218b83ae07983aa0ff8aba2b6837282788ba2c1810a53389c613e8b1e0af8c7a11244fb137a2be12e84fa111455f0ea832a079830600ec03a042446b298824e11a455321a803d153c2661648505142c50615e84f5140e0da8cf44c3297803d0e0c54614b84f50b2c2ca0e042130b282110d1c2ca0d1420b0b282090d8c2ca0d8433b0b28339008c2ca008446b0b2846912fc2ca183449f0b2895511bc2ca25241230b281210b3c2ca0b3445f0b288f9115c2ca20744530b287d910fc2ca1fc443b0b286850a9c2ca0a944330b29131) (packedGroup 6 0x20a808e0cc405b0368175014cd9a099839a0248bb2006869213a818a040a40d013c09613d40430d5802500dc19a026400b0668056079817607680aa13c400378280420189d76002809a01380023ee8fe20149db200da3d6148805678083323f4820674e40370149db200283ee00d8e7204f80f20a540530008fba3f8800a02680420189d5a75d83f675b8522780851e3f49d39000c06275680020789ded013c00a02683ee00d8062756800277b806a738807e0fe842675b9db22f68e72363a04677f9e0602183e9002c0360109d76772800a1d5871600982f610e8299002c04e7629dde002852a780400b0189d5a0009dee01083663ee9d76002851a75b404f018804215c810d00dc062756800277b8b8a0109d7634b85960269d8a06982ea0139e0a35b9e0200d86663908051013c06201085960698d8678240030188042000804e069890213d404f00082660138ff23de80022338062756804275d887a749404f000804275d9dca0138902749812e12a84a231c87160359e01013c07a77f400300080420189d5a97b9ce2013805a0699dfe2df8396021cfba3f8807b0109d767729b5a43581321c59d3a1499ddd016c00297b9ce201080627569d7601684ee74980b274e851e75b809e14b9e01016c0420188059000c0420188002069805b2c684f5000c0627569dfa2dd804275d9dca16580020749d262e8812e01680860e58fba3f18fe241080c21c59dde01e80b21499d39030c4ae1d48c623af8ce5021c0620109dfa165800602182c608a829a782400377e85960018086010806278280020b1822a0a6400316584ee77f800677e8d32780946a01080627569d767728baa7818ec214a9dde1c5875240f90367f28fe20fa800231b40870189d5a2dd9dca3028c02030808613b9dfe099882a2ea9e063b0868a80940c301080627569d760749d262e8a6323f28f7a03088ce21f40c30109d7604b882a023a00a753406301884e603040d714a9ddd030c042772833218580d6028e5a6009407f77e9ce20829ded018c39a05e40430108062028800616581da05d817a151807d018c19a0109d5a7499dca0269d8a076817606f817a0e08536777a6427809d6e1ed8fba3ef8bc67ff8ffa018857e76c8d426c340b30688109028c04213384de762817677f817a11e81c501fc4de11e807d010c1ee762809a1389dfe1369d5a03080422fa8fbe3fe80a215180b207240c307b9d8a13884da02680a20d5854614d853e1299e0202c9d6e7778bc603e80c2191812107bc512028c4d274e809a762822205e84da1389d5a77f88223ee8fbe7ff8ffa07b9d6e0289caa52583ba7809dfa1219db2194854277741ef772845a1189db277e81c610d41cb026835603e857d071cd520f440fb00981a60269dca7569dfe1ed87422df9dde2088fce43d8caa319854278040f31308b05035dd761c69da102cc0b21729d963549e19029c316009409b0fb817901fc09a36c8005009c156009826607180da05881e613c4027015807e65882161f78332095802616180c6071407f01f9f9a8cba07208781fe03c80da07281d60ca81fa0ff407f0fc80a6001807e65880fa0b482160968c9e0488596035817b0158019035c21632787560aa83a5029c07e65880d603e817a0b48e160858a5a34b82960fc825a09d8c9e0f682a66db812210f874e6ec8ace40f90b23768f4a42682ba02983c675c407f03e82d22b983f2015825a0cc8372019807e0ac40fb03e996265a80560ca82f203b83f20858a965b840fb08583f265a9bde5b840e706680560e6864e00b8225035c3f2035836a65a99622ef96e1035c36a03580e600140d73af8d2e11182160da80d603e98be015819a07b801903ec3f203e96e108ac4c208e8b05050c0ce050897a30290ba41ba15227c84b103bc4c203b421708d95e9080c05614141ff07f819a015811d07fca622c181fe08082dd071c05604ac33209b82620668129005c19a005419f06680ad065c596001416b0dd87ce27b9115055c056066801902dc1620e697fa02d8639035c69600987660358156059c2560158331055c15683582f20158329055ca4229580ef08f8b05035c01e658408b10880da914407f0878b06243890a13085e20238189007c01e39280270fc96e1007c0560098a4e1d680061a5827a01f801e20d82c215c857685490ba8cf81420fc896a079816603780d603b96760558089059c95208a81ba059407f00980060318e4a0fc807e059a33e42ca0ca1c49735059c3f206681e6254896a25d822a5c9819e07185921088196100407f06680c606e822a254816a8cf40271d68d6200186960158026007a12e059824201280c6095857215d895225a822a06e9a3201f97dd009c00635880560fc928e00985765a2847612d8216089c0f20368089085c00635880560fc802615c8a4e15d968a0e685061d68646085973200a850a2d3a5b2106902e42c83b61bc90160a89765085cd6201583f2001821604d973d085c21606e8229)) (q (packedGroup 6 0x89649005c0560ca804e06681be00680160ff83aa0e7814604c8039013c04e00b8061013c19a01b8056013406f01b84de136814101bc20232084e204c801a03784e200e400301b8001007c01e00040ab05a8001028c502000404b0128001027c136000409b1718001025c3e600040930858001023d57a00040870388001020c4320264067019809901fdb7a0004077696800101cc1ee026405b1aa8001011c6b20004043065800100cc75e000402f0258099009c09202640131d88001003c1b651c400b03a8099001c0da01c83dd000c0563fa835a0fc809a00382ae0008e420028006076821a0d88ace00b400b0118099000c04203b8042000800e0ab8012002821a0c9836208f80560278025002c09a00283c20878285002c09a2b5800e023800a254805a0188031016c00e0e1a45a392805602780260e840330268e922b580be00c88be060823a2fc907e45488e63b18812375844201d40430268a56000800e0d08042086842a0c9827608981ee08283e24249096384906e45f81ea08a82da02886da063817203540430268a5602f8ad63a4827209d83ca02688be20e81ee082811642389f6056909e0bc8329000c272000803f03d8009004c09a00182fd000c0420268096003808e01880026db80566c2833274a803e77d811223888de2369e22004810e0418b8e027812e05e80aa046861605881c5010c00e083813d003c00e01080569628059017c20e000405b0268342011c43209c4043026800e0528042076840606b8302962836e063875605f81a207c81fe0e14043015809a2b3a58a028a45a09c400f0aba0720fc8042003809a10184121de8481003ce020fc82ae01080560caa2be16a833208485fe0c1814a18c804637e86c607d800e06740470268ea211781226d49dda74888de23682d609c404381c814a02880c2053818e061815603e826217f84ee0e29a72119805900dcea208c402b0958109009c19a010808605d80fd003c1aa01f40073af829e0019dbe00d80260038ebe0fc975608d824208b86961aa990e5fc81620e6802a0624037009800e1ac80660fc80563fa9555009c026003c00e00d8ad6916400f0018ebe0a7800e01780be3af9dbe78880460d681021a986b6122818a0b840470408e4604a826a011405f003805e02981cd017c036024828d003c0361db80ea42d908242ca0ca0248ad602f821e40c92368d08b920498a9a0be8e2236f81e623988ea1ff805e2e0815e3dd8f6e33e8f7e00381b100dc3f22b5809200d87c642da09a02081fa09c4083015809e00d8ebe010819a03f901205d40370248ebe2b583f208d828a5578222010819a2938056027814203f8e92184810e2cb81a65b340073af800600d808207683420248ad609c80f2029848903cdc321f140373af80062b583420d280921f18a4a42e90ae00d86ee1b082e2081848900dcebe00183f207086be00d82e102cc12201f9de9009c3f2076400702380263a5874200181fa088915245aa0ca41680b205b81d27b740b3023868e1b186be04a9eea1d88ef607887c1009c056027819a01081be05080f2009810e02c403b141803a13d402b0158029050c47e0064063000805607581de0188019014c0560284007014800501ac06a001411b046800501bc142001401f007800500ac00601b8029071c00601b81c503fc06e03f800504dc13600141bf001806e06f41830608005045c116001424701b824903ac0ea001424301b87e908fc2ee001423b1e2800508cc93a001422f218800507ac1ea001422b10b8005089d572001413f04f8005088c65e001421f20c8005085c712001421301b9add04cc06e04c800504ac00601b8129082c5ce001420731f8005043c00601b810d041c06e0418005040c06e040800507fd53e00141fb45b800507be1be00141e73408005078cd42001419715d8005032cd0600140bf3288005026c06e032409725c8005024c976001408f024800501ec08e001405b026833900be45a029400706581de0158332025800600b8421001c196141801a01680da001807a02f811d025c0560658095076c1da0a141df01581e5076c06e0f3806606b41d30fc807d072c3f2048411b34b834d007c70e34b801d009c11a009402b34b8029071cd2e14240ff34b80fd020c08200941c31c3821106fcd2e07e41a71038025062c51600941870618025053c14e009417b09f802505dc9de00941231c3812105bc70e1264157123802504fcd2e10e413334b900904bc16e009412b34b952d043cd2e0c7410b3d08025041cd2e2d3410334b945d03ee22600940f311c8025035c41600940c3872802502cc3b200940ab0e48025001cd8a001409f0c38025024cd2e0a6408f34b8295021c79a009407f1c381dd01bc266066801a07980620998129018c0da13c403b135803a01e40531d0806d00fc0620418052015803e055816200e84f500fc052018810600f8056066807b124801901ad5825f682ee59f4063066805601481c21418ba2) (packedGroup 4 0xfc8002005801a01480ee81c802e0018082017823e68b4007006800203b805200180460048035001c016000a0725d2400300180020fc800a0148ea2003801e43480225e2401f00680025b1967e0108099002c01a015800a29390ba8548026007802a0234027014800600081ca009978a003c6f2005816207780560348e02125839a064858213d85aa17f8ed202e8152022400701e83f200080b201440030fc823602980060088002003806a05881de03940230068276008400f00680a6001a3b63ed918600c80020ef940e0034007006800202980123a8800659f8042016803a5ce803e03380a900ec01a000800659f805a01080a63a880120328095001c0a6000805649c80065ce809245f909601c8039001c16206e800500ec0de005816237e858218e83d60e240270068026010805a0284003059801a00290ba85490b28328026029804a293805602780760048ea25cd974a7dd803e0ad800203180b659e400f015814a0cc83720038421008c042016807d006c3f20068236554401b00680260218051001c016015832a2ab8aba0dc9b0a0cc81de02b8006047401b00696420cd813a091401b005a0722b98066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s12925 : Store4 := (N (N (N (N (L 69253 11687544482993220 198961 8878989144779800) (L 9857679021583368 59093705 26222862400 16515803963432) (L 15183667753 33483510441 16518487007296 17072526508090) (L 25952604825 65400563 13768360759350 25952604825)) (N (L 43848327 13040393801 212301 8741137873420312) (L 84643 47270115408 45172254 17341780916278) (L 32397157009 34019333805 15420862808142 31711090696) (L 8471211551 64123 17068237844544 8471211551)) (N (L 5921439234722948 32405562057 201071 30109909022) (L 5513169417 120483 26216526888 17069318926408) (L 25684176551 16524813913294 15413601681432 27963465776) (L 34410429616 34560406241 17074680295536 34410429616)) (N (L 38084233 126681 213919 14183076237342) (L 8175442375035016 62771943 25812566074 8880230121902134) (L 50688695 34022484723 12529531120680 8174890991509540) (L 14112033289 207763 7892864646271000 14112033289))) (N (N (L 26080775300 62233285 214327 16513104901144) (L 29039342230 56988313 33328799864 7893828866436136) (L 50684589 8741766846058664 17343530989632 8739493974675520) (L 11056284949313066 13237654830239832 17066895667254 11056284949313066)) (N (L 9808654857 15192072781 218447 8883524630278168) (L 10280713976038404 59093200 51147806 33331146810) (L 32528492194 34019318445 16522790363232 8174062599686152) (L 50691767 13378667733375068 15420044132424 50691767)) (N (L 7048439728771716 8458639374389392 207221 15417615608862) (L 14103629321 30724709 26222876736 17345002141774) (L 8668436978558118 12955628752379952 22586347550 31723673656) (L 102083 34560393921 23125310488 102083)) (N (L 37049607172 33074285718 210303 17344184225822) (L 31452124834 16267921993 27431573562 8741141899952182) (L 25952612009 66450165 16515260801064 8319482677219408) (L 28104298121 214297 23125324824 28104298121))) (N (N (L 51712645 11759150178274318 203069 7191376222523416) (L 38402539030 63051 26217623576 15415736562728) (L 63267497 29152811 16519547359299 8458294947518536) (L 42445339194 13237654558650424 27418204218 42445339194)) (N (L 22722974343 30253883081 215393 13766462820382) (L 10351220159693830 118501 27700010014 14182027140160) (L 32797451428 122479 11565310955544 17620139024392) (L 11263474171670576 67238636 15420581003340 11263474171670576)) (N (L 105105 125144 214393 26862449694) (L 14105727497 62245573 24470385718 17349565544560) (L 8739122713 34557252305 25807585310 31193092176) (L 53840517 34557248193 15413589064728 53840517)) (N (L 14433815 25473561 217471 17350626701342) (L 16241464267940 16267907625 32263430202 8883528656810038) (L 33468804777 66448101 26888708168 33468804777) (L 29180138121 215327 15416288133144 29180138121))) (N (N (L 10228231 107089 222127 8458288505067544) (L 18979 115297 15415080173592 8881877510307880) (L 25950509737 121453 15420594372684 8882981316911176) (L 17071675 9024343486083256 33860679738 17071675)) (N (L 22722974341 30253882057 221537 25814925342) (L 60640903 120551 33337176094 17343123093568) (L 93751 12885191691914318 13214578409496 27960320036) (L 34544644785 51303214142 17070116892750 34544644785)) (N (L 73231 45591 199555 33317483550) (L 31321313929 29151847 14182432414774 16517131433014) (L 8739115545 30729779 32250060830 67230830) (L 52792967 17694791418048 11842338443288 52792967)) (N (L 78361 115417 51191838 13767024873512) (L 13080367549582 32407670441 14044996081728 16519547359290) (L 65372857 31780407 32257417328 65372857) (L 8177645701663880 197927 7049401782529048 8177645701663880)))) (N (N (N (L 83589 11688645606021706 201009 13764315345944) (L 24870465161 65389273 26894737480 17065559781416) (L 20905770115624 32407655081 16518897262656 17347405463610) (L 33470902937 65400551 14043238668342 33470902937)) (N (L 52236935 15192072783 218445 8881875362824216) (L 85667 47270113360 51206174 25814925370) (L 91699 34020383461 17070130262094 67178504) (L 16545335 32831035 17343115753536 16545335)) (N (L 7047339141565572 30253879953 216433 32257400862) (L 14103629349 124611 45172282 17344196835400) (L 33201943223 123505 16513113317400 67199024) (L 34410426544 34560406209 17349558204528 34410426544)) (N (L 54862473 111255 217469 15420031537182) (L 87595 64868007 26222821434 8458292531599414) (L 48590505 66448115 22586356776 8174891259944998) (L 5912387943877872708 220075 8455814603886616 5912387943877872708))) (N (N (L 5509637 106063 219447 17062862812184) (L 14868143221896 65385113 33337188472 8456778824051752) (L 63267501 8742248285573288 14045667956808 8458293873776704) (L 11056284949046314 13237654830239800 17341773576246 11056284949046314)) (N (L 20573393543 15192072777 214359 23129509918) (L 45437605 67224280 26886311966 33868019770) (L 64317093 8882986311862476 17072546181216 6203875186985992) (L 50429622 13378667733366844 16519555768392 50429622)) (N (L 11279883 8459670569193616 203659 16517131430942) (L 6587435529 27576901 26894751816 16522784333920) (L 8668024526163094 34557255377 45162526 67203128) (L 100933 34559353569 12527360031768 100933)) (N (L 77335 111193 211867 16522768597022) (L 62216875 16270021193 27700010042 8881879389356086) (L 25952611993 66450165 17339894528040 17623379136592) (L 31327621829 218393 13217264861208 31327621829))) (N (N (L 84613 31998451398 211265 8739488605966360) (L 38402539022 25475661 26212332568 16515252384808) (L 50684561 62773995 17069316567112 8739769926326344) (L 97855 34559341241 30102569018 97855)) (N (L 27017941639 28105872017 217441 15415736553502) (L 48059047 120549 30115938334 15418977730624) (L 64057522 29679183 23125368856 67181582) (L 21998972991544 66447596 16520092639308 21998972991544)) (N (L 88709 125124 215971 27400369182) (L 24874667657 62245541 26220196918 17350639286392) (L 16257413687 34557252273 26881331230 67215440) (L 8036082504795268 17694793523424 16513104886808 8036082504795268)) (N (L 40185479 31765065 219519 12530074283048) (L 50160299 6489413298765219880 33337176122 15418957791290) (L 33468804761 129781 27425579084 33468804761) (L 8177645701663940 218399 17065555587096 8177645701663940))) (N (N (L 10231303 10892384841 211273 8880500973279256) (L 20003 24202299093072 15419375140888 8882977021943848) (L 32397157037 16806894157 16520106008652 8883531072729160) (L 8740695583 8777846451450040 13769702936640 8740695583)) (N (L 22722978441 32405562061 200035 26888671262) (L 8104935117636742 118467 33874049054 14045661927496) (L 5588619561984091158 63299307 13764334227480 67193894) (L 25953923248 51303210046 16522776993888 25953923248)) (N (L 38084231 60999 201607 33855403038) (L 6486041818646664 27577927 16517144830006 17066889344054) (L 16257413673 64349875 33323806750 6203878945082404) (L 54365831 17694254547136 11565288411160 54365831)) (N (L 3361483273 111305 51206288 14041902782504) (L 16378902432910 33483510501 14182435036224 17069305270330) (L 48583321 61043 33331159160 48583321) (L 20748875 200999 7190139271932952 20748875)))) (N (N (N (L 99973 11688645606021700 199987 14039194301464) (L 24736246920 59093657 27431608396 17340437690408) (L 40831574568 8742248285587656 17068653080640 17349552955450) (L 8738943295639704 65400503 15417628213302 8738943295639704)) (N (L 6977933276680327 13040392777 210255 8742237385056280) (L 87715 34553049809 24470383646 26888671290) (L 10774259677545490 34020383405 17345008171086 5851894024521736) (L 16545311 63035 14045654587464 16545311)) (N (L 7048438653193348 32401363601 218023 33331146782) (L 6587436553 8530729332999330 51206202 15420588343372) (L 33200369319 15195755057 17062869135384 25549634616) (L 99907 34560402145 17350631946360 99907)) (N (L 14317311564936 102039 219517 16519547359262) (L 20492642436106 60657319 26894700602 8880504999811126) (L 48590489 125683 13216725893160 34409577532) (L 5911824443228325896 206101 8878027072098328 5911824443228325896))) (N (N (L 9710085 11759150178276422 210235 17337741767704) (L 29039342216 47699 33874059388 8878991292263464) (L 50684585 8742248285049000 15420057501768 8459668263321664) (L 16794286651 13237654830231608 25807585338 16794286651)) (N (L 22720877191 28105874121 211297 12529507520542) (L 8033879178167428 67224272 26894700574 13769710276672) (L 64320165 8882986311850156 17350645315704 8174200038640648) (L 98881 13378667731269692 17069311586376 98881)) (N (L 74373 64073924 211321 17066889341982) (L 14105727525 62247653 33868039804 17072540151904) (L 8668436978551958 34557254377 24465402910 131132) (L 53842629 34559353537 20416314392 53842629)) (N (L 8139287 25473609 213375 17072526508062) (L 62218925 16270021161 30107549754 8742241411588150) (L 33470902967 127733 45162554 17623922301032) (L 28104297097 210207 13767020679192 28104297097))) (N (N (L 100997 27971652750 215361 8880226095370264) (L 19662099983374 32817757 14044985595928 17339889251368) (L 63275697 62248619 17069324955720 8739907365280840) (L 8740697655 33481405113 32250060858 8740697655)) (N (L 20573393541 30253883025 218465 24472742942) (L 24606232199 124645 32255041566 16518489366592) (L 64054436 29152847 12527383637016 54566932) (L 21998972989488 34426185964 17069848457292 21998972989488)) (N (L 105133 45639 219513 30089966622) (L 24874666633 64342725 14044993460278 13768341877814) (L 16255315497 34557239985 27418204190 67227752) (L 20746823 17694793523392 17062862797848 20746823)) (N (L 48050839 23368217 221567 23129519144) (L 50160271 6489131342348980264 33874049082 16518473613370) (L 50688681 125669 27694014542 50688681) (L 7614145052117128 220447 17340433496088 7614145052117128))) (N (N (L 37556871 13040393805 214345 8458425944022040) (L 22051 24202299093072 16518886776856 24472745014) (L 32397157033 16805841485 17069861826636 131155) (L 17071671 9024343482937528 14044580845632 17071671)) (N (L 27017945737 30253882001 201065 27425544222) (L 86569 124651 23129572904 14183100881992) (L 5588619149531696150 63299303 14039212136472 67195946) (L 17618139967664 51302161470 17072532811872 17618139967664)) (N (L 54338191 60951 211325 13769684058142) (L 8175442375036068 27577895 16518894641206 17341768299574) (L 16257413657 125557 33860679710 8174203796737060) (L 102985 9059734283993280 7048439709847576 102985)) (N (L 7656974857 127705 51191866 14179341737000) (L 16380783053966 32407669417 15418975371328 17344184225850) (L 65368745 61031 33868030076 65368745) (L 105037 202023 7893826718952472 105037)))) (N (N (N (L 99975 54893253 210231 15413589079064) (L 29031214216 65385161 30115962976 12529508576296) (L 46488233 8742248285587624 17343120734272 7895069038252096) (L 11056284949313074 127609 16517139849270 11056284949313074)) (N (L 70153 15187876425 216399 8882974874460184) (L 91811 34418831568 26220194846 30109909050) (L 63794867 34019330733 16522781974624 6203737748031496) (L 16543263 129661 14183093541960 16543263)) (N (L 7048439728771718 32405562001 200053 33868019742) (L 14105727527 28627557 25814976064 17069855797324) (L 6697699689188502 15194169905 17337747044376 27965562936) (L 101059 34560402113 11565283687448 101059)) (N (L 13380115 126615 221565 17069305270302) (L 61692587 119401 27423184954 8459666921144374) (L 65368759 34022484709 14041359620136 17620154753092) (L 5912387943877872648 211225 12530070088728 5912387943877872648))) (N (N (L 70277 11759150178276366 212283 7894513913724952) (L 38394407950 63069 26212318232 13766462829608) (L 46486161 29153899 16519547359267 8742242753765440) (L 42429610554 13237654827085880 26881331258 42429610554)) (N (L 27015844487 30253883085 213345 22563803166) (L 85543 6381115388755739682 27431573534 14044588185664) (L 48325796 8882986310277292 20438858776 8174887233413128) (L 8740172337 67238644 17344189495368 8740172337)) (N (L 88721 110788 213369 17341768297502) (L 14103628297 64346853 33874073724 17347418060896) (L 94777 34557254353 37778462 67206206) (L 52791941 34559345345 13764315331608 52791941)) (N (L 14430743 31769177 215423 17347405463582) (L 62216869 15194165801 30115938362 8882978900992054) (L 24878338713 66448101 25814966336 24878338713) (L 31329723081 213279 14041898588184 31329723081))) (N (N (L 51726981 31998184590 220481 7895338547451928) (L 19662099983374 32815693 14182424550424 8458290652551208) (L 63267473 62772907 17344194476104 8742243827507272) (L 8740697631 9024343486091448 33323806778 8740697631)) (N (L 22720877189 32401366673 220075 45118494) (L 48057991 117443 32263430174 17068245184576) (L 64057508 29150799 20438873112 61921300) (L 34544647865 51303214190 17344726366284 34544647865)) (N (L 27425579140 61017 221561 32241644574) (L 24876765833 60132005 14180682603574 15417615610934) (L 16255315481 9023792653377712 30102568990 67229804) (L 54366919 17694793515200 17337741753368 54366919)) (N (L 48049799 31765017 51147811 13217269055528) (L 62750385 33483510503 13770118172736 15420031537210) (L 50688665 62071 30109933664 50688665) (L 8177644761352328 199973 12527361092632 8177644761352328))) (N (N (L 39654023 15187877453 211277 8459662894612504) (L 26147 47270115416 17343520503832 15417635553334) (L 32392958609 34020383467 17344739735628 27952979976) (L 17071647 9024343214502072 15418970390592 17071647)) (N (L 27022140041 32401365649 202089 27693980702) (L 6587436581 120515 26217631784 16519563108424) (L 5588619561984085014 63299279 14176651090968 24742228016) (L 34410429624 34560406257 17347410720864 34410429624)) (N (L 54337159 12041175985327126 212349 16518473613342) (L 8175442375036040 29150759 17341778556982 8457467897872438) (L 16255308313 25580319073380 23129563176 6697147352768548) (L 14114132551 203659 7189177199251480 14114132551)) (N (L 9857679021583380 111257 25812607040 15416292327464) (L 90673 33483510473 15419385626688 16522768597050) (L 65368729 60983 24465404982 65368729) (L 5984586550283113540 199979 8456776676568088 5984586550283113540)))))
set_option maxRecDepth 524288 in
private def p12925 : Prog := (q (q (q (packedGroup 6 0x1f1cade0b3861635687c61588d6e35a85da20d854a3a8844e3dac0a235748370b38d6a20d8bd51f1c5061f18bd60b38d6a2b7850620dc55210c8f2e185846a3578d5a35884ea01485de20d43f30fc86db13e86d93a4c6661dd488b15986363a4486f111888a02e8d611b6c6da128486b1df86d61d743f33598bd60b38d6e3dc8d7214a8f6a14a82be13884f61da853e0fc886a35a886e17688aa1c847d322c87190fcc4f614a82be138898e264853e21a886221b88a622a87d2127876a1c8871a0e785ce12e81020138ade12283f20ec80113dccd6e2f582ce3dd8f723564f7713d8abd3dcc6ee3d680da31c476b1ae84a11b8c6ee1c7464719186e21da48370ea83f60f3c6660f38836106447311c85513dbc8ca211c86e2114f6b3568c5722f886a218886e22988aa1f48c553d9c3961ae8499315c4ee0af80521788c553d8c2aa1bc8719133c0da1334f5f0e5849d3d6c4ee0af8052178859b040859a1c74f570b28f053d4c0da0484bb31108bb13d3c6d61cc47f31fc83693d2c5e21c7483b22988393d1c6463d14c5731581013d1c63e1624f431c7889a234c8d623487713ccc8021c74f0f1c286d63c34f2b1d283461bf87713bdcef612c84ae1314f27137874a0d28ef53bec2aa341c6f21c74ceb13f8abd20dc84a20d4c5712e871d2ecc3aa0f347db1f688d6226871d1f9c4fa1f9488b11484561118d5e35683ae35847370cf86ee0ad80da13b87363be48870d38151212c8d6212482722288851fec6e21d947e71b484a11cdc8d6209889a1f3836a1c781a204044cf1d186ee13343670cb80da0d987fa22444cf0d284c50a4c52a1d087350a3c28e13382910b3cc5633a82ce34187e62ec8f230368f1f1bb8f1b0d2874a131c4c60484f0703a84fe0444abf1b984a125fc31a0d9497b1428f051f9c7e625e897e0b2810a01a8abd3c1c0ea0b281113bcc1221fe8369342c6ee1d28771339c7a21a8406b01a805701580111f9c7e6315481f230881d203c8d620347e7339834e0548cea1f9874a3cc48b33ba889920cc33620c8f19153c482140854d20cc7da0c688b120bc83220b4d03238884f222884d33fc6e61d74cf70d38f2933cc2ee0424cef1bc874a0d187371dc86a73bb853d1a8c48e15645371e48555116c4e6175871d0b3c2ce33f879e33b8c560cf8f2614184590b3cf260b3878634287421b6852a3c7885a2358c5633a834a3bc439b136845614d42cf13e8c563d08bb203684e23c98cee0cf8f06339870a14c82ce1b687360e68d0a1ec874214a86a217f86a63c78cf2216886223588a61f688d220e812a1dc80b212d8abe17380ca028804e33d8f220f3439b3d08bb21388c563c98cee0cf877e3408cea1b6874a3bc8ef623585262168cf6151849a115839a33c4f433158cee0cf8f0633982ce1b34f270b386da3c98f413cfc3520df4f273158f3e1e78f2633f4f3f33b86da0b38e963cf8bb20a88f43339870a13e87313cfc2ce1b685161cc8f3b13381113cdc7423a24f2b1d08f293ccc86e2398e8921cc8be036887204887eb20c87e93cbc47a1544f270d38f050b3c2f20b3481322988111ffc8a61f447271ff81210b3ccee315833e0b387263c98cfe116c45a1544f273cb8f253bfcefe2094f2f0cf8f073c18f2b3a288e621b87e60544f071b6851e0548f063c742cf0b38cee3158cfb0cf85cb0d58e9d116cabe10c8796340846a185847a33e8cf233d85ca0ea83f611647f31fc88d13c9c2ce3394f23114844a34085fe33c4f073c187d9024c0920484f1f14f84d61284f1b03888913c5c04e0404f1321b88693c3c2ce1cc409319380fd023c0da2244003023800202447571d1831a1d54f0b14581113c1c8d62164f030368eff2358efb1f681213bdc53e21688d63bcc7da234888d1b3c5161b3479f141879d3bbc85a3bac8d62344ee71bf833a1dc4e8b1bf834e1dc48bf138853d22cc8d62098365225c8c222f48930cb81211e7c79e155488f10a8121201c50620146cf03a81111b0c6c21b3858921fc86e1f948071e08555200c86a21b88a91ffc3661fec7da1fcc8d620947ef0cd82a63a247d71d087551cfc4f6127462b0ae84ee04045cb1e587823408d0a19987421dd45c717285c613446230738589166c8aa21b87d5075c59a18341cb18a81d60744097188809607242071fb87f2081472f1cb84c21cf47f7225887d1f0c88e22d8879034c6be03487c222447f322d88051efc7be1fe47cb1fc88b2200429b03b829916bc7f622d87fd00bc38e00b85ae0e947c31f087c9202c7f622d8809197c4f6128465b13c8551159c65a159865d394c8d61f6403300c85ba058461b1bb871e0da88a22298829185c5021218551158c61a158861505fc18e05f8e51214c5061f1c79615544030fd8401116c666239841a1f1885110ac4ba1dc43af0eb845a10a464f1f688d61f341271d28126131c772046c7e621b88e5042c11a1318109190c64219385893b8c4ee0ab87193b7c336054c0e2048413304c8151) (packedGroup 6 0x12bc71612b872101dc0ea01d82de04548a30bd88a1397c0ae05586b709b825e1ad8251253c2020b3494b252894e0044067039806604346df1bb874a19986dd118c5021188551396c6ba395c4f21284bbb17685d62ee420b06382090aac6f20aa427b13b8279070c2ea07042fb13b82f908fc4ee08f4e4b1d08ee5351c4f212746131d283320f3460f1d0833e3bd441b11083aa10643eb0e3849d0f9c31a351407f0e3839215d856e13d807d060c57615b8612060860d01fc3e60fa807e18341971b98765061c38e39341831228e4905fc186060817e3ae819639643ef0e3839214483ed223c34a223412312e8121180c60206f4e4f13f849d392c38e0e4807a14483e9060c1863978ec20608ec5143c38e0e4850d350c5163c3423314583921c280ea13441c3055823207040ff0ae80fd23acd3a33d8d55219ceee3ca47eb14788711f2c7ea23a87751efc4ee22c82f919ecd421fd8d9d19dc67a19d85890a5c1660a541370d287bd00cc13600c45a7149898d009c02616941cf07388661f28145066c3f61d08199238c3520dd486715d817200445af1d785ae1d9462318881e1166c0da16640f71bf80f5213c52a26347cb003858916fc03616f47bf0d38afd1b4c3460d28c59189c2361e941631ef816116fc5be05845af19287b506ec2c606e409716b809513ec50a155420b00d85ba08287ca05844ab1428f2d126c2260dd41a31898655067c4fa1b48499066c446199819a1db84ae12d853a2198419066c8e2239884e3c4841a12a8539064c2420e04187061819a06381a23924187064819e0618e55064c19239345a716981593a3c1860638ebd0aac2aa3a04073200871d018c0720188011064c1923ad4e8313785da3cc853d39cca861148a7939bc52614e4d03149845214e47f703886f2137834e340876b1fd853d179c81a17940ff13b80fd179c76a1a843ff14b874218d84f219684320fd85e6236878a22583fe3d9875139ac0b60044e431d288d138fc6fe0a44d731bf827535bc0a60044d6b1948761359c64a1d84d631998779357c5d63aa4d5b11e8559351c6361d18759024c0da02448d323485391f4c7d21dc4d071c688032008539340c51e1314cef11d855931cc5021554bd71a888b322c8f292b7c3360388725235c8d614f473f0e7873d234c8d221645ff3c98bd1143c50e17f83e5264c8961f747f713a88590dec5ea1fd88210b4c2d208e8379263c34a1d28ef506ec16606e48d720086a109ec2be1768721057c8621ff885a20380de040804e09981be091815e09e40f703880f522bc84623940571fa88ad006c01a13f898e264802a23580562b7402b00a849d235c01a13f898e264888a04348c301888b7039810d148c63614883fd229c3aa21048a301d8109219c84e21941530d08151222c0e6004487b01081b91f1c34a3d446e300a83a5109c67e10946df1068d021db462f0b184a212786ea0e9802e00881c1120c4821408551148c5221d445e71d085d31bb86661db454b148876d13ace5222144871bb876d0fcce8a22c86a1006c01a2b743cf1bb87710bec2ae341423f03782ae04041af1bb829101bc5e61578879016c0ee004401b016801a10c8659016c01a10c83f2359805a08f80a2357844a10e8d5a358807e02e80c9016cd661f1801b0068bd606b847a121848e11a8d5e3568d6a35883f613a83aa0168d6e175806e01383cd01bc1ae01b80fb13c8abd01bcbd600681ae016806e1238d6a11e8d5e35c856618d8e6d01bc48e121846a358847a35783f6152806e03e82f9152c4f212784a21b7809a0e942fb35a8d5a13a8d5e35c856618d8eae1528d6a35c863635b8d5a175852e1b8889e1e28f5e0ff405b00681ae1238d6a11e8d5e2018d72159863639b81ae201801a123847a2f582fa01680fa031806d06bcc7235981ae0288d5e149862d087c6ee081c7421dc41b3138854506bc6da35b406f3578d7235a856618d8e41016cd5e35a888a35c401b39a83f22f5801a03e8e3e01b805a263899200441ab16a83a504cc506154401b196801903dc74a0d084c5006ce6a03d88a235b83f205e8e8e38f81b206a81ae01f8ea239c8e8235685d200685d6081813103dce6a31c8bd603d804e359821e1498f69087cbd6138853a2168e520fc811e02c821e03242fb0be83f1228c3f20be8e8d092c24a129429b05981f905ac16a0a648771ae86a1215c81a21588760e586ba129462f3c98d45074c62e07448771758721215c83a20685d60f184b61c748430fd8419092c02e09b4023008849d011c046134418b1378ced049c34a049417f062817d00cc19200c413f04f8249058c136058455f22d855d12fc8a612f481b22988a11e2c8c221046cf2358819157c87615744bf21584bd1a8c6f23b841771e286a104ec2e61b3409704e8095056c142056414705181750e9c38e0e941d305281d1094c14e09444731408471072c14a072486f02680111f1c86e35a43f30fc87c62b7848e19647c71f1883713c8555)) (q (packedGroup 6 0x38184ee1bb874a0d287d108ec0060fe825608e86e63dd86e2129424300183fa09082d22df40571a8805605442d30278d9d0a3cd4e3c88be1090c6e636c423b3118f22381422b0ba821a0dd41d71e881cf08d838505fc21223840070fe824200184f220d865a1288d4610c86ba0e585aa075837200a86e20f683d602b823a1ae822a0fe874206886320b082ea09686ca078814a0a381ce05f428f34580f634941d713c84a235185aa0e586ba196843208a83fa00a86e211880ae09281d608ec6361d081a1075c742351839613c84a21ae83260d481d60fc8b0d075c52e30e840222b821d068c52e1028f6e1d440070d6800618d823a0fe822a0b48eae1d382561958572068870e0ba81d60a383cd096c25a03243cf3ac8e861a28ea90c7c1522fe42d30fe823a0d6800618d822a1d383863ab828f0768565095c59e16884a5092c2120dd42430fe809a0908e56351861606a424308a83fa1d3809e159835a00186363ab823b08a870e1d387a508ac35a1a18006047c7a220d40b710e8e6d00bc78e0644007001811e00b800602d8189032c65e25a40b703280f638189da27780b62c941cb1f8888505cc2ae1bc881a20486a209d86ba091826502dc22a1e38646095809a1d886c6004863e072867602d858a05c81f5032c0ca070c0f630340cb0fe80f63cd87420fc88de1ae881a0be8db219782ea032402f001802e047caae0278c8100bc00600b811d057c2420dd411f2f8809e2a040cb37b85e2348402f001818a00b80ca05780da3c780da3818dee1e386ee3d6811e348415f0f38dd5032c0ca13380da37b815e05ac6ee3d6415f0b089de2768d2208e835205982d20a3824e353815606e85fa17c869a18840cb2c2809e34f402f001802e03282c22ca8f222c9411f0d482d1032cf76375402f001802e0278dfe34f402f00184ce2c94007001818a05a87f600b811e137802e2e78526112853a1bc8b9e218881a03283fa0578f621c48b922e385ce08d80a6070415f1ae8249032c29e0ba80c900bc15e02784de0fe802e39b844a31d402f09c886220686a21ae84a600b86e209a856a094415f137815e39b844a2a9415f218881a1a886ba0be85ce0ab86f2137815e2a985e22a4416b00187f605a84de14988d60a4c6ba19742571e3875d057c23a0ba815d032cf4a2e34007032800605aca5e047c09e2e44007032825606280ca05a8a9a047822a0fe82c209286ba1d286ee13785262a58aa6112853a2348c5621883262a4881a001411f0fe82c23da824a1ae86ee137852632d811e14f829231588620c98c5e2068c6e08e80071c485ce001416b05a82570278dfe31a416b19786ba2a6822a13785262a5853e1bb8862206871a0af85b22a4411f137852632d874214f885e225875218e831d032c18a05a824202780ca095811d0f3c78e33f425714988be2168e523d483260dd82c20ba8f7231587c636a40cb0278242137848a032811f37f8bcd032c0da22f885a2188e521ff8f52047832602c8376032829e3c5416b06284de16387d605a86ee1498a763cc8a6d05ac3fa0b0824a1ae8f6a137852622f885a2188eea20686ee26383ce1c687120c982be1738255001c2c218b81c2130800600281691f5c5262638afd070c1c2055887a021458f1978f7616384de149853e263885a3ba83ce0c98a6e1bb84de1ae852614f88622068712173871a26382c20af82572b1822a05981ba095828d163c65e1ae8f760ee84de149853e2178862225881a1bb898e1c48f3a2fb87421d4858e0c743cf1bb83ce0878f5e1d28c19181c34a34245b3181837b05581b90c7c862206885e225885a3ba86ee1d087d61c687121db831e0af85b20de4f733168f263434f3b36e8f263274e1b0278019062c18a32f8e1a1498f2637a4f0713f8eb60198011365cb760278d9505ac2c205a8d6d37fc2c22ca4db312884f6092496b00b84a5062c96a0624cd7050825d304c44a2d5496b25a8a4f0b58f0525aca4e25a4a5313f84a125ac96e25a82ee042806a2ac4a4f36c8a4e29482ee042806a2dd4b2b0d48499062cb2a2e98cd614984ee14f8cae0628c961bb885a3ba874a1dc83260b0849a2ac4b2b37f8c120368f3a14988be2168eea0b086ee3c98f5e0c9849a2ca41bf13b81021c7804e17381bd37fcdb237f80f63734db31498f261fd8db13dac6e60924f5f1fa877122fc52622f4f3b3c78dfd3ccc44a3c6c34a3904c1330f8c121498f253b9c2022b54ee30368f193b1c31a0d948830808a61186c33e3ae84b2186455f15788811fcce521fc4ec305580de1bc881a20486a209d86ba09182693afc32e3bc4ebb0cf8ef11fcc33e3d446df0cc87f2184464f0cb80da3d4864e18a459b13b82ba1c743ef13b85990ecc3f60ea86dd0e6c14a00441b70b1815606d416f1498399012c0b605b8049060c4c23ce404b0ec804901ec07a06083ed00ec03a00780893adce4e13f84a216a802a0e94ea30bd810a0078e5d161c14e094858600447171448e4e0f6810d) (packedGroup 6 0x442f70988e950b4c6ee35842831158545098c35e3a142431bb8f4103bc33e3a7405f08085da186404b01780ee01240d7035822302881ef1b9824206541eb0d081bd079c8de206871106fc52a21c415f0b0815e1e9837d06dc0a236240d7027803200640af0288bdd025c52e1484033079853202581b6035835a1c3835600c82f606f87ee02b403302580d600c80f63c88c01079c2d2025c22225e809506fc50a10040970cf870e0d687ae3a781b605e816639d81be3a181e607b81ea39e8eb2399809616f41bf1c3835a1eb835e06f422308881be0ae8459088c0d606f82ba3118c1a3c9852630d80a22a341bf06d82c60d6870e3a587aa09881be0888e7d098c70e0d681b60b1828106fc1fe1c3835a06d82c63a587ae03581660c286ee03687f222687ce06f41b709880d606d8d1a03d8d2906dc3f20d680d60cf82621cd830a14285321c383563a787aa15c81b603d80af02b8dc906dc70e06d8b310fcc2620b4c0d60b480d602786790b4cb7e1fd8b15098c0d609882b60ae8f562f2426309880d60d6870e1b78eba0368c1a0b282833a5897a1eb4263035828209882b60ae897a2f242630a0897a0a080d60fc8f1e12c80da09882d22f284821788c290fcc0d6306873634a42830d6870e1eb82820d7c35e3a642830cf870e0d687ae3a780d63a582ca0a08e76130873606383f231184de0b444c334c853a2f243f31cd8c19098c3f2130809e09844c3080809e2e1447b11e86590fcc94e36840330358dba30680321f88edd0e7c6be1f085e9035c35a1c380d60cf87ae3a783563d5831e2398f12117832e1308c0d0dec4de0a3837a216403303680310cbc31a3a640d7035856a14285521038d45035c56a142855215a839e0cb831a1428d4612885aa008810e04280d60fc439f14c856a0618d463ad839e00189ce3c1457311d855115ac4c2116c35a1c3845a14c835a1c381b6159c00629e443710d88a514ec33e131c6ee03684af1fa84c5117c4de0a3440313e8402154445b1968836100c4761ea43fb13f8e4e0e8801201a88b50d9c2ba0d943db11785510e6c6f20388276205887e3b74127049889a0dece523b7428f14a853d093c52a1378d05082c6f20a98336038827e1c7836a0828129068c5d6139881a0a384b611640331bc833600c40cb0a98add001c0ca33a80ca09383fa02b80063ad850a0fe8e4e15484a216a802204380e61ae83960e38432120873e00489c22808a0e1d1863606840af032824e14285520fe897a39380fa1288eb6061873e1c5853a0f686ba18584821188066035810a0e6829e096801202b858219581e207f837a0cd8ef10dec9be26889ae0de89b50fcc29e1c9423b0bd82390c5c5121cf8066393838e004424f0328cea00180ca1c387ae09383163d58cf90c5c9fa27f8b3e3838512019886d093c0ca0ee83fa3ad40cb00180ca03e824e0c5830b0c28a8d0f1c5da12b437b10f86360fd852e1d588ca21184050c7c33e087431714b8316093870e06d833e08788da2258e561ae875629b43170938a720c2c70e06d4157055830906ac4f200a81a9093c0fa093428f206883a1c88f660f142633b98d35093c24e3c88b320278d55093c4c2093413f083813d093ce1a06ec0da3c78b1906dc836196848e1ea41271bc82a61c640cb06d8c0e00183f23078612239887e2f880ca311831e3078c0e18488e621f88de20688da207874a1bb83f224c893606e829e0ad8bc20558166083837a173889204984b202c87121ae8262091824e0c581c607881f6170864106ecc1e18488e621f88de20686ee22486de12c81fe0b4871a17386ba0de8bc20808c3e1928765032c6122368896207874a0fe852e0c68756032830d03fc1ca00cc2ba20687fe20482fa1a880fe18a827609f86b2033803106dc1b6159828e06e82ba3c88dae1cd81ca3b08d2106ec32e10041b7159828e0ae80da3ae80da07f8f1e0ae86ee1cd81ba348413f05981b500cc13e2028031159c0060368f1e37940cb09180c914ec6ea12840cb1ae80ca09a44c31bb833e1d08772112c8e6102c87e3d444030cd8dad0fccc1e0cb8c0d0fbc2ba3b1414717181450f5c56e15d86090f3c8a23a843b301a8cf1001c00606184fe0fe83b20fe8eb600143b31cf80660bb8f563c1858633543a71e483850b4c6ee1d2834a3d041bb059815606d81ba01385ce0fb423b055826d001c23a1ae8e56001819608e86ba0fe8243129865e09586e1001c0062df824208e86ba0fe809a09682c209a84a6197825215a83a5090c3fa08e86ba36c423b001823a13c824214d82d20a782c22a386ee13b871a22681363c042d30fe861602681ab13c84a206a8d45090c3fa090822613c802a08480ad090c2d223883fa13c853620d87a209083760c98a8e13c802a3978f02226827a1a88d19008c3da00883a50b4c83613c85361e88242196846a185843213c85360278d5636183b236442433138f22382423b090829e001823a06582d10dcc34a0d38dad0b4cc46))) (q (q (packedGroup 6 0xb806e2544193061892901bc43e00b807a0c182560ef81920ac89d227289c614984da02d885a2188eea20e87fe08b866e19a876a269806e08c892501bc33e13688ee1a1838a0368f5e1bd806e013805226081660b88601064c2b2272879a13689d202d885a3948186249858e06443bf0ac89d227284da10d884a143419b14981990c1c0a2095c02e23e4177199830501ec9e600bc6da00b89721b6802e01e842a295407b1b6802e1d2834a3bd852628e80a2245402f10a817601e818600b83ca0958f220ef8921095c02e061836a216845e24f834a131417700b8186095407b10a818600b843e01e8176095cf2224d41771118256127407b3c8893900bc38e393891e13b807a0f2843e1d286ee12188f2028817600b895e2598326140448701e891e13b83ca10f897623c86ee1d2800a00380a2257852e339896610e88d20c983462528572251407b10a843e259896e137874a19984862398f1202d895e02888f101dc51201d80790f2c54a0f244af259800628c43cb10a85361b6843e0f28a2a28684de18488e63c480b628580aa26543cb0f284b210f852614d86da12b898e25c44af13684ae02d44b310f83ca14d86da12c890a10f86da14d83ca12c80aa23d44b311080a212c8a390f2c58a0f28a31162c6da2958006259454b13d83e914dce1a240450f21680b5140c43a14988d110ac38e35143cb028890d0cdc33212d42b3122850d040c33625d406f0ea844210a81020f285960ac806d12dc74a3a4443f0e38d46061892e10f89f629089620cf84c61b68a4512ac32606b443f258843e26c80e227586da3c78a4510fc43e24b89d61b68a463c8896110fc43e33a8a4910fc43e29089d614a898e258443f25e82c227586da291892e258858a1338a4910ac4da2ec43370e3819d03fc6f20cd80e203d80fd101cd5632384062fa80da3c786da36944072be899e26683fb0c583fa3ad43ff0b68b2904cc1320ff801a185848211c84061858a95101cae62bc85322b685360da880622e837a2be43f710f86361d0834e19984b622e428b120811504cc28a360813214c8c760018d7612a8ae10a2cae204c84fa1e58d7e2018d861d0852210c84aa11a8d7635e852e18d83f619984b620f840504cc42a04c8d7e0a2847711d86590a2c42a0a28d8214c850235d428b10a81322148d7d04cc42a2b8842a04c8d760a28f2e1418d820358c7504cc42a31d85a210a854a3618bda0a2801a04c846a1268d7904cc42a0a280d604c8d81168c42a2b8454b10a88063608532140c00631d442b10a8616299442b10a84720a28532185850220185372b98af60018a95140c4621858aea0068afa2a5849b199844910ac4821858af10a2c28a0ffc50214d847210a8c8e31e879e12084623228c860ff8c7d10ac47210a86162b9442b14c879e18580062bd428b2f685321e78d822b88c760018d76356879235284ce36141471c185ee1ce4107134828a051408300f8106020441b23687de1d2842a22443bf1e38d650a9c2a60ef4307152841901acc961688dce0c18bfe01a8dbe14e84990c1c30633a8ddd168c30603e8ddd167c5061ea43070c1849b1b68dd90c1c06a36f874e00c8c95045c7aa13e406b0c18dde325806a2ff811637384e20a3885a394849a163c3263d4449b163849a2c3458f0458b0e0d682f2376818a0288dc50c1c2222c341171e78dda2c38532325800611e8dc501acb0e0288c96371858e26d89ba0c18516026806a2228115163c58e14c835a0628dd9163cdce1e78006376458b1e48f3d161caa20018b39160c0e601141e71bb81e618144b72128eea21084b61db454f1e8854d15cc2c2092456b1e88ced0e1c7860adc2120e141af13781ad07dc16607d405f0ad805d158c86614f45231428551146c2fe3c244e713786a6184441314187823c342570da8859034c25612984a210484f61b840cf1ac80ce03443df1ca83de15840232948e4e16a84fe042802219644c316a86e101cc4de01c44b312784af3bb8611127c4de15143e72128eea0f9444b0cf87421128775116c4ee0ae8719080c7061c0858a1b08201108c5161cc441f0d680d50f9c42210784b615243bf0ca897d030c52a150403b0308039019c512019439f13988550e6c52a183437b14b83e50daceea394874a22341230cf86663948eea04887790d3c7421d643230828de10c7cf021f3420b036834e1bf84ad080c5f61cb418f138828d049c4de049828d058c2ba100412b03682ba3af41272168eea0c740cb0538cd500dc1260a984de03883363bf836a032837a1bc820200d85461a387da3b740371bc80e22168862394880e206815204a827e1c7832200d85ba0588821049c4de04982a60cd839a1ac80e23bf836a0de86f2082853e151851a3b787e2206881212f871e09f83be16485b6063839d082c85a2188e52203881a08243f31b983f1100c4de0a0845621588610fcc6521d942bf0af8e810e8c5da3be435f1148f190d0c43a3a9430b13f88c212783a2) (packedGroup 6 0x8c022005879e14c8b8a2ae800602a8b6d008c00200581d61e7853202a802201180c61e7874201c8b6a074852e18d88da2258e5a1d4407300082120dd832601e402302a800200880171b6801601c813638040730388016047852a01c84e209440732ea884e305401700580e201c8c923758bfa1338dad01cc01600080720258cde064807b01e821d025c072005809501cc01603881c22e840170058a9a005807205e83261314073038800230081ae0c98071005c15200580022a78346342807b02d88dd005c0de0ab86f20008e961e982360dd83260c7840a01e823e22a881600582fa1a8827616481be033409700081920254153038815212a817b000807105cc0020ad41530af8bad04dc302336411f0998ce1038c0a603080aa0618f05025c0b6072403b00e81f9024c00205f407308b8375000c00202a81ed01ac06a2de4053114805101ac3062ab40531498e41000c09e0ba80520008ad5014c00201a82ea0bb82c204780522e38c5a3178c6613886d238f40530148d1203d8d21014c52a2638d0e0828bb5000c09e0bc80022e280022ae80021bb8b320d2874a1dc88e621f80f62c582d63d48a8d000c06a08d80aa0b082ee01c80922ad817a213830215387a20008051024c2c20bb80922a68a5e2f587be1ae85e212884f62a940930b082ee1d1829e04d86ee024809600188362d840971d1852a13781be29e82423c685ce10c843a1ab867e29f40930b082ee1e8836e0c186ee0a784de06f8a6a0d4824203888de204825a3a3827d019c73e019407301a82c20bb80722cb8a9e0018b2615a8b2101cc072138828e2168eea2cb86ee2a781363d740733058b9a1fd8bed01ac2f201a406f0628b6501ac2c2027806a2c4806a2cb80f62ad406b02782ee0a7806e01a807219684320248a9a3c88afd024c4f214c8bee2e580061818bf623784720688bf101cc06e2c582ea0bb806e29a829e2c2806a100845e218881a2b08b020a4827901bc06e196843201c80923518e5602a83961ae86a22268eea08c86a222788961e28bd632b8096329409314c800639580aa1ae80562c840730bb829e01c8ba62e68f2a23782ea2068b8e39586ba0f1407314c82ee00182ea0a78e5602a86ba30c8c0a2ef88b20f1406f01b8aae01b80aa0c1406f01b80720ba829e2ac8092218845e2ae409313b881a02486a20e8829231840730d682ea13b829e02a80720c881721008546216886239485e605484f6347407301c8b860aa85262db40731bc852a07a8e820628b2101bc2ea0bb829e0d680aa092806e1bc84de2a3852a093829a01c86ba2f1865e2ee40670198011014c05239143532978e8a29a43230628d2d0afc7f6314429b14a88020e8818a30c426b2a680062c142670c88c51094c53e21682520da84ea36d425332c8562326422b17f8be5040cd421b581021c0825209941f30c9822a0b341cf1e381cd055c26a0558265074cb2e3ca8b11069c2820af4043069804105dc77e05d41670a6816607481f10c0c0f637440c70318b650b7c0ea0b78111041c4f204142a71618b41046c11a1f14107179882a0a940c72e080062ac408318d82b1014cb5a0148a89011c302297403f00f8045000c4fa31c8001010c04200780c6020808a0f483e2041434f0d38452304434f2d984562d243431138b610c1c0062d843031598a890b8caa62ad85d62ac42d30de899202342830cf82810afcaa20d28b190acc52e0d342830cc8a9d095c25632f833232b42570cf834a37a424b30b8ba20018c4108cccb63ca8c9d08bc6260df422714b83f5067c34a106411b046819d080c02e39a41df0cc833e32c419f0d284b5066c39200b846e10941930dc8c920d18ca905dc51605186c2080842105ccad21148acd048c5521678559018c3020188109040c5160bf8f4d030c2ee03240331d38031009c1de00940b70378171024c4560e7407b138809101dc4da0a0406f39c8a8100bc06e00b86ee03080b601e870e10f857e15d810226981221e4878e27789e21a084de1118666151885a23e884a3ba83e60d48226174817602c851e27281fa01d816624982be260412300b806e01e80b6030810226989ea04887a227781ae0c982c20928989048c0b601b870e10a87a5040c7f6277879233d89e902dc0b6030c07a01b80d609540b709580c200b8102277843e02d89ca12280a20d089d102dc0c201b802e04089de01e843e02d818624940b711080b6274847e3a940b703683aa13780b62188e3a1bb84bd040c0c23398255030c06e00b80c200b89e201b843e31c89de137825602889d202d885a3ba82260e083260b440c3278870e27283d6357407b00b895101bc42a01b802e277406f095830601e843e01b81020668a3611180c227c812221684ea0ff89a9048c5461388191030c4460e3812221680c20678a3d066c07a0c1806e00b89e210f810200b819a10e8526150885a04889c5066c57e15d868210f802e066866627a87863ac410325b843e257819a040406f)) (q (packedGroup 6 0x384408311a8551019c7c60d28065002c096020841e2558009020c08602c8b5e049808102cccea025c0961c3801e021409718488e63c4808611784e6149809630a80ba308409701a870e18488e602186ee237881a11686ba3c4845e0308b5d022ce4a0a880de025408701a8b5101ec07a1b68ccd01ec07a020ccc606b8332328407b00a870e1d3807202640632d38cc202186da38a405701e82f5010c02a1ea403f00a806100ec00e02b401f3288df614e8c05003c00e1428abd003c05a13e852204580561a7800e00e850a060810a007803d003c142052800d00ec03a148805a045848e0a2850a022403b016811611d828a14884fa1a58056142808202c810e010803902cc0e6014405b0bf851a032801e016408325e83cd018c6da0208b3e23f8b4202c84de02d83162948aa22cd86ba2c6806207985e22b240831b6808211d800603680d22a840db1b6811602c40d32d18b3e14a898e2c640b302c8b4102dca52393831613040b301181ba2a8408314c82a5015c5221aa84f9013c6da011804e0a8808201588322e24057011804e020808e1f888120a880de0ca82720d686f209d824601586ba03140832ae81062ad404f011804e2c58b120fb8a99013c04e2ae831a0d6833201c87aa3b2404f0118072020831a2e28b86193812a01380b63b9408302083662e2408302387de22583ee2e0837a0068b69011c04600a8a71011c01a0348a8e29b831a0348a8e01f8a8201c80ae29e808222e8eea1d08e4a29a8a5e0cf8776198820612e80461c2822629f846229d88ce20b88c620986ce394835a048843218d8a6e0c4830e04b81c609180b210b84ca03686920d885de0a7829629840db07f81f622040d329b8a5e034898e149801a29e40d30348a6a2a080da1048a89036c70e0068045034ca5e03d8a6d01fc6da01f403f00f801101fc28206b839a2ad401f007810901bc2e6145877e01f814615e806d033c636187863a1578671001c0fa00140c300a80c101bc06e1d8408b0d580ea0b7810e044801e022828616040731208071025c8de204809502bc6da3128a862e9808700a80d5001ccfe1b687b5000c0060008a4e001c006009c532027400702187b61b582fe001826e0098765021c4fa02180ce03482563a783560b287623a580ae09840d3385818a38740870bf8101001c08600140cf35a8005031c15600140c316b800502ec3f200140b704f8005014c05200140af0768005029c0a600140ab0858005027c6da02740a305381420bf825d027cd9603e802a365809b1ea8835025c33a35c40871b58239002c00a0fe407f002817501bc00a3d140630028309016c00a22240530028d6d00bc00a01640130028011008c64a001400f0788005000c00a0bb800233c80c200786b6018815a00987f9002c096002891a002802a240800a026803223c400b066801a00a809a1b6802e15f857615b8656002800e182805227b8a1227c8a0611385d618d8ed20088ed9014c00a003801a00a809a0e38e4e10a806e035891e256816225b402311a87b9003c6da014802d002c38e393842a006802a1b687ba0fa86da0e3800a15d856e00384f6021802218284963b58ece01f8e61026c6da0258a5a0e383ea10a84d6295852a12986ba00a8a0a0a3885e225875627940970e386e6129407f0f0890501ec20e001406f1b684ae295406b0278005019c7421f2402b0008005006c0aa001c02a006806a001839a101804b1b9806500ac04a00a8a6601a800601f86ee01b84f60368f22131807a352407f1b6804a2bd406f01a80062af840614a898e0128ad900ac4fe39382ee030802a0e3888a044406b0128a95019c0d21d9404b01286da3228066006800631b84e614980a231e4067012894225180660ec8b91019c04a01986da322406700184e21c3804a31b800614c8222101852a06b85620c9815e01f404b0018066101852a263806a1b6804a354406b0018066101852a26380d61b68d51019c0061f980660358d5226385260288d8d019c7e600180a20128d521698d8d012c09a001806a08280da3c884c62618d3a0c98066012406b001806e025806a14980ad025ca5202586e61014097001852a0e68cf6263801a2938d3901bc0061f9840614a898e2f4813a23a404b2628b2a21b806e0b6804a0b38d5205a8d49024c7b23a6407f0d28c6901ecf5a07c400701e86da2bb8d9a320800606d407b04c83ba01cc65a351840e06a406f000821a059406b08a8b91019c0ba08040030278001014c46601f40230d38b520d08b75005cb0a2ab80f62c9400300580020e18022005800201482120e98aad014c0220008016073821205f837602a8a9a2ad8ab22a783262aa86f21378051008c016008878605c4023000817e005806e0008016073835a01980aa008406701a8b7a2c48912245820a2a281d202a88e62da8f1205b80662d6406b1bb80aa01a84de1fd8afe2c185260d7406f1e48171008c06e2e040170248016008879e2c48016008853202a8269) (packedGroup 5 0x6a01280020038a9a00180f200f80122bf808e394885a0638b0a002804d003c00600f801a0044007011800e000801600f807e00440031b6803e0018002001801201b81ad006ce4a02288de091881a03c82721b6800621d8065004c0121b68005004c02e00680120008b15004c02e00480fe2ae401b00b801214e8ab9004c01e00b8046003801a00180120b28b15007c6da00b802201c80aa00782f5008caba1b6800600b8b860178ad60108055006c05a0114003006800e01182ba01c870e01080620278c721558e9600082c617583de3aa401b2df80322ab40132ae80362df40072ad8b2e00e800601c802606788960068b6a0de80fa2e2400700180462de801200e40072cb8ab60018b822de803a0238e52216818e2e2802206540071a18b7a00e8006011801301f8cea2e240072de8b8200e80122dc80062cb401303c801200a891202f805100ac0462e08b7a01d885a394803a00a80ee2ad402b011832600a4077138807606c8d0200084462da83ae2dc402b3d48ab5003c02a003406f00a81a5019c02a031406300a812100ec02a2d0402f00a8b45007c02a1eb401300a87b5002c02a0d5400301a801200080862018b5a2c7809618488e621f88de20686ee002868600480020218806007859a02382e1007c02a00080b2021400b025800a0078612239887e000808601c803a0238cc9007c002021807237c400b0048002021880601c8e2d001c4460cd8eee06c400300185320078001001c02a004800621a8011000c09614c800a004802e0008c2621a80ad000c02e0258532002801200080620cf8066289801a02d406700a877e028806e17240630258532002801221a8ccd00bc68600a8006004c02a024801202e8099004c02a02e80920488096141801200b80a60188492105807a2878a2237c8cca388836a0c680663b888ba1be86f603382b101ec50600b80a60188aa60258b1e0b48b49018c532025808202780621268079029c02a003809600e8c06308831a089806211a8a7500bc02a141800e11e83da011809601e806211286662d5401337e809202e802e0048dc100bc0f6334401300a870a0038c2a28b8e3214180a600b8012334811a01883b61344093025800a02486da0258e360c68df5024c02a02480bb1b6802a025807200287ae38d832e37d40b30038045007c0f20258086002801e33381de06f898e38d852602e8e2500ec02a01c8039025c02a2cd802a32e86da00a80d6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12925 : (runProg 5 (evenMask 217) (s12925,get4 s12925 0) p12925).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s13952 : Store4 := (N (N (N (N (N (L 5637 67181582 5637 5637) (lf 25950509737) (lf 8460291869348008) (lf 13770116599866)) (N (L 23257750149 8319482677219408 23257750149 23257750149) (lf 95803) (lf 60983) (lf 26881357896)) (L 14868143220872 14112033289 203069 8457464676646942) (L 31317118601 31765065 99984 24460181558)) (N (N (L 37032581 25549634616 37032581 37032581) (lf 48581269) (lf 31871060140) (lf 14183106911304)) (L 41754251 16545335 9024343214502072 23125344280) (L 18979 10354461197 213345 17063669198878) (L 31590275755 118501 17068642594840 17068231530560)) (N (N (L 43855495 67215440 43855495 43855495) (lf 8668436978558102) (lf 15195755089) (lf 33337176140)) (L 39660179 8740698673 67498176 13764328984600) (L 85543 31998184590 203659 48846906) (L 16241464264844 28625445 17068644167710 17069306343496)) (N (N (L 27022144137 17616926699562 27022144137 27022144137) (lf 65368759) (lf 32407659185) (lf 21244198942)) (L 48050839 35395 218399 6767927609027614) (L 14105727527 45639 217471 45152352) (L 13080367549582 29150759 88131 27952979976))) (N (N (N (L 99973 67193894 99973 99973) (lf 25950507665) (lf 120427) (lf 26221264954)) (N (L 10611334667 17623922301032 10611334667 10611334667) (lf 49903282) (lf 64868023) (lf 62988400)) (L 75916 31327621829 222127 13765126950942) (L 31321313929 65385113 51191932 26892341306)) (N (N (L 43326085 49839164 43326085 43326085) (lf 32797451428) (lf 29679183) (lf 26894712904)) (L 7258857692533894 50691771 16807942717 8738251655375896) (L 84643 11688643994617868 220075 25008567336) (L 23801976485 120551 12528863702046 32262643776)) (N (N (L 9804452357 67230830 9804452357 9804452357) (lf 8739122729) (lf 15195230769) (lf 62998128)) (L 40184467 21998972991544 206083 39895064) (L 48059047 15187877453 219513 14183100881992) (L 50160295 62247653 13770111881256 65073228)) (N (N (L 3938827 8317829114798128 3938827 3938827) (lf 33468804777) (lf 64349875) (lf 13768360759350)) (L 48053911 100933 202021 12528183700510) (L 6587435529 60951 26220194851 12806275494966) (L 90673 8671741968485542 32263460976 8174062599686152))) (N (N (N (L 6836920372497540 46168112 6836920372497540 6836920372497540) (lf 49114803) (lf 62773995) (lf 13770118172736)) (L 38084235 42445339194 13237654830231608 6766277536267288) (L 19662099985422 8177645701663940 212301 27690310686) (L 8175442375035016 63003 13425302336536 24989702202)) (N (N (L 51726981 27967135806 51726981 51726981) (lf 93751) (lf 63299303) (lf 26894727240)) (L 28089588361 50691743 51303214190 8738526533284888) (L 20071465632772 11759150178276422 202083 44089384) (L 31855040165 124611 13770109259806 25802358848)) (N (N (L 27015844487 8174203796737060 27015844487 27015844487) (lf 16255315481) (lf 34557255405) (lf 32263430240)) (L 78485 34544644785 197903 17062862831640) (L 8104935117636742 13040392777 212349 88140) (L 62750385 64346853 16518890971176 62972000)) (N (N (L 44898955 17623370747952 44898955 44898955) (lf 65372857) (lf 25579782202468) (lf 17066895667254)) (L 5047131659050690568 15694935983236 197931 12803054269470) (L 14103628297 111255 26216570920 8738942876680246) (L 50684589 15194165801 13426115510326 8174887233413128))) (N (N (N (L 9703941 31990012976 9703941 9703941) (lf 8527424342803602) (lf 32408721069) (lf 16518897262656)) (L 27821153927 17071675 9024343486091480 8736602387921944) (L 49888918 8177645701663880 214359 17063668138014) (L 10492234942923786 92324440 26212341784 24997052474)) (N (N (L 37556871 31193092176 37556871 37556871) (lf 25684176551) (lf 123505) (lf 38979)) (L 14317311564940 50163359 26267245665342 13214565826584) (L 45437605 31998451398 209261 24472754230) (L 12117892221068 28627557 26213924894 52467784)) (N (N (L 22720877189 8175440747327524 22720877189 22720877189) (lf 16255308313) (lf 32408720081) (lf 39919640)) (L 14433815 34410429616 214297 22590017566) (L 5513169417 28105872017 210303 88160) (L 50157199 64342693 51206220 62978160)) (N (N (L 35973764100 34420609084 35973764100 35973764100) (lf 33470902953) (lf 62071) (lf 16517676720186)) (L 14863981684872 54366919 199987 13215365890078) (L 22726658697 33074285718 26222862400 47749174) (L 63267497 33483510473 26220216374 67180556)))) (N (N (N (N (L 5639 27960320036 5639 5639) (lf 25950509713) (lf 8741766846058664) (lf 26221254714)) (N (L 45425293 8389851421921360 45425293 45425293) (lf 8471737899) (lf 65400563) (lf 73804)) (L 8140307 5912387943877872708 211265 8738939655454750) (L 23800924809 31765017 51191904 17066890424374)) (N (N (L 39129733 27965562936 39129733 39129733) (lf 64320149) (lf 32274499756) (lf 52465699)) (L 54337163 16545311 64123 6767926803721240) (L 20003 14649952781 215393 45174824) (L 49108619 120549 26212366360 14182007217216)) (N (N (L 52252295 67227752 52252295 52252295) (lf 8668024526163094) (lf 15195755057) (lf 54101582)) (L 23930153107 8740696625 67494080 39884824) (L 10347921624810502 107089 211321 25009635386) (L 46487207 30722629 26213939230 54041676)) (N (N (L 5921439234722948 8175442357940272 5921439234722948 5921439234722948) (lf 25952611993) (lf 8495820645179568) (lf 17063674441758)) (L 41758355 36419 220447 7049402587835422) (L 14107824679 61017 219519 6768205708162102) (L 16378902432910 62771943 100012 67178504))) (N (N (N (L 99975 27961892906 99975 99975) (lf 32397157009) (lf 29153899) (lf 16518895689786)) (L 10611334663 49903274 17075645566134 65085560) (L 81439 28104297097 202053 13765134290974) (L 6486041818646664 42523 13421544225816 8739493169369146)) (N (N (L 51714693 54566972 51714693 51714693) (lf 32797451412) (lf 29152847) (lf 16519569137736)) (L 19499129481 25954186911 26130210416748 12527378394136) (L 85667 106063 221537 12804396446760) (L 23801976461 118467 13424767036446 33336389696)) (N (N (L 9808654857 67233908 9808654857 9808654857) (lf 8739122713) (lf 15195218481) (lf 63014512)) (L 40184467 21998972991536 209815 32252157976) (L 44387975 13040393801 199555 52516936) (L 46485135 64344805 26216536104 63564)) (N (N (L 11278859 8388197859500080 11278859 11278859) (lf 33468804761) (lf 33081648818) (lf 47783990)) (L 78361 13576213061 208165 6768202486936606) (L 14105727525 12041175985327126 26221245475 12806282834998) (L 20905770115624 119401 33337202808 6203875186985992))) (N (N (N (L 68101 25547537456 68101 68101) (lf 48064147) (lf 62248619) (lf 26222827584)) (L 27821153931 97855 13237654827085880 7047752515075096) (L 19662099983374 7614145052117128 210255 41467934) (L 20486199985162 23793335047194 13426107645976 48807994)) (N (N (L 3936775 67206206 3936775 3936775) (lf 8470687271) (lf 63299279) (lf 27700010060)) (L 28097979017 50165431 51303214142 12802256303128) (L 20079519484450 11757088458443790 207203 44103720) (L 31855040141 100003 26213914654 8742242753765440)) (N (N (L 22722974343 6486041118662692 22722974343 22722974343) (lf 8739115545) (lf 32409246417) (lf 33337176160)) (L 76421 25953923248 203023 20433649688) (L 86569 15187876425 213919 45137996) (L 62743183 62245573 17068646789160 65073248)) (N (N (L 44899979 8390122004863024 44899979 44899979) (lf 48583321) (lf 65399539) (lf 24465438774)) (L 9857679021583368 30653383812 199979 8457052359783454) (L 14107828777 126663 51206288 13218599698486) (L 46488209 16267907625 13770115551286 17615844040712))) (N (N (N (L 9705989 67199024 9705989 9705989) (lf 48588453) (lf 32408717997) (lf 17068653080640)) (L 41755279 17071671 9024343486091448 22588444696) (L 49888910 8177645701662856 212315 21238956062) (L 49109675 92324432 51195928 26893914176)) (N (N (L 43848327 31729965136 43848327 43848327) (lf 24878337687) (lf 15195757161) (lf 99916)) (L 14317311564936 13219823971486 34559353537 8738938850148376) (L 45435525 27971652750 211313 47798326) (L 16241464267940 27576901 16513910195742 52478024)) (N (N (L 22722978441 6486041387098150 22722978441 22722978441) (lf 50688695) (lf 32408720049) (lf 20438892568)) (L 40185491 17618139967664 210207 45169694) (L 14103629349 32401366673 211867 63002736) (L 62750379 60132005 27700058190 33318563936)) (N (N (L 38083211 8390123883911230 38083211 38083211) (lf 33470902937) (lf 31780407) (lf 17067432538170)) (L 14868143221908 54365831 214327 7261196016713758) (L 31317118629 25473609 26894737480 47759414) (L 50684561 33483510441 17068650459190 17616918835212)))) (N (N (N (N (L 17927 67192868 17927 17927) (lf 32397157037) (lf 8742248285573288) (lf 51213370)) (N (L 45423237 8390126299830352 45423237 45423237) (lf 8202774059) (lf 65400551) (lf 54075470)) (L 8140299 5911824443228325896 219457 13215378472990) (L 31317117577 65385161 32263446640 25818595386)) (N (N (L 43324037 31723673656 43324037 43324037) (lf 64309909) (lf 122479) (lf 52465731)) (L 41754247 16543263 32831035 7049401782529048) (L 22051 11688643994620996 217441 24471694376) (L 61699755 124645 13422887981086 14182014557248)) (N (N (L 6977933276680327 32005741676 6977933276680327 6977933276680327) (lf 8668436978551958) (lf 15195742769) (lf 27700019278)) (L 76309 8740172337 197891 20426299416) (L 10351222039006754 10892384841 214393 50419776) (L 50160299 30722597 13425306530856 49228)) (N (N (L 7048438653193348 17618538891312 7048438653193348 7048438653193348) (lf 33470902967) (lf 31255155) (lf 44113960)) (L 48049811 101059 198949 24469072926) (L 14103629321 45591 26213893662 12806270252086) (L 16380783056014 61197991 45137955 5851894024521736))) (N (N (N (L 99979 67195946 99979 99979) (lf 91699) (lf 28628523) (lf 17068651507770)) (L 18564731638790 49112234 127609 73852) (L 19657937923086 31325522569 214345 41457694) (L 8174891678910600 63051 26217623576 13768892387386)) (N (N (L 43330181 61921340 43330181 43330181) (lf 32795871380) (lf 29150799) (lf 17069324955720)) (L 23794622089 50691767 26130210416700 7049676660438040) (L 87715 14918915599 197987 25813876776) (L 31856089771 124651 13425303909406 50395200)) (N (N (L 20573393543 6203878945082404 20573393543 20573393543) (lf 16257413687) (lf 15194169905) (lf 65111672)) (L 76435 21998972989488 198925 33325903896) (L 48057991 15187877449 201607 26888683592) (L 62743207 61196997 51204136 32555084)) (N (N (L 11279883 8319478382252080 11279883 11279883) (lf 50688681) (lf 125557) (lf 24465424438)) (L 9857674860046344 11406618186253316 197927 7049677465744414) (L 7661177353 111303 26212376600 7261199237939254) (L 40831574568 16270021193 51206268 8174200038640648))) (N (N (N (L 3412485 27963465776 3412485 3412485) (lf 49112723) (lf 16806894157) (lf 51216448)) (L 21378702983 8740697655 34559355625 21246262296) (L 10066995192540174 8177095005538440 216399 32253730846) (L 20492646372898 47270113360 13765812719640 32261070906)) (N (N (L 10228231 27968708676 10228231 10228231) (lf 5588619561984091158) (lf 62772943) (lf 38947)) (L 12114126772360 25684700831 51303210046 7261195211407384) (L 10280713976038404 11759150178276366 199017 17065010315304) (L 23801973389 8530729332999330 42810398 16518476783680)) (N (N (L 27017941639 6697147352768548 27017941639 27017941639) (lf 16257413673) (lf 34557255377) (lf 51181664)) (L 8139287 17618139967664 198933 17062863892504) (L 6587436581 15192072781 219517 54089806) (L 44912271 62245541 26216560680 63584)) (N (N (L 22854310027 17617735679032 22854310027 22854310027) (lf 65368729) (lf 65399525) (lf 48832570)) (L 24870464137 101959 198961 8738527338591262) (L 14105727497 102039 26220240950 26891292726) (L 63267501 6489413298765219880 47793718 17616917786632))) (N (N (N (L 18094597 27963990066 18094597 18094597) (lf 48588437) (lf 32274502884) (lf 26222852160)) (L 27824824975 17071647 8777846451450040 11565305712664) (L 25543126158 20748875 207763 8742238190362654) (L 45438603 47270113360 26212352024 50370624)) (N (N (L 52236935 31998401616 52236935 52236935) (lf 6697699689188502) (lf 15195757137) (lf 51167308)) (L 14317311563912 98881 67498224 13214573166616) (L 60119717 31998451342 218023 24472764470) (L 16241464267916 27576869 16513910212126 33338486856)) (N (N (L 27017945737 8174891259944998 27017945737 27017945737) (lf 48590505) (lf 34557254353) (lf 13765139533854)) (L 41759383 34410426544 213279 23126917150) (L 7663276583 32401363601 213375 65099896) (L 62740111 29151847 88099 17074675052656)) (N (N (L 45423243 17624179727422 45423243 45423243) (lf 33468797593) (lf 61043) (lf 50405440)) (L 7612489329617032 102985 219447 25811255326) (L 23800925833 31769177 51191884 32260022326) (L 63275697 33481396905 26220230710 27954552846)))) (N (N (N (N (L 4650039322884967428 27960844326 4650039322884967428 4650039322884967428) (lf 32392960657) (lf 8742248285049000) (lf 24989692963)) (N (L 73231 8390129521055848 73231 73231) (lf 25550480554) (lf 65400503) (lf 73824)) (L 15482395 5912387943877872648 220481 26885001246) (L 24876765833 56988313 33337188472 8457468434743354)) (N (N (L 51712645 67203128 51712645 51712645) (lf 24742807700) (lf 29679211) (lf 52528712)) (L 54345359 25954186935 63035 24467500056) (L 26147 11688643994620940 218465 12529525877800) (L 8245948021818506 117443 26217626654 50380864)) (N (N (L 70153 67229804 70153 70153) (lf 94777) (lf 15195230801) (lf 99936)) (L 37049607172 11263474171670576 203659 27688737816) (L 10351220159693830 13040393805 215971 26888673352) (L 46487183 26511909 13426111840296 62971980)) (N (N (L 7048439726935172 8177091625394224 7048439726935172 7048439726935172) (lf 24878338713) (lf 30729779) (lf 88208)) (L 41758343 102083 199973 8738252460682270) (L 7663276581 60999 26216517667 25012237366) (L 16380783053966 60657319 51206240 6203737748031496))) (N (N (N (L 99987 24742228016 99987 99987) (lf 10774259677545490) (lf 29152811) (lf 26221279290)) (L 21378702987 16794286651 16271069753 37812320) (L 19662099985430 31327621769 211277 17063668127774) (L 8175442375036040 38427 13424765463576 48797754)) (N (N (L 51718789 131132 51718789 51718789) (lf 32797444244) (lf 63299307) (lf 26886338632)) (L 23794621065 25954184863 26130210412604 25004373016) (L 91811 14918913551 200035 8738940997632040) (L 23264578189 120515 13426109218846 17068231540800)) (N (N (L 22720877191 6485353923890212 22720877191 22720877191) (lf 16255315497) (lf 12955629021876304) (lf 99964)) (L 40184453 34544647865 203021 39909400) (L 60649127 15192072783 211325 27693980748) (L 50160271 61196965 22573764643 54065230)) (N (N (L 37558923 8389847126954032 37558923 37558923) (lf 50688665) (lf 16808995429) (lf 16517139849270)) (L 9857679021583380 26895287428 200999 25005945886) (L 14107824677 126681 26213949470 25817546806) (L 46488233 16270021161 13425310200886 6697143594672136))) (N (N (N (L 5509637 31721576496 5509637 5509637) (lf 32664022707) (lf 12815647716463716) (lf 26222837824)) (L 38084231 8740697631 34559349433 10878103600152) (L 41757838 8177644761352328 210263 41482270) (L 20492642436106 47270113360 13770107686936 17067426234426)) (N (N (L 10231303 67209284 10231303 10231303) (lf 5588619561984085014) (lf 16524813913294) (lf 83532)) (L 14313150027912 50165407 51302161470 25809682456) (L 20079518696452 11759150178274318 201065 22581133352) (L 31856089741 117349 51199006 17068232601664)) (N (N (L 20573393541 8174890991509540 20573393541 20573393541) (lf 16257413657) (lf 34557254377) (lf 17074693664880)) (L 14430743 34410429624 211225 6766965536346142) (L 7661178405 15192072777 221565 27693989966) (L 62740135 64342725 26894751816 33348972656)) (N (N (L 72205 34409577532 72205 72205) (lf 25952604825) (lf 33350345956) (lf 25002295354)) (L 12664958429320 20746823 201009 12803061609502) (L 24874667685 126615 26221289530 13768355516470) (L 46486161 33483510503 51211318 27954028556))) (N (N (N (L 18106885 48265272 18106885 18106885) (lf 47008405) (lf 32274502828) (lf 26894702664)) (L 54338191 8471211551 9024343482937528 45166616) (L 25543126158 20223499 211297 16513913380894) (L 61692587 6381115388755739682 16518886776856 25795008576)) (N (N (L 43851399 32803711056 43851399 43851399) (lf 8668436978558118) (lf 15195757105) (lf 32263430220)) (L 13380115 8740698681 34559090880 26883428376) (L 8033879178167428 16383207115918 199029 24472778806) (L 16241060825228 30726757 16518888349726 52492360)) (N (N (L 27022140041 8175441015762982 27022140041 27022140041) (lf 48590489) (lf 34557252305) (lf 41492510)) (L 40185479 99907 215327 6556821374921758) (L 6587436553 32267148488 215423 88188) (L 62750351 27577895 88227 131155)) (N (N (L 38083205 17624986609732 38083205 38083205) (lf 8738943295639704) (lf 61031) (lf 52502600)) (L 14868143221896 14114132549 198973 13215371132958) (L 24874667657 25473561 83600 17066889363510) (L 63267473 8742248285587624 13426116558906 31981100046)))))
set_option maxRecDepth 524288 in
private def p13952 : Prog := (q (q (q (packedGroup 6 0x46343470fe855216a429b0d1829a008447f12d847d456c6e21b7854e456442744784262a1872244e921527ec9fa27d89c2284cabe28452a70838546253919911fc54e108847e16a52a30d2851549cc20e49c526b06c92694a7c4e607b529b2aa91ae1cd529702e81ed235c90623541f71bb81f54a4c5ee2a5528f04c8021052c142052802119fc86619f44fb13e919302d81ed203c1ba464880e45a528b24091551edc7b6179528741c900e0ad9005234c44e234845d292ca2a29252831a38a9549ec1a249e527f14f820e44641f306f81f149ec4ea07b5277212896149cc54648f526f074822d49ac20e44849ab15c89a947bc71a258517b44e9186284ca12485442745e91ee44741cb0728425496c54a4969179499c8f2259521f128921d498c8f2479525f17b86651fac7ea28c8a6d496cac6270822519ec13e19e52270718021483c8f2455c94625944271098185448c94e14f912128dc77a445400f0038a3526ac292122498b26289a93f4d1561ce4aa744e8a9b28f87392a5c63a1984a8f0a48a8b1088479299c13608f4a63083920d18dc20e489426b1e382690afc2be18d4a5f0b28fd1279c24a279441f0928a610a1c2460a1424f093841d0a3c2460a3432f092832d0cac24a0ca43330928331176c5c217642670908265098c2420984a332a68a31273ca9a27346d72a386d5296ca8e2a247272a98725288caa6288473f2a5873d262ca9626249a32a589a11cfca5a1cf4a37299873d28cca5e1cf472728d87251b5ca321b5520b23c894e0839209447c8f644752371c39235450c24a450513f134913d09fc25209f42a309582a1177c5ca17745e317285e10d3c25a0d34433097843108fc56a08f41f3008916a06d81f1495c20e149923d494c85225a524f20f882a412524b071822d491c21a1c78665490c6fe07991c61ca4a9304d8a5315b8235293c08e0784a3b03d802126cc79e200448313a81c2120412b45b8a4e2918a522a38a9226c8a39047c11e04a802128ec70612c80961f98a39483c1aa483523f06a821d48ec69626d4a1b2a38a1928eca3a079523706e80ba07c52331a28ea52adc9262a18ab32ad8ab2259522f25385422408965466d19a48ac6ca1b19121489c6fa25385464665223127921f23d8925484c13608e4a3b1b4892526dc5ee183499314e88f212a81aa1c1921226d400f0038a3a264521b06a81dd485c54a4464a272ad8a25484cab62818a8626b859a24982ea079520f25288f2482515314b81aa1649152458520b151912108fc1d208f51e725191e526dc9b62ac821e481c722259447f143838611ec47a1bb847d448d12208752031478591475c1c212f91d547fc21e454859947ec42212f845547dc0ba44d51f302b809a0084a7b0778a7a26b51ef4618a8528bcab628b86d529ecab626d8ab24468a131c89179283ca122834a2b29e8a2946fc54a46f51eb13781ed479c966478d18a1cc51df04d82351f6c7da24951771598512145842e45d51db074857208c467f1ad867d475c1a207d51d32519179473c14e08d51bf25191be44651cb1558231469ca062828ab629489b629391a608749c745b81aa295821e28489c5120c422243856612049f72a389f5471ca46470ca8e26c51bf080917946eca0a46dca5229387312a8c5362a8917d453d14e2ac51b315b9149449c1ae14f912545cd17226d51271bf820e449821d410ca0628f8a9e1658736225895d409d042162902546bca52293512744981dd46ac1aa45851a71b28731239c8e623a8769468c422143519f1c481f545ccab628f455f1579171466c73228f91972ad89b62ac915d203c1ce2035193047822d463c70a1fc893d462ca3e461cab62ac518324381d210884c2120517f2408536259517b240854a25951770d2876945cc1d208c516f1bf87312aec9662a8cab22ad8a06164495b2568aba2a886c62a98a421cc516b067819200851672a98aa1458c52e083821d2aec94625689662a88aa62ae515f44c821d456c42212049c329489c1455ca4e2948a91454c9b6453cab6281495b2518959452c1ba08c426b00f82691f3c4ae1c181e5021c2561f380850cfc33e1da51471e487fd1e5c7961ff514320780da0cb513f243870a1fe89392a0c9e2272426f090826d0c9c0da0c94943090878a09943270908325021c0860a8493724d86de2504a7316283d5262c98a00347bb1ee88861fa45e717285e5265c99629c49db2a589d9298c81a0ca49eb2768a9627a49e70358325277c9de2a689e50a2c2460a249e32a589e127cc9de2a689f1285c90e12186e224e49d32a08a15263ca8227448472638a621cf483f20f8746211513b2ad89b53f4c06a1ef828d234c8d21e588ed103c40e0418171203c12a08b480b203874220246370b082aa3f4462b18d86da18a51371c381fd44cc6d2259512f0cd851544ac5f219f512726d8ab626b512325982032708a522b141ef08086e207b511f1c184a2248511b06c821d1cac6fe1ca51170908269) (q (packedGroup 6 0x3bd8422153850e11e825a3238299298ca62336ce7a3cc4a632988f25330c4b63bd46b722e8171167d39e3308cda4e7826a33b86b616784a21c181b223d854a27e8a1211b8a5a4708dba48781e613682ca39b459f1678d0e4edc5520ba459f12881b223d854a4748abe27d8dba11a859e106851123bc7a223b4a1326f8a1136ec4a223d8a5a27d911e350c46a236841a1154cef49a8f25336d39e3368cc33308fca36e43cb0cd83c9336d39e33686b532dc41616946b73508fca32d467b1ad886619e4cdb4e78cda3c084b64e392ca33b8e7b06a9209336d39e3368fca33c8e79336d39e3368a6233b4cdb4b28cd9441ce0e1f9928a4418db14e7d39e2628cbe3f28db54ecca3e4ebd18647453ab18d8d5d4e7d39e09a483320c87694e9c6363b3539f4e784b615683fa16953a31a38d094e7ccd63f28e7548dc3fa16c51071369105203c80e48d53933f28e8909ac26a3d48fd6344447f15289464af426b3d4847e09a8e2947ac0ba337c1a247a40cb1c380c90bec5f24d6426b33791d609a9391032c042169848a05782fa01d80c9337c1a208484de07b891a25e85ba0578cde3e8447f11f8e294e6c52616b447f11f8fa14e5d186483447f11f93950c5c2920c5447f11f8cf312d938d11fc91a25e847e4a98cf14e5c6fa1cc8a464708cde4e6818a4e5539b3f28eb54e5cd963be84a248653933e892a63ca538f1568c554e2d3522594cdf2628cdd4c1c5464c153874869383471916d4dfc51e454445b44e91864df428309c81ae23d8a5a27d8282447846a06288da106845929ec1ae29e51ff083852e47f4ab323c853a16691fe28187222ac537f14e937b499872248f529f1598a892d5c1a24a7479b069821110ac5ce1bc41f31b881f1061c42a06d818507dc6de07d408b06f8089172c25e09584850b4c0ba0b485c918cc632189879a17944cf07080b613381fd2d4cb522d580214a7c0c24a7512b2199129060c1ce06080210a0c1ae23d870629691c227d921e078846e1f5808e0a082720c647db1bd87d9496c1b24964dd714d8dd54b6d2de4b6521f1c1921d456c94645f426b12d9159090c24209a51cb06e91c94dcc94e14c92654bcc94614e9199409c63a19948431018841407c51e4bc4bb7409857e160901d210c1060de480705c816a02f86bd1ffd26a2fc469b1bf8c8d058c3f62014157004875e1d885ce1d5874e068821207b92964648fca0578156058827e21085ba19d845e23b89761a6886e1ff8bb6442480715485a51ffd3722f642d31d5874e20182d21ff5377255871a19380ee08453732ec882a2f4510714985a52edcbb62148bd1440c94e2518c1d3f8c1a20844fdb44090ce21f91050b4c6ba4db42bf0b88fe20af90a20b48fd9172c5ca173870e18b515f151915d087c6d20874c671fd831d310cc661a386a23104c67319869630f536f17285ce02e870e189536b1ae80c53f8c2e23f890ae0ac90b94aec5ca17392b94d9c712173890e07086f14d8c4f6467535f12b9311114c272114535b04986754d5d18a48b53531c889c539fce7e2628ec14d3c056218c7a6179485f218885e1da4a5f0668021091c246297534b014827d4d1c20e48f52ef012827d00ac02a03c466318e894619840d300d80d24bb826d4d0c35e0f14ec71518ec54cfc0760a8533b206832d49ac90249a532b17e86bd36fc53a14d853236f52ef4bb80f1375c54a1508dd501ac06a4ca533711982890f6c9ee0f65333207832d4cbc06e4cac7c20a3532727791411efc06e1ef828d4c8c1a23f2426300d826124fc71224f4fd715891dd3f2c106084466717b86961994c8b31d8c6e0084c7f053823d315c3f61694c5320888392b0c6f61a5872d28ac6f61ce46631a788521b089621b186ce1cb8a4a19846c32b08ac628a91ae19886c21cb461b013879a18685e10bac41616c42e30b882d60b082ea3f242e331482e20ad8fd5314d3223f346af01180cd1a6c69a1ab8c561aa8c3d1abc6ae1a88c7d1a6cca2314869a3224fd33f489254c8c2ca42652eb23c92e94c7c05e008531b1be87314aac6aa1cb498b1be85c74aa8731063c02e48f82261c5820a08180661b5818e17189894c5c6fa1ab8fd21f653131c181dd04bc12e05a411f4bf811e08d530f048812e00840b302c809e008530b1a792bd4c1c94e4af530324091e528ec0fe28e41c707191c94bfc1c608c52fb18e86694bdc33614352270739225484c56248452f320a894a257512324091214bbc98e26752df1be92dd4bac90235452e706c81ae34c52e319789714b7c70636452db36686fe3e952d70ed86814b4c9024afd2be1cb518f06b81dd1fcc55244b43430d08769188c60241b431711e843e0c545ab1fc84e216a89361b988ea18c918e18852cf3a886a23a552cb15392c710885114b0c4ca24385a94afcab228f52bb1c287f218852b745989b94acc0e600852af0538681016c54e24384ca456842224e847a1158452016879e0bd827d4aad17a28f518f01385e516ac976) (packedGroup 6 0x109421b00b8d8600b824a246821604c86fa35b829a21c86aa1cb8a3e291913a2968d5e34f820e10181060198d4e23d81b214f89261f6822a1f78d7e0438d3602f8169019c4b62ea402f092806600b8f3a03bc0ee3e2412b15384b632d897a16b40ef4b283bd019c02e3e2802e01987060e24067092806633c8f4d019c70609293860628cf24e4402f1c181aa092821604c916e4e18a3e2908a46062913a28891664708fca079802e0c98e8a0a6821221c86aa20a80ee20f88ee194864e41288de1c7863e18e84da086806604689a627485da04a931623d8e490c9c7060c9442704c824a246821635b8d4e0a688f621c86aa1cb8a4629689261f78d3613684122ea43bf2628ef10e2d16e4e18a3e062913a3f28f1e49f8e710cac29a21c8baa1018d3d0c9c24a085813245b8a46470921a0628fca3a284b60a68872493424b0e284722ad857a246898209290360fb86c9092c91a15e898211c824a1398992413424b2ad838a092857a085853a2468982419857614084720a98e7e09c8336402901a2508a820c9424b09284262628d550c9c32a0c9881e40083be424438b14e891a15e898241984720a9829240484aa40d838a0e8839e406909240093264cb44ab246857a2608992246857a11c84ba26b447311c8ab628484aa13f4a13393898a39b44ff11c857a246898241384fe2ad86ca2ad932239f46cb347898a33944732ad847212a8e6511cc47214e8ab615e891a1668ab228286ca06a91ae1cc8da612f89af260904d11cc57a246898211c8993162905d11cc53a246857a26090662ad904e12f84724048a7e26482c226b8da61be8a1129fce6e1168d3926bc99226b473f1cf8a7d2adc7262b191ae4c68a852a3c1323c84a8704c8f8929ecfca3a949fb147905d27cc78e09b49bf1a29291116c6fa11689bb28f873126bc56635949670c49071233c56641947cf1528ec50fcc5660a483f20f3463306891f9167c5f21ac863104cc59e04c41fb07084be07e472714e920d114c422114446b1598e510a0ce5a093c4ba0a4929d092c4ae1c188f214e8cc1091c1aa4828f09063c72626e413304c8d9105fc4ae29691c227d921e447935e1f3846a11b88ce05f824504cc9662ad853a06381321408f0223d84ae06a8706109891633b89fa29e8a8626b88ce05f846e48787ce091c24e27c824504ccab60638f0225984ae14e81aa04c891a2a38b9e3cc91fe45883d226f828213f8db9063c96604c891a3038bca0cd8982406824a0634ab725984ae04c891a3958cda15989822ad84ba43a4cdb33689663038422159850e0cd8bcb2f2818d303c96612b937e303818d395c53a2594e5310892f50a0c4ae06a937e4588f020a089bd2e7cec24df8e852adc99239b8b9e0634a8f06a818a4c489ae44e93463c9496704c8f4d063c4ae06a870623c853a25189662458abe2b189ae27087ce06381dd298c5660f3491744e91864de48ef20a93751d0c7422a347b71d5876224584290c1c30623b413304c859f068859d018c0621ed4a1323c894e1518ab504cc13228487f23b04a1329884da12392de15e82160a688f23948e561f7892612d8a5a2848ed1394c8f2136848e25385464998abe29689261f78e6133bc9fa1528469330c9222a1913a461920648f480b1878809298c57a085829a04c8d1e0fd88722468ba9172c2520968371109cda61098f01100ca6212c84a2392413304c887224692de1008e6234387de33084b63bd85ca4884cc30fd8ba9100c13213688722468eb21008bab25e85b92dac82620e4a8f1d4883904cc57a0858131298cd361278d4d031c07203148ef1ec836a4d2459f1678d0d1d6c8ee1d2c74a1d68839293c3e216945cb4eb8a85167cfca3ac443b17291f104cc26a167829a3898e2e2938d2a29888f61be818a12881ae251819a0698cbe10581321cb92be28f8a46149918629691c232d921e078843a11084da441808e1438db21ae81760ea82e104ccb6e2da86861a8868e38381323884a6334a8cbe23d818a12881ae25186fa1058dde150922e4af8abe1a191c20788db60238a8d293cdca32f894623c86fa06681a612d8cb614992be1a186a21a38b6a2db8e0e38885f236d840e4d6928d0c5ca4e05e429b0a6898a0c5447b1a3872d04cc5f24d681320084317364829a1288706167818a1528a790a6c59e09a8a620a68316353429b09a859e29883162ea84b6153819a0698422143847a0968b360a6413304c80a205d4bab0c593a92e6c1264a34a8f04181790c5c6fa062916e28f8a4646191c2486848e0c58b9a2a388f24e2852632d8ce52a3c6fa062916e29191c248684b2123854e06681a6108850e11e8a8e0968baa0a64b9b0c586fa062916e29191c2486848e2e688f247985263158cd52e6d16e1be818a29191c248684b2123854e06681a6108850e11e8a8e0968b9a0a643174e9916e1be818a06a8a4647081da023921a12c848e28f918623c938a482852639483fa0c54a63364859e069819a2988cc2))) (q (packedGroup 6 0x16c429b08389c508cc28204741f31c480f603f81f202691f245a81b646741f307c81fd001c7c2207800507ac79220e41cf05283b24bf41c706e822d060c25609683c5056c56a46040cb07084de4758cde3f886de032410b0688fe2337830611340e71bb823d038c1ea011830e05680c5037ca264618a961b38961030c6fe479404b01280c233e85520308cfa014829a16c405334380de0b28d161be841a33580c233e804a01491ca32f81b223d8d1a15291d22af8a5a27d84de0688d4224840df0b28d161be80c233e804a01491ca32f841a33588f61278cca1cf847e3464053343804a0308cfa01482ca345841a3358cb212887062c08afe4e18cbe15581c608c81ce037821214580e2008810a33340df08c823606981820398515014c18a0b28d161068cd632c84a201280c233e8b022bf846e32f855608d81c608c82120378d061ba81ce1458022343805201083aa0ee897a0af838e16942bf0b28d161068cd623d80c233e84da1688cca0b882be28c88be19c93a111bc2ca345841a335898a343441b10680490b2c0c233e84e20128a4e33342c31aa8735012c04a343429b0f88ccd012c04a3448cea14a8cd648b8ac646b829a34192aa1be86fe345850e32c404b33a852a335922e2af89f6296890215080c233e87fa12384da13784e23328cb234592da48881ae4a9846e32f82ca0ad82c215883fa42a8fde08d804a03147fb0308cfa0fe8cea14a8cd615e82991cfcb5633f86a2341457b15885a514accea0308cfa4a988dd126c6fa49844931b191b508ec73e23840c308e8d12346894634380c232f92a633a841a335917a49685c63418a3e04386f61cd8cfe1a1912a4e840c33438d1a0308cb21bf87322958a0e124848e12644933468d0e0308cb21bf873228f91864568cd614a8d164dc849114acd1a34380c232c86fe1cc8a3e461915a33581d215c8a56283890e122829233284a6126c49a33a851e14c8591126c0c232c8d1a34386fe1cc8a3e461915a1068cd5030cd1a45291da15b80c233a449333a841b11a8ccd0c8c41a29e40c3335852a1478d0e2ac8cb215e881a250859612684923458cca0308cfe1bd93561cc40c30f487fa030832209c8ccd2acc6fe46e8ab115ecd0e335848e2508a0a46b87324c686fe34584ea32c450f06e823f06884ea467423b346823a33585362e7423b346823e33a853208e423f343857a2ad853a32f823e31f810e342850e214869e19a8a3d2e7cd0e335928a2b191ae1cd86aa3414ab721c8986233423b34389464a9851e32f823a4104aa31be91e24dc4a0728191ba46991861b1920508ed18608e8969245c56245240ab06f80aa44d48df1578cbd22dc4962a8481b453922d1d4c8f212b8ab908ec85215c823a34246e324588de28f429b49a8cbd091c2462ed829a40f44771b8847602046f31d48801021c81a0cc408302182a202086f10d3c8b6451428f0d383c5001c28e001832d2acc4962504aa7125918d2a0c562473423b074814e08e4a7f15c914929ec90233b4a631d09145293c5522934a331be8fd1284c56216d422b08381b214f8229274c2ba4cd49bb462937126bc6fa1ce466b289918619a49a742990b20b0909d19bc57a00b466b19b866a1b391ed264c4c647d417f28f91864dc8a4623c81ae14d817d24fc4f624f494314a9201249c53a0884917083894e48a8739088d18644e822123bcaa64d145ab1c285a917ac5ea1b392761a048df083918644e894e457483f14e8852087450f14387351e6d17a1e647db14e9195088c222089872244c421f44e918625a896e1c8821d1e6ca3e1cd472745c87351b2d1c6076467f251895d194c5da3c1463f46b916d176c6fe17145871bf938515fc9761328345153c1aa08944ab15984aa45d44ff1be84fd0bec6b20be42971be82961cc450f1a78d090a5ca3e4618725022c29602244ff24589b912ac29e0f341cb13181563f881a203d81c911cca4a2b0443b0f98195109c4be06881ed100c7de48843db1e091150efc3be41343cb0a48a61099c782099431f023831d0efc99240d438b28c83d90cac5ee28a8a3e28992810c9c84a065c5660f2418706581850a6c57e16190210a0c0fe1e642472ed9051086c25e096850d00bc24a00b8f5907dc13e19f415f0f9816904ac53e271402f04a813200b81a229e412b00b81a204a802e47a812a057802d072c1ca07d415f3f284de337821205785a614986fa4b3872e4e58a3d07dc4be07081ee07d843904ac02e09281a24e44067023930e05a402f019802e123824a24682160ca8d6d019c06600b848e092891a085821a0a6812a21c8baa1048401086c4b2128824a3b7824a0a0406700b84a2019821a0918ef6123938d091c4a2123916e28f913a4e382464d18ec9091c526315421b0928245019c02e12c84a2123824a246821604c916e28f913a086829a21c832601985a64958ecd0c9c4061048e45086c13245b8a3e44e824a49c8f0900bc02e361821a4b7802e092891a35b812a) (q (packedGroup 6 0xff810e0658b190a4c69a3018c022ff86f611e8a3e291918628691c20ff885a21585c62f782924d98b210a4c53a1bd8ad621c85be06a938a23e860a02380962e282921348c6508fc9761a6823e4ed8c0108fc97617b86f60c98c0611e8a3e44e89222c881aa0ba8526156923e2f787162408a2d055c69a08f84320d1841625d849217b86f60ca85520558b321cc81aa1548a3e44e8a260e29245124c976105869a30f85520558b2e1ca8a3e28992fa0e2c10e0c143470e28c220d187350e2c32a0e28c2510cc69a10c40e71a68c420148c86212823e03984332d9832a2d840e71a680e630f884a310838a0c98c250e2ca2a0d1c21e28f40e70398c850c9c9764ed40e721c83262898a3e11e86f60394327212887226f80e508fcc0630086f626f8a2608f428f0a380c9037c63a1b080de2588a3e1b1872d0c7c56e44b8ebd0b4c7ea1dd8772192428f0148afa2bb82d22c2828e25d831e15592350c7cafa321868e1c98afa0b48b0a0a38c861a380522bb8ade25d831e21283262ba8902152911a1c8834625c84f62b18ada46b87290c9c68e4b0832a2bd431f0fe80522bb8552005801a05483070f382a325d8756005834615f84f20a8428f321868e0148aee00680162bc828e2b781521cd8a3e2b983ea45e821e0c98ae90a3c0522bb8c862bc868e1cd8a3e461828e2c442d33218afa1988b110a3c15a4568ae9093c8522408961055c4f616d40cb2c3805230680ca329891e46c8b820558c5a0b4879a2fd41573218b0e32080523068ca61bd815632b88520a341570ff86f617b863a11e8a3e291913a289866626f810e21281562fd81b2240867248541570658bd5032cc823298c862d086fe2c38052306847a29191c20558c362a48b422c380523068b8206a80ca2d0818a2a981de2fd84a60938ba5055cc861bf847a29191c22c380523068a922e083f615485a6123921a06280cb3f28bd5014c05203286360e240cb0e280ca39e8b39032c306055838a0c1831e15680c9055c4de055438b2db8306321838a157894e4b78c8e10c85422fb443323c92be1a38c750e2c9160c1431f49a8ae90b4c70e13382d10c1cc8e0148c2a32186fa004801e006801626e847a32240530148c990b8c13231e428f4aa8a4a26f410b06e82e1039cc961a68c4d014c0e60c7894e0148c2e2c98af21bf810a2d791da2f889021508c2e321930a30c869a31092bd08fca3e11e410b039831e0148b2608f8c2d014c012007801a005828e014810a3f5871a2d4410b2ba855e2b740530a3810a0c1838a2b7805225d84e216c40530a3810a0c1838a2b785621508c861d7875621b8b0a214805243e438b1bf8c8615089022538fd62d9868e4af43070a38b063f58b710a3c10a08381aa0a3912208f8bf10a3c4ca042823e4e38b0508fc5460a6410b0398ada039871a2c7810a3f58b15042c0e608391be2d140e7164849203981a213d85020078762118843208481ee11384560c1892a16e40e716484f6140801e1d8849211884320e28712004875e00687561d38016039886e08f86ee06e893a0548cde0688fe2113810a0a382a24d0827d0a3c75e00682720bc828d039c976039893d164c38a0c78af1124c38a4d98ae90e2c31e2488c290c7c38a0c78b3a16484924d987fd124cb720e2cc8616484921658b8614b8c86164849216586e21a7838a3254597252859614b820e4664597004801e00680161658a3e461922e4d98b51165cac21cd8b621a1936e2b74493164831e2c5820e4bc831e1648b1614b84921b845930c7850e2cd4493321869e2cf838b32186961a192ba318431f3218c9e0e285320c7820e2718c8d0c7c492129848e252851e26a853224685be2b28b722d286fe1cc91e62568a3e2918a561b488fe23e88da4618a1a4708a0e44f896a27d85962d888562df83d218282921fd831d124c532147894a4df85922ae8b721248a090e2cc86327838a323469b1ae92b90e2c5321a6851e25285be1cc8ab2479895a28f8a4229588fe23e91864598a0e25a89f6257859216588561df84a61b58ad20e246d72958a0e16484a62958a0e164848e15c86d64778ae1182c5ee1a58836079860a1dd84a61fa4623188908527dc94e49449ab004801e006801626a8b522ac8b7126ac51e14b820e45489c61258bf1250d14a24cc526126442b24381d210a492313d8155247c6864db8c4120dc6f648e483320d8831238c94e499918a4c648df1cc86c6455481b14993010f0c7de20642570fd825a095813615883c1206c69e28c47fb21480dd1edc2ae431473f04e822d1c6c4ca4e347070938e45053c14e29446df0e983a208d46d7074890e26a46731c586d516cc3fa28445a302e91f602a81ee06d931d0b5d0be0b590b515ac56a1a5923115ace9a1a38e8d14ac6e624c449f4259086247904d11fc3de0dc421f14e821d11bc13649b441310480b605a441b1be869610686662898a99106c6fa23c871a4af430f06e82c90b8d1da1ed42cb04d822d0afc3f6) (packedGroup 6 0xce80e90aed01e4ad91a9083c20e3808532379420f14e85463c3418f083818d0adcd8a34b813236842ab3db802e382409724480950a8cb9a05c423f1ea8c5106fc5ce06f41cf09681cd080c20208f429311c863a0a441bf1d3876206f40ef17380ed0a4c68a497428f19d800d093c00e4c3424b12e845107fc90a2418831079c53614c8ed106fc1e64ab800d026c1be02681fd08ec2720cd847d08cc70e02e859d074c89241c418722e8381056c532147823904ac79e1ec893903bc68200340df03b8f3a03781d23c740ef03b8e1a04a8916361412b0378f1e03b8e1a1578ef2150890204a8f8903bc0de3c792a63e240df0568c7631b80de386804a1558231037c0de03b8f91037c0de056c24a3ce412b0308f95037c12a36181861c484e23e28c7631b815a28f87321cd86f61a18f720378f8e1a78f8601282fa17c91f21688625056c12a36191ca386917a0a3412b1388f8a1bf82a228f91860a48e1a056812a3bc89763e58f8e251824e2a08f850a8c7323e242933e292ca1768ef1074cf9614781d10a3d2ca3bc41d30748f1e092c24a386856e44b8ea1074c04a253824a38682923dc8f8a0a38f8604e873e07181d236188b63bc428f253824a386869628a8a3e461917e0a342930928e1a2538c7631b880e36188b60a3c46e3bc424b3e5828e0928ef10a3cf8a14e85da26289023618f9206884ea3e591e61bd8f720a2d296012424b3e2828a38692a6092428b0a2824b0928f1d0a2c57214c828a4528d850a2cc7231a851e08e8f8909fc5664b1424b11a8ea108ec9461d486fe25687324798a3e29088fa23f9186459896a19f877e205823908fc54627d404305d804205c42371f9822723d8a31088c4ee46441f717381f600342071b6852907bc56a3ab8e9e1a88e91079c866003885d052c14a08d41bb3a0854636d41b317a860d02bc0ae07b419740786aa4a6418314d92d1055d18646b88dd054c87a222902d04ac55616b406b03582b201a41170838129044c1c2264410b1e2826d029c04e218406b207806a277832d022c0a602240e706084a9037c97616a40cb14e87cd025c29e1224093025809226982ba0b190ad025c0960b582ce0b790b9025d09e42682e642840930aa82b61ed401b0f589ea0a2401709c88d1003c0920038016025801a4b2898a2fb409700582e20034093005800e024802e2bc4093005824a00340173238b6e00580533f58049006c05230240172db801a00580522ff8b2200386fa1cc817e4768bdd006c0522db80160038c8606e914a08b8526043801a1068c01006cb6e1c3800e2468109005c31e321800e1be801611e8a3e461920e149912e2f1401715b912e2ec400f00380922dc805230480ca1d7801a1d5874e00580de30b80e60458156328886e06580963ff81523158c7a20e84ca20a8bf215290f5025cca21d7874e0448bf21528c7a20e8095065c00e0378c2e0148552304415700380de30b80523048552032800e0378c2e25d82ea2c1411700380de30b805230480920328c8600680162128852328897615482a20fe82ea05483cd044c10e2c183f60658bcd039c00e32a40df00380920148c12037846a2f340df2dc8bf22c181b22f393220cd8b3a14684960c8409300380922c1409720a90f5024c0520038a92304400f32180ca0a3800e024805203980de0258852305869a3008ac228f918611b8bde14d928a30740971a3863a1b0809625b85362f7842a1c2832a30040df32180521a38bfe044910203741131d5884a2148c16158841625d813648485b20f386ee13c8475039c28e2a4800d025c68e1b186ce1cb8a4a2a540930148a92301400f31d80ca0a3800e3218092014875e1d5886e0258c160398c3204489222cf41130398c321a386fe06a872a28f913a461871a3be854a485890208987161c892e228b40e71a3853a1cd8a0628f892645e810e3be93662cf80e62e883ee0f240e7129859a0f481962f440971d7875621b8c86024805202580e61a3873628f883e1a3873628f8a264be810e2ff917a2f8843a3a240e72148c85025c75e1d5886e0248c861a3805219888521cd8a3e0fd866a45e810e2fe8c1e0658bd9024cb7e3218b661988b85003c28e03280523218012007801a005869a039800e2d98b5a2d886f60ff847a28f8a26461902604380922d481962d340930248b5e4568b85024c3fe1548305003cc8601480ca0a3869a31080e6055823e0a4800e032828e1a68c42024879a2f940931a68c4228a8a3e45e8bed003c69a21c82221bf827e003873a28f892604383f1003c1aa1bf85be216885614e93521ce91ba18f938228f8a422918ac624987da2888a1a4e2810e0458112197865a08188fa0258b962e48ace0b4860a024800e1758605025c4a6079859a02583d20658bad09fc1aa1bf81d6004874e0058c2230985ee11e8a3e291913a2898a1a0ff924604383f20658b8e033827e02589b649082e60b78fcd088c2221208b25088c69a4d98b2e28a853a28f8222)))) (q (q (packedGroup 6 0x7cc38201641ef09e8059078c37201640672538065077c25e09481a213a844d061c18601641b73f884ea06d41db0108e01022d32201640072768005003c00e022418f003818d061c00e06141cf003822d072c00e07f41c7003883102cc00e02c41bb00381cd06dc00e07c411f003811d06cc00e23941af003916906ac00e1da40230038021067c336016419317e8801058c3aa05a414b172805904ec3760164107041805904ac00e09692b1049cfca016411301683e6012401f0f78059003c04a00380130f98059003c00e044875e1d38839003c04a01681060de812a049813a091800e004801e1d985ce08a92d504ec0420448c32309882a30e412b012805a041832e0844127012805a04182120e0902e4168126162844241241270108c29044c1f601240430108059039c37a01640af0df805902ac22a05a409723a812a117408b159809645d405b3ac808a0168db6026ca92012408b3a0808a34f8bba2f08ebe026815a3a2409b012809a022c04a0168db6071810e2f18bbe203813a3a580de0a48ea9016c05a39d85da34f854a0228eba3af93021bd8e9606884ea0a2405b02a808a3ae8bbe02b805a3a240af02b8d3e1bf873228f81aa02a808a3ae853a249821e043884a13087061088a562838a4647084a6077859a06283d211384561ec80e502bc0aa0228eba243871207084d610881a218c848607e844e23a82f24bb40ab4a98e81022c04a085802e022854a06e92ca39d408b00b84fe34f808a39d80aa3f8408b13f8d3e23c86fa044808a07b80ad022c4c602240ab3f58db60378bc62ef85da152890234f80aa3aa868e02b86fa3ae84f607c40af4af89463af40ab03780fe022823212384f613b8e963ae8e461a88235026c14a34f408b2f18bbe02a8e96037808a3ae871207c8eb202686f61a881261cb8e4628f8a464618a1a06480ae4d881b605841932ef8bc602a8e960228eba3ac86f603786a21cb8a462868a3e46181f21c4809a0498e460678192058cb9a3ac86f60fd816219e816a3a08eb602387e225381b1022cbc62ef81ae391822206781922e684120228a3906bcbbe2f180aa3a587e61c080de3ac86a21cb8a4629692220728e7502ac0aa4a582fa45a412713e84120499169052c14a36d85da33c8e75052c2822f18bbe05240530f4805203b418f0968341040c10243390da21e90dd040c1022238882439410304090d103bcfda22288964434053221889a4424043014804a4e3823e01280ee014840616e89760108fb606b81e1010c23e03b804a0148cb6149932210185ba25d8fca4b6818a04185ca066828236781da010816208a818e37b840e23c832508fc04a014938e03b804a014840616e897608f80423e98a86389423f01280ee3f2805232d85264c8840616e89764b6818a04185ca0668282010822a10386861cb8a3e4618256076823e4a28dcd095d2ea455423f25188f24af80de2db86861a3840e2e68e21055c946055895503bc23e012810610185ca3f28282066822a05c816a03a80ee09582c60ba86bd08fc04a101805216981060ed884208f8371095c6b2028800e0b141db1bf938245b81aa0768a3e023913a0c18169093c6920a3885229d889d08ac13e093422703e80e906bc0520f88579063c25639040670639345014c05212d804a13784e20198fca06287f21238e2e06b827636791260ca41af3598f321768ed5019c4b60128fca0628106019840a1fc848e13792da0898dde3898d2a372894a06b8542240928a4af8abe1a191c20c54227019804a1378fca4b6818a1fc848e089822a2a18fa508ac2a214f89024a293062b18686270840e0438229089c2be089432f1108381089cf2e2a38de1019c4e201484b601941e338d81323e640670198fa60198e262a1806713787f212382260cb84063f28282062806635485863734067062833e066832e04185ca4b692e60d18b8234c834a29191c201981e10d2ce3a4aa8e1d0d1c18a4498d990cfcd621618de90cbd2da1cc8a3e44e8cf6338927e331422713784da1fc848e01284060418fca0a085ca062819a0898dca0a8c58635342270cb833e44988f638a8db22db87de0f082260a88e210cfc8f63658d362cd87de0f0822636382a31a182a10cbcdde0afc586357429f2628ef909dce363e681323ed42571948da906fc6fe06a86ca45b41870e0837a09e833d016c5521388a8a11a91a20a783ae01683aa0d280ee239408b17d8089052c562052410321d90d5010c25606f856210282be0528136040827606180410afc5620af428f1a487f906fc76606f40e703b80e5010c28e010811d0c9c94e0c9432b3748e7a3c141572a781562aa43271a192bd032cdbe0324323397802e36b431f348802e35d40cb032831d052d2fe052420308092710c7cdd6370415f04d815d0c1c10e153428f173828d0bac07a1a042e3112893508bd22608b400727880050b7c5fa17842d71f1830a26c42cf0b389990b4c5363be42cf27889e50b1c28229740eb) (q (packedGroup 6 0xda415f01d81f102ac07608481a6066811202a412f044812d056c1f6003414301d8112010413f0048ddd04dc01238b400f004800d012c16e012412705d804903fc0fe01240bf02f804902ec0ba01241230598049047c13e012409f0278049004c012012410717e85dd00bc61200b4103185802d03fc6b200b40bf02f802d025c70a00b40671518065003cfa2025800e1bf873228f918608e80fe2dd8b7a056915a0478de503fc23a0258fa203f8105003c09603f8fa2040812238e800e0b48499048cfa2041c2963eb410303f8fa2076828a003829d025c0fe3e8833a3ee8e3e262845a02540ff38a8fa206d8d9603f85da3be40ff06d8d963e8827e083829a3ca402b1628ff63fa802a43040b702d8049022c08a01240b318a8371004c10604d91de0b286ea02c8012040868102cc136492810607d80fe052816a05080b1040c3b621a86de03b401304d8012041880603fc10601040eb04981e1034c6223f140cf40a907a41c901609e9005031c07607840a341d907a21f9029024c1fa010407b18b802d01dc106012404707c87a20db40430848122011814a06681a2010822a031404301281ce08481a20348122023818a01082ce0c782e609581be0a04043048821205c81a2010810201e8076034814a0b8809202881f203f88a620981ca1f4815d028c212034814a112843e24d88d61fb8185024c212034817201082e204881a20408076073817e22a88be112843e28583ce06782a1010c17208481a20348122011804207f80920be8935024c61e09d80ce1af81ea01e86820b581f1010c172084812207380d205282720ef822601080ea008404309c83be0aa804220a8322202807601e80a2024802e1af81ee1f886823149111073c212048804605280ea07341ff23a844a0db412b05c8049034c21211081e20488046066812a07f8446034804a0488212011819a11081e204a81f20de8171034d0023fc804a028900a034876e1e2878e17890fd07fc21211081e205281fe008437b22e82f90ddc3b2078417b05e80490b8c0e607888ba22c82e1048c12e052804a05a8212048802104bc12e01240ab05280aa012416b05a8049024c0920ef8321058c1620124373180802d0dbc1f22da81e10dac2fa41742cf0c183bd077c3ba0e981e100ac2ce00a404301081dd045c042045426b0108269089c042089432301083210c7c0420c740cb01080c9083c04208342ab01082a90d9c0423b943630108f3d0d7c04235a435b0108df50d5c0423b643530108f450d2c04235b43470108f4d0d0c0423d5433f0108f490cec0423da43370108f610cbc0423d6432b0108e590c9c04235e43170108d710c3c042351430701089810bec04226142f30108e050bac04237f42e70108df90b1c04238242bf0108d210a8c04215d42930108ee10a2c0423d942830108f5d08ec0423d440bb02e802d06cd08642085fe41b417f1ad81f103bc0e607887aa20e40c320a9059016c52e03b402f05f80c200b805a3de417f05f8042030802e2608f8227e8f1505fc0c23dd8f123128c463df815a4a98d7e1438e0d047c27e3be40c30108f3500bc02e030866e0c38e0d030cf760308cba0a58d01030c02e3dd914a149849a06c88e23c6402f01280420308f761be802e05f8d5a2ca8d26299811e352881a360417f3dd80c205f8f761168f1a3178e1615b811d030caa23dd405b09f8f7606d809a0308cd2016810608e40c324085360308e161768d81030c0c235f41b706d804906cc28a06c891a0a08d010a2c91a0108f7a3dd8296262853a26088ce3bb42833de8a92010802e38341b306c8e12126853214d8dda09f8dc506ccf7606c817f35f8c4a31188f245b815a030817e3c485264b18ee906cc9423dd415f06c893503ec0fa057427b1de87ba29a8a6e27889ce4cc800228d415f07f81e1050c0fa05080e9049c436146405b0108ede016808a3928dca3bd8d4e129812616140f70108edd016cbea09e80f6011813601640f703d815d09ec0f608442771d186f109cc04225f405b01681cd077cf4200b8df106dc1de06d41173c28f4e3b78d6e0458df900ac0d600a411f0a0811d09acd7a3828ee61768f61058c386058424f251882a093425f0bc933d086c2e629c40ff23088b207c40f703d80fe04d81cd071c03e27c4147051805906ac56608685124a8842e06a41270628125061c1c607d8185096c1fa07c412b01c8129008c1a60668021070c19a0698129040c0464da86ad03bc6fe23b4053040805222480ed025cefa003cfa2365800e29f8e29003cfb2003897a3eb82963d484c64e68499003c90e13587120708c9206880964a9800e3ca4257010802d089c26a3d9405b089805903ac0ea016418f0638059057c15e016423b08e8059072c1ca016424b0928059005c01601641c70718059094c35e01642470da805908fc36e01642370d9805908cc362016422f0d48059088c35a01642170d5805907fc33a01640fb03e805907ec27201641f70fa8059) (packedGroup 6 0x1d801a0d54047037894601f809618e814e04f87d62878a9e192895617488da0818079001c036001403b037801e01a80ea000401f0b9801e00d80fe001401f037806a00d804e0008fbe01d82123fc802e41b80d21918642423806602880861e480ca01b810610f801e040401b0448017009806203180ed002c306006904e00e8016002801238c808a0ad813a12584a63bf8e6a00781fa01180d500ec01600284ae04c801201d8fe234b4017017800b00292a6024400b0068306002803a01f904e42380160d2807212884b203d80d60ca401701c849e02981a2005403b002803a05b829100ec0920128799002c09214e814a2908a2228f9186012807e04992f2249915608781561c7820a23f88ca027864a19385c200e878603c899e2668846268800a0464093004804a02489ae290916602680fa0b9409b01d8092009811203b89320314093012801202282f234c812a00981121bf807602380ee251818202887460368dcd006c00e006809a042834201282e6024816e03d40934ec89ad006c00e0d0834601289ae1be8a46296801a13984be0ca811603d401b003801203884ba0068329017c012042400f00d80aa252851e00380fa04a8a9e2ab91862838092030805e43b409300d848e13084ba02990f214c896a024858d02ac076044802602a405307c8052078404701d8045023c25a010404f00080760238012048804208480b606283460d281be0b9400f013800d041c10600340eb03a800d011c0460034103040800d03bc0ee0034153059800d053c24e003414b0b0800d050c202003413f0a3800d04ec2ba003412b065800d049c66200340af02b800d029c0a60034117100800d028c0a20034087021800d01cc07200340fb407800d027c84e0034093221800d01fc82a003406b1a9800d012c6aa003403701a800d008d2a605b400f056810e01d8212024800e03e8021003c15a07c804200d809e003804a01f8169024c0760568091042c10a0ba410f01d8149042c36204c8281017c012017410721c819103ac8724ca40ab03a80a9011c872011410321c836d03bc87203b409b02680a9038c50204540db06a80a9035c24a02a40cf05380a9032c18e02a40c74a880a9030c50207940b346c80a902bc87207a40a721c8a61028c8721d0408721c874901cc8721d6400f22c800d01ac8720be406315980a9017c5020a840574328fe618090e1014c2220588049013c51e030403f208868100bc03e040806201d802e050801e05881e100bc06200f810200b8076044804b0c6804100fc11201d806207c87a60b7805e0844037027817900cc092078402706780a9006c11204f4007044810601d821205e812a01c80be01381b20c281c20784003420801a0099016001813e00d800227289e200f904600c92860e6807641e821245080e23fe403300f904600c892e09c403f00089ca278800604f801a009900640582ae403839a41e83964508ff9000c0264018002071906900dc00604f82a600c8026401800241a803e3f080520ac82da40390461f2892e0d3879641d907e0128109001c01a40590560018526141851602a400700d902a41880060e89079001c026401800241a801a09089ca40580060e4900d00dc02600683d20314033009801a07d813e04e803242088a2033891a0c14033009801a07d813a22b9081000c0020068026401861a3f0803200d813a41d878209b804b27289e20069016415933a10780da1418ffa0e7906100dc0021868fc20068026401901600d823e3fb804a3fe8396403806a0e9907900dc01a0098035000c01a009800204e80374d381e1000c02640190721de801a405905607d800202b8fee1e980d600d826e27289e2015850641880a6012839e3fe40570cc881220e400307d823e41d800e41c887641e800201585e5000c01a009900640590561eb907e25483a241885061488a0227f898e278810a0008085009c026091801a415821210f815201bc51a02a405341c8fc202c9069009c1fa041401b006806e014800e07d812a05e81060ee802501bc11200690063fb905604f902a04a817a0dd810607783aa418826241e900e16089ca27387c227689ee27483d64118886259404b0438049014c01a08b823240a817a41d81060c28175009c2320c28051006c12640a813e08d9076094900600680260f689ce27b806e0ee80a205f401b049902a08d825204f806e06783ba0ea83b206e907a028900e41887c205c801a11880c9049c38e01bc2163fe813e40a8126041825208d900641d826627289ce27689ee061900e01b932e1ef828641e90720c4904611983b6418418741582fe0c0904641c8176086417f04f819e05c83d505dc896074417302a813a04f90564019076160851e1e0906209989d6265882e20583b641e4153405850a40e40a3028815240c8896422416f09f80a904fc2a6041405301488c600340ab01d8f2605b8212062813e06f808e02a410701d8041013c04e041416f0228d5d059c872))) (q (packedGroup 3 0x37400f04480de002800e00d83bd004c076084811204381ae02d812d000c06a000400b002801200682be00792a60c5400b037832e002802201a80ba49e4023037832e002804e49e401f00780b200e82c6037801e00e8336012804e10980de00e8336012802100ec01e06d8039007c0de006816e0c3801e0af917a28f814a0c5401f033801d00ec00a03740231e68365007c0de00683260c581260d7401b00480de075801a246800a04282c60088269006c03a00781d60d0801a0b1833e09a814205b401b037801a0d681260ba401b00d80061a1801a0138045006c3524a985da) (q (packedGroup 2 0x154003007802a000803a011800d000c02a004865603a8001004c01a01d80220518112004804100ac11200a807600c402b00a8232094808d00ac15e209823602b804202f8236014400f0038135002c02a0024047016800900ec06a03740230038f9d007c00e3ea401b0038d9d000c002) (packedGroup 1 0x448002001802e01d802a03a811e005802600d80e607880ee028886a00f83c61b686e609780820bd81520bb800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13952 : (runProg 6 (evenMask 217) (s13952,get4 s13952 0) p13952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h22 h42 h63 h64 h78 h80 h87 h90 h94 h127
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xad:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xaf:=zu 3 1 [2,7,35] (by decide)
  have Xah:=zu 3 1 [1,7,19] (by decide)
  have Xai:=zu 5 1 [7,13,21] (by decide)
  have Xaj:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xam:=zu 3 0 [11,19,35] (by decide)
  have Xan:=zu 3 1 [2,11,19] (by decide)
  have Xap:=zu 3 1 [7,11,19] (by decide)
  have Xaq:=zu 5 1 [1,13,21] (by decide)
  have Xar:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xas:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xat:=zu 3 1 [2,7,11] (by decide)
  have Xaw:=zu 3 1 [2,11,35] (by decide)
  have Xay:=zu 3 1 [7,11,35] (by decide)
  have Xaz:=zs 6 (by decide)
  have XaB:=zs 3 (by decide)
  have XaC:=zu 3 1 [2,7,19] (by decide)
  have XaF:=zu 3 1 [1,7,11] (by decide)
  have XaG:=zs 5 (by decide)
  have XaH:=zu 3 1 [7,19,35] (by decide)
  have XaI:=zu 5 1 [7,1,13] (by decide)
  have XaK:=zu 5 1 [7,1,21] (by decide)
  have XaL:=zu 35 0 [33,51,3] (by decide)
  have XaM:=zu 30 0 [28,26,62] (by decide)
  have XaN:=zc 2 (by decide)
  have XaO:=zu 3 1 [11,19,35] (by decide)
  have XaP:=zu 6 0 [4,14,38] (by decide)
  have XaQ:=zu 35 1 [33,39,51] (by decide)
  have XaR:=zu 3 0 [1,11,35] (by decide)
  have XaS:=zl 31 0 [30,29,27,15,63] (by decide)
  have XaU:=zu 27 1 [26,19,59] (by decide)
  have XaV:=zs 33 (by decide)
  have XaW:=zl 29 0 [28,25,21,13,61] (by decide)
  have XaX:=zl 35 1 [34,33,39,43,51] (by decide)
  have XaY:=zu 31 1 [27,23,63] (by decide)
  have Xba:=zu 27 1 [25,31,59] (by decide)
  have Xbb:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xbd:=zu 30 0 [31,28,62] (by decide)
  have Xbe:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xbf:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xbg:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xbj:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xbl:=zu 30 0 [28,14,62] (by decide)
  have Xbm:=zu 35 1 [33,39,3] (by decide)
  have Xbo:=zu 27 1 [26,11,59] (by decide)
  have Xbp:=zs 1 (by decide)
  have Xbq:=zs 30 (by decide)
  have Xbr:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xbt:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xbv:=zu 27 1 [25,19,11] (by decide)
  have Xbx:=zu 30 0 [31,26,62] (by decide)
  have Xby:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xbz:=zu 5 1 [4,7,13] (by decide)
  have XbA:=zu 27 1 [31,11,59] (by decide)
  have XbD:=zl 35 0 [34,33,39,43,3] (by decide)
  have XbF:=zu 30 0 [26,14,62] (by decide)
  have XbG:=zl 37 0 [36,39,33,45,53] (by decide)
  have XbH:=zu 31 0 [29,27,23] (by decide)
  have XbL:=zu 30 1 [31,26,22] (by decide)
  have XbM:=zl 31 0 [30,27,23,15,63] (by decide)
  have XbN:=zu 27 1 [25,31,19] (by decide)
  have XbP:=zu 30 0 [31,28,26] (by decide)
  have XbQ:=zl 31 1 [30,29,27,23,63] (by decide)
  have XbR:=zl 4 1 [5,6,12,20,36] (by decide)
  have XbS:=zu 27 1 [25,11,59] (by decide)
  have XbU:=zu 30 0 [31,14,62] (by decide)
  have XbW:=zs 31 (by decide)
  have XbX:=zl 31 1 [29,27,23,15,63] (by decide)
  have XbY:=zu 5 1 [4,13,21] (by decide)
  have XbZ:=zs 35 (by decide)
  have Xca:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xcb:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xcc:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xcd:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xce:=zu 27 1 [26,19,11] (by decide)
  have Xch:=zu 29 0 [28,31,61] (by decide)
  have Xcj:=zu 31 1 [30,27,63] (by decide)
  have Xcl:=zu 27 1 [25,31,11] (by decide)
  have Xcm:=zu 30 0 [31,28,14] (by decide)
  have Xcn:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xco:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xcp:=zu 27 1 [31,19,11] (by decide)
  have Xcs:=zu 30 0 [28,26,14] (by decide)
  have Xcu:=zs 32 (by decide)
  have Xcv:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xcw:=zu 23 1 [21,19,31] (by decide)
  have Xcy:=zl 11 1 [9,15,3,27,43] (by decide)
  have XcA:=zl 59 1 [57,63,51,43,27] (by decide)
  have XcD:=zs 18 (by decide)
  have XcE:=zl 38 1 [36,34,46,54,6] (by decide)
  have XcF:=zu 27 1 [26,25,59] (by decide)
  have XcH:=zu 19 0 [18,23,51] (by decide)
  have XcJ:=zl 22 1 [23,20,18,30,6] (by decide)
  have XcL:=zu 19 1 [27,3,51] (by decide)
  have XcN:=zl 25 1 [24,27,29,17,57] (by decide)
  have XcO:=zu 54 0 [55,62,38] (by decide)
  have XcQ:=zl 37 0 [39,33,45,53,5] (by decide)
  have XcR:=zc 10 (by decide)
  have XcT:=zu 18 1 [19,22,26] (by decide)
  have XcU:=zu 39 0 [38,37,55] (by decide)
  have XcX:=zu 19 0 [17,23,3] (by decide)
  have XcZ:=zs 23 (by decide)
  have Xdb:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xdc:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xdd:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xde:=zs 26 (by decide)
  have Xdf:=zu 54 1 [55,50,22] (by decide)
  have Xdg:=zu 7 1 [5,3,39] (by decide)
  have Xdh:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xdi:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xdk:=zu 27 0 [26,11,59] (by decide)
  have Xdl:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xdm:=zu 39 0 [37,35,47] (by decide)
  have Xdn:=zu 22 1 [23,30,54] (by decide)
  have Xdp:=zu 19 0 [17,3,51] (by decide)
  have Xdr:=zu 23 1 [22,21,31] (by decide)
  have Xds:=zu 51 0 [55,35,19] (by decide)
  have Xdt:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xdu:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xdv:=zu 26 1 [27,30,18] (by decide)
  have Xdw:=zs 55 (by decide)
  have Xdx:=zu 17 1 [19,21,25] (by decide)
  have Xdy:=zl 38 1 [39,36,34,46,54] (by decide)
  have XdA:=zu 27 0 [19,11,59] (by decide)
  have XdC:=zu 19 0 [18,17,3] (by decide)
  have XdD:=zu 39 1 [38,35,7] (by decide)
  have XdF:=zl 11 1 [10,9,15,3,43] (by decide)
  have XdG:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XdH:=zu 23 1 [22,19,55] (by decide)
  have XdI:=zu 51 1 [55,59,35] (by decide)
  have XdJ:=zl 51 1 [50,49,59,35,19] (by decide)
  have XdM:=zl 53 1 [55,49,61,37,21] (by decide)
  have XdQ:=zl 26 1 [27,24,18,10,58] (by decide)
  have XdR:=zu 55 0 [54,51,23] (by decide)
  have XdS:=zs 39 (by decide)
  have XdT:=zu 27 1 [26,31,11] (by decide)
  have XdV:=zl 22 1 [23,20,18,6,54] (by decide)
  have XdX:=zu 23 1 [31,7,55] (by decide)
  have XdZ:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xea:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xeb:=zu 54 0 [52,62,38] (by decide)
  have Xec:=zu 7 1 [6,5,3] (by decide)
  have Xed:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xef:=zs 38 (by decide)
  have Xeh:=zu 27 0 [26,31,11] (by decide)
  have Xei:=zu 39 0 [38,35,47] (by decide)
  have Xej:=zs 11 (by decide)
  have Xek:=zu 19 0 [17,23,51] (by decide)
  have Xel:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xem:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xen:=zs 51 (by decide)
  have Xep:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xeq:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xer:=zu 54 1 [55,38,22] (by decide)
  have Xes:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xet:=zu 21 1 [20,5,53] (by decide)
  have Xeu:=zu 27 0 [31,19,11] (by decide)
  have Xev:=zs 19 (by decide)
  have Xew:=zu 39 0 [37,35,55] (by decide)
  have Xey:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xez:=zu 51 0 [59,35,19] (by decide)
  have XeA:=zl 59 1 [58,57,63,51,27] (by decide)
  have XeB:=zl 47 0 [46,45,39,63,15] (by decide)
  have XeC:=zl 7 1 [6,3,15,23,39] (by decide)
  have XeD:=zu 63 1 [59,55,31] (by decide)
  have XeE:=zl 38 1 [39,36,34,46,6] (by decide)
  have XeF:=zl 21 1 [20,23,17,29,53] (by decide)
  have XeH:=zu 27 1 [26,25,31] (by decide)
  have XeI:=zu 19 0 [18,17,51] (by decide)
  have XeJ:=zu 39 1 [38,55,7] (by decide)
  have XeM:=zl 11 1 [10,9,15,27,43] (by decide)
  have XeO:=zu 23 1 [22,31,7] (by decide)
  have XeP:=zu 51 1 [55,59,19] (by decide)
  have XeQ:=zu 23 1 [21,31,55] (by decide)
  have XeR:=zl 51 1 [50,55,59,35,19] (by decide)
  have XeU:=zs 54 (by decide)
  have XeY:=zl 26 1 [27,30,18,10,58] (by decide)
  have XeZ:=zu 39 0 [38,37,35] (by decide)
  have Xfa:=zu 22 1 [23,20,30] (by decide)
  have Xfb:=zu 27 1 [26,31,59] (by decide)
  have Xfc:=zu 19 0 [18,3,51] (by decide)
  have Xfe:=zs 24 (by decide)
  have Xff:=zs 59 (by decide)
  have Xfg:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xfi:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xfj:=zu 54 0 [50,62,38] (by decide)
  have Xfk:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xfn:=zu 27 0 [26,31,59] (by decide)
  have Xfo:=zu 55 0 [51,39,23] (by decide)
  have Xfp:=zu 18 1 [22,26,2] (by decide)
  have Xfq:=zs 57 (by decide)
  have Xfr:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xfs:=zu 51 0 [55,59,35] (by decide)
  have Xft:=zu 53 0 [55,61,37] (by decide)
  have Xfu:=zl 14 0 [12,10,6,30,46] (by decide)
  have Xfv:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xfw:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xfx:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xfy:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xfz:=zl 38 0 [39,36,46,54,6] (by decide)
  have XfA:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XfB:=zu 27 0 [31,19,59] (by decide)
  have XfC:=zu 55 1 [54,63,39] (by decide)
  have XfE:=zu 19 0 [18,17,23] (by decide)
  have XfF:=zu 39 0 [37,47,55] (by decide)
  have XfH:=zu 19 0 [23,3,51] (by decide)
  have XfJ:=zu 23 1 [22,21,55] (by decide)
  have XfK:=zl 51 0 [50,49,55,59,19] (by decide)
  have XfL:=zl 53 1 [52,55,49,61,37] (by decide)
  have XfM:=zl 59 1 [58,57,51,43,27] (by decide)
  have XfN:=zl 47 0 [46,43,39,63,15] (by decide)
  have XfO:=zl 26 1 [27,24,30,18,10] (by decide)
  have XfP:=zu 27 1 [26,25,19] (by decide)
  have XfQ:=zu 55 1 [53,63,39] (by decide)
  have XfR:=zu 39 1 [35,55,7] (by decide)
  have XfV:=zu 23 1 [22,31,55] (by decide)
  have XfW:=zl 51 1 [49,55,59,35,19] (by decide)
  have XfY:=zu 19 1 [23,27,3] (by decide)
  have Xga:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xgd:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xge:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xgg:=zs 27 (by decide)
  have Xgh:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xgi:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xgj:=zu 39 0 [38,37,47] (by decide)
  have Xgm:=zl 22 1 [23,18,30,6,54] (by decide)
  have Xgo:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xgq:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xgr:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xgs:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xgt:=zu 54 1 [55,52,22] (by decide)
  have Xgu:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xgx:=zu 27 0 [26,19,59] (by decide)
  have Xgy:=zu 39 0 [38,47,55] (by decide)
  have Xgz:=zu 22 1 [23,30,6] (by decide)
  have XgA:=zl 11 0 [10,9,15,27,43] (by decide)
  have XgC:=zu 23 1 [22,21,19] (by decide)
  have XgD:=zu 51 0 [55,59,19] (by decide)
  have XgE:=zu 6 1 [7,2,22] (by decide)
  have XgF:=zl 20 0 [21,22,16,4,52] (by decide)
  have XgG:=zl 47 0 [46,45,43,39,15] (by decide)
  have XgH:=zl 26 0 [27,30,18,10,58] (by decide)
  have XgI:=zl 54 1 [55,52,50,62,38] (by decide)
  have XgJ:=zl 62 0 [63,58,54,46,30] (by decide)
  have XgK:=zl 38 0 [39,34,46,54,6] (by decide)
  have XgL:=zu 21 1 [23,5,53] (by decide)
  have XgM:=zu 27 0 [31,11,59] (by decide)
  have XgN:=zu 55 1 [53,51,63] (by decide)
  have XgP:=zu 39 0 [35,47,55] (by decide)
  have XgR:=zl 11 1 [10,9,15,3,27] (by decide)
  have XgT:=zu 23 1 [22,19,7] (by decide)
  have XgU:=zu 51 1 [50,55,59] (by decide)
  have XgV:=zl 53 1 [52,55,61,37,21] (by decide)
  have XgW:=zu 6 1 [7,22,38] (by decide)
  have XgX:=zl 59 1 [58,63,51,43,27] (by decide)
  have XgY:=zu 20 1 [21,22,52] (by decide)
  have XgZ:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xha:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xhc:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xhd:=zu 27 1 [26,25,11] (by decide)
  have Xhe:=zu 55 1 [51,63,39] (by decide)
  have Xhg:=zu 19 0 [18,23,3] (by decide)
  have Xhj:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xhk:=zu 19 1 [18,27,3] (by decide)
  have Xhm:=zu 23 1 [22,7,55] (by decide)
  have Xhn:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xho:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xhp:=zu 35 1 [34,39,3] (by decide)
  have Xhq:=zu 35 1 [39,43,3] (by decide)
  have Xhs:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xht:=zu 30 0 [31,26,14] (by decide)
  have Xhu:=zu 27 1 [25,19,59] (by decide)
  have Xhv:=zs 37 (by decide)
  have Xhw:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xhx:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xhy:=zu 35 1 [39,43,51] (by decide)
  have Xhz:=zu 35 0 [34,39,51] (by decide)
  have XhA:=zl 51 1 [50,49,55,35,19] (by decide)
  have XhB:=zs 28 (by decide)
  have XhC:=zu 19 1 [18,3,51] (by decide)
  have XhD:=zu 25 1 [27,17,9] (by decide)
  have XhE:=zl 53 1 [52,49,61,37,21] (by decide)
  have XhF:=zu 6 1 [4,14,22] (by decide)
  have XhG:=zu 37 0 [36,33,5] (by decide)
  have XhH:=zu 20 1 [21,28,52] (by decide)
  have XhI:=zl 26 1 [27,24,30,10,58] (by decide)
  have XhJ:=zu 55 0 [54,51,39] (by decide)
  have XhL:=zu 31 0 [30,29,23] (by decide)
  have XhM:=zl 21 1 [23,17,29,5,53] (by decide)
  have XhO:=zu 55 1 [51,39,23] (by decide)
  have XhQ:=zu 23 1 [19,31,7] (by decide)
  have XhR:=zs 52 (by decide)
  have XhS:=zl 28 1 [29,30,24,12,60] (by decide)
  have XhU:=zc 11 (by decide)
  have XhV:=zl 6 1 [7,4,2,14,38] (by decide)
  have XhW:=zu 30 1 [31,28,22] (by decide)
  have XhX:=zu 61 0 [57,53,29] (by decide)
  have XhY:=zu 21 1 [20,23,17] (by decide)
  have XhZ:=zu 27 0 [26,31,19] (by decide)
  have Xia:=zu 55 0 [53,51,23] (by decide)
  have Xib:=zu 9 1 [8,11,13] (by decide)
  have Xic:=zu 22 1 [23,18,30] (by decide)
  have Xie:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xif:=zu 24 1 [25,26,28] (by decide)
  have Xig:=zu 6 1 [7,4,22] (by decide)
  have Xii:=zu 30 1 [31,22,14] (by decide)
  have Xij:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xik:=zu 21 1 [20,17,53] (by decide)
  have Xil:=zu 55 1 [54,53,63] (by decide)
  have Xim:=zu 9 1 [11,13,25] (by decide)
  have Xin:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xio:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xip:=zu 53 1 [52,55,21] (by decide)
  have Xiq:=zu 6 1 [7,2,38] (by decide)
  have Xir:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xis:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xit:=zl 20 0 [22,16,28,4,52] (by decide)
  have Xiu:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xiv:=zu 30 1 [26,22,14] (by decide)
  have Xiw:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xix:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xiy:=zu 55 1 [53,51,39] (by decide)
  have Xiz:=zu 22 1 [20,30,6] (by decide)
  have XiB:=zu 27 1 [31,19,59] (by decide)
  have XiC:=zu 19 1 [18,17,3] (by decide)
  have XiD:=zu 23 1 [21,31,7] (by decide)
  have XiE:=zu 28 0 [29,30,20] (by decide)
  have XiG:=zu 19 1 [17,23,3] (by decide)
  have XiH:=zu 25 1 [27,9,57] (by decide)
  have XiI:=zu 6 1 [4,22,38] (by decide)
  have XiJ:=zu 37 0 [33,53,5] (by decide)
  have XiK:=zu 20 1 [22,28,4] (by decide)
  have XiL:=zl 8 1 [9,10,12,24,40] (by decide)
  have XiM:=zu 31 0 [30,27,23] (by decide)
  have XiN:=zl 18 0 [19,16,22,26,2] (by decide)
  have XiO:=zu 22 1 [23,20,18] (by decide)
  have XiQ:=zl 55 1 [54,53,51,39,23] (by decide)
  have XiT:=zu 19 0 [18,27,51] (by decide)
  have XiU:=zu 6 0 [2,14,38] (by decide)
  have XiV:=zl 28 1 [29,30,20,12,60] (by decide)
  have XiW:=zl 58 1 [59,56,62,50,26] (by decide)
  have XiX:=zs 14 (by decide)
  have XiZ:=zu 30 1 [31,28,14] (by decide)
  have Xja:=zu 21 1 [20,23,5] (by decide)
  have Xjb:=zu 55 0 [53,39,23] (by decide)
  have Xjc:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xjd:=zu 18 1 [19,22,2] (by decide)
  have Xje:=zc 0 (by decide)
  have Xjf:=zu 22 1 [23,18,6] (by decide)
  have Xjh:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xji:=zu 33 0 [35,37,49] (by decide)
  have Xjj:=zu 24 1 [25,26,8] (by decide)
  have Xjk:=zu 6 1 [7,4,38] (by decide)
  have Xjl:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xjm:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xjn:=zu 26 0 [27,30,18] (by decide)
  have Xjo:=zu 7 1 [3,23,39] (by decide)
  have Xjp:=zu 30 1 [28,26,22] (by decide)
  have Xjq:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xjr:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xjt:=zu 55 1 [54,53,39] (by decide)
  have Xju:=zu 9 1 [13,1,25] (by decide)
  have Xjv:=zu 22 1 [23,6,54] (by decide)
  have Xjw:=zu 57 1 [56,59,25] (by decide)
  have Xjx:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xjy:=zu 19 0 [23,27,51] (by decide)
  have XjA:=zu 23 1 [22,21,7] (by decide)
  have XjB:=zu 25 1 [24,27,17] (by decide)
  have XjC:=zu 53 1 [55,49,21] (by decide)
  have XjD:=zu 6 1 [7,14,22] (by decide)
  have XjE:=zl 14 1 [15,12,6,30,46] (by decide)
  have XjF:=zl 35 1 [33,39,43,51,3] (by decide)
  have XjG:=zu 20 1 [21,22,28] (by decide)
  have XjH:=zu 55 0 [54,53,51] (by decide)
  have XjI:=zu 17 1 [21,25,1] (by decide)
  have XjJ:=zu 55 1 [53,51,23] (by decide)
  have XjL:=zl 31 1 [30,27,23,15,63] (by decide)
  have XjM:=zu 22 1 [20,30,54] (by decide)
  have XjN:=zu 19 1 [18,17,51] (by decide)
  have XjO:=zu 28 0 [29,24,20] (by decide)
  have XjQ:=zu 19 1 [17,3,51] (by decide)
  have XjR:=zu 25 1 [17,9,57] (by decide)
  have XjS:=zu 6 1 [2,14,22] (by decide)
  have XjT:=zu 20 1 [22,28,52] (by decide)
  have XjU:=zu 55 0 [54,39,23] (by decide)
  have XjV:=zs 9 (by decide)
  have XjW:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xka:=zl 22 1 [23,20,30,6,54] (by decide)
  have Xkd:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xke:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xkf:=zu 35 1 [33,51,3] (by decide)
  have Xkg:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xkh:=zu 7 1 [6,3,23] (by decide)
  have Xki:=zu 38 0 [36,54,6] (by decide)
  have Xkj:=zu 21 1 [20,23,53] (by decide)
  have Xkk:=zu 9 1 [8,13,25] (by decide)
  have Xkl:=zu 39 0 [38,35,55] (by decide)
  have Xkm:=zu 22 1 [23,18,54] (by decide)
  have Xko:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xkp:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xkq:=zu 19 0 [17,27,3] (by decide)
  have Xks:=zu 24 1 [25,28,8] (by decide)
  have Xkt:=zu 6 1 [7,2,14] (by decide)
  have Xku:=zu 59 1 [57,63,51] (by decide)
  have Xkv:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xkw:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xkx:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xky:=zu 30 1 [28,26,14] (by decide)
  have Xkz:=zu 21 1 [23,17,5] (by decide)
  have XkA:=zu 22 1 [20,18,6] (by decide)
  have XkB:=zu 57 1 [59,49,25] (by decide)
  have XkC:=zu 11 1 [9,3,27] (by decide)
  have XkD:=zs 34 (by decide)
  have XkE:=zu 25 1 [24,27,9] (by decide)
  have XkF:=zu 6 1 [7,14,38] (by decide)
  have XkG:=zl 14 1 [15,10,6,30,46] (by decide)
  have XkH:=zc 4 (by decide)
  have XkI:=zu 20 1 [21,22,4] (by decide)
  have XkJ:=zu 55 0 [54,53,39] (by decide)
  have XkK:=zl 7 1 [5,3,15,23,39] (by decide)
  have XkL:=zu 17 1 [21,25,49] (by decide)
  have XkM:=zl 38 1 [39,36,46,54,6] (by decide)
  have XkN:=zc 9 (by decide)
  have XkO:=zl 21 1 [20,23,29,5,53] (by decide)
  have XkR:=zu 19 0 [18,23,27] (by decide)
  have XkS:=zu 22 1 [20,6,54] (by decide)
  have XkT:=zu 27 1 [19,11,59] (by decide)
  have XkU:=zl 11 1 [10,9,3,27,43] (by decide)
  have XkV:=zu 19 1 [18,23,3] (by decide)
  have XkW:=zu 51 1 [59,35,19] (by decide)
  have XkX:=zu 23 1 [21,7,55] (by decide)
  have XkY:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xla:=zu 54 0 [55,52,62] (by decide)
  have Xlb:=zu 6 1 [14,22,38] (by decide)
  have Xlc:=zu 30 1 [31,28,26] (by decide)
  have Xld:=zu 55 0 [53,51,39] (by decide)
  have Xle:=zu 22 1 [23,20,6] (by decide)
  have Xlh:=zu 19 0 [17,23,27] (by decide)
  have Xli:=zu 6 1 [7,4,14] (by decide)
  have Xlj:=zu 59 0 [57,51,27] (by decide)
  have Xlk:=zu 35 1 [39,51,3] (by decide)
  have Xlm:=zu 7 1 [5,3,23] (by decide)
  have Xln:=zu 30 1 [31,26,14] (by decide)
  have Xlo:=zu 38 0 [34,54,6] (by decide)
  have Xlp:=zu 21 1 [20,17,5] (by decide)
  have Xlq:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xlr:=zu 9 1 [11,13,1] (by decide)
  have Xls:=zu 18 1 [22,26,50] (by decide)
  have Xlu:=zu 57 0 [59,61,49] (by decide)
  have Xlv:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xlw:=zu 19 0 [17,27,51] (by decide)
  have Xlx:=zu 24 1 [26,28,56] (by decide)
  have Xly:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xlz:=zu 59 1 [63,51,27] (by decide)
  have XlA:=zl 14 1 [15,12,10,6,46] (by decide)
  have XlB:=zl 7 1 [6,5,3,15,39] (by decide)
  have XlC:=zu 30 1 [28,22,14] (by decide)
  have XlD:=zl 17 0 [16,21,25,1,49] (by decide)
  have XlE:=zs 49 (by decide)
  have XlF:=zu 19 0 [18,17,27] (by decide)
  have XlG:=zu 22 1 [20,18,54] (by decide)
  have XlH:=zl 57 1 [56,59,61,49,41] (by decide)
  have XlI:=zu 19 1 [18,17,27] (by decide)
  have XlJ:=zu 25 1 [24,17,9] (by decide)
  have XlK:=zl 14 1 [12,10,6,30,46] (by decide)
  have XlM:=zu 55 0 [54,53,23] (by decide)
  have XlN:=zu 31 0 [30,29,27] (by decide)
  have XlO:=zl 38 1 [39,34,46,54,6] (by decide)
  have XlP:=zl 21 1 [20,17,29,5,53] (by decide)
  have XlR:=zl 39 1 [38,37,35,47,55] (by decide)
  have XlS:=zu 22 1 [30,6,54] (by decide)
  have XlT:=zu 35 0 [33,39,51] (by decide)
  have XlU:=zl 13 1 [12,15,9,29,45] (by decide)
  have XlV:=zl 13 1 [15,9,5,29,45] (by decide)
  have XlW:=zs 12 (by decide)
  have XlX:=zu 12 1 [13,14,44] (by decide)
  have XlY:=zu 12 1 [13,8,44] (by decide)
  have XlZ:=zu 12 1 [13,28,44] (by decide)
  have Xmc:=zu 23 0 [19,31,55] (by decide)
  have Xmd:=zu 53 1 [52,61,21] (by decide)
  have Xme:=zu 39 1 [35,47,55] (by decide)
  have Xmg:=zu 63 1 [61,59,47] (by decide)
  have Xmh:=zu 57 1 [56,59,61] (by decide)
  have Xmi:=zu 37 1 [33,53,5] (by decide)
  have Xmj:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xmk:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xml:=zu 53 1 [61,37,21] (by decide)
  have Xmm:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xmn:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xmp:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xmq:=zu 63 1 [61,47,31] (by decide)
  have Xmr:=zu 27 1 [26,31,19] (by decide)
  have Xms:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xmt:=zu 39 1 [38,35,47] (by decide)
  have Xmu:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xmv:=zu 5 1 [7,13,37] (by decide)
  have Xmw:=zu 57 1 [61,49,25] (by decide)
  have Xmx:=zs 47 (by decide)
  have Xmy:=zs 53 (by decide)
  have Xmz:=zl 59 1 [58,57,63,43,27] (by decide)
  have XmA:=zu 3 1 [1,11,19] (by decide)
  have XmB:=zu 39 1 [37,35,47] (by decide)
  have XmC:=zu 18 1 [22,2,50] (by decide)
  have XmD:=zl 54 0 [55,52,50,38,22] (by decide)
  have XmE:=zu 51 1 [50,55,19] (by decide)
  have XmG:=zu 11 1 [10,3,27] (by decide)
  have XmI:=zu 51 1 [55,35,19] (by decide)
  have XmJ:=zu 53 1 [55,49,61] (by decide)
  have XmK:=zl 3 1 [2,1,7,11,35] (by decide)
  have XmL:=zu 39 1 [35,47,7] (by decide)
  have XmM:=zu 26 1 [27,30,58] (by decide)
  have XmN:=zu 63 1 [61,59,31] (by decide)
  have XmO:=zs 20 (by decide)
  have XmQ:=zu 57 1 [56,61,25] (by decide)
  have XmR:=zl 59 0 [58,57,63,51,27] (by decide)
  have XmS:=zl 47 1 [46,45,43,63,15] (by decide)
  have XmT:=zu 25 1 [24,17,57] (by decide)
  have XmU:=zl 39 1 [37,35,47,55,7] (by decide)
  have XmV:=zu 63 1 [59,55,47] (by decide)
  have XmW:=zs 10 (by decide)
  have XmX:=zs 43 (by decide)
  have XmY:=zu 57 1 [59,61,25] (by decide)
  have Xna:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xnb:=zu 55 1 [51,63,23] (by decide)
  have Xnc:=zu 39 1 [37,47,55] (by decide)
  have Xne:=zu 51 1 [49,55,59] (by decide)
  have Xng:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xnh:=zu 47 1 [43,39,63] (by decide)
  have Xni:=zu 53 1 [55,61,21] (by decide)
  have Xnj:=zu 26 1 [27,18,58] (by decide)
  have Xnk:=zu 63 1 [61,55,47] (by decide)
  have Xnn:=zu 23 1 [22,19,31] (by decide)
  have Xno:=zu 39 1 [38,37,35] (by decide)
  have Xnp:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xnq:=zu 25 1 [27,17,57] (by decide)
  have Xns:=zu 39 1 [38,47,7] (by decide)
  have Xnt:=zu 18 1 [19,26,2] (by decide)
  have Xnu:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xnv:=zu 5 1 [13,21,37] (by decide)
  have Xnw:=zu 19 1 [17,27,3] (by decide)
  have Xnx:=zu 55 1 [63,39,23] (by decide)
  have Xnz:=zl 51 0 [50,49,55,35,19] (by decide)
  have XnA:=zu 23 1 [19,31,55] (by decide)
  have XnB:=zu 53 0 [49,61,37] (by decide)
  have XnC:=zu 39 1 [37,47,7] (by decide)
  have XnD:=zl 19 1 [18,17,23,27,51] (by decide)
  have XnE:=zu 11 0 [9,3,27] (by decide)
  have XnF:=zu 51 1 [49,55,19] (by decide)
  have XnG:=zu 37 1 [39,33,5] (by decide)
  have XnH:=zl 47 1 [46,45,43,39,63] (by decide)
  have XnI:=zu 24 1 [25,26,56] (by decide)
  have XnJ:=zu 53 1 [49,61,21] (by decide)
  have XnK:=zs 61 (by decide)
  have XnL:=zl 3 1 [2,7,11,19,35] (by decide)
  have XnM:=zu 39 1 [47,55,7] (by decide)
  have XnN:=zu 63 1 [61,55,31] (by decide)
  have XnO:=zu 57 1 [59,61,49] (by decide)
  have XnQ:=zu 39 1 [38,37,47] (by decide)
  have XnR:=zl 61 1 [60,63,57,45,29] (by decide)
  have XnS:=zu 63 1 [59,47,31] (by decide)
  have XnT:=zu 21 1 [17,5,53] (by decide)
  have XnW:=zl 5 1 [4,7,1,21,37] (by decide)
  have XnX:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xoa:=zu 23 1 [19,7,55] (by decide)
  have Xob:=zu 53 1 [52,55,61] (by decide)
  have Xoc:=zu 39 1 [37,55,7] (by decide)
  have Xod:=zu 63 1 [61,59,55] (by decide)
  have Xoe:=zu 6 1 [2,22,38] (by decide)
  have Xof:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xog:=zp false [6,15,63] [] 0 0 (by decide)
  have Xoh:=zp true [28,35] [32] 0 1 (by decide)
  have Xoi:=zp false [39,51,53] [] 0 0 (by decide)
  have Xoj:=zp true [7,35,61] [] 0 0 (by decide)
  have Xok:=zb 29 2 (by decide)
  have Xol:=zp true [14,31,55] [] 0 0 (by decide)
  have Xom:=zp true [26,47,61] [] 0 0 (by decide)
  have Xon:=zp false [15,27,30] [] 0 0 (by decide)
  have Xoo:=zp true [11,21,47] [] 0 0 (by decide)
  have Xop:=zb 47 1 (by decide)
  have Xoq:=zp true [14,59,61] [] 0 0 (by decide)
  have Xos:=zp false [15,39,63] [] 0 0 (by decide)
  have Xot:=zp true [37,59] [32] 0 1 (by decide)
  have Xou:=zl 63 1 [62,61,59,47,31] (by decide)
  have Xov:=zp true [11,35,61] [] 0 0 (by decide)
  have Xow:=zp true [14,59] [32] 0 1 (by decide)
  have Xox:=zp true [35,59,61] [] 0 0 (by decide)
  have Xoy:=zp true [7,14,47] [] 0 0 (by decide)
  have Xoz:=zb 14 4 (by decide)
  have XoA:=zb 62 3 (by decide)
  have XoB:=zp true [21,47,61] [] 0 0 (by decide)
  have XoC:=zp false [3,15,39] [] 0 0 (by decide)
  have XoD:=zp false [15,18,63] [] 0 0 (by decide)
  have XoE:=zp true [28,47] [32] 0 1 (by decide)
  have XoF:=zp false [51,53,63] [] 0 0 (by decide)
  have XoG:=zp true [14,35,47] [] 0 0 (by decide)
  have XoH:=zp true [7,61] [32] 0 1 (by decide)
  have XoI:=zp true [35,47] [32] 0 1 (by decide)
  have XoJ:=zp true [14,26] [16] 1 0 (by decide)
  have XoK:=zp false [15,54,63] [] 0 0 (by decide)
  have XoL:=zb 59 4 (by decide)
  have XoM:=zp true [21,35,38] [] 0 0 (by decide)
  have XoN:=zp true [7,26,35] [] 0 0 (by decide)
  have XoO:=zp true [14,26,61] [] 0 0 (by decide)
  have XoP:=zp true [26,28,47] [] 0 0 (by decide)
  have XoQ:=zp false [3,17,51] [] 0 0 (by decide)
  have XoR:=zp true [31,35] [32] 0 1 (by decide)
  have XoS:=zb 37 1 (by decide)
  have XoT:=zp true [11,28] [32] 0 1 (by decide)
  have XoU:=zp true [11,28,59] [] 0 0 (by decide)
  have XoV:=zp true [14,35] [32] 0 1 (by decide)
  have XoW:=zp false [17,18,51] [] 0 0 (by decide)
  have XoX:=zp true [47,55] [32] 0 1 (by decide)
  have XoY:=zp true [11,47,59] [] 0 0 (by decide)
  have XoZ:=zb 61 1 (by decide)
  have Xpa:=zp true [7,26,59] [] 0 0 (by decide)
  have Xpb:=zp true [14,28,47] [] 0 0 (by decide)
  have Xpc:=zp false [3,23,51] [] 0 0 (by decide)
  have Xpd:=zp true [31,55] [32] 0 1 (by decide)
  have Xpe:=zp true [11,14,59] [] 0 0 (by decide)
  have Xpf:=zb 42 2 (by decide)
  have Xpg:=zp true [14,47,59] [] 0 0 (by decide)
  have Xph:=zp true [11,37] [32] 0 1 (by decide)
  have Xpi:=zp true [28,47,61] [] 0 0 (by decide)
  have Xpj:=zp false [15,39,51] [] 0 0 (by decide)
  have Xpk:=zp true [14,47] [32] 0 1 (by decide)
  have Xpl:=zb 11 2 (by decide)
  have Xpm:=zb 62 0 (by decide)
  have Xpn:=zp true [7,28,55] [] 0 0 (by decide)
  have Xpo:=zb 24 1 (by decide)
  have Xpp:=zp true [7,31] [32] 0 1 (by decide)
  have Xpq:=zp false [15,17,39] [] 0 0 (by decide)
  have Xpr:=zp true [28,37] [32] 0 1 (by decide)
  have Xps:=zb 31 0 (by decide)
  have Xpt:=zp true [7,47] [32] 0 1 (by decide)
  have Xpu:=zp true [26,59,61] [] 0 0 (by decide)
  have Xpv:=zp false [15,27,39] [] 0 0 (by decide)
  have Xpw:=zb 47 2 (by decide)
  have Xpx:=zp true [11,61] [32] 0 1 (by decide)
  have Xpz:=zp false [15,51,63] [] 0 0 (by decide)
  have XpA:=zl 63 1 [62,61,55,47,31] (by decide)
  have XpB:=zb 59 0 (by decide)
  have XpC:=zp true [21,28,47] [] 0 0 (by decide)
  have XpD:=zp true [14,61] [32] 0 1 (by decide)
  have XpE:=zp true [7,14,59] [] 0 0 (by decide)
  have XpF:=zb 14 5 (by decide)
  have XpG:=zb 62 4 (by decide)
  have XpH:=zp false [3,15,63] [] 0 0 (by decide)
  have XpI:=zp true [28,55] [32] 0 1 (by decide)
  have XpJ:=zp true [14,35,61] [] 0 0 (by decide)
  have XpK:=zp true [11,14] [32] 0 1 (by decide)
  have XpL:=zp true [28,35,59] [] 0 0 (by decide)
  have XpM:=zp true [11,26,61] [] 0 0 (by decide)
  have XpN:=zb 47 5 (by decide)
  have XpO:=zp true [19,28,47] [] 0 0 (by decide)
  have XpP:=zp true [14,26] [32] 0 1 (by decide)
  have XpQ:=zc 5 (by decide)
  have XpR:=zp true [28] [16,32] 0 1 (by decide)
  have XpS:=zp true [26,28,61] [] 0 0 (by decide)
  have XpT:=zp false [3,18,23] [] 0 0 (by decide)
  have XpU:=zp true [31,37] [32] 0 1 (by decide)
  have XpV:=zp true [11,14,35] [] 0 0 (by decide)
  have XpW:=zb 38 0 (by decide)
  have XpX:=zp false [15,30,63] [] 0 0 (by decide)
  have XpY:=zp true [11,28,61] [] 0 0 (by decide)
  have XpZ:=zp true [14,37] [32] 0 1 (by decide)
  have Xqa:=zp true [31,55,59] [] 0 0 (by decide)
  have Xqb:=zp true [47,59] [32] 0 1 (by decide)
  have Xqc:=zp true [11,47,61] [] 0 0 (by decide)
  have Xqd:=zc 7 (by decide)
  have Xqe:=zp true [21,37,47] [] 0 0 (by decide)
  have Xqf:=zp true [7,26,61] [] 0 0 (by decide)
  have Xqg:=zb 20 1 (by decide)
  have Xqh:=zp true [14,28,55] [] 0 0 (by decide)
  have Xqi:=zp true [7,21] [32] 0 1 (by decide)
  have Xqj:=zp false [15,23,63] [] 0 0 (by decide)
  have Xqk:=zp true [31,59] [32] 0 1 (by decide)
  have Xql:=zp true [14,47,61] [] 0 0 (by decide)
  have Xqm:=zp true [7,11,47] [] 0 0 (by decide)
  have Xqn:=zb 14 0 (by decide)
  have Xqo:=zc 6 (by decide)
  have Xqp:=zp true [7,28,59] [] 0 0 (by decide)
  have Xqq:=zb 26 2 (by decide)
  have Xqr:=zp true [7,35] [32] 0 1 (by decide)
  have Xqs:=zp false [15,27,53] [] 0 0 (by decide)
  have Xqt:=zp true [11,26,35] [] 0 0 (by decide)
  have Xqu:=zb 47 3 (by decide)
  have Xqv:=zp true [38,47] [32] 0 1 (by decide)
  have Xqw:=zp true [11,37,47] [] 0 0 (by decide)
  have Xqx:=zb 59 2 (by decide)
  have Xqy:=zp true [19,28] [32] 0 1 (by decide)
  have Xqz:=zp false [3,17,18] [] 0 0 (by decide)
  have XqA:=zp false [15,20,63] [] 0 0 (by decide)
  have XqB:=zp true [28,59] [32] 0 1 (by decide)
  have XqC:=zb 35 2 (by decide)
  have XqD:=zp true [11,21] [32] 0 1 (by decide)
  have XqE:=zp true [28,35,61] [] 0 0 (by decide)
  have XqF:=zp true [35,59] [32] 0 1 (by decide)
  have XqG:=zp true [11,28,35] [] 0 0 (by decide)
  have XqH:=zp true [14,28] [32] 0 1 (by decide)
  have XqI:=zp false [17,18,23] [] 0 0 (by decide)
  have XqJ:=zc 1 (by decide)
  have XqK:=zp true [7,26,47] [] 0 0 (by decide)
  have XqL:=zb 18 0 (by decide)
  have XqM:=zp true [14,28,35] [] 0 0 (by decide)
  have XqN:=zp true [21,61] [32] 0 1 (by decide)
  have XqO:=zp false [3,18,51] [] 0 0 (by decide)
  have XqP:=zp false [15,23,39] [] 0 0 (by decide)
  have XqQ:=zb 38 3 (by decide)
  have XqR:=zp false [17,23,30] [] 0 0 (by decide)
  have XqS:=zp true [11,59,61] [] 0 0 (by decide)
  have XqT:=zb 61 4 (by decide)
  have XqU:=zb 23 0 (by decide)
  have XqV:=zp true [14,28,59] [] 0 0 (by decide)
  have XqW:=zp true [11,19,61] [] 0 0 (by decide)
  have XqX:=zp true [11,47] [32] 0 1 (by decide)
  have XqY:=zp true [37,47] [32] 0 1 (by decide)
  have XqZ:=zl 63 1 [62,61,59,55,47] (by decide)
  have Xra:=zp true [21,26,47] [] 0 0 (by decide)
  have Xrb:=zp false [18,23,51] [] 0 0 (by decide)
  have Xrc:=zp true [7,14,35] [] 0 0 (by decide)
  have Xrd:=zb 14 1 (by decide)
  have Xre:=zp true [14,21,47] [] 0 0 (by decide)
  have Xrf:=zb 62 1 (by decide)
  have Xrg:=zb 26 4 (by decide)
  have Xrh:=zp true [7,37] [32] 0 1 (by decide)
  have Xri:=zb 31 5 (by decide)
  have Xrj:=zp true [7,59] [32] 0 1 (by decide)
  have Xrk:=zp true [28,31,55] [] 0 0 (by decide)
  have Xrl:=zp false [15,27,63] [] 0 0 (by decide)
  have Xrm:=zb 47 4 (by decide)
  have Xrn:=zp true [19,26,61] [] 0 0 (by decide)
  have Xro:=zp true [14,21] [32] 0 1 (by decide)
  have Xrp:=zp false [15,53,63] [] 0 0 (by decide)
  have Xrq:=zc 8 (by decide)
  have Xrr:=zp true [21,35,37] [] 0 0 (by decide)
  have Xrs:=zb 17 1 (by decide)
  have Xrt:=zp true [14,26,59] [] 0 0 (by decide)
  have Xru:=zp false [3,17,23] [] 0 0 (by decide)
  have Xrv:=zp false [15,23,27] [] 0 0 (by decide)
  have Xrw:=zp true [28,61] [32] 0 1 (by decide)
  have Xrx:=zp true [7,47,61] [] 0 0 (by decide)
  have Xry:=zb 37 0 (by decide)
  have Xrz:=zp false [15,29,63] [] 0 0 (by decide)
  have XrA:=zp true [35,61] [16] 1 0 (by decide)
  have XrB:=zb 48 1 (by decide)
  have XrC:=zb 61 0 (by decide)
  have XrD:=zp true [7,26,55] [] 0 0 (by decide)
  have XrE:=zb 18 1 (by decide)
  have XrF:=zp true [7,14] [32] 0 1 (by decide)
  have XrG:=zp true [26,28] [32] 0 1 (by decide)
  have XrH:=zp true [31,47] [32] 0 1 (by decide)
  have XrI:=zp true [11,14,47] [] 0 0 (by decide)
  have XrJ:=zp true [28,47,59] [] 0 0 (by decide)
  have XrK:=zb 51 1 (by decide)
  have XrL:=zp true [19,47,61] [] 0 0 (by decide)
  have XrM:=zp false [17,23,51] [] 0 0 (by decide)
  have XrN:=zb 11 0 (by decide)
  have XrO:=zb 61 5 (by decide)
  have XrP:=zp true [21,35] [32] 0 1 (by decide)
  have XrQ:=zp false [29,30,63] [] 0 0 (by decide)
  have XrR:=zp true [7,28,47] [] 0 0 (by decide)
  have XrS:=zb 23 1 (by decide)
  have XrT:=zp true [14,28,61] [] 0 0 (by decide)
  have XrU:=zp true [7,28] [32] 0 1 (by decide)
  have XrV:=zp true [26,35,61] [] 0 0 (by decide)
  have XrW:=zp true [35,37] [32] 0 1 (by decide)
  have XrX:=zb 47 0 (by decide)
  have XrY:=zp true [11,55] [32] 0 1 (by decide)
  have XrZ:=zp true [37,55] [32] 0 1 (by decide)
  have Xsa:=zl 63 1 [62,61,59,55,31] (by decide)
  have Xsb:=zp true [21,26,61] [] 0 0 (by decide)
  have Xsc:=zp true [14,55] [32] 0 1 (by decide)
  have Xsd:=zb 14 2 (by decide)
  have Xse:=zb 62 2 (by decide)
  have Xsf:=zp false [15,63] [40] 0 0 (by decide)
  have Xsg:=zp true [26,47,59] [] 0 0 (by decide)
  have Xsh:=zp true [28,31] [32] 0 1 (by decide)
  have Xsi:=zu 7 1 [6,5,39] (by decide)
  have Xsm:=zu 19 1 [23,27,51] (by decide)
  have Xsn:=zu 35 1 [34,51,3] (by decide)
  have Xsp:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xsq:=zu 25 1 [24,27,57] (by decide)
  have Xss:=zs 58 (by decide)
  have Xsu:=zu 28 0 [29,30,24] (by decide)
  have Xsv:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xsz:=zu 22 1 [18,6,54] (by decide)
  have XsA:=zu 35 1 [33,43,3] (by decide)
  have XsB:=zl 52 1 [53,54,60,36,20] (by decide)
  have XsC:=zu 5 1 [1,13,37] (by decide)
  have XsD:=zl 3 0 [2,1,7,19,35] (by decide)
  have XsE:=zu 37 0 [36,39,33] (by decide)
  have XsF:=zu 53 1 [55,37,21] (by decide)
  have XsG:=zl 39 1 [38,37,47,55,7] (by decide)
  have XsH:=zu 61 1 [60,63,53] (by decide)
  have XsI:=zl 31 0 [29,27,23,15,63] (by decide)
  have XsL:=zl 33 1 [32,35,37,41,49] (by decide)
  have XsN:=zl 13 1 [12,15,9,5,45] (by decide)
  have XsP:=zl 5 0 [4,1,13,21,37] (by decide)
  have XsQ:=zl 55 0 [54,51,63,39,23] (by decide)
  have XsR:=zu 59 1 [58,63,51] (by decide)
  have XsS:=zu 17 1 [19,25,1] (by decide)
  have XsT:=zl 24 0 [25,26,16,8,56] (by decide)
  have XsV:=zl 57 0 [56,59,61,49,25] (by decide)
  have XsZ:=zu 19 0 [23,27,3] (by decide)
  have Xta:=zu 51 1 [49,59,35] (by decide)
  have Xtb:=zu 22 1 [20,18,30] (by decide)
  have Xtc:=zu 26 1 [24,30,58] (by decide)
  have Xtf:=zu 37 1 [36,53,5] (by decide)
  have Xth:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xtj:=zu 35 1 [33,39,43] (by decide)
  have Xtl:=zl 23 0 [22,21,31,7,55] (by decide)
  have Xtm:=zu 39 1 [38,37,55] (by decide)
  have Xto:=zs 17 (by decide)
  have Xtq:=zu 11 1 [10,9,3] (by decide)
  have Xts:=zu 22 1 [23,20,54] (by decide)
  have Xtt:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xtx:=zu 19 1 [18,23,51] (by decide)
  have Xty:=zs 2 (by decide)
  have Xtz:=zu 5 1 [1,21,37] (by decide)
  have XtA:=zu 39 1 [38,47,55] (by decide)
  have XtB:=zu 55 1 [53,63,23] (by decide)
  have XtC:=zu 37 0 [36,33,53] (by decide)
  have XtD:=zu 53 1 [49,61,37] (by decide)
  have XtE:=zl 23 1 [21,19,31,7,55] (by decide)
  have XtF:=zl 39 1 [38,35,47,55,7] (by decide)
  have XtG:=zu 11 1 [9,27,43] (by decide)
  have XtH:=zu 61 1 [63,57,53] (by decide)
  have XtI:=zu 18 1 [19,26,50] (by decide)
  have XtL:=zu 51 1 [50,59,19] (by decide)
  have XtM:=zs 4 (by decide)
  have XtN:=zu 54 1 [50,38,22] (by decide)
  have XtQ:=zu 19 1 [17,23,27] (by decide)
  have XtR:=zu 35 0 [33,39,3] (by decide)
  have XtS:=zu 59 1 [58,63,27] (by decide)
  have XtU:=zu 39 1 [37,35,55] (by decide)
  have XtX:=zu 17 1 [19,25,49] (by decide)
  have XtZ:=zu 18 1 [26,2,50] (by decide)
  have Xua:=zu 51 1 [49,59,19] (by decide)
  have Xuc:=zu 19 1 [17,27,51] (by decide)
  have Xud:=zl 52 0 [53,54,60,36,20] (by decide)
  have Xue:=zu 5 1 [4,13,37] (by decide)
  have Xuf:=zu 55 1 [54,51,63] (by decide)
  have Xug:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xuh:=zu 23 1 [21,19,7] (by decide)
  have Xuk:=zs 50 (by decide)
  have Xul:=zu 3 1 [1,7,35] (by decide)
  have Xum:=zu 37 1 [39,33,53] (by decide)
  have Xuo:=zu 51 0 [50,55,59] (by decide)
  have Xup:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xuq:=zu 7 1 [6,3,39] (by decide)
  have Xur:=zu 12 1 [13,4,44] (by decide)
  have Xut:=zu 22 1 [18,30,6] (by decide)
  have Xuv:=zu 26 0 [27,24,30] (by decide)
  have Xuw:=zu 59 0 [57,43,27] (by decide)
  have Xux:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xuz:=zu 5 1 [7,21,37] (by decide)
  have XuA:=zu 39 1 [38,37,7] (by decide)
  have XuB:=zl 26 1 [24,30,18,10,58] (by decide)
  have XuE:=zu 53 1 [55,61,37] (by decide)
  have XuG:=zu 11 1 [10,9,27] (by decide)
  have XuH:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XuJ:=zl 33 0 [32,35,37,49,1] (by decide)
  have XuK:=zu 54 1 [55,50,38] (by decide)
  have XuL:=zu 7 1 [5,23,39] (by decide)
  have XuO:=zu 53 0 [52,55,37] (by decide)
  have XuP:=zu 55 1 [53,39,23] (by decide)
  have XuR:=zu 57 0 [56,59,61] (by decide)
  have XuT:=zl 61 1 [60,63,57,53,45] (by decide)
  have XuU:=zu 31 1 [30,23,63] (by decide)
  have XuW:=zl 7 1 [6,5,3,23,39] (by decide)
  have XuY:=zl 13 1 [12,15,5,29,45] (by decide)
  have XuZ:=zu 28 1 [30,24,20] (by decide)
  have Xvb:=zu 5 1 [4,7,21] (by decide)
  have Xvc:=zu 55 1 [54,53,51] (by decide)
  have Xvd:=zu 26 1 [24,30,18] (by decide)
  have Xve:=zu 39 1 [37,35,7] (by decide)
  have Xvf:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xvi:=zu 3 1 [2,19,35] (by decide)
  have Xvj:=zu 21 1 [23,17,53] (by decide)
  have Xvk:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xvl:=zu 6 1 [2,14,38] (by decide)
  have Xvn:=zu 38 1 [39,54,6] (by decide)
  have Xvo:=zs 8 (by decide)
  have Xvq:=zu 35 1 [34,39,51] (by decide)
  have Xvr:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xvs:=zu 55 1 [54,51,39] (by decide)
  have Xvu:=zs 56 (by decide)
  have Xvw:=zl 60 1 [61,62,56,52,28] (by decide)
  have Xvx:=zu 24 1 [25,28,56] (by decide)
  have Xvz:=zu 51 0 [50,59,35] (by decide)
  have XvA:=zu 19 0 [18,27,3] (by decide)
  have XvC:=zl 37 1 [36,39,45,53,5] (by decide)
  have XvD:=zu 7 1 [6,23,39] (by decide)
  have XvF:=zu 19 1 [18,23,27] (by decide)
  have XvH:=zu 22 1 [18,30,54] (by decide)
  have XvJ:=zu 26 0 [27,24,18] (by decide)
  have XvK:=zu 14 1 [10,6,30] (by decide)
  have XvL:=zl 29 0 [28,31,21,13,61] (by decide)
  have XvO:=zs 60 (by decide)
  have XvQ:=zu 18 1 [19,22,50] (by decide)
  have XvR:=zu 51 1 [50,55,35] (by decide)
  have XvS:=zu 38 0 [39,54,6] (by decide)
  have XvT:=zu 25 1 [24,9,57] (by decide)
  have XvU:=zu 13 1 [12,9,5] (by decide)
  have XvW:=zu 19 1 [18,27,51] (by decide)
  have XvX:=zu 35 0 [34,51,3] (by decide)
  have XvY:=zl 22 1 [23,20,18,30,54] (by decide)
  have XvZ:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xwa:=zu 53 0 [55,49,37] (by decide)
  have Xwb:=zu 27 0 [26,19,11] (by decide)
  have Xwd:=zu 17 1 [19,21,1] (by decide)
  have Xwe:=zu 37 0 [33,45,5] (by decide)
  have Xwf:=zu 53 1 [49,37,21] (by decide)
  have Xwg:=zu 6 1 [4,14,38] (by decide)
  have Xwh:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xwl:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xwn:=zl 13 1 [12,9,5,29,45] (by decide)
  have Xwo:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xwp:=zu 19 1 [17,23,51] (by decide)
  have Xwq:=zu 5 1 [4,7,37] (by decide)
  have Xwr:=zl 22 1 [20,18,30,6,54] (by decide)
  have Xws:=zu 26 1 [24,30,10] (by decide)
  have Xwt:=zu 59 1 [57,51,27] (by decide)
  have Xwu:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xwv:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xww:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xwz:=zl 53 1 [52,55,49,37,21] (by decide)
  have XwA:=zl 57 0 [59,61,49,41,25] (by decide)
  have XwB:=zu 19 0 [27,3,51] (by decide)
  have XwG:=zu 55 1 [54,51,23] (by decide)
  have XwJ:=zu 53 1 [52,37,21] (by decide)
  have XwL:=zu 37 1 [39,53,5] (by decide)
  have XwM:=zu 7 1 [6,5,23] (by decide)
  have XwN:=zu 24 1 [26,28,8] (by decide)
  have XwO:=zu 51 0 [49,55,59] (by decide)
  have XwP:=zp true [7,41] [32] 0 1 (by decide)
  have XwQ:=zp true [35,38] [32] 0 1 (by decide)
  have XwR:=zp true [11,59] [32] 0 1 (by decide)
  have XwS:=zp true [31,37,59] [] 0 0 (by decide)
  have XwT:=zp true [21,28,41] [] 0 0 (by decide)
  have XwU:=zp true [14,26,31] [] 0 0 (by decide)
  have XwV:=zp true [21,41] [32] 0 0 (by decide)
  have XwW:=zp true [7,41,55] [] 0 0 (by decide)
  have XwX:=zp true [28,35,41] [] 0 0 (by decide)
  have XwY:=zp false [15,29,30] [] 0 0 (by decide)
  have XwZ:=zp true [11,26,59] [] 0 0 (by decide)
  have Xxa:=zp true [19,28,41] [] 0 0 (by decide)
  have Xxb:=zp true [31,41,55] [] 0 0 (by decide)
  have Xxc:=zp true [41,55] [16] 1 0 (by decide)
  have Xxd:=zb 0 4 (by decide)
  have Xxe:=zp true [11,41,47] [] 0 0 (by decide)
  have Xxf:=zp true [19,35] [32] 0 1 (by decide)
  have Xxg:=zp true [37,41,59] [] 0 0 (by decide)
  have Xxh:=zp false [23,39,53] [] 0 0 (by decide)
  have Xxi:=zb 17 2 (by decide)
  have Xxj:=zp true [26] [16,32] 0 1 (by decide)
  have Xxk:=zp true [21,55] [32] 0 1 (by decide)
  have Xxl:=zp false [15,23,29] [] 0 0 (by decide)
  have Xxm:=zp true [11,14,31] [] 0 0 (by decide)
  have Xxn:=zp true [14,38,41] [] 0 0 (by decide)
  have Xxo:=zp true [28,37,47] [] 0 0 (by decide)
  have Xxp:=zp false [15,30,39] [] 0 0 (by decide)
  have Xxq:=zp true [35,61] [32] 0 1 (by decide)
  have Xxr:=zb 48 2 (by decide)
  have Xxs:=zp true [19,41,47] [] 0 0 (by decide)
  have Xxt:=zp true [31,47,61] [] 0 0 (by decide)
  have Xxu:=zb 6 0 (by decide)
  have Xxv:=zp true [21,37,41] [] 0 0 (by decide)
  have Xxw:=zp true [19,55] [32] 0 1 (by decide)
  have Xxx:=zp true [41,47,55] [] 0 0 (by decide)
  have Xxy:=zp false [23,51,63] [] 0 0 (by decide)
  have Xxz:=zb 20 0 (by decide)
  have XxA:=zp true [7,19] [32] 0 1 (by decide)
  have XxB:=zp true [26,31,59] [] 0 0 (by decide)
  have XxC:=zp true [26,31] [32] 0 1 (by decide)
  have XxD:=zp false [15,23,54] [] 0 0 (by decide)
  have XxE:=zp true [37,41] [32] 0 0 (by decide)
  have XxF:=zp true [11,31,47] [] 0 0 (by decide)
  have XxG:=zb 53 5 (by decide)
  have XxH:=zp true [21,26,37] [] 0 0 (by decide)
  have XxI:=zp true [35,37,41] [] 0 0 (by decide)
  have XxJ:=zp false [17,27,51] [] 0 0 (by decide)
  have XxK:=zp true [7,11,41] [] 0 0 (by decide)
  have XxL:=zp true [14,19,41] [] 0 0 (by decide)
  have XxM:=zp true [21,41,47] [] 0 0 (by decide)
  have XxN:=zp true [21,37] [32] 0 1 (by decide)
  have XxO:=zp true [41,55,61] [] 0 0 (by decide)
  have XxP:=zp false [29,51,63] [] 0 0 (by decide)
  have XxQ:=zp true [14,31,37] [] 0 0 (by decide)
  have XxR:=zp true [26,37,41] [] 0 0 (by decide)
  have XxS:=zp true [26,47] [32] 0 1 (by decide)
  have XxT:=zp false [5,15,63] [] 0 0 (by decide)
  have XxU:=zp false [39,51,54] [] 0 0 (by decide)
  have XxV:=zp true [7,37,41] [] 0 0 (by decide)
  have XxW:=zp true [14,31,59] [] 0 0 (by decide)
  have XxX:=zp true [35,41] [16] 0 0 (by decide)
  have XxY:=zp true [11,26,31] [] 0 0 (by decide)
  have XxZ:=zp true [19,21,41] [] 0 0 (by decide)
  have Xya:=zp true [31,38,47] [] 0 0 (by decide)
  have Xyb:=zp true [38,41] [32] 0 1 (by decide)
  have Xyc:=zp true [11,37,41] [] 0 0 (by decide)
  have Xyd:=zp true [37,38,41] [] 0 0 (by decide)
  have Xye:=zp false [23,27,51] [] 0 0 (by decide)
  have Xyf:=zp true [14,26,35] [] 0 0 (by decide)
  have Xyg:=zp true [26,28,31] [] 0 0 (by decide)
  have Xyh:=zp true [21,41] [32] 0 1 (by decide)
  have Xyi:=zp false [15,20,39] [] 0 0 (by decide)
  have Xyj:=zp true [7,41,59] [] 0 0 (by decide)
  have Xyk:=zb 33 2 (by decide)
  have Xyl:=zp false [15,29,39] [] 0 0 (by decide)
  have Xym:=zp true [35,55] [32] 0 1 (by decide)
  have Xyn:=zp true [31,41,59] [] 0 0 (by decide)
  have Xyo:=zp false [15,57,63] [] 0 0 (by decide)
  have Xyp:=zp true [41,55] [32] 0 1 (by decide)
  have Xyq:=zp true [11,41,55] [] 0 0 (by decide)
  have Xyr:=zp true [21,35,41] [] 0 0 (by decide)
  have Xys:=zp true [19,37] [32] 0 1 (by decide)
  have Xyt:=zp true [37,41,61] [] 0 0 (by decide)
  have Xyu:=zp false [23,39,54] [] 0 0 (by decide)
  have Xyv:=zp true [7,26,41] [] 0 0 (by decide)
  have Xyw:=zb 17 5 (by decide)
  have Xyx:=zp true [14,28,31] [] 0 0 (by decide)
  have Xyy:=zp true [21,59] [32] 0 1 (by decide)
  have Xyz:=zp false [15,23,30] [] 0 0 (by decide)
  have XyA:=zp true [14,41,47] [] 0 0 (by decide)
  have XyB:=zp true [11,31] [32] 0 1 (by decide)
  have XyC:=zp true [28,41,47] [] 0 0 (by decide)
  have XyD:=zp true [37,38] [32] 0 1 (by decide)
  have XyE:=zb 48 4 (by decide)
  have XyF:=zp true [19,41,61] [] 0 0 (by decide)
  have XyG:=zp false [17,23,27] [] 0 0 (by decide)
  have XyH:=zb 6 2 (by decide)
  have XyI:=zp true [41,47,59] [] 0 0 (by decide)
  have XyJ:=zp false [23,53,54] [] 0 0 (by decide)
  have XyK:=zp true [26,31,61] [] 0 0 (by decide)
  have XyL:=zp true [26,35] [32] 0 1 (by decide)
  have XyM:=zp false [3,23,63] [] 0 0 (by decide)
  have XyN:=zp true [11,19,41] [] 0 0 (by decide)
  have XyO:=zb 44 1 (by decide)
  have XyP:=zp true [11,41] [32] 0 1 (by decide)
  have XyQ:=zp true [31,35,41] [] 0 0 (by decide)
  have XyR:=zp false [15,39,53] [] 0 0 (by decide)
  have XyS:=zp true [37,41] [32] 0 1 (by decide)
  have XyT:=zp true [11,31,59] [] 0 0 (by decide)
  have XyU:=zb 55 0 (by decide)
  have XyV:=zp true [21,26,41] [] 0 0 (by decide)
  have XyW:=zp true [14,55] [16] 0 0 (by decide)
  have XyX:=zp true [35,41,47] [] 0 0 (by decide)
  have XyY:=zp false [18,23,27] [] 0 0 (by decide)
  have XyZ:=zp true [14,21,41] [] 0 0 (by decide)
  have Xza:=zp true [21,41,55] [] 0 0 (by decide)
  have Xzb:=zp true [21,38] [32] 0 1 (by decide)
  have Xzc:=zp true [47,59,61] [] 0 0 (by decide)
  have Xzd:=zp false [30,53,54] [] 0 0 (by decide)
  have Xze:=zp true [14,31,38] [] 0 0 (by decide)
  have Xzf:=zp true [26,41,47] [] 0 0 (by decide)
  have Xzg:=zp true [26,59] [32] 0 1 (by decide)
  have Xzh:=zp false [15,17,63] [] 0 0 (by decide)
  have Xzi:=zp true [28,41] [32] 0 1 (by decide)
  have Xzj:=zp false [39,53,54] [] 0 0 (by decide)
  have Xzk:=zp true [7,38,41] [] 0 0 (by decide)
  have Xzl:=zb 31 4 (by decide)
  have Xzm:=zp true [14,31,61] [] 0 0 (by decide)
  have Xzn:=zp true [7,55] [32] 0 1 (by decide)
  have Xzo:=zp true [28,31,41] [] 0 0 (by decide)
  have Xzp:=zp true [35,41] [32] 0 0 (by decide)
  have Xzq:=zp true [19,26,41] [] 0 0 (by decide)
  have Xzr:=zp true [14,19] [32] 0 1 (by decide)
  have Xzs:=zp true [31,38,61] [] 0 0 (by decide)
  have Xzt:=zp false [15,53,54] [] 0 0 (by decide)
  have Xzu:=zb 0 0 (by decide)
  have Xzv:=zp true [21,31,41] [] 0 0 (by decide)
  have Xzw:=zp true [37,41,47] [] 0 0 (by decide)
  have Xzx:=zp true [7,19,41] [] 0 0 (by decide)
  have Xzy:=zb 17 0 (by decide)
  have Xzz:=zp true [14,26,41] [] 0 0 (by decide)
  have XzA:=zp true [14] [16,32] 0 1 (by decide)
  have XzB:=zp true [26,28,37] [] 0 0 (by decide)
  have XzC:=zp true [21,47] [16] 0 0 (by decide)
  have XzD:=zp true [7,41,61] [] 0 0 (by decide)
  have XzE:=zp true [14,37,41] [] 0 0 (by decide)
  have XzF:=zp false [15,29,53] [] 0 0 (by decide)
  have XzG:=zb 48 0 (by decide)
  have XzH:=zp true [19,31,41] [] 0 0 (by decide)
  have XzI:=zp true [31,41,61] [] 0 0 (by decide)
  have XzJ:=zp true [41,59] [32] 0 1 (by decide)
  have XzK:=zb 5 0 (by decide)
  have XzL:=zp true [11,41,59] [] 0 0 (by decide)
  have XzM:=zp true [21,35,47] [] 0 0 (by decide)
  have XzN:=zp true [19,41] [32] 0 1 (by decide)
  have XzO:=zp true [37,47,61] [] 0 0 (by decide)
  have XzP:=zp false [23,51,53] [] 0 0 (by decide)
  have XzQ:=zp true [7,11] [32] 0 1 (by decide)
  have XzR:=zp true [26,31,38] [] 0 0 (by decide)
  have XzS:=zp true [31,41] [32] 0 1 (by decide)
  have XzT:=zp true [11,14,41] [] 0 0 (by decide)
  have XzU:=zp true [14,41,55] [] 0 0 (by decide)
  have XzV:=zp true [11,35] [16] 1 0 (by decide)
  have XzW:=zp true [28,41,55] [] 0 0 (by decide)
  have XzX:=zp false [15,33,39] [] 0 0 (by decide)
  have XzY:=zp true [37,41] [16] 0 0 (by decide)
  have XzZ:=zb 51 0 (by decide)
  have XAa:=zp true [19,47,59] [] 0 0 (by decide)
  have XAb:=zp true [14,41] [16] 1 0 (by decide)
  have XAc:=zp true [31,55,61] [] 0 0 (by decide)
  have XAd:=zp true [47,61] [32] 0 1 (by decide)
  have XAe:=zb 9 0 (by decide)
  have XAf:=zp true [21,38,41] [] 0 0 (by decide)
  have XAg:=zp true [19,61] [32] 0 1 (by decide)
  have XAh:=zp false [27,30,63] [] 0 0 (by decide)
  have XAi:=zp true [7,28,41] [] 0 0 (by decide)
  have XAj:=zp true [7,26] [32] 0 1 (by decide)
  have XAk:=zp true [26,35,41] [] 0 0 (by decide)
  have XAl:=zp true [26,41] [16] 1 0 (by decide)
  have XAm:=zp false [15,24,39] [] 0 0 (by decide)
  have XAn:=zp true [31,61] [32] 0 1 (by decide)
  have XAo:=zp true [14,55,59] [] 0 0 (by decide)
  have XAp:=zp true [31,37,41] [] 0 0 (by decide)
  have XAq:=zp false [15,39,54] [] 0 0 (by decide)
  have XAr:=zp true [11,31,61] [] 0 0 (by decide)
  have XAs:=zp true [14,55] [32] 0 0 (by decide)
  have XAt:=zp true [35,41,59] [] 0 0 (by decide)
  have XAu:=zp true [21,41,59] [] 0 0 (by decide)
  have XAv:=zp true [21,41] [16] 0 0 (by decide)
  have XAw:=zp true [55,59,61] [] 0 0 (by decide)
  have XAx:=zp false [30,54,63] [] 0 0 (by decide)
  have XAy:=zp true [7,31,41] [] 0 0 (by decide)
  have XAz:=zp true [14,31,41] [] 0 0 (by decide)
  have XAA:=zp true [26,41,55] [] 0 0 (by decide)
  have XAB:=zp true [26,61] [32] 0 1 (by decide)
  have XAC:=zp false [6,15,39] [] 0 0 (by decide)
  have XAD:=zp false [15,18,39] [] 0 0 (by decide)
  have XAE:=zp true [28,47] [16] 0 0 (by decide)
  have XAF:=zp false [51,53,54] [] 0 0 (by decide)
  have XAG:=zp true [7,41,47] [] 0 0 (by decide)
  have XAH:=zp true [14,35,41] [] 0 0 (by decide)
  have XAI:=zp true [35,41] [32] 0 1 (by decide)
  have XAJ:=zp true [11,26,41] [] 0 0 (by decide)
  have XAK:=zp true [31,41,47] [] 0 0 (by decide)
  have XAL:=zp true [41,47] [32] 0 1 (by decide)
  have XAM:=zp true [11,38,41] [] 0 0 (by decide)
  have XAN:=zp true [19,31] [32] 0 1 (by decide)
  have XAO:=zp true [37,41,55] [] 0 0 (by decide)
  have XAP:=zp false [23,39,51] [] 0 0 (by decide)
  have XAQ:=zp true [7,21,41] [] 0 0 (by decide)
  have XAR:=zp true [19] [16,32] 0 1 (by decide)
  have XAS:=zp true [26,28,41] [] 0 0 (by decide)
  have XAT:=zp true [21,47] [32] 0 1 (by decide)
  have XAU:=zp true [11,26] [32] 0 1 (by decide)
  have XAV:=zp true [28,37,41] [] 0 0 (by decide)
  have XAW:=zp true [11,28,41] [] 0 0 (by decide)
  have XAX:=zp true [19,31,59] [] 0 0 (by decide)
  have XAY:=zp true [14,31] [32] 0 1 (by decide)
  have XAZ:=zp true [31,47,59] [] 0 0 (by decide)
  have XBa:=zp false [17,18,27] [] 0 0 (by decide)
  have XBb:=zp true [41,61] [32] 0 1 (by decide)
  have XBc:=zb 5 2 (by decide)
  have XBd:=zp true [11,41,61] [] 0 0 (by decide)
  have XBe:=zp true [21,37,38] [] 0 0 (by decide)
  have XBf:=zp true [19,47] [16] 0 0 (by decide)
  have XBg:=zp false [23,51,54] [] 0 0 (by decide)
  have XBh:=zp true [14,28,41] [] 0 0 (by decide)
  have XBi:=zp true [26,31,41] [] 0 0 (by decide)
  have XBj:=zp false [3,23,30] [] 0 0 (by decide)
  have XBk:=zp false [15,23,53] [] 0 0 (by decide)
  have XBl:=zb 42 0 (by decide)
  have XBm:=zp true [14,41,61] [] 0 0 (by decide)
  have XBn:=zp true [11,35] [32] 0 1 (by decide)
  have XBo:=zp false [15,33,63] [] 0 0 (by decide)
  have XBp:=zp true [37,41] [16] 1 0 (by decide)
  have XBq:=zp true [11,31,41] [] 0 0 (by decide)
  have XBr:=zp true [14,41] [32] 0 1 (by decide)
  have XBs:=zp true [31,59,61] [] 0 0 (by decide)
  have XBt:=zp true [55,59] [32] 0 1 (by decide)
  have XBu:=zp true [14,19,31] [] 0 0 (by decide)
  have XBv:=zp true [21,38,47] [] 0 0 (by decide)
  have XBw:=zp true [41,55,59] [] 0 0 (by decide)
  have XBx:=zp true [26,41] [32] 0 1 (by decide)
  have XBy:=zp false [5,15,39] [] 0 0 (by decide)
  have XBz:=zp false [15,27,29] [] 0 0 (by decide)
  have XBA:=zp true [11,21,41] [] 0 0 (by decide)
  have XBB:=zp true [14,55,61] [] 0 0 (by decide)
  have XBC:=zp true [31,37,47] [] 0 0 (by decide)
  have XBD:=zp false [15,39,57] [] 0 0 (by decide)
  have XBE:=zp true [11,35,41] [] 0 0 (by decide)
  have XBF:=zb 57 0 (by decide)
  have XBG:=zp true [35,41,61] [] 0 0 (by decide)
  have XBH:=zp false [18,27,51] [] 0 0 (by decide)
  have XBI:=zp true [7,14,41] [] 0 0 (by decide)
  have XBJ:=zp true [14,26,28] [] 0 0 (by decide)
  have XBK:=zp true [21,41,61] [] 0 0 (by decide)
  have XBL:=zp true [21,41] [16] 1 0 (by decide)
  have XBM:=zp false [33,57,63] [] 0 0 (by decide)
  have XBN:=zp true [7,35,41] [] 0 0 (by decide)
  have XBO:=zb 29 0 (by decide)
  have XBP:=zp true [14,31,47] [] 0 0 (by decide)
  have XBQ:=zp true [7,41] [16] 1 0 (by decide)
  have XBR:=zp false [6,15,54] [] 0 0 (by decide)
  have XBS:=zp false [3,15,53] [] 0 0 (by decide)
  have XBT:=zb 54 1 (by decide)
  have XBU:=zp true [21,35,59] [] 0 0 (by decide)
  have XBV:=zp true [28,31] [16] 1 0 (by decide)
  have XBW:=zp true [11,19,47] [] 0 0 (by decide)
  have XBX:=zp true [11,28,55] [] 0 0 (by decide)
  have XBY:=zp true [19,26,47] [] 0 0 (by decide)
  have XBZ:=zb 57 4 (by decide)
  have XCa:=zp true [14,26,47] [] 0 0 (by decide)
  have XCb:=zp true [21,38,61] [] 0 0 (by decide)
  have XCc:=zp true [11,14,21] [] 0 0 (by decide)
  have XCd:=zp true [7,19,55] [] 0 0 (by decide)
  have XCe:=zp true [11,21,28] [] 0 0 (by decide)
  have XCf:=zp true [11,35,37] [] 0 0 (by decide)
  have XCg:=zp true [35,55] [32] 0 0 (by decide)
  have XCh:=zp true [35,37,55] [] 0 0 (by decide)
  have XCi:=zp true [14,19,35] [] 0 0 (by decide)
  have XCj:=zp false [3,39,63] [] 0 0 (by decide)
  have XCk:=zp true [26,28] [16] 1 0 (by decide)
  have XCl:=zp true [21,55,61] [] 0 0 (by decide)
  have XCm:=zu 33 1 [37,41,1] (by decide)
  have XCn:=zu 63 1 [55,47,31] (by decide)
  have XCo:=zp true [7,21,35] [] 0 0 (by decide)
  have XCp:=zp true [11,37,55] [] 0 0 (by decide)
  have XCq:=zp true [11,47] [16] 1 0 (by decide)
  have XCr:=zp true [35,55,61] [] 0 0 (by decide)
  have XCs:=zp true [7,28,61] [] 0 0 (by decide)
  have XCt:=zp true [26,28,55] [] 0 0 (by decide)
  have XCu:=zp true [7,14,55] [] 0 0 (by decide)
  have XCv:=zp true [28,35,55] [] 0 0 (by decide)
  have XCw:=zp true [7,21,55] [] 0 0 (by decide)
  have XCx:=zp true [19,21,59] [] 0 0 (by decide)
  have XCy:=zb 37 4 (by decide)
  have XCz:=zb 55 3 (by decide)
  have XCA:=zp true [14,21,55] [] 0 0 (by decide)
  have XCB:=zp true [21,28] [16] 1 0 (by decide)
  have XCC:=zp true [21,35,61] [] 0 0 (by decide)
  have XCD:=zp true [7,55,61] [] 0 0 (by decide)
  have XCE:=zb 61 3 (by decide)
  have XCF:=zp true [7,19,28] [] 0 0 (by decide)
  have XCG:=zp true [11,19,55] [] 0 0 (by decide)
  have XCH:=zp true [31,37,55] [] 0 0 (by decide)
  have XCI:=zp true [14,35] [16] 1 0 (by decide)
  have XCJ:=zp true [21,28,61] [] 0 0 (by decide)
  have XCK:=zp true [7,35,55] [] 0 0 (by decide)
  have XCL:=zp true [14,26,55] [] 0 0 (by decide)
  have XCM:=zp true [7,14,21] [] 0 0 (by decide)
  have XCN:=zp true [11,14,26] [] 0 0 (by decide)
  have XCO:=zp true [14,47,55] [] 0 0 (by decide)
  have XCP:=zp true [7,19,61] [] 0 0 (by decide)
  have XCQ:=zb 11 4 (by decide)
  have XCR:=zp true [11,35,59] [] 0 0 (by decide)
  have XCS:=zp true [35,59] [16] 1 0 (by decide)
  have XCT:=zp true [14,19,47] [] 0 0 (by decide)
  have XCU:=zp true [7,11,21] [] 0 0 (by decide)
  have XCV:=zp true [14,28,37] [] 0 0 (by decide)
  have XCW:=zp true [21,59,61] [] 0 0 (by decide)
  have XCX:=zp true [11,14,55] [] 0 0 (by decide)
  have XCY:=zp true [28,31,47] [] 0 0 (by decide)
  have XCZ:=zp true [7,21,37] [] 0 0 (by decide)
  have XDa:=zp true [11,21,59] [] 0 0 (by decide)
  have XDb:=zb 35 0 (by decide)
  have XDc:=zp true [11,37,61] [] 0 0 (by decide)
  have XDd:=zp true [19,55,61] [] 0 0 (by decide)
  have XDe:=zp true [14,21,35] [] 0 0 (by decide)
  have XDf:=zp true [7,11,35] [] 0 0 (by decide)
  have XDg:=zp true [7,47,55] [] 0 0 (by decide)
  have XDh:=zp true [26,28,59] [] 0 0 (by decide)
  have XDi:=zl 63 1 [62,59,55,47,31] (by decide)
  have XDj:=zp true [11,19,28] [] 0 0 (by decide)
  have XDk:=zp true [7,21,59] [] 0 0 (by decide)
  have XDl:=zp true [11,26,37] [] 0 0 (by decide)
  have XDm:=zp true [11,28,37] [] 0 0 (by decide)
  have XDn:=zp true [28,55,61] [] 0 0 (by decide)
  have XDo:=zp true [21,28,35] [] 0 0 (by decide)
  have XDp:=zp true [7,35,37] [] 0 0 (by decide)
  have XDq:=zp true [14,21,59] [] 0 0 (by decide)
  have XDr:=zp true [21,28] [32] 0 1 (by decide)
  have XDs:=zp true [7,59,61] [] 0 0 (by decide)
  have XDt:=zp true [14,35,55] [] 0 0 (by decide)
  have XDu:=zp true [26,37,61] [] 0 0 (by decide)
  have XDv:=zb 9 4 (by decide)
  have XDw:=zb 28 0 (by decide)
  have XDx:=zp true [31,47,55] [] 0 0 (by decide)
  have XDy:=zp true [14,19,26] [] 0 0 (by decide)
  have XDz:=zp true [7,35,59] [] 0 0 (by decide)
  have XDA:=zp true [21,61] [16] 1 0 (by decide)
  have XDB:=zp true [7,14,26] [] 0 0 (by decide)
  have XDC:=zu 33 1 [35,37,41] (by decide)
  have XDD:=zp true [11,14,28] [] 0 0 (by decide)
  have XDE:=zp true [28,47] [16] 1 0 (by decide)
  have XDF:=zp true [7,21,28] [] 0 0 (by decide)
  have XDG:=zp true [11,21,35] [] 0 0 (by decide)
  have XDH:=zb 31 2 (by decide)
  have XDI:=zp true [19,28,61] [] 0 0 (by decide)
  have XDJ:=zp true [14,21,26] [] 0 0 (by decide)
  have XDK:=zp true [14,55] [16] 1 0 (by decide)
  have XDL:=zp false [9,15,39] [] 0 0 (by decide)
  have XDM:=zp true [26,37] [32] 0 1 (by decide)
  have XDN:=zb 62 5 (by decide)
  have XDO:=zp true [7,21,38] [] 0 0 (by decide)
  have XDP:=zp true [11,21,61] [] 0 0 (by decide)
  have XDQ:=zp true [21,26,28] [] 0 0 (by decide)
  have XDR:=zp true [14,21,37] [] 0 0 (by decide)
  have XDS:=zp true [7,14,61] [] 0 0 (by decide)
  have XDT:=zl 63 1 [61,59,55,47,31] (by decide)
  have XDU:=zp true [11,19,35] [] 0 0 (by decide)
  have XDV:=zp true [31,47] [16] 1 0 (by decide)
  have XDW:=zp true [7,21,61] [] 0 0 (by decide)
  have XDX:=zb 18 2 (by decide)
  have XDY:=zp true [11,26,47] [] 0 0 (by decide)
  have XDZ:=zb 26 0 (by decide)
  have XEa:=zp true [11,28,47] [] 0 0 (by decide)
  have XEb:=zp true [19,26,28] [] 0 0 (by decide)
  have XEc:=zp true [31,61] [16] 1 0 (by decide)
  have XEd:=zp true [31,35,47] [] 0 0 (by decide)
  have XEe:=zp true [11,55,61] [] 0 0 (by decide)
  have XEf:=zp true [47,55] [16] 1 0 (by decide)
  have XEg:=zb 57 1 (by decide)
  have XEh:=zp true [21,37,59] [] 0 0 (by decide)
  have XEi:=zp true [7,11,61] [] 0 0 (by decide)
  have XEj:=zp true [11,14,19] [] 0 0 (by decide)
  have XEk:=zp true [14,35,59] [] 0 0 (by decide)
  have XEl:=zp true [26,47,55] [] 0 0 (by decide)
  have XEm:=zp true [7,19,37] [] 0 0 (by decide)
  have XEn:=zp true [11,21,26] [] 0 0 (by decide)
  have XEo:=zb 28 1 (by decide)
  have XEp:=zp true [19,28,35] [] 0 0 (by decide)
  have XEq:=zp true [35,55] [16] 0 0 (by decide)
  have XEr:=zp true [7,28,35] [] 0 0 (by decide)
  have XEs:=zp true [14,19,28] [] 0 0 (by decide)
  have XEt:=zp true [7,11,14] [] 0 0 (by decide)
  have XEu:=zb 59 1 (by decide)
  have XEv:=zp true [7,14,28] [] 0 0 (by decide)
  have XEw:=zu 33 1 [35,41,1] (by decide)
  have XEx:=zp true [26,55,61] [] 0 0 (by decide)
  have XEy:=zp true [11,21,37] [] 0 0 (by decide)
  have XEz:=zp true [19,37,55] [] 0 0 (by decide)
  have XEA:=zp true [14,21,28] [] 0 0 (by decide)
  have XEB:=zp true [7,11,28] [] 0 0 (by decide)
  have XEC:=zp false [9,15,53] [] 0 0 (by decide)
  have XED:=zb 59 5 (by decide)
  have XEE:=zp true [11,14,61] [] 0 0 (by decide)
  have XEF:=zp true [19,21,31] [] 0 0 (by decide)
  have XEG:=zp true [28,35,47] [] 0 0 (by decide)
  have XEH:=zp true [11,26,28] [] 0 0 (by decide)
  have XEI:=zp true [11,47,55] [] 0 0 (by decide)
  have XEJ:=zp true [37,61] [32] 0 1 (by decide)
  have XEK:=zp true [14,21,38] [] 0 0 (by decide)
  have XEL:=zp true [21,35,55] [] 0 0 (by decide)
  have XEM:=zp true [26,61] [16] 1 0 (by decide)
  have XEN:=zp true [11,19,37] [] 0 0 (by decide)
  have XEO:=zp true [28,47,55] [] 0 0 (by decide)
  have XEP:=zp true [7,26,28] [] 0 0 (by decide)
  have XEQ:=zp true [11,26,55] [] 0 0 (by decide)
  have XER:=zc 3 (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u14 := (R u78 (zs 13 (by decide)) 78)
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk65.1.2.1.2.1.2
  have Xab:=bk65.1.1.1.1.2.2
  have Xac:=bk65.1.2.1.2.2.2
  have Xae:=bk65.1.2.1.1.2.1
  have Xag:=bk65.2.1.2.1.2.2
  have Xak:=bk65.1.1.2.1.1
  have Xal:=bk65.1.2.2.1.1
  have Xao:=bk65.2.1.2.1.1
  have Xau:=bk1.2.2.1.2.2.2
  have Xav:=bk1.2.1.2.1.1
  have Xax:=bk65.2.1.2.1.2.1
  have XaA:=bk65.1.2.1.2.1.1
  have XaD:=bk1.1.2.1.2.2.1
  have XaE:=bk1.2.1.1.2.1.2
  have XaJ:=bk1.1.1.1.2.1
  have XaT:=bk1.2.2.1.2.1.2
  have XaZ:=bk65.2.2.1.1.2.2
  have Xbc:=bk1.1.2.1.1.2.2
  have Xbh:=bk107.1.1.2.1.2.2
  have Xbi:=bk1.1.1.2.1.2.1
  have Xbk:=bk65.1.2.1.2.2.1
  have Xbn:=bk1.2.2.1.1.2.2
  have Xbs:=bk1.2.1.2.1.2.2
  have Xbu:=bk65.2.2.1.2.2.2
  have Xbw:=bk1.1.2.1.2.2.2
  have XbB:=bk107.1.1.2.2.2.1
  have XbC:=bk1.1.1.1.2.2.2
  have XbE:=bk65.1.2.1.1.2.2
  have XbI:=bk65.2.1.2.2.1.1
  have XbJ:=bk65.1.1.2.2.1.2
  have XbK:=bk65.1.2.2.1.2.2
  have XbO:=bk1.1.2.1.2.1.2
  have XbT:=bk1.1.2.2.1.1
  have XbV:=bk45.1.1.2.2.1
  have Xcf:=bk65.2.1.2.2.1.2
  have Xcg:=bk65.1.2.1.1.1
  have Xci:=bk65.1.2.2.2.1.1
  have Xck:=bk65.2.2.1.2.1.2
  have Xcq:=bk43.1.1.2.1.2.2
  have Xcr:=bk1.1.2.1.1.2.1
  have Xct:=bk65.2.1.1.2.1.2
  have Xcx:=bk43.2.2.2.2.2.1
  have Xcz:=bk43.2.1.1.2.2.2
  have XcB:=bk1.1.2.2.2.1.2
  have XcC:=bk113.1.1.1.2.1
  have XcG:=bk107.1.1.1.1.2.2
  have XcI:=bk43.1.2.2.2.1.2
  have XcK:=bk49.2.1.1.1.2.1
  have XcM:=bk107.2.2.1.1.1
  have XcP:=bk65.1.2.2.2.1.2
  have XcS:=bk113.1.1.2.1.2.2
  have XcV:=bk113.1.2.2.1.1
  have XcW:=bk113.2.2.2.1.2.1
  have XcY:=bk43.2.1.1.2.1.2
  have Xda:=bk113.2.2.1.2.1
  have Xdj:=bk113.1.2.1.1.2.2
  have Xdo:=bk113.1.2.2.2.2.1
  have Xdq:=bk107.1.2.2.2.1.1
  have Xdz:=bk49.1.2.1.2.2.2
  have XdB:=bk43.1.1.1.2.2.1
  have XdE:=bk43.2.2.2.2.1.2
  have XdK:=bk107.2.2.2.2.1.1
  have XdL:=bk43.2.2.1.1.1
  have XdN:=bk45.2.2.2.2.1.1
  have XdO:=bk1.1.2.2.2.2.1
  have XdP:=bk113.1.1.1.2.2.1
  have XdU:=bk43.2.1.1.1.1
  have XdW:=bk113.2.1.2.1.2.2
  have XdY:=bk49.2.2.1.1.2.2
  have Xee:=bk65.1.2.2.2.2.1
  have Xeg:=bk113.1.1.2.1.2.1
  have Xeo:=bk113.2.2.1.1.1
  have Xex:=bk113.1.2.2.2.1
  have XeG:=bk49.1.2.1.2.2.1
  have XeK:=bk113.1.2.1.2.1
  have XeL:=bk43.2.2.2.1.2.1
  have XeN:=bk43.2.1.2.2.2.1
  have XeS:=bk107.2.2.2.1.2.2
  have XeT:=bk107.2.1.1.2.2.2
  have XeV:=bk45.2.2.2.1.1
  have XeW:=bk1.1.2.2.2.2.2
  have XeX:=bk113.1.1.1.2.2.2
  have Xfd:=bk43.1.2.2.2.1.1
  have Xfh:=bk45.1.2.1.2.2.1
  have Xfl:=bk65.1.2.2.2.2.2
  have Xfm:=bk113.1.2.1.1.1
  have XfD:=bk43.1.1.1.1.1
  have XfG:=bk113.1.2.2.1.2.2
  have XfI:=bk107.1.2.1.2.2.1
  have XfS:=bk49.2.1.2.1.2.1
  have XfT:=bk43.2.2.2.1.1
  have XfU:=bk43.2.1.2.2.2.2
  have XfX:=bk107.2.2.2.1.2.1
  have XfZ:=bk107.2.1.1.2.2.1
  have Xgb:=bk45.2.2.2.2.1.2
  have Xgc:=bk1.2.1.1.1.1
  have Xgf:=bk113.1.1.1.1.2.2
  have Xgk:=bk49.2.2.2.1.1
  have Xgl:=bk43.1.2.1.2.2.2
  have Xgn:=bk113.2.1.1.1.2.1
  have Xgp:=bk49.2.2.1.2.1
  have Xgv:=bk65.2.1.1.1.1
  have Xgw:=bk113.1.1.2.2.2.2
  have XgB:=bk107.2.1.1.1.1
  have XgO:=bk43.1.1.1.1.2.2
  have XgQ:=bk113.2.1.1.1.1
  have XgS:=bk107.2.1.1.2.1.2
  have Xhb:=bk1.2.2.2.2.1.2
  have Xhf:=bk107.1.1.1.1.2.1
  have Xhh:=bk49.2.1.1.2.2.2
  have Xhi:=bk43.2.2.2.2.2.2
  have Xhl:=bk43.2.1.2.2.1.2
  have Xhr:=bk107.1.1.2.2.1.1
  have XhK:=bk65.2.2.2.2.2.1
  have XhN:=bk49.1.2.2.1.2.1
  have XhP:=bk1.2.1.2.2.1.1
  have XhT:=bk107.2.2.1.2.2.1
  have Xid:=bk107.1.1.1.2.2.1
  have Xih:=bk45.2.1.1.2.2.2
  have XiA:=bk113.1.2.2.2.2.2
  have XiF:=bk45.1.1.2.1.1
  have XiP:=bk49.1.2.2.2.2.2
  have XiR:=bk107.1.1.2.1.1
  have XiS:=bk1.2.1.2.2.1.2
  have XiY:=bk45.1.2.1.2.2.2
  have Xjg:=bk113.1.2.2.1.2.1
  have Xjs:=bk113.1.1.1.1.1
  have Xjz:=bk107.1.2.1.2.2.2
  have XjK:=bk107.1.1.1.2.1.1
  have XjP:=bk45.1.1.1.2.2.2
  have XjX:=bk49.1.2.2.2.2.1
  have XjY:=bk49.2.2.2.1.2.1
  have XjZ:=bk107.1.1.2.1.2.1
  have Xkb:=bk113.2.1.2.1.1
  have Xkc:=bk49.2.1.2.2.2.2
  have Xkn:=bk113.1.2.1.2.2.2
  have Xkr:=bk107.1.2.2.2.1.2
  have XkP:=bk49.1.2.1.2.1
  have XkQ:=bk107.1.1.1.1.1
  have XkZ:=bk45.1.1.1.2.2.1
  have Xlf:=bk49.1.2.1.1.2.2
  have Xlg:=bk107.1.1.1.2.1.2
  have Xll:=bk45.1.2.1.2.1
  have Xlt:=bk113.1.2.1.2.2.1
  have XlL:=bk45.1.1.2.2.2.1
  have XlQ:=bk49.1.2.2.2.1
  have Xma:=bk65.1.1.1.1.2.1
  have Xmb:=bk107.2.1.2.2.2.1
  have Xmf:=bk113.1.1.2.2.2.1
  have Xmo:=bk49.1.2.2.1.1
  have XmF:=bk65.1.1.1.1.1
  have XmH:=bk107.2.1.2.2.2.2
  have XmP:=bk113.2.1.1.2.2.2
  have XmZ:=bk45.2.2.1.1.1
  have Xnd:=bk49.2.1.2.1.1
  have Xnf:=bk107.2.1.2.2.1.2
  have Xnl:=bk1.1.2.2.1.2.2
  have Xnm:=bk45.1.2.2.2.2.1
  have Xnr:=bk45.2.2.1.1.2.2
  have Xny:=bk43.2.1.1.2.2.1
  have XnP:=bk45.2.1.1.1.1
  have XnU:=bk45.2.1.2.1.2.1
  have XnV:=bk113.2.2.1.2.2.1
  have XnY:=bk107.1.1.1.2.2.2
  have XnZ:=bk65.2.1.1.2.2.2
  have Xor:=bk65.2.1.1.1.2.1
  have Xpy:=bk65.2.1.1.1.2.2
  have Xsj:=bk43.1.2.1.2.2.1
  have Xsk:=bk65.2.2.1.2.1.1
  have Xsl:=bk113.1.1.2.2.1
  have Xsr:=bk107.1.2.2.2.2.2
  have Xsw:=bk1.1.2.1.2.1.1
  have Xsx:=bk107.1.2.1.1.1
  have Xsy:=bk65.2.2.1.1.1
  have XsJ:=bk113.2.1.2.2.1
  have XsK:=bk65.1.1.2.1.2.1
  have XsM:=bk107.1.2.2.1.1
  have XsO:=bk49.1.1.2.1.2.1
  have XsU:=bk107.1.2.1.2.1.1
  have XsW:=bk107.2.2.1.1.2.1
  have XsX:=bk113.2.1.1.1.2.2
  have XsY:=bk65.1.1.2.2.1.1
  have Xtg:=bk1.1.1.1.2.2.1
  have Xti:=bk65.2.2.1.2.2.1
  have Xtk:=bk113.2.2.2.1.1
  have Xtn:=bk45.1.2.2.1.2.2
  have Xtv:=bk49.1.1.1.1.2.2
  have Xtw:=bk1.1.2.2.1.2.1
  have XtJ:=bk113.2.1.2.1.2.1
  have XtK:=bk65.1.1.2.1.2.2
  have XtO:=bk107.2.1.1.1.2.2
  have XtP:=bk1.1.2.2.2.1.1
  have XtT:=bk1.2.1.1.1.2.2
  have XtY:=bk107.1.2.1.2.1.2
  have Xub:=bk107.2.2.1.2.2.2
  have Xun:=bk43.1.2.2.1.2.2
  have Xus:=bk107.1.1.2.2.2.2
  have Xuu:=bk65.2.2.2.2.2.2
  have Xuy:=bk113.1.1.2.1.1
  have XuC:=bk45.1.2.2.1.1
  have XuF:=bk113.2.2.2.2.1.2
  have XuI:=bk49.2.1.1.1.1
  have XuN:=bk49.1.1.1.2.1
  have XuQ:=bk45.2.2.2.2.2.2
  have XuS:=bk107.2.2.1.2.1.2
  have XuV:=bk65.1.1.1.2.2.2
  have XuX:=bk107.2.1.1.2.1.1
  have Xva:=bk49.2.2.1.1.1
  have Xvm:=bk65.2.2.1.1.2.1
  have Xvp:=bk113.1.1.1.1.2.1
  have Xvt:=bk65.2.1.1.2.1.1
  have Xvy:=bk43.1.2.2.1.1
  have XvB:=bk65.2.1.2.2.2.1
  have XvE:=bk107.1.2.2.2.2.1
  have XvG:=bk65.2.1.2.2.2.2
  have XvI:=bk65.2.2.2.2.1.2
  have XvM:=bk113.2.1.2.2.2.2
  have XvN:=bk45.1.2.2.1.2.1
  have XvP:=bk113.2.2.2.2.2.2
  have XvV:=bk49.1.1.1.2.2.1
  have Xwc:=bk45.2.2.2.2.2.1
  have Xwi:=bk107.1.2.1.1.2.2
  have Xwj:=bk107.2.2.1.1.2.2
  have Xwk:=bk113.2.1.1.2.2.1
  have Xwm:=bk107.2.1.1.1.2.1
  have XwC:=bk43.1.1.2.2.2.1
  have XwD:=bk1.2.2.2.2.2.1
  have XwE:=bk65.1.2.2.1.2.1
  have XwF:=bk113.2.2.1.1.2.1
  have XwH:=bk43.1.1.2.1.1
  have XwI:=bk45.1.2.2.2.1
  by_cases h110 : (∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
    have u111 := (R u110 (R u109 (zu 44 1 [45,46] (by decide)) 109) 110)
    have u105 := (R u110 (R u109 (zu 44 1 [45,40] (by decide)) 109) 110)
    have u101 := (R u110 (R u109 (zu 44 1 [45,36] (by decide)) 109) 110)
    have u125 := (R u110 (R u109 (zu 44 1 [45,60] (by decide)) 109) 110)
    have u77 := (R u110 (R u109 (zu 44 1 [45,12] (by decide)) 109) 110)
    have u46 := (R u110 (zs 45 (by decide)) 110)
    have u112 := (R u110 (R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109) 110)
    have u106 := (R u110 (R u109 (R u78 (zu 45 1 [44,41,13] (by decide)) 78) 109) 110)
    have u102 := (R u110 (R u109 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 109) 110)
    have u126 := (R u110 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 110)
    have good : Claims4 f s13952 := ⟨⟨⟨⟨⟨⟨XaJ,(R (R (R Xog u16 16) u64 64) u80 80),XaJ,XaJ⟩,Xcw,XhA,Xoh⟩,⟨⟨XaK,Xoi,XaK,XaK⟩,XhB,(R u63 Xcx 63),(R (R Xoj u8 8) u126 126)⟩,⟨(R Xcy u80 80),XaL,Xok,Xol⟩,⟨XhC,Xcz,(R (R (R XwP u8 8) u42 42) u106 106),(R (R Xom u112 112) u126 126)⟩⟩,⟨⟨⟨Xaa,(R (R Xon u16 16) u80 80),Xaa,Xaa⟩,(R u90 XhD 90),(R (R XhE u102 102) u126 126),XwQ⟩,⟨(R u87 XhF 87),(R u63 XaM 63),XcA,(R (R Xoo u22 22) u112 112)⟩,⟨(R u49 XcB 49),XhG,Xop,(R Xoq u126 126)⟩,⟨XhH,XcC,XwR,(R XwS u102 102)⟩⟩,⟨⟨⟨Xor,(R (R (R Xos u16 16) u64 64) u80 80),Xor,Xor⟩,XhI,XhJ,(R Xot u102 102)⟩,⟨XhK,XhL,(R (R (R Xou u112 112) u126 126) u127 127),(R Xov u126 126)⟩,⟨XcD,(R (R XcE u101 101) u111 111),XaN,(R (R (R XwT u22 22) u42 42) u106 106)⟩,⟨(R XhM u94 94),XhN,Xow,(R Xox u126 126)⟩⟩,⟨⟨⟨XaO,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),XaO,XaO⟩,(R u90 XcF 90),XhO,(R (R Xoy u8 8) u112 112)⟩,⟨XcG,(R u49 XhP 49),Xoz,XwU⟩,⟨XcH,XcI,XoA,(R (R (R XoB u22 22) u112 112) u126 126)⟩,⟨(R u87 XcJ 87),XcK,(R (R (R XwV u22 22) u42 42) u106 106),(R (R XoC u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xab,(R (R (R XoD u16 16) u64 64) u80 80),Xab,Xab⟩,XhQ,XhR,(R XoE u112 112)⟩,⟨⟨XaP,(R XoF u64 64),XaP,XaP⟩,(R (R (R XhS u77 77) u94 94) u125 125),XhT,(R (R (R XwW u8 8) u42 42) u106 106)⟩,⟨(R (R (R u78 (R (zl 13 1 [12,15,9,5,29] (by decide)) u77 77) 78) u80 80) u94 94),XaQ,XhU,(R XoG u112 112)⟩,⟨XcL,XcM,(R (R XoH u8 8) u126 126),(R (R XwX u42 42) u106 106)⟩⟩,⟨⟨⟨Xac,(R (R (R XwY u16 16) u80 80) u94 94),Xac,Xac⟩,(R (R u90 XcN 90) u94 94),(R u63 XcO 63),(R XoI u112 112)⟩,⟨XhV,(R u87 XhW 87),XhX,XwZ⟩,⟨(R u113 XcP 113),(R XcQ u46 46),XcR,(R (R Xxa u42 42) u106 106)⟩,⟨XhY,XcS,XoJ,(R (R Xxb u42 42) u106 106)⟩⟩,⟨⟨⟨XaR,(R (R (R XoK u16 16) u64 64) u80 80),XaR,XaR⟩,XhZ,Xia,(R (R Xxc u42 42) u106 106)⟩,⟨(R u78 Xib 78),(R (R XaS u16 16) u64 64),Xxd,(R (R (R Xxe u42 42) u106 106) u112 112)⟩,⟨(R u87 XcT 87),XcU,XoL,(R XoM u22 22)⟩,⟨(R u87 Xic 87),XcV,Xxf,(R (R (R Xxg u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨XaT,Xxh,XaT,XaT⟩,XaU,XcW,(R XoN u8 8)⟩,⟨Xid,XaV,Xxi,(R XoO u126 126)⟩,⟨XcX,XcY,Xxj,(R XoP u112 112)⟩,⟨XcZ,Xie,(R Xxk u22 22),XoQ⟩⟩⟩,⟨⟨⟨⟨(R u65 Xad 65),(R (R (R Xxl u16 16) u80 80) u94 94),(R u65 Xad 65),(R u65 Xad 65)⟩,(R u90 Xif 90),Xda,XoR⟩,⟨(R u87 Xig 87),(R (R (R XaW u14 14) u22 22) u26 26),(R Xdb u64 64),Xxm⟩,⟨(R (R Xdc u16 16) u47 47),XaX,XoS,(R (R Xxn u42 42) u106 106)⟩,⟨Xdd,Xih,XoT,(R (R Xxo u102 102) u112 112)⟩⟩,⟨⟨⟨Xae,(R (R Xxp u16 16) u80 80),Xae,Xae⟩,Xde,(R u87 Xdf 87),(R Xxq u126 126)⟩,⟨Xdg,(R u87 Xii 87),(R (R u63 (R Xdh u47 47) 63) u64 64),XoU⟩,⟨(R (R Xij u22 22) u26 26),(R Xdi u47 47),Xxr,(R (R (R Xxs u42 42) u106 106) u112 112)⟩,⟨Xik,Xdj,XoV,(R (R Xxt u112 112) u126 126)⟩⟩,⟨⟨⟨Xaf,XoW,Xaf,Xaf⟩,Xdk,Xil,(R XoX u112 112)⟩,⟨(R u90 (R u78 Xim 78) 90),XaY,Xxu,(R XoY u112 112)⟩,⟨Xdl,Xdm,XoZ,(R (R (R (R Xxv u22 22) u42 42) u102 102) u106 106)⟩,⟨(R u87 Xdn 87),Xdo,Xxw,(R (R (R Xxx u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨XaZ,(R Xxy u64 64),XaZ,XaZ⟩,(R u90 Xba 90),(R (R Xin u26 26) u42 42),(R Xpa u8 8)⟩,⟨Xio,(R Xbb u102 102),Xxz,(R Xpb u112 112)⟩,⟨Xdp,Xdq,(R XxA u8 8),XxB⟩,⟨(R u87 Xdr 87),Xds,XxC,Xpc⟩⟩⟩,⟨⟨⟨⟨Xbc,(R (R XxD u16 16) u80 80),Xbc,Xbc⟩,Xdt,Xip,Xpd⟩,⟨Xiq,(R u63 Xbd 63),Xir,Xpe⟩,⟨(R (R (R Xis u77 77) u80 80) u111 111),Xbe,Xpf,(R Xpg u112 112)⟩,⟨(R Xit u23 23),(R (R (R (R Xdu u16 16) u46 46) u47 47) u64 64),(R Xph u102 102),(R (R Xpi u112 112) u126 126)⟩⟩,⟨⟨⟨Xag,(R (R Xpj u16 16) u80 80),Xag,Xag⟩,Xdv,Xdw,(R (R (R XxE u42 42) u102 102) u106 106)⟩,⟨(R Xiu u80 80),(R u87 Xiv 87),(R u63 (R Xiw u47 47) 63),(R XxF u112 112)⟩,⟨(R u90 Xdx 90),(R (R Xdy u101 101) u111 111),XxG,(R (R XxH u22 22) u102 102)⟩,⟨(R Xix u94 94),Xdz,(R Xpk u112 112),(R (R (R XxI u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Xah,XxJ,Xah,Xah⟩,XdA,Xiy,(R (R (R XxK u8 8) u42 42) u106 106)⟩,⟨XdB,(R (R Xbf u80 80) u94 94),Xpl,(R (R XxL u42 42) u106 106)⟩,⟨XdC,XdD,Xpm,(R (R (R (R XxM u22 22) u42 42) u106 106) u112 112)⟩,⟨(R u87 Xiz 87),XiA,(R (R XxN u22 22) u102 102),(R (R (R XxO u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R (R (R Xbg u8 8) u14 14) u22 22),(R (R XxP u64 64) u94 94),(R (R (R Xbg u8 8) u14 14) u22 22),(R (R (R Xbg u8 8) u14 14) u22 22)⟩,XiB,(R u63 XdE 63),(R Xpn u8 8)⟩,⟨(R XdF u80 80),Xbh,Xpo,(R XxQ u102 102)⟩,⟨XiC,(R (R u107 (R XdG u105 105) 107) u111 111),(R Xpp u8 8),(R (R (R XxR u42 42) u102 102) u106 106)⟩,⟨(R u87 XdH 87),XdI,(R XxS u112 112),(R (R (R XxT u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbi,(R (R Xpq u16 16) u80 80),Xbi,Xbi⟩,XiD,XdJ,(R Xpr u102 102)⟩,⟨⟨(R u78 Xai 78),XxU,(R u78 Xai 78),(R u78 Xai 78)⟩,XiE,XdK,(R (R (R (R XxV u8 8) u42 42) u102 102) u106 106)⟩,⟨XiF,Xbj,Xps,XxW⟩,⟨XiG,XdL,(R (R Xpt u8 8) u112 112),(R Xpu u126 126)⟩⟩,⟨⟨⟨Xbk,(R (R Xpv u16 16) u80 80),Xbk,Xbk⟩,(R u90 XiH 90),(R (R XdM u102 102) u126 126),(R (R XxX u42 42) u106 106)⟩,⟨(R u87 XiI 87),(R u63 Xbl 63),(R u63 XdN 63),XxY⟩,⟨(R u49 XdO 49),XiJ,Xpw,(R (R (R XxZ u22 22) u42 42) u106 106)⟩,⟨(R u87 XiK 87),XdP,(R Xpx u126 126),(R Xya u112 112)⟩⟩,⟨⟨⟨Xpy,(R (R (R Xpz u16 16) u64 64) u80 80),Xpy,Xpy⟩,XdQ,XdR,(R (R Xyb u42 42) u106 106)⟩,⟨(R (R XiL u77 77) u105 105),XiM,(R (R (R XpA u112 112) u126 126) u127 127),(R (R (R Xyc u42 42) u102 102) u106 106)⟩,⟨(R XiN u23 23),XdS,XpB,(R (R XpC u22 22) u112 112)⟩,⟨(R u87 XiO 87),XiP,(R XpD u126 126),(R (R (R Xyd u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Xaj,Xye,Xaj,Xaj⟩,XdT,XiQ,(R XpE u8 8)⟩,⟨XiR,(R u49 XiS 49),XpF,Xyf⟩,⟨XiT,XdU,XpG,Xyg⟩,⟨(R u87 XdV 87),XdW,(R (R (R Xyh u22 22) u42 42) u106 106),(R (R (R XpH u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xak,(R (R Xyi u16 16) u80 80),Xak,Xak⟩,XdX,XdY,XpI⟩,⟨XiU,(R (R (R XiV u77 77) u94 94) u125 125),(R XiW u127 127),(R (R (R Xyj u8 8) u42 42) u106 106)⟩,⟨XiX,Xbm,Xyk,(R XpJ u126 126)⟩,⟨XdZ,XiY,XpK,XpL⟩⟩,⟨⟨⟨Xal,(R (R (R Xyl u16 16) u80 80) u94 94),Xal,Xal⟩,(R (R u90 Xea 90) u94 94),(R u63 Xeb 63),Xym⟩,⟨Xec,XiZ,(R (R Xed u46 46) u64 64),(R XpM u126 126)⟩,⟨(R u113 Xee 113),Xef,XpN,(R XpO u112 112)⟩,⟨Xja,Xeg,XpP,(R (R Xyn u42 42) u106 106)⟩⟩,⟨⟨⟨Xam,(R (R (R Xyo u16 16) u64 64) u80 80),Xam,Xam⟩,Xeh,Xjb,(R (R Xyp u42 42) u106 106)⟩,⟨(R u90 (zu 9 1 [8,11,25] (by decide)) 90),(R (R Xjc u16 16) u64 64),XpQ,(R (R Xyq u42 42) u106 106)⟩,⟨(R u87 Xjd 87),Xei,Xje,(R (R (R Xyr u22 22) u42 42) u106 106)⟩,⟨(R u87 Xjf 87),Xjg,(R Xys u102 102),(R (R (R (R Xyt u42 42) u102 102) u106 106) u126 126)⟩⟩,⟨⟨⟨Xbn,Xyu,Xbn,Xbn⟩,Xbo,(R (R Xjh u105 105) u125 125),(R (R (R Xyv u8 8) u42 42) u106 106)⟩,⟨Xej,Xji,Xyw,Xyx⟩,⟨Xek,(R (R u43 Xel 43) u47 47),XpR,(R XpS u126 126)⟩,⟨(R (R Xem u22 22) u23 23),Xen,(R Xyy u22 22),XpT⟩⟩⟩,⟨⟨⟨⟨Xbp,(R (R Xyz u16 16) u80 80),Xbp,Xbp⟩,(R u90 Xjj 90),Xeo,(R XpU u102 102)⟩,⟨Xjk,Xbq,(R Xep u64 64),XpV⟩,⟨(R (R Xeq u16 16) u47 47),Xbr,XpW,(R (R (R XyA u42 42) u106 106) u112 112)⟩,⟨(R (R Xjl u22 22) u23 23),(R (R (R u45 Xjm 45) u46 46) u47 47),XyB,(R (R (R XyC u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Xbs,(R (R (R XpX u16 16) u64 64) u80 80),Xbs,Xbs⟩,Xjn,(R u87 Xer 87),(R XyD u102 102)⟩,⟨Xjo,(R u87 Xjp 87),(R (R u63 (R Xes u47 47) 63) u64 64),(R XpY u126 126)⟩,⟨(R (R Xjq u22 22) u26 26),(R Xjr u47 47),XyE,(R (R (R XyF u42 42) u106 106) u126 126)⟩,⟨Xet,Xjs,(R XpZ u102 102),Xqa⟩⟩,⟨⟨⟨Xan,XyG,Xan,Xan⟩,Xeu,Xjt,(R Xqb u112 112)⟩,⟨(R u90 (R u78 Xju 78) 90),(R (R Xbt u80 80) u94 94),XyH,(R (R Xqc u112 112) u126 126)⟩,⟨Xev,Xew,Xqd,(R (R (R Xqe u22 22) u102 102) u112 112)⟩,⟨(R u87 Xjv 87),Xex,(zp true [19,59] [32] 0 1 (by decide)),(R (R (R XyI u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Xbu,XyJ,Xbu,Xbu⟩,(R u90 Xbv 90),(R u90 Xjw 90),(R (R Xqf u8 8) u126 126)⟩,⟨(R Xey u16 16),(R (R Xjx u102 102) u106 106),Xqg,Xqh⟩,⟨Xjy,Xjz,(R (R Xqi u8 8) u22 22),(R XyK u126 126)⟩,⟨(R u87 XjA 87),Xez,XyL,(R XyM u64 64)⟩⟩⟩,⟨⟨⟨⟨Xbw,(R (R (R Xqj u16 16) u64 64) u80 80),Xbw,Xbw⟩,(R u90 XjB 90),XjC,Xqk⟩,⟨(R u87 XjD 87),(R u63 Xbx 63),XeA,(R (R XyN u42 42) u106 106)⟩,⟨(R (R (R XjE u77 77) u80 80) u111 111),XjF,XyO,(R (R Xql u112 112) u126 126)⟩,⟨(R u87 XjG 87),(R (R (R (R XeB u16 16) u46 46) u47 47) u64 64),(R (R XyP u42 42) u106 106),(R (R XyQ u42 42) u106 106)⟩⟩,⟨⟨⟨Xao,(R (R XyR u16 16) u80 80),Xao,Xao⟩,(zu 26 1 [27,18,10] (by decide)),XjH,(R (R (R XyS u42 42) u102 102) u106 106)⟩,⟨(R XeC u80 80),(R Xby u127 127),XeD,XyT⟩,⟨(R u90 XjI 90),(R (R XeE u101 101) u111 111),XyU,(R (R (R XyV u22 22) u42 42) u106 106)⟩,⟨(R XeF u94 94),XeG,XyW,(R (R (R XyX u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Xap,XyY,Xap,Xap⟩,(R u90 XeH 90),XjJ,(R (R Xqm u8 8) u112 112)⟩,⟨XjK,(R XjL u80 80),Xqn,(R (R (R XyZ u22 22) u42 42) u106 106)⟩,⟨XeI,XeJ,Xqo,(R (R (R Xza u22 22) u42 42) u106 106)⟩,⟨(R u87 XjM 87),XeK,(R Xzb u22 22),(R (R Xzc u112 112) u126 126)⟩⟩,⟨⟨⟨(R u78 Xbz 78),Xzd,(R u78 Xbz 78),(R u78 Xbz 78)⟩,XbA,XeL,(R Xqp u8 8)⟩,⟨(R XeM u80 80),XbB,Xqq,Xze⟩,⟨XjN,XeN,(R Xqr u8 8),(R (R (R Xzf u42 42) u106 106) u112 112)⟩,⟨(R u87 XeO 87),XeP,Xzg,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XbC,(R (R (R Xzh u16 16) u64 64) u80 80),XbC,XbC⟩,XeQ,XeR,(R (R Xzi u42 42) u106 106)⟩,⟨⟨(R u78 Xaq 78),Xzj,(R u78 Xaq 78),(R u78 Xaq 78)⟩,XjO,XeS,(R (R (R Xzk u8 8) u42 42) u106 106)⟩,⟨XjP,XbD,Xzl,(R Xzm u126 126)⟩,⟨XjQ,XeT,(R Xzn u8 8),(R (R Xzo u42 42) u106 106)⟩⟩,⟨⟨⟨XbE,(R (R Xqs u16 16) u80 80),XbE,XbE⟩,(R u90 XjR 90),XeU,(R (R Xzp u42 42) u106 106)⟩,⟨(R u87 XjS 87),(R u63 XbF 63),XeV,Xqt⟩,⟨(R u49 XeW 49),(R XbG u46 46),Xqu,(R (R Xzq u42 42) u106 106)⟩,⟨(R u87 XjT 87),XeX,Xzr,(R Xzs u126 126)⟩⟩,⟨⟨⟨Xar,(R (R Xzt u16 16) u80 80),Xar,Xar⟩,XeY,XjU,(R Xqv u112 112)⟩,⟨XjV,XbH,Xzu,(R (R Xqw u102 102) u112 112)⟩,⟨(R XjW u23 23),XeZ,Xqx,(R (R (R Xzv u22 22) u42 42) u106 106)⟩,⟨(R u87 Xfa 87),XjX,Xqy,(R (R (R (R Xzw u42 42) u102 102) u106 106) u112 112)⟩⟩,⟨⟨⟨Xas,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Xas,Xas⟩,Xfb,XjY,(R (R (R Xzx u8 8) u42 42) u106 106)⟩,⟨XjZ,(R u113 XbI 113),Xzy,(R (R Xzz u42 42) u106 106)⟩,⟨Xfc,Xfd,XzA,(R XzB u102 102)⟩,⟨(R u87 Xka 87),Xkb,(R (R XzC u22 22) u112 112),Xqz⟩⟩⟩,⟨⟨⟨⟨XbJ,(R (R (R XqA u16 16) u64 64) u80 80),XbJ,XbJ⟩,Xfe,Xkc,XqB⟩,⟨(R (R Xkd u8 8) u23 23),(R (R (R Xke u77 77) u94 94) u125 125),Xff,(R (R (R (R XzD u8 8) u42 42) u106 106) u126 126)⟩,⟨(R (R Xfg u16 16) u47 47),Xkf,XqC,(R (R (R XzE u42 42) u102 102) u106 106)⟩,⟨Xkg,Xfh,(R XqD u22 22),(R XqE u126 126)⟩⟩,⟨⟨⟨XbK,(R (R (R XzF u16 16) u80 80) u94 94),XbK,XbK⟩,(R (R u90 Xfi 90) u94 94),(R u63 Xfj 63),XqF⟩,⟨Xkh,(R u87 XbL 87),(R (R Xfk u46 46) u64 64),XqG⟩,⟨(R u113 Xfl 113),Xki,XzG,(R (R XzH u42 42) u106 106)⟩,⟨Xkj,Xfm,XqH,(R (R (R XzI u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨Xat,XqI,Xat,Xat⟩,Xfn,Xfo,(R (R XzJ u42 42) u106 106)⟩,⟨(R u90 (R u78 Xkk 78) 90),(R (R XbM u16 16) u64 64),XzK,(R (R XzL u42 42) u106 106)⟩,⟨(R u87 Xfp 87),Xkl,XqJ,(R (R XzM u22 22) u112 112)⟩,⟨(R u87 Xkm 87),Xkn,(R (R XzN u42 42) u106 106),(R (R (R XzO u102 102) u112 112) u126 126)⟩⟩,⟨⟨⟨Xau,XzP,Xau,Xau⟩,(R u90 XbN 90),Xfq,(R (R XqK u8 8) u112 112)⟩,⟨(R Xko u16 16),(R Xkp u42 42),XqL,XqM⟩,⟨Xkq,Xkr,(R XzQ u8 8),XzR⟩,⟨(R (R (R Xfr u8 8) u22 22) u23 23),Xfs,(R (R XqN u22 22) u126 126),XqO⟩⟩⟩,⟨⟨⟨⟨XbO,(R (R XqP u16 16) u80 80),XbO,XbO⟩,(R u90 Xks 90),Xft,(R (R XzS u42 42) u106 106)⟩,⟨Xkt,XbP,Xku,(R (R XzT u42 42) u106 106)⟩,⟨(R Xfu u47 47),Xkv,XqQ,(R (R XzU u42 42) u106 106)⟩,⟨(R (R Xkw u22 22) u23 23),(R (R (R Xfv u46 46) u47 47) u64 64),XzV,(R (R XzW u42 42) u106 106)⟩⟩,⟨⟨⟨Xav,(R (R XzX u16 16) u80 80),Xav,Xav⟩,Xfw,(R u87 (zu 54 1 [52,38,22] (by decide)) 87),(R (R (R XzY u42 42) u102 102) u106 106)⟩,⟨(R Xkx u80 80),Xky,(R (R u63 (R Xfx u47 47) 63) u64 64),(zp true [11,31,38] [] 0 0 (by decide))⟩,⟨(R Xfy u22 22),(R Xfz u47 47),XzZ,(R XAa u112 112)⟩,⟨Xkz,(R u113 XfA 113),(R (R XAb u42 42) u106 106),(R XAc u126 126)⟩⟩,⟨⟨⟨Xaw,XqR,Xaw,Xaw⟩,XfB,XfC,(R (R XAd u112 112) u126 126)⟩,⟨XfD,(R XbQ u94 94),XAe,(R XqS u126 126)⟩,⟨XfE,XfF,XqT,(R (R (R XAf u22 22) u42 42) u106 106)⟩,⟨(R u87 XkA 87),XfG,(R XAg u126 126),(R (R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u42 42) u106 106) u112 112) u126 126)⟩⟩,⟨⟨⟨(R (R XbR u77 77) u101 101),(R XAh u64 64),(R (R XbR u77 77) u101 101),(R (R XbR u77 77) u101 101)⟩,(R u90 XbS 90),(R u90 XkB 90),(R (R (R XAi u8 8) u42 42) u106 106)⟩,⟨XkC,XkD,XqU,XqV⟩,⟨XfH,XfI,(R XAj u8 8),(R (R XAk u42 42) u106 106)⟩,⟨(R u87 XfJ 87),XfK,(R (R XAl u42 42) u106 106),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64)⟩⟩⟩,⟨⟨⟨⟨XbT,(R (R XAm u16 16) u80 80),XbT,XbT⟩,(R u90 XkE 90),(R (R XfL u102 102) u126 126),(R XAn u126 126)⟩,⟨XkF,(R u63 XbU 63),XfM,(R XqW u126 126)⟩,⟨(R (R XkG u80 80) u111 111),XbV,XkH,XAo⟩,⟨(R u87 XkI 87),(R (R (R XfN u16 16) u47 47) u64 64),(R XqX u112 112),(R (R (R XAp u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Xax,(R (R XAq u16 16) u80 80),Xax,Xax⟩,XfO,XkJ,(R (R XqY u102 102) u112 112)⟩,⟨(R XkK u80 80),XbW,(R (R (R XqZ u112 112) u126 126) u127 127),(R XAr u126 126)⟩,⟨(R u90 XkL 90),(R (R XkM u101 101) u111 111),XkN,(R (R Xra u22 22) u112 112)⟩,⟨(R XkO u94 94),XkP,XAs,(R (R XAt u42 42) u106 106)⟩⟩,⟨⟨⟨Xay,Xrb,Xay,Xay⟩,(R u90 XfP 90),XfQ,(R Xrc u8 8)⟩,⟨XkQ,(R (R XbX u80 80) u94 94),Xrd,(R (R Xre u22 22) u112 112)⟩,⟨XkR,XfR,Xrf,(R (R (R XAu u22 22) u42 42) u106 106)⟩,⟨(R u87 XkS 87),XfS,(R (R (R XAv u22 22) u42 42) u106 106),(R XAw u126 126)⟩⟩,⟨⟨⟨(R u78 XbY 78),(R XAx u64 64),(R u78 XbY 78),(R u78 XbY 78)⟩,XkT,(R u63 XfT 63),(R (R (R XAy u8 8) u42 42) u106 106)⟩,⟨XkU,XbZ,Xrg,(R (R XAz u42 42) u106 106)⟩,⟨XkV,XfU,(R (R Xrh u8 8) u102 102),(R (R XAA u42 42) u106 106)⟩,⟨(R u87 XfV 87),XkW,(R XAB u126 126),(R (R XAC u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xca 1),(R (R XAD u16 16) u80 80),(R u1 Xca 1),(R u1 Xca 1)⟩,XkX,XfW,(R XAE u112 112)⟩,⟨⟨Xaz,XAF,Xaz,Xaz⟩,(R (R XkY u94 94) u125 125),XfX,(R (R (R (R XAG u8 8) u42 42) u106 106) u112 112)⟩,⟨XkZ,Xcb,Xri,(R (R XAH u42 42) u106 106)⟩,⟨XfY,XfZ,(R Xrj u8 8),Xrk⟩⟩,⟨⟨⟨XaA,(R (R (R Xrl u16 16) u64 64) u80 80),XaA,XaA⟩,(R (R u90 Xga 90) u94 94),(R u63 Xla 63),(R (R XAI u42 42) u106 106)⟩,⟨(R u87 Xlb 87),Xlc,(R u63 Xgb 63),(R (R XAJ u42 42) u106 106)⟩,⟨(R u49 Xgc 49),(R Xgd u46 46),Xrm,(R Xrn u126 126)⟩,⟨Xge,Xgf,(R Xro u22 22),(R (R (R XAK u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨XaB,(R (R (R Xrp u16 16) u64 64) u80 80),XaB,XaB⟩,Xgg,Xld,(R (R (R XAL u42 42) u106 106) u112 112)⟩,⟨(R (R (R Xgh u14 14) u26 26) u42 42),(R Xcc u64 64),XaN,(R (R XAM u42 42) u106 106)⟩,⟨(R Xgi u23 23),Xgj,Xrq,(R (R Xrr u22 22) u102 102)⟩,⟨(R u87 Xle 87),Xlf,XAN,(R (R (R XAO u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Xcd,XAP,Xcd,Xcd⟩,Xce,Xgk,(R (R (R (R XAQ u8 8) u22 22) u42 42) u106 106)⟩,⟨Xlg,(R u113 Xcf 113),Xrs,Xrt⟩,⟨Xlh,Xgl,XAR,(R (R XAS u42 42) u106 106)⟩,⟨(R u87 Xgm 87),Xgn,(R (R XAT u22 22) u112 112),Xru⟩⟩⟩,⟨⟨⟨⟨Xcg,(R (R Xrv u16 16) u80 80),Xcg,Xcg⟩,(R Xgo u26 26),Xgp,(R Xrw u126 126)⟩,⟨Xli,Xch,Xlj,(R (R (R Xrx u8 8) u112 112) u126 126)⟩,⟨(R (R Xgq u16 16) u47 47),Xlk,Xry,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102)⟩,⟨Xgr,Xll,XAU,(R (R (R XAV u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨Xci,(R (R (R (R Xrz u16 16) u64 64) u80 80) u94 94),Xci,Xci⟩,(R (R u90 Xgs 90) u94 94),(R u87 Xgt 87),(R XrA u126 126)⟩,⟨Xlm,Xln,(R (R Xgu u46 46) u64 64),(R (R XAW u42 42) u106 106)⟩,⟨(R u113 Xgv 113),Xlo,XrB,XAX⟩,⟨Xlp,Xgw,XAY,(R XAZ u112 112)⟩⟩,⟨⟨⟨XaC,XBa,XaC,XaC⟩,Xgx,(R Xlq u64 64),(R (R (R XBb u42 42) u106 106) u126 126)⟩,⟨(R u78 Xlr 78),Xcj,XBc,(R (R (R XBd u42 42) u106 106) u126 126)⟩,⟨(R u87 Xls 87),Xgy,XrC,(R (R XBe u22 22) u102 102)⟩,⟨(R u87 Xgz 87),Xlt,(R XBf u112 112),(R (R (R (zp true [38,41,61] [] 0 0 (by decide)) u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨Xck,XBg,Xck,Xck⟩,(R u90 Xcl 90),Xlu,(R XrD u8 8)⟩,⟨(R XgA u16 16),(R (R Xlv u102 102) u106 106),XrE,(R (R XBh u42 42) u106 106)⟩,⟨Xlw,XgB,(R XrF u8 8),(R (R XBi u42 42) u106 106)⟩,⟨(R u87 XgC 87),XgD,XrG,XBj⟩⟩⟩,⟨⟨⟨⟨XaD,(R (R XBk u16 16) u80 80),XaD,XaD⟩,Xlx,(R Xly u22 22),(R XrH u112 112)⟩,⟨(R u87 XgE 87),Xcm,Xlz,(R XrI u112 112)⟩,⟨(R (R (R XlA u77 77) u80 80) u111 111),Xcn,XBl,(R (R (R XBm u42 42) u106 106) u126 126)⟩,⟨(R (R XgF u22 22) u23 23),(R (R (R XgG u16 16) u46 46) u47 47),XBn,(R XrJ u112 112)⟩⟩,⟨⟨⟨XaE,(R (R (R XBo u16 16) u64 64) u80 80),XaE,XaE⟩,XgH,(R XgI u127 127),(R (R (R XBp u42 42) u102 102) u106 106)⟩,⟨(R XlB u80 80),(R u87 XlC 87),(R (R u63 (R XgJ u47 47) 63) u64 64),(R (R XBq u42 42) u106 106)⟩,⟨(R (R XlD u22 22) u26 26),(R XgK u47 47),XrK,(R (R XrL u112 112) u126 126)⟩,⟨XgL,XlE,(R (R XBr u42 42) u106 106),(R XBs u126 126)⟩⟩,⟨⟨⟨XaF,XrM,XaF,XaF⟩,XgM,XgN,XBt⟩,⟨XgO,(R (R Xco u80 80) u94 94),XrN,XBu⟩,⟨XlF,XgP,XrO,(R (R XBv u22 22) u112 112)⟩,⟨(R u87 XlG 87),XgQ,(R XrP u22 22),(R (R XBw u42 42) u106 106)⟩⟩,⟨⟨⟨XaG,(R (R XrQ u64 64) u94 94),XaG,XaG⟩,Xcp,(R (R XlH u106 106) u126 126),(R (R XrR u8 8) u112 112)⟩,⟨(R XgR u80 80),Xcq,XrS,(R XrT u126 126)⟩,⟨XlI,XgS,(R XrU u8 8),(R XrV u126 126)⟩,⟨(R u87 XgT 87),XgU,(R (R XBx u42 42) u106 106),(R (R XBy u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨Xcr,(R (R (R XBz u16 16) u80 80) u94 94),Xcr,Xcr⟩,(R u90 XlJ 90),(R (R XgV u102 102) u126 126),(R XrW u102 102)⟩,⟨(R u87 XgW 87),Xcs,XgX,(R (R (R XBA u22 22) u42 42) u106 106)⟩,⟨(R (R XlK u77 77) u111 111),XlL,XrX,(R XBB u126 126)⟩,⟨(R u87 XgY 87),(R u49 XgZ 49),XrY,(R (R XBC u102 102) u112 112)⟩⟩,⟨⟨⟨Xct,(R (R XBD u16 16) u80 80),Xct,Xct⟩,Xha,XlM,(R XrZ u102 102)⟩,⟨Xhb,XlN,(R (R Xsa u126 126) u127 127),(R (R XBE u42 42) u106 106)⟩,⟨Xhc,(R XlO u111 111),XBF,(R (R Xsb u22 22) u126 126)⟩,⟨(R XlP u94 94),XlQ,Xsc,(R (R (R XBG u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨XaH,XBH,XaH,XaH⟩,(R u90 Xhd 90),Xhe,(R (R (R XBI u8 8) u42 42) u106 106)⟩,⟨Xhf,Xcu,Xsd,XBJ⟩,⟨Xhg,(R (R XlR u102 102) u112 112),Xse,(R (R (R (R XBK u22 22) u42 42) u106 106) u126 126)⟩,⟨(R u87 XlS 87),Xhh,(R (R (R XBL u22 22) u42 42) u106 106),(R (R (R Xsf u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u78 XaI 78),(R XBM u64 64),(R u78 XaI 78),(R u78 XaI 78)⟩,Xcv,(R u63 Xhi 63),(R (R (R XBN u8 8) u42 42) u106 106)⟩,⟨(R Xhj u80 80),XlT,XBO,(R XBP u112 112)⟩,⟨Xhk,Xhl,(R (R (R XBQ u8 8) u42 42) u106 106),(R Xsg u112 112)⟩,⟨(R u87 Xhm 87),Xhn,Xsh,(R (R XBR u16 16) u80 80)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p13952 ok13952)
  · by_cases h106 : (∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
    · have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
      have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
      have u74 := (R u106 (R u90 (R u78 (zu 9 1 [13,25,41] (by decide)) 78) 90) 106)
      have u77 := (R (R (R (R u78 (R XlU u74 74) 78) u80 80) u94 94) u110 110)
      have u70 := (R (R (R (R u78 (R XlV u74 74) 78) u80 80) u94 94) u110 110)
      have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
      have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
      have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
      have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
      have u69 := (R u77 (R u70 (R u65 (zu 4 1 [5,0,12] (by decide)) 65) 70) 77)
      have u6 := (R u70 XaG 70)
      have u13 := (R u77 XlW 77)
      have u79 := (R u109 (R u78 (R u77 XlX 77) 78) 109)
      have u73 := (R u109 (R u78 (R u77 XlY 77) 78) 109)
      have u93 := (R u109 (R u78 (R u77 XlZ 77) 78) 109)
      have good : Claims4 f s12925 := ⟨⟨⟨⟨⟨Xma,(R (zl 37 0 [36,39,33,45,5] (by decide)) u6 6),XqU,XpM⟩,⟨(R Xey u16 16),Xmb,(R Xpp u8 8),(R (zp true [19,21,55] [] 0 0 (by decide)) u22 22)⟩,⟨Xmc,XeP,(zp true [31,55] [16] 1 0 (by decide)),(R XrJ u93 93)⟩,⟨Xcp,XdK,(R XoN u8 8),Xcp⟩⟩,⟨⟨Xao,Xei,XoS,XoY⟩,⟨(R u113 XcP 113),(R (R (R XeB u16 16) u47 47) u64 64),(R (R (zp true [14,21] [16] 1 0 (by decide)) u22 22) u79 79),(R Xsb u22 22)⟩,⟨XdX,Xmd,Xqv,(R (R XBS u16 16) u80 80)⟩,⟨Xcs,(R u63 XdN 63),(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),Xcs⟩⟩,⟨⟨Xaj,Xme,XBT,(R (R Xre u22 22) u79 79)⟩,⟨XdC,Xmf,(R Xqy u93 93),(R XBU u22 22)⟩,⟨Xdv,(R XgI u127 127),(R Xqm u8 8),(R (R XqP u16 16) u80 80)⟩,⟨(R (R Xbf u80 80) u94 94),Xmg,(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R (R Xbf u80 80) u94 94)⟩⟩,⟨⟨(R u70 Xec 70),XgB,Xqd,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79)⟩,⟨Xdd,XdW,(R XBV u93 93),XrV⟩,⟨(R u90 XeH 90),Xmh,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),XrM⟩,⟨XaL,XkH,XBW,XaL⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xad 65) u69 69) u73 73),(R u70 Xmi 70),Xqq,(R XBX u93 93)⟩,⟨(R (R XeM u74 74) u80 80),XfZ,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),XBY⟩,⟨(R u87 Xdr 87),XdJ,XAn,(zp true [31,35,59] [] 0 0 (by decide))⟩,⟨(R Xho u13 13),(R Xmj u64 64),(R Xpa u8 8),(R Xho u13 13)⟩⟩,⟨⟨Xam,XfF,(zb 38 4 (by decide)),XqS⟩,⟨(R Xfy u22 22),(R (R (R Xmk u80 80) u110 110) u111 111),(R (R XqH u79 79) u93 93),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93)⟩,⟨(R (R Xdt u73 73) u93 93),Xml,XoX,XoQ⟩,⟨(R u87 XbL 87),(R Xed u64 64),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u87 XbL 87)⟩⟩,⟨⟨Xmm,Xmn,XBZ,(R XCa u79 79)⟩,⟨Xfc,Xmo,(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R XCb u22 22)⟩,⟨Xha,(R Xmp u64 64),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u79 79),(R (R Xqs u16 16) u80 80)⟩,⟨(R u113 Xcf 113),Xmq,(R (R XCc u22 22) u79 79),(R u113 Xcf 113)⟩⟩,⟨⟨(R (R (R Xgh u14 14) u26 26) u42 42),(R (R u107 (R XdG u105 105) 107) u111 111),Xpm,(R XpJ u79 79)⟩,⟨(R (R Xge u69 69) u93 93),(zu 51 0 [49,59,35] (by decide)),(R Xpr u93 93),Xsg⟩,⟨Xmr,(R u106 (zu 57 1 [59,61,41] (by decide)) 106),(R XCd u8 8),Xoi⟩,⟨Xhp,Xpl,(R (R XCe u22 22) u93 93),Xhp⟩⟩⟩,⟨⟨⟨XaA,(R XgK u47 47),Xok,XCf⟩,⟨(R (R (R Xgq u13 13) u16 16) u47 47),Xfh,(R XqD u22 22),(R XpO u93 93)⟩,⟨(R u87 XdH 87),Xgp,XCg,XCh⟩,⟨(R (R (R XaW u14 14) u22 22) u26 26),(R Xms u64 64),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u93 93),(R (R (R XaW u14 14) u22 22) u26 26)⟩⟩,⟨⟨Xan,Xmt,Xpw,(R XCi u79 79)⟩,⟨(R Xgi u23 23),XcC,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R u90 XcN 90) u94 94),XeU,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R XCj u64 64)⟩,⟨(R Xcc u64 64),(R (R (R Xmu u94 94) u110 110) u125 125),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R Xcc u64 64)⟩⟩,⟨⟨(R u78 (R u70 Xmv 70) 78),(R (R u106 (R (R (zl 41 1 [40,43,45,57,9] (by decide)) u74 74) u105 105) 106) u110 110),Xqx,(R (R XqM u79 79) u93 93)⟩,⟨XfH,Xex,(R XCk u93 93),(R XCl u22 22)⟩,⟨Xeh,Xhe,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u79 79),(R (R Xpj u16 16) u80 80)⟩,⟨(R u106 XCm 106),XCn,(R XrI u79 79),(R u106 XCm 106)⟩⟩,⟨⟨XdB,Xhl,XoA,(R Xoq u79 79)⟩,⟨(R XeF u94 94),Xez,(R XpI u93 93),Xpu⟩,⟨XaU,(R u90 Xmw 90),(R (R XCo u8 8) u22 22),XaU⟩,⟨Xhq,Xsd,(R Xoo u22 22),Xhq⟩⟩⟩,⟨⟨⟨Xav,XdS,XhU,XCp⟩,⟨(R u49 XcB 49),Xmx,XCq,XrL⟩,⟨Xcw,Xmy,XqY,XCr⟩,⟨(R u63 Xbd 63),Xmz,(R (R XCs u8 8) u93 93),(R u63 Xbd 63)⟩⟩,⟨⟨XmA,XmB,XpN,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79)⟩,⟨(R u87 XmC 87),XcS,(R Xow u79 79),(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22)⟩,⟨Xde,(R XmD u23 23),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R (R Xpq u16 16) u80 80)⟩,⟨XaY,(R (R u63 (R Xes u47 47) 63) u64 64),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),XaY⟩⟩,⟨⟨Xaz,Xfd,Xje,(R (R XqV u79 79) u93 93)⟩,⟨XcL,XfS,(zp true [26,38] [32] 0 1 (by decide)),(R XCt u93 93)⟩,⟨Xeu,Xgk,(R (R XCu u8 8) u79 79),(R (R (R XoK u16 16) u64 64) u80 80)⟩,⟨Xhr,(R XpA u127 127),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),Xhr⟩⟩,⟨⟨Xej,(R u107 (R u106 (zu 43 1 [42,41,47] (by decide)) 106) 107),(R (R XrF u8 8) u79 79),(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22)⟩,⟨(R u87 XcJ 87),XmE,XpU,(R XCv u93 93)⟩,⟨(R u90 Xba 90),XeL,(R (R XCw u8 8) u22 22),(R u90 Xba 90)⟩,⟨Xbe,XqL,Xqt,Xbe⟩⟩⟩⟩,⟨⟨⟨⟨XmF,(R Xgd u6 6),XrS,(R XqG u93 93)⟩,⟨XmG,XmH,(R Xqr u8 8),(R XCx u22 22)⟩,⟨(R (R Xem u22 22) u23 23),XmI,Xpd,(R Xpi u93 93)⟩,⟨XbA,XeS,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),XbA⟩⟩,⟨⟨Xax,Xgy,XCy,Xqc⟩,⟨(R u113 Xee 113),(R (R (R XfN u16 16) u47 47) u64 64),(R (R Xro u22 22) u79 79),(R (R (zp true [21,28,31] [] 0 0 (by decide)) u22 22) u93 93)⟩,⟨Xfe,XmJ,(zp true [38,59] [32] 0 1 (by decide)),(R (R (R XpH u16 16) u64 64) u80 80)⟩,⟨(R u63 XaM 63),XeV,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),(R u63 XaM 63)⟩⟩,⟨⟨XmK,XmL,XCz,(R (R XCA u22 22) u79 79)⟩,⟨XeI,Xdj,(R (R XCB u22 22) u93 93),(R XCC u22 22)⟩,⟨XmM,Xdw,(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R (R (R Xqj u16 16) u64 64) u80 80)⟩,⟨(R (R XbX u80 80) u94 94),XmN,(R XCD u8 8),(R (R XbX u80 80) u94 94)⟩⟩,⟨⟨(R u70 Xdg 70),Xdq,XCE,(R XoG u79 79)⟩,⟨XmO,XmP,(R Xsh u93 93),(zp true [26,37,55] [] 0 0 (by decide))⟩,⟨(R u90 XfP 90),(R u90 XmQ 90),(R (R XCF u8 8) u93 93),Xrb⟩,⟨Xbj,XcR,XCG,Xbj⟩⟩⟩,⟨⟨⟨XaD,Xef,Xrg,(R XoU u93 93)⟩,⟨(R Xhj u80 80),XcM,(R Xrj u8 8),(zp true [19,26,55] [] 0 0 (by decide))⟩,⟨(R u87 XfJ 87),XeR,XrW,XCH⟩,⟨(R Xhs u13 13),(R XmR u64 64),(R Xqf u8 8),(R Xhs u13 13)⟩⟩,⟨⟨Xat,XgP,Xpf,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u22 22) u79 79)⟩,⟨(R u90 Xdx 90),(R (R (R XmS u80 80) u110 110) u111 111),(R XCI u79 79),(R (R XCJ u22 22) u93 93)⟩,⟨(R u90 XmT 90),XfL,Xqb,XpT⟩,⟨(R (R (R Xby u79 79) u93 93) u127 127),(R Xfk u64 64),(R XCK u8 8),(R (R (R Xby u79 79) u93 93) u127 127)⟩⟩,⟨⟨Xau,XmU,XaN,(R XCL u79 79)⟩,⟨XcX,XeG,(R XrP u22 22),(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22)⟩,⟨XdQ,XfC,(R (R (R XCM u8 8) u22 22) u79 79),(R (R (R Xrl u16 16) u64 64) u80 80)⟩,⟨XaV,XmV,(R XCN u79 79),XaV⟩⟩,⟨⟨XmW,XmX,Xqo,(R XCO u79 79)⟩,⟨(R u70 Xet 70),Xfs,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Xom⟩,⟨XdT,(R u90 XmY 90),(R XCP u8 8),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64)⟩,⟨XaQ,XCQ,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),XaQ⟩⟩⟩,⟨⟨⟨(R u70 Xac 70),(R (R Xdy u101 101) u111 111),Xps,XCR⟩,⟨(R (R (R Xdc u13 13) u16 16) u47 47),XmZ,(R XoT u93 93),(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93)⟩,⟨(R u87 XeO 87),Xda,XCS,(zp true [35,37,59] [] 0 0 (by decide))⟩,⟨Xbq,(zu 59 1 [63,43,27] (by decide)),(R (R XrR u8 8) u93 93),Xbq⟩⟩,⟨⟨Xaw,XdD,Xqu,(R XCT u79 79)⟩,⟨(R u87 XcT 87),XdP,(R Xpk u79 79),(R (zp true [21,31,47] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R u90 (R Xea u74 74) 90) u94 94),(R u63 XcO 63),(R (R XCU u8 8) u22 22),(R (R (R Xog u16 16) u64 64) u80 80)⟩,⟨(R (R XaS u16 16) u64 64),(R (R (R Xna u94 94) u110 110) u125 125),(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),(R (R XaS u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Xaq 70) 78),(R (R u106 (R (R (zl 41 1 [40,45,33,57,9] (by decide)) u74 74) u105 105) 106) u110 110),Xrq,(R (R XCV u79 79) u93 93)⟩,⟨Xhk,XfG,(R XrG u93 93),(R XCW u22 22)⟩,⟨Xfn,Xnb,(R (R Xrc u8 8) u79 79),(R (R (R Xos u16 16) u64 64) u80 80)⟩,⟨Xbb,(R XqZ u127 127),(R XCX u79 79),Xbb⟩⟩,⟨⟨Xhf,Xcz,XpG,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22)⟩,⟨(R u87 Xfa 87),XfK,(R XqB u93 93),(R XCY u93 93)⟩,⟨Xbo,(R u106 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 106),(R (R XCZ u8 8) u22 22),Xbo⟩,⟨XaX,Xoz,(R XDa u22 22),XaX⟩⟩⟩,⟨⟨⟨XaE,XeZ,XDb,XDc⟩,⟨(R u49 XdO 49),(R (R Xfv u47 47) u64 64),XqX,XDd⟩,⟨XeQ,Xft,XrZ,Xox⟩,⟨Xht,XfM,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Xht⟩⟩,⟨⟨Xap,Xnc,XrB,(R (R XDe u22 22) u79 79)⟩,⟨Xdl,Xeg,(R XpD u79 79),(R Xrr u22 22)⟩,⟨Xfw,(R u87 Xgt 87),(R XDf u8 8),(R (R (R XoD u16 16) u64 64) u80 80)⟩,⟨(R (R Xbt u80 80) u94 94),(R (R u63 (R Xfx u47 47) 63) u64 64),(R XDg u8 8),(R (R Xbt u80 80) u94 94)⟩⟩,⟨⟨(R u87 XgE 87),Xgl,XqJ,(R (R XrT u79 79) u93 93)⟩,⟨XdZ,Xnd,(zp true [26,55] [16] 1 0 (by decide)),(R XDh u93 93)⟩,⟨XfB,XcW,(R (R XpE u8 8) u79 79),XqI⟩,⟨XbB,(R XDi u127 127),(R XDj u93 93),XbB⟩⟩,⟨⟨(zu 11 0 [10,9,3] (by decide)),(R u107 (R u106 (zu 43 1 [42,41,35] (by decide)) 106) 107),(R (R Xqi u8 8) u22 22),(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22)⟩,⟨(R u87 XdV 87),Xne,(zp true [31,38] [32] 0 1 (by decide)),(R XpL u93 93)⟩,⟨(R u90 Xbv 90),(R u63 XfT 63),(R (R XDk u8 8) u22 22),(R u90 Xbv 90)⟩,⟨XbV,XrE,XDl,XbV⟩⟩⟩⟩,⟨⟨⟨⟨Xab,(R XcQ u6 6),Xpo,(R XDm u93 93)⟩,⟨(R (R XgR u74 74) u80 80),Xnf,(R Xrh u8 8),(R (zp true [19,21,61] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R (R Xfr u8 8) u22 22) u23 23),Xng,Xqk,(R XDn u93 93)⟩,⟨Xcv,XfX,(R XqK u8 8),Xcv⟩⟩,⟨⟨Xar,Xdm,XpW,(zp true [11,55,59] [] 0 0 (by decide))⟩,⟨(R u113 Xfl 113),Xnh,(R XoJ u79 79),(R (R XDo u22 22) u93 93)⟩,⟨(R Xgo u26 26),Xni,(zp true [38,61] [32] 0 1 (by decide)),Xqz⟩,⟨(R u63 Xbl 63),(R u63 Xgb 63),(R XDp u8 8),(R u63 Xbl 63)⟩⟩,⟨⟨Xas,XfR,XkN,(R (R XDq u22 22) u79 79)⟩,⟨Xhg,(R u113 XfA 113),(R (R XDr u22 22) u93 93),(R Xqe u22 22)⟩,⟨Xnj,XdR,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R (R Xon u16 16) u80 80)⟩,⟨Xcu,Xnk,(R XDs u8 8),Xcu⟩⟩,⟨⟨(R XeC u80 80),XfI,XqT,(R XDt u79 79)⟩,⟨(R (R XgF u22 22) u23 23),Xgn,(R Xoh u93 93),XDu⟩,⟨(R u90 Xhd 90),(R u106 (R u90 (zu 57 1 [56,41,25] (by decide)) 90) 106),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R (R XrQ u64 64) u94 94)⟩,⟨XbD,XDv,XqW,XbD⟩⟩⟩,⟨⟨⟨Xnl,(R Xdi u47 47),XDw,(R XpY u93 93)⟩,⟨(R (R Xcy u74 74) u80 80),Xnm,(R XoH u8 8),Xrn⟩,⟨(R u87 Xnn 87),XfW,XoI,XDx⟩,⟨Xch,(R Xdb u64 64),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u93 93),Xch⟩⟩,⟨⟨XaC,Xno,XrX,(R XDy u79 79)⟩,⟨Xhc,(R (R (R Xnp u80 80) u110 110) u111 111),(R XoV u79 79),(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22)⟩,⟨(R u90 Xnq 90),XgV,(zp true [59,61] [32] 0 1 (by decide)),XqO⟩,⟨XbW,(R Xgu u64 64),(R XDz u8 8),XbW⟩⟩,⟨⟨(R u78 (R u70 XaI 70) 78),(R (R u106 (R (zl 41 1 [40,43,45,33,57] (by decide)) u105 105) 106) u110 110),XpB,(R Xrt u79 79)⟩,⟨Xek,XcV,(R XDA u22 22),(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22)⟩,⟨XeY,XgN,(R (R XDB u8 8) u79 79),(R (R (R (R Xrz u16 16) u64 64) u80 80) u94 94)⟩,⟨(R u106 XDC 106),XeD,(R (R XDD u79 79) u93 93),(R u106 XDC 106)⟩⟩,⟨⟨XfD,XeN,Xrf,(R Xpg u79 79)⟩,⟨(R u70 XgL 70),XgD,(R XDE u93 93),(zp true [26,55,59] [] 0 0 (by decide))⟩,⟨Xfb,(R u106 (R u90 (zu 57 1 [59,41,25] (by decide)) 90) 106),(R (R (R XDF u8 8) u22 22) u93 93),(R XoF u64 64)⟩,⟨Xbm,Xqn,(R XDG u22 22),Xbm⟩⟩⟩,⟨⟨⟨(R u70 Xal 70),(R (R XeE u101 101) u111 111),XDH,Xov⟩,⟨(R (R Xeq u16 16) u47 47),Xnr,Xph,(R XDI u93 93)⟩,⟨(R u87 XfV 87),Xeo,XqF,(zp true [35,38,59] [] 0 0 (by decide))⟩,⟨XbP,(zu 59 1 [51,43,27] (by decide)),(R (R Xpn u8 8) u93 93),XbP⟩⟩,⟨⟨XaF,Xns,Xrm,(R (R XDJ u22 22) u79 79)⟩,⟨Xnt,XeX,(R XDK u79 79),(R (zp true [21,31,55] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R u90 (R Xfi u74 74) 90) u94 94),(R u63 Xeb 63),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R (R (R XDL u16 16) u74 74) u80 80)⟩,⟨(R (R XbM u16 16) u64 64),(R (R Xnu u94 94) u110 110),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R (R XbM u16 16) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Xnv 70) 78),XcI,XoL,(R (R Xpb u79 79) u93 93)⟩,⟨Xnw,XgQ,XDM,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93)⟩,⟨Xgx,Xnx,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u79 79),(R (R (R Xpz u16 16) u64 64) u80 80)⟩,⟨Xcq,(R Xsa u127 127),(R Xpe u79 79),Xcq⟩⟩,⟨⟨XcG,Xny,XDN,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u93 93)⟩,⟨(R u87 Xgz 87),Xnz,(R Xrw u93 93),(R Xrk u93 93)⟩,⟨(R u90 XbN 90),(R u106 (R u90 (zu 57 1 [49,41,25] (by decide)) 90) 106),(R (R XDO u8 8) u22 22),(R u90 XbN 90)⟩,⟨Xbr,XpF,(R XDP u22 22),Xbr⟩⟩⟩,⟨⟨⟨Xag,Xgj,XqC,(zp true [11,38,55] [] 0 0 (by decide))⟩,⟨(R u49 XeW 49),(R (R XgG u16 16) u47 47),XrY,(R (R XDQ u22 22) u93 93)⟩,⟨XnA,XnB,Xot,(R (R (R Xsf u16 16) u64 64) u80 80)⟩,⟨(R u63 Xbx 63),XgX,(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R u63 Xbx 63)⟩⟩,⟨⟨Xay,XnC,XrK,(R (R XDR u22 22) u79 79)⟩,⟨Xev,Xfm,(R (zp true [19,21] [16] 1 0 (by decide)) u22 22),(R XoM u22 22)⟩,⟨(zl 26 0 [27,24,18,10,58] (by decide)),(R u87 Xdf 87),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R (R (R XqA u16 16) u64 64) u80 80)⟩,⟨(R XbQ u94 94),(R (R u63 (R XgJ u47 47) 63) u64 64),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R XbQ u94 94)⟩⟩,⟨⟨(R u87 XgW 87),XcY,XrC,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79)⟩,⟨XnD,Xhh,(zp true [26,55] [32] 0 1 (by decide)),(R XpS u93 93)⟩,⟨XgM,Xfq,(R (R XDS u8 8) u79 79),XoW⟩,⟨XbZ,XDT,XDU,XbZ⟩⟩,⟨⟨XnE,(R u107 (R u106 (zu 43 1 [42,41,59] (by decide)) 106) 107),(R (R XrU u8 8) u93 93),(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22)⟩,⟨(R u87 Xgm 87),XnF,XDV,(R XqE u93 93)⟩,⟨(R u90 Xhu 90),(R u63 Xhi 63),(R (R XDW u8 8) u22 22),(R u90 Xhu 90)⟩,⟨Xhv,XDX,XDY,Xhv⟩⟩⟩⟩,⟨⟨⟨⟨Xak,(R u70 XnG 70),XDZ,(R XEa u93 93)⟩,⟨(R (R XdF u74 74) u80 80),XeT,(R Xpt u8 8),(R XEb u93 93)⟩,⟨(R u87 XgC 87),Xhn,XEc,XEd⟩,⟨(R Xhw u13 13),Xff,(R XrD u8 8),(R Xhw u13 13)⟩⟩,⟨⟨XaB,Xew,XqQ,XEe⟩,⟨(R u113 Xgv 113),(R (R XnH u110 110) u111 111),(R XpP u79 79),(R (R XpC u22 22) u93 93)⟩,⟨(R u90 XnI 90),XnJ,XEf,Xru⟩,⟨(R u63 XbF 63),XnK,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u63 XbF 63)⟩⟩,⟨⟨XnL,XnM,XEg,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u79 79)⟩,⟨XcH,Xdz,(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),(R XEh u22 22)⟩,⟨XfO,Xfo,(R XEi u8 8),(R (R Xpv u16 16) u80 80)⟩,⟨(R u113 XbI 113),XnN,(R XEj u79 79),(R u113 XbI 113)⟩⟩,⟨⟨Xhb,XgS,XrO,(R XEk u79 79)⟩,⟨(R u87 XgY 87),Xen,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),XEl⟩,⟨(R u90 XcF 90),XnO,(R XEm u8 8),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64)⟩,⟨Xcb,XrN,(R XEn u22 22),Xcb⟩⟩⟩,⟨⟨⟨(R u70 Xaa 70),(R Xfz u47 47),XEo,XxF⟩,⟨(R (R (R Xfg u13 13) u16 16) u47 47),XnP,(R XpK u79 79),(R XEp u93 93)⟩,⟨(R u87 XgT 87),XdY,XEq,Xqa⟩,⟨(R (R (R Xhx u14 14) u22 22) u26 26),(R Xep u64 64),(R (R XEr u8 8) u93 93),(R (R (R Xhx u14 14) u22 22) u26 26)⟩⟩,⟨⟨Xaf,XnQ,Xop,(R (R XEs u79 79) u93 93)⟩,⟨XcD,(R u49 XgZ 49),(R XpZ u79 79),(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R u90 (R Xga u74 74) 90) u94 94),XdM,(R (R XEt u8 8) u79 79),Xpc⟩,⟨XbH,(R (R (R XnR u94 94) u110 110) u125 125),(R Xoj u8 8),XbH⟩⟩,⟨⟨(R u78 (R u70 Xai 70) 78),(R (R u106 (R (R (zl 41 1 [40,43,45,33,9] (by decide)) u74 74) u105 105) 106) u110 110),XEu,(R XoO u79 79)⟩,⟨Xdp,Xdo,(R XqN u22 22),(R XoB u22 22)⟩,⟨Xgg,XfQ,(R (R (R XEv u8 8) u79 79) u93 93),(R (R (R XpX u16 16) u64 64) u80 80)⟩,⟨(R u106 XEw 106),XnS,(R XpV u79 79),(R u106 XEw 106)⟩⟩,⟨⟨XgO,XfU,Xse,(R Xql u79 79)⟩,⟨(R u70 XnT 70),Xds,(R XoE u93 93),XEx⟩,⟨Xce,(R u106 (zu 57 1 [61,49,41] (by decide)) 106),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22),Xce⟩,⟨Xhy,Xrd,(R XEy u22 22),Xhy⟩⟩⟩,⟨⟨⟨Xae,(R (R XcE u101 101) u111 111),Xri,Xqw⟩,⟨(R (R Xfu u13 13) u47 47),XnU,(zp true [11,38] [32] 0 1 (by decide)),XEz⟩,⟨(R u87 Xhm 87),XnV,XrA,(zp true [35,55,59] [] 0 0 (by decide))⟩,⟨Xcm,XeA,(R (R Xqp u8 8) u93 93),Xcm⟩⟩,⟨⟨Xah,XeJ,XcR,(R (R (R XEA u22 22) u79 79) u93 93)⟩,⟨(R u87 Xfp 87),Xgf,(R Xsc u79 79),(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22)⟩,⟨(R (R u90 (R Xgs u74 74) 90) u94 94),(R u63 Xfj 63),(R (R XEB u8 8) u93 93),(R (R (R XEC u16 16) u74 74) u80 80)⟩,⟨Xcj,(R (R u63 (R Xdh u47 47) 63) u64 64),(R (zp true [7,37,61] [] 0 0 (by decide)) u8 8),Xcj⟩⟩,⟨⟨(R u70 (R XnW u69 69) 70),XdU,XED,(R (R Xqh u79 79) u93 93)⟩,⟨XfY,XeK,(zp true [26,38] [16] 1 0 (by decide)),(R XoP u93 93)⟩,⟨Xdk,XnX,(R (R Xoy u8 8) u79 79),(R (R (R Xrp u16 16) u64 64) u80 80)⟩,⟨Xbh,(R Xou u127 127),(R XEE u79 79),Xbh⟩⟩,⟨⟨XnY,XdL,(R XpR u93 93),(R XEF u22 22)⟩,⟨(R u87 Xdn 87),XgU,XoR,(R XEG u93 93)⟩,⟨(R u90 Xcl 90),(R u63 XdE 63),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22),(R u90 Xcl 90)⟩,⟨Xcn,Xrs,(R XEH u93 93),Xcn⟩⟩⟩,⟨⟨⟨XnZ,XcU,Xry,XEI⟩,⟨(R u49 Xgc 49),(R (R (R Xdu u16 16) u47 47) u64 64),Xpx,(R Xra u22 22)⟩,⟨Xoa,Xob,XEJ,(R (R XoC u16 16) u80 80)⟩,⟨(R u63 XbU 63),XcA,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R u63 XbU 63)⟩⟩,⟨⟨XaH,Xoc,(zb 51 2 (by decide)),(R (R XEK u22 22) u79 79)⟩,⟨XfE,Xgw,(R (zp true [19,21] [32] 0 1 (by decide)) u22 22),(R XEL u22 22)⟩,⟨XgH,(R u87 Xer 87),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R (R Xrv u16 16) u80 80)⟩,⟨(R (R Xco u80 80) u94 94),Xod,(R Xrx u8 8),(R (R Xco u80 80) u94 94)⟩⟩,⟨⟨(R u87 Xoe 87),(R (R u43 Xel 43) u47 47),XoZ,(R Xol u79 79)⟩,⟨Xgr,XcK,XEM,(zp true [26,31,55] [] 0 0 (by decide))⟩,⟨XdA,(R (R Xof u26 26) u42 42),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22),XqR⟩,⟨Xhz,XaN,XEN,Xhz⟩⟩,⟨⟨(R XgA u16 16),(R u107 (R u106 (zu 43 1 [42,41,11] (by decide)) 106) 107),(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R (zp true [19,21,47] [] 0 0 (by decide)) u22 22)⟩,⟨XcZ,XdI,XrH,(R XEO u93 93)⟩,⟨(R u90 XbS 90),(R u63 Xcx 63),(R (R XEP u8 8) u93 93),(R u90 XbS 90)⟩,⟨XbG,Xqg,XEQ,XbG⟩⟩⟩⟩⟩
      exact refute (finish_target 5 217 (init4 good) p12925 ok12925)
    · have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
      have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
      have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
      have good : Claims4 f s28928 := ⟨⟨⟨⟨⟨⟨XaJ,(zb 24 0 (by decide)),XaJ,XaJ⟩,⟨XkR,XEJ,XkR,XkR⟩,⟨(R u49 XiS 49),(R XDQ u22 22),(R u49 XiS 49),(R u49 XiS 49)⟩,⟨Xfs,(zp false [20,54] [46] 0 1 (by decide)),Xfs,Xfs⟩⟩,⟨⟨Xay,XyU,Xay,Xay⟩,⟨(R XlP u94 94),(R XCK u8 8),(R XlP u94 94),(R XlP u94 94)⟩,⟨Xmi,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u42 42) u106 106),Xmi,Xmi⟩,⟨(R u63 Xla 63),XqO,(R u63 Xla 63),(R u63 Xla 63)⟩⟩,⟨⟨Xsi,(zp true [11,28] [16] 1 0 (by decide)),Xsi,Xsi⟩,⟨Xlx,XyT,Xlx,Xlx⟩,⟨Xsj,(R (R XBG u42 42) u106 106),Xsj,Xsj⟩,⟨(R u90 XmY 90),(R (R XAq u16 16) u80 80),(R u90 XmY 90),(R u90 XmY 90)⟩⟩,⟨⟨(R u109 (R u78 XlX 78) 109),(R (zp true [21,55] [16] 1 0 (by decide)) u22 22),(R u109 (R u78 XlX 78) 109),(R u109 (R u78 XlX 78) 109)⟩,⟨XbA,XBP,XbA,XbA⟩,⟨(R XnH u110 110),(zp false [6,39] [46] 0 1 (by decide)),(R XnH u110 110),(R XnH u110 110)⟩,⟨Xod,(R XAx u64 64),Xod,Xod⟩⟩⟩,⟨⟨⟨Xbp,(zb 29 3 (by decide)),Xbp,Xbp⟩,⟨XlI,(R (R XCU u8 8) u22 22),XlI,XlI⟩,⟨Xbh,(R (R (R Xzv u22 22) u42 42) u106 106),Xbh,Xbh⟩,⟨XmI,(zp false [24,30] [46] 0 1 (by decide)),XmI,XmI⟩⟩,⟨⟨Xsk,XoL,Xsk,Xsk⟩,⟨(R u87 XjM 87),XDD,(R u87 XjM 87),(R u87 XjM 87)⟩,⟨XeE,XpL,XeE,XeE⟩,⟨XdR,(R (R (R Xog u16 16) u64 64) u80 80),XdR,XdR⟩⟩,⟨⟨Xhb,Xzr,Xhb,Xhb⟩,⟨(R (R u90 Xgs 90) u94 94),(R (R Xxe u42 42) u106 106),(R (R u90 Xgs 90) u94 94),(R (R u90 Xgs 90) u94 94)⟩,⟨XmX,(R (R XxO u42 42) u106 106),XmX,XmX⟩,⟨Xff,XqR,Xff,Xff⟩⟩,⟨⟨(R (R Xdc u16 16) u47 47),XxS,(R (R Xdc u16 16) u47 47),(R (R Xdc u16 16) u47 47)⟩,⟨Xch,(R (R XyA u42 42) u106 106),Xch,Xch⟩,⟨Xsl,(R (R (zp false [15,24] [46] 0 1 (by decide)) u16 16) u80 80),Xsl,Xsl⟩,Xzu⟩⟩,⟨⟨⟨Xac,XoS,Xac,Xac⟩,⟨Xsm,(R XCF u8 8),Xsm,Xsm⟩,⟨Xsn,(R XCb u22 22),Xsn,Xsn⟩,⟨Xeo,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Xeo,Xeo⟩⟩,⟨⟨(R u78 Xai 78),XpG,(R u78 Xai 78),(R u78 Xai 78)⟩,⟨(R (R (R Xfr u8 8) u22 22) u23 23),XBW,(R (R (R Xfr u8 8) u22 22) u23 23),(R (R (R Xfr u8 8) u22 22) u23 23)⟩,⟨XnQ,(zp true [28,59,61] [] 0 0 (by decide)),XnQ,XnQ⟩,⟨XfC,(R (R (R Xxl u16 16) u80 80) u94 94),XfC,XfC⟩⟩,⟨⟨XdB,XAs,XdB,XdB⟩,⟨XdQ,(zp true [14,19,55] [] 0 0 (by decide)),XdQ,XdQ⟩,⟨XnP,(zp false [3,30] [46] 0 1 (by decide)),XnP,XnP⟩,⟨XfM,(zp false [20,51,53] [] 0 0 (by decide)),XfM,XfM⟩⟩,⟨⟨(R u113 Xgv 113),Xrw,(R u113 Xgv 113),(R u113 Xgv 113)⟩,⟨Xlc,(zp true [19,26,37] [] 0 0 (by decide)),Xlc,Xlc⟩,⟨XiP,(zp false [17,24] [46] 0 1 (by decide)),XiP,XiP⟩,XyH⟩⟩,⟨⟨⟨Xar,Xrm,Xar,Xar⟩,⟨(R u87 XiK 87),(R XEP u8 8),(R u87 XiK 87),(R u87 XiK 87)⟩,⟨XlL,XpS,XlL,XlL⟩,⟨XmJ,(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),XmJ,XmJ⟩⟩,⟨⟨Xkt,(R Xpp u8 8),Xkt,Xkt⟩,⟨XkX,Xqt,XkX,XkX⟩,⟨XfR,(R (R XzI u42 42) u106 106),XfR,XfR⟩,⟨Xgk,(R (R (R XwY u16 16) u80 80) u94 94),Xgk,Xgk⟩⟩,⟨⟨(R Xey u16 16),(R (zp true [21,26] [32] 0 1 (by decide)) u22 22),(R Xey u16 16),(R Xey u16 16)⟩,⟨(R u90 Xhd 90),(R (R Xzz u42 42) u106 106),(R u90 Xhd 90),(R u90 Xhd 90)⟩,⟨bk109.1.2.1.1.2,(zp false [5,30] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨XhX,(zp false [27,30,51] [] 0 0 (by decide)),XhX,XhX⟩⟩,⟨⟨(R Xgi u23 23),XoI,(R Xgi u23 23),(R Xgi u23 23)⟩,⟨(R Xcc u64 64),(zp true [19,35,37] [] 0 0 (by decide)),(R Xcc u64 64),(R Xcc u64 64)⟩,⟨Xhh,(zp false [18,33] [46] 0 1 (by decide)),Xhh,Xhh⟩,Xxi⟩⟩⟩,⟨⟨⟨⟨(R u1 Xca 1),(zb 24 4 (by decide)),(R u1 Xca 1),(R u1 Xca 1)⟩,⟨XiT,(R (R XAL u42 42) u106 106),XiT,XiT⟩,⟨XaV,(R (R (R XyV u22 22) u42 42) u106 106),XaV,XaV⟩,⟨XfK,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),XfK,XfK⟩⟩,⟨⟨XmK,XBF,XmK,XmK⟩,⟨(R u87 Xle 87),(R (R (R Xzk u8 8) u42 42) u106 106),(R u87 Xle 87),(R u87 Xle 87)⟩,⟨(R Xsp u110 110),Xom,(R Xsp u110 110),(R Xsp u110 110)⟩,⟨(R XmD u23 23),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R XmD u23 23),(R XmD u23 23)⟩⟩,⟨⟨Xlm,XBn,Xlm,Xlm⟩,⟨(R u90 Xsq 90),(R (R XBE u42 42) u106 106),(R u90 Xsq 90),(R u90 Xsq 90)⟩,⟨Xsr,(R (R Xzw u42 42) u106 106),Xsr,Xsr⟩,⟨Xss,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),Xss,Xss⟩⟩,⟨⟨bk109.1.1.1.2.1,(R XqN u22 22),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Xsu,(R (R XAH u42 42) u106 106),Xsu,Xsu⟩,⟨(R Xsv u80 80),(R (R (zp false [9,15] [46] 0 1 (by decide)) u16 16) u80 80),(R Xsv u80 80),(R Xsv u80 80)⟩,⟨XnN,XxU,XnN,XnN⟩⟩⟩,⟨⟨⟨Xsw,XDH,Xsw,Xsw⟩,⟨XkV,(R Xqm u8 8),XkV,XkV⟩,⟨Xsx,(R XzM u22 22),Xsx,Xsx⟩,⟨XhA,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),XhA,XhA⟩⟩,⟨⟨Xsy,XrC,Xsy,Xsy⟩,⟨(R u87 Xsz 87),(R (R XzT u42 42) u106 106),(R u87 Xsz 87),(R u87 Xsz 87)⟩,⟨XdS,(zp true [28,37,55] [] 0 0 (by decide)),XdS,XdS⟩,⟨Xjb,(R (R XEC u16 16) u80 80),Xjb,Xjb⟩⟩,⟨⟨XiL,XqH,XiL,XiL⟩,⟨Xjn,XEI,Xjn,Xjn⟩,⟨Xcz,XAw,Xcz,Xcz⟩,⟨(R XmR u64 64),(zp false [17,27,53] [] 0 0 (by decide)),(R XmR u64 64),(R XmR u64 64)⟩⟩,⟨⟨(R XlA u80 80),XBV,(R XlA u80 80),(R XlA u80 80)⟩,⟨(R (R (R XaW u14 14) u22 22) u26 26),XCO,(R (R (R XaW u14 14) u22 22) u26 26),(R (R (R XaW u14 14) u22 22) u26 26)⟩,⟨Xgw,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u80 80),Xgw,Xgw⟩,Xxd⟩⟩,⟨⟨⟨Xae,(zb 38 2 (by decide)),Xae,Xae⟩,⟨Xkg,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Xkg,Xkg⟩,⟨XsA,(R (R (R XBK u22 22) u42 42) u106 106),XsA,XsA⟩,⟨XsB,(zp false [30,33] [46] 0 1 (by decide)),XsB,XsB⟩⟩,⟨⟨(R u78 XsC 78),Xxj,(R u78 XsC 78),(R u78 XsC 78)⟩,⟨(R u87 XjA 87),(R XEn u22 22),(R u87 XjA 87),(R u87 XjA 87)⟩,⟨XdD,(zp true [31,35,55] [] 0 0 (by decide)),XdD,XdD⟩,⟨XfQ,(R (R XBk u16 16) u80 80),XfQ,XfQ⟩⟩,⟨⟨XcG,XpD,XcG,XcG⟩,⟨XhZ,(R XEA u22 22),XhZ,XhZ⟩,⟨XiY,(zp false [3,54] [46] 0 1 (by decide)),XiY,XiY⟩,⟨(R u63 XdN 63),XAP,(R u63 XdN 63),(R u63 XdN 63)⟩⟩,⟨⟨(R Xfy u22 22),(R (R XzS u42 42) u106 106),(R Xfy u22 22),(R Xfy u22 22)⟩,⟨Xln,(zp true [19,26,59] [] 0 0 (by decide)),Xln,Xln⟩,⟨Xjg,(zp false [17,33] [46] 0 1 (by decide)),Xjg,Xjg⟩,XrN⟩⟩,⟨⟨⟨(R XsD u8 8),XrB,(R XsD u8 8),(R XsD u8 8)⟩,⟨Xja,(R XrD u8 8),Xja,Xja⟩,⟨XsE,(R (R XBi u42 42) u106 106),XsE,XsE⟩,⟨XsF,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),XsF,XsF⟩⟩,⟨⟨XkF,(R (R (R XBQ u8 8) u42 42) u106 106),XkF,XkF⟩,⟨XdX,XDY,XdX,XdX⟩,⟨XsG,Xqa,XsG,XsG⟩,⟨Xjh,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Xjh,Xjh⟩⟩,⟨⟨XkC,(R XrP u22 22),XkC,XkC⟩,⟨Xfb,XoO,Xfb,Xfb⟩,⟨Xnr,(zp false [5,54] [46] 0 1 (by decide)),Xnr,Xnr⟩,⟨XsH,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),XsH,XsH⟩⟩,⟨⟨Xnt,XCS,Xnt,Xnt⟩,⟨(R (R XsI u16 16) u64 64),XEz,(R (R XsI u16 16) u64 64),(R (R XsI u16 16) u64 64)⟩,⟨XsJ,(zp false [18,54] [46] 0 1 (by decide)),XsJ,XsJ⟩,XqL⟩⟩⟩,⟨⟨⟨⟨XsK,(zb 26 5 (by decide)),XsK,XsK⟩,⟨Xek,(R (R XBb u42 42) u106 106),Xek,Xek⟩,⟨(R XsL u106 106),(R Xsb u22 22),(R XsL u106 106),(R XsL u106 106)⟩,⟨XmE,(zp false [23,39] [46] 0 1 (by decide)),XmE,XmE⟩⟩,⟨⟨Xmm,XBZ,Xmm,Xmm⟩,⟨(R u87 Xkm 87),(R (R (R XzD u8 8) u42 42) u106 106),(R u87 Xkm 87),(R u87 Xkm 87)⟩,⟨Xki,(R (R Xzo u42 42) u106 106),Xki,Xki⟩,⟨(R u87 Xer 87),(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Xer 87),(R u87 Xer 87)⟩⟩,⟨⟨(R Xkx u80 80),XCq,(R Xkx u80 80),(R Xkx u80 80)⟩,⟨(R u90 XhD 90),Xov,(R u90 XhD 90),(R u90 XhD 90)⟩,⟨XsM,XzO,XsM,XsM⟩,⟨(R u63 Xhi 63),(R (R (R Xrp u16 16) u64 64) u80 80),(R u63 Xhi 63),(R u63 Xhi 63)⟩⟩,⟨⟨(R (R (R u78 XsN 78) u80 80) u110 110),XxC,(R (R (R u78 XsN 78) u80 80) u110 110),(R (R (R u78 XsN 78) u80 80) u110 110)⟩,⟨Xho,XpJ,Xho,Xho⟩,⟨XsO,(zp false [9,23] [46] 0 1 (by decide)),XsO,XsO⟩,⟨XnS,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),XnS,XnS⟩⟩⟩,⟨⟨⟨Xnl,Xyk,Xnl,Xnl⟩,⟨XhC,(R XEv u8 8),XhC,XhC⟩,⟨XlT,(R XBe u22 22),XlT,XlT⟩,⟨XhR,(zp false [27,53] [46] 0 1 (by decide)),XhR,XhR⟩⟩,⟨⟨(R (R XsP u14 14) u22 22),XCE,(R (R XsP u14 14) u22 22),(R (R XsP u14 14) u22 22)⟩,⟨(R u87 XdV 87),XEE,(R u87 XdV 87),(R u87 XdV 87)⟩,⟨Xei,(R (R XyC u42 42) u106 106),Xei,Xei⟩,⟨(R XsQ u64 64),(R (R (R Xzh u16 16) u64 64) u80 80),(R XsQ u64 64),(R XsQ u64 64)⟩⟩,⟨⟨(R u90 (R u78 Xkk 78) 90),XoV,(R u90 (R u78 Xkk 78) 90),(R u90 (R u78 Xkk 78) 90)⟩,⟨XmM,XqS,XmM,XmM⟩,⟨XmH,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),XmH,XmH⟩,⟨XsR,XyY,XsR,XsR⟩⟩,⟨⟨XlK,Xpr,XlK,XlK⟩,⟨(R u63 Xbd 63),XBB,(R u63 Xbd 63),(R u63 Xbd 63)⟩,⟨(R u113 XfA 113),(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),(R u113 XfA 113),(R u113 XfA 113)⟩,XcR⟩⟩,⟨⟨⟨XaE,(zb 42 4 (by decide)),XaE,XaE⟩,⟨(R (R Xjl u22 22) u23 23),(R (R XDF u8 8) u22 22),(R (R Xjl u22 22) u23 23),(R (R Xjl u22 22) u23 23)⟩,⟨Xlk,(R XCW u22 22),Xlk,Xlk⟩,⟨Xft,(zp false [30,54] [46] 0 1 (by decide)),Xft,Xft⟩⟩,⟨⟨Xaz,(R XrF u8 8),Xaz,Xaz⟩,⟨(R u87 XdH 87),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),(R u87 XdH 87),(R u87 XdH 87)⟩,⟨XmB,XwS,XmB,XmB⟩,⟨Xnb,(R (R XAm u16 16) u80 80),Xnb,Xnb⟩⟩,⟨⟨Xid,Xxf,Xid,Xid⟩,⟨Xgx,(R (R (R XyZ u22 22) u42 42) u106 106),Xgx,Xgx⟩,⟨(R (R u45 Xjm 45) u47 47),(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),(R (R u45 Xjm 45) u47 47),(R (R u45 Xjm 45) u47 47)⟩,⟨(R u63 Xgb 63),XBg,(R u63 Xgb 63),(R u63 Xgb 63)⟩⟩,⟨⟨(R u90 XsS 90),Xqk,(R u90 XsS 90),(R u90 XsS 90)⟩,⟨(R u87 XlC 87),(R (R Xxa u42 42) u106 106),(R u87 XlC 87),(R u87 XlC 87)⟩,⟨Xex,(zp false [17,57] [46] 0 1 (by decide)),Xex,Xex⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Xan,XzZ,Xan,Xan⟩,⟨Xet,(R (R (R XAi u8 8) u42 42) u106 106),Xet,Xet⟩,⟨XiJ,(R (R XAk u42 42) u106 106),XiJ,XiJ⟩,⟨Xml,(R (R XoC u16 16) u80 80),Xml,Xml⟩⟩,⟨⟨(R u87 XiI 87),(R Xrj u8 8),(R u87 XiI 87),(R u87 XiI 87)⟩,⟨(R XsT u26 26),XqG,(R XsT u26 26),(R XsT u26 26)⟩,⟨(R u109 XsU 109),(R (R XxI u42 42) u106 106),(R u109 XsU 109),(R u109 XsU 109)⟩,⟨(R XsV u26 26),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),(R XsV u26 26),(R XsV u26 26)⟩⟩,⟨⟨(R XeM u80 80),(R Xzb u22 22),(R XeM u80 80),(R XeM u80 80)⟩,⟨(R u90 XbN 90),(R (R XBh u42 42) u106 106),(R u90 XbN 90),(R u90 XbN 90)⟩,⟨(R u109 XsW 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 XsW 109),(R u109 XsW 109)⟩,⟨(R (R Xmu u94 94) u110 110),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Xmu u94 94) u110 110),(R (R Xmu u94 94) u110 110)⟩⟩,⟨⟨(R u87 XmC 87),XyD,(R u87 XmC 87),(R u87 XmC 87)⟩,⟨(R (R Xbt u80 80) u94 94),(R (R Xxs u42 42) u106 106),(R (R Xbt u80 80) u94 94),(R (R Xbt u80 80) u94 94)⟩,⟨XsX,(zp false [20,24] [46] 0 1 (by decide)),XsX,XsX⟩,Xxz⟩⟩⟩,⟨⟨⟨⟨XsY,(zb 28 4 (by decide)),XsY,XsY⟩,⟨XsZ,XAd,XsZ,XsZ⟩,⟨(R Xjx u106 106),(R (R (R XwT u22 22) u42 42) u106 106),(R Xjx u106 106),(R Xjx u106 106)⟩,⟨Xta,(zp false [23,57] [46] 0 1 (by decide)),Xta,Xta⟩⟩,⟨⟨Xau,XEu,Xau,Xau⟩,⟨(R u87 Xtb 87),(R XDs u8 8),(R u87 Xtb 87),(R u87 Xtb 87)⟩,⟨(R Xfz u47 47),(zp true [28,31,61] [] 0 0 (by decide)),(R Xfz u47 47),(R Xfz u47 47)⟩,⟨XjH,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),XjH,XjH⟩⟩,⟨⟨(R XeC u80 80),(zp true [11,61] [16] 0 0 (by decide)),(R XeC u80 80),(R XeC u80 80)⟩,⟨(R (R u90 Xga 90) u94 94),(zp true [11,37,59] [] 0 0 (by decide)),(R (R u90 Xga 90) u94 94),(R (R u90 Xga 90) u94 94)⟩,⟨Xjz,(zp true [38,59,61] [] 0 0 (by decide)),Xjz,Xjz⟩,⟨XfX,XBa,XfX,XfX⟩⟩,⟨⟨(R (R (R (R u78 XlV 78) u80 80) u94 94) u110 110),(R (R XAl u42 42) u106 106),(R (R (R (R u78 XlV 78) u80 80) u94 94) u110 110),(R (R (R (R u78 XlV 78) u80 80) u94 94) u110 110)⟩,⟨(R XkY u94 94),(zp true [14,37,61] [] 0 0 (by decide)),(R XkY u94 94),(R XkY u94 94)⟩,⟨XeX,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),XeX,XeX⟩,(R Xou u127 127)⟩⟩,⟨⟨⟨Xbk,(zb 35 3 (by decide)),Xbk,Xbk⟩,⟨Xnw,(R Xoy u8 8),Xnw,Xnw⟩,⟨XbD,(R XEh u22 22),XbD,XbD⟩,⟨Xgp,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Xgp,Xgp⟩⟩,⟨⟨(R u78 XbY 78),Xqo,(R u78 XbY 78),(R u78 XbY 78)⟩,⟨XcZ,XDU,XcZ,XcZ⟩,⟨Xew,XEO,Xew,Xew⟩,⟨Xjt,(R (R (R XoD u16 16) u64 64) u80 80),Xjt,Xjt⟩⟩,⟨⟨XmW,(zp true [14,47] [16] 1 0 (by decide)),XmW,XmW⟩,⟨Xtc,XCi,Xtc,Xtc⟩,⟨XcM,(zp false [3,23] [46] 0 1 (by decide)),XcM,XcM⟩,⟨Xlz,XBH,Xlz,Xlz⟩⟩,⟨⟨(R u49 Xgc 49),XDE,(R u49 Xgc 49),(R u49 Xgc 49)⟩,⟨Xcs,(R XCx u22 22),Xcs,Xcs⟩,⟨XeG,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80),XeG,XeG⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Xao,XrX,Xao,Xao⟩,⟨(R u87 XjG 87),(R (R (R (R XAQ u8 8) u22 22) u42 42) u106 106),(R u87 XjG 87),(R u87 XjG 87)⟩,⟨Xcn,(R (R XAS u42 42) u106 106),Xcn,Xcn⟩,⟨Xob,(zp false [39,53] [46] 0 1 (by decide)),Xob,Xob⟩⟩,⟨⟨(R (R Xkd u8 8) u23 23),(R (R (zp true [7,21] [32] 0 0 (by decide)) u8 8) u22 22),(R (R Xkd u8 8) u23 23),(R (R Xkd u8 8) u23 23)⟩,⟨Xcw,(R XDa u22 22),Xcw,Xcw⟩,⟨XnC,Xzs,XnC,XnC⟩,⟨XiQ,(R (R Xpv u16 16) u80 80),XiQ,XiQ⟩⟩,⟨⟨XnE,(zp true [19,47] [32] 0 1 (by decide)),XnE,XnE⟩,⟨XgM,XBJ,XgM,XgM⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,23] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [24,27,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Xhc,(R (R XxX u42 42) u106 106),Xhc,Xhc⟩,⟨XlN,(R (R XzH u42 42) u106 106),XlN,XlN⟩,⟨XeK,(zp false [18,24] [46] 0 1 (by decide)),XeK,XeK⟩,Xoz⟩⟩,⟨⟨⟨Xah,(zb 53 1 (by decide)),Xah,Xah⟩,⟨XnT,(R XCs u8 8),XnT,XnT⟩,⟨Xtf,XDu,Xtf,Xtf⟩,⟨XgV,Xru,XgV,XgV⟩⟩,⟨⟨(R u87 Xlb 87),(R (zp true [11,21] [16] 1 0 (by decide)) u22 22),(R u87 Xlb 87),(R u87 Xlb 87)⟩,⟨(R u90 XnI 90),XBX,(R u90 XnI 90),(R u90 XnI 90)⟩,⟨Xfd,(R (R (zp true [35,38,41] [] 0 0 (by decide)) u42 42) u106 106),Xfd,Xfd⟩,⟨Xmh,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Xmh,Xmh⟩⟩,⟨⟨XlW,(R (R (R Xyh u22 22) u42 42) u106 106),XlW,XlW⟩,⟨(R u90 Xhu 90),XrT,(R u90 Xhu 90),(R u90 Xhu 90)⟩,⟨(R (R (R Xdu u16 16) u47 47) u64 64),(zp false [6,27] [46] 0 1 (by decide)),(R (R (R Xdu u16 16) u47 47) u64 64),(R (R (R Xdu u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R Xes u47 47) 63) u64 64),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),(R (R u63 (R Xes u47 47) 63) u64 64),(R (R u63 (R Xes u47 47) 63) u64 64)⟩⟩,⟨⟨XfE,(R (R XyS u42 42) u106 106),XfE,XfE⟩,⟨(R XjL u80 80),XAa,(R XjL u80 80),(R XjL u80 80)⟩,⟨Xen,(zp false [20,33] [46] 0 1 (by decide)),Xen,Xen⟩,(zb 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xtg,Xpo,Xtg,Xtg⟩,⟨Xhg,(R (R Xyb u42 42) u106 106),Xhg,Xhg⟩,⟨(R u113 XbI 113),(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),(R u113 XbI 113),(R u113 XbI 113)⟩,⟨XgD,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),XgD,XgD⟩⟩,⟨⟨XaH,(zb 55 2 (by decide)),XaH,XaH⟩,⟨(R XhM u94 94),(R XDz u8 8),(R XhM u94 94),(R XhM u94 94)⟩,⟨(R Xth u110 110),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u42 42) u106 106),(R Xth u110 110),(R Xth u110 110)⟩,⟨(R u63 XcO 63),XBj,(R u63 XcO 63),(R u63 XcO 63)⟩⟩,⟨⟨Xkh,XoT,Xkh,Xkh⟩,⟨Xdt,XAr,Xdt,Xdt⟩,⟨XcY,XCr,XcY,XcY⟩,⟨(R u90 XkB 90),(R (R XBD u16 16) u80 80),(R u90 XkB 90),(R u90 XkB 90)⟩⟩,⟨⟨(R u109 (R u78 XlY 78) 109),(R Xxk u22 22),(R u109 (R u78 XlY 78) 109),(R u109 (R u78 XlY 78) 109)⟩,⟨XkT,Xol,XkT,XkT⟩,⟨(R (R Xmk u80 80) u110 110),(zp false [6,51] [46] 0 1 (by decide)),(R (R Xmk u80 80) u110 110),(R (R Xmk u80 80) u110 110)⟩,⟨Xmg,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Xmg,Xmg⟩⟩⟩,⟨⟨⟨XbO,(zb 29 5 (by decide)),XbO,XbO⟩,⟨XiC,(R XEB u8 8),XiC,XiC⟩,⟨Xhr,(R Xrr u22 22),Xhr,Xhr⟩,⟨XkW,(zp false [24,33] [46] 0 1 (by decide)),XkW,XkW⟩⟩,⟨⟨Xti,XED,Xti,Xti⟩,⟨(R u87 XkS 87),Xxm,(R u87 XkS 87),(R u87 XkS 87)⟩,⟨XkM,XqE,XkM,XkM⟩,⟨XjU,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),XjU,XjU⟩⟩,⟨⟨XhK,(R Xro u22 22),XhK,XhK⟩,⟨Xde,(R (R Xyq u42 42) u106 106),Xde,Xde⟩,⟨XeN,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u42 42) u106 106),XeN,XeN⟩,⟨Xlj,XrM,Xlj,Xlj⟩⟩,⟨⟨(R (R Xeq u16 16) u47 47),Xzg,(R (R Xeq u16 16) u47 47),(R (R Xeq u16 16) u47 47)⟩,⟨(R (R (R Xhx u14 14) u22 22) u26 26),(R (R XzU u42 42) u106 106),(R (R (R Xhx u14 14) u22 22) u26 26),(R (R (R Xhx u14 14) u22 22) u26 26)⟩,⟨Xeg,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Xeg,Xeg⟩,Xje⟩⟩,⟨⟨⟨Xal,XCy,Xal,Xal⟩,⟨XcL,(R XEm u8 8),XcL,XcL⟩,⟨Xtj,(R (R (R XxM u22 22) u42 42) u106 106),Xtj,Xtj⟩,⟨Xtk,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Xtk,Xtk⟩⟩,⟨⟨(R u78 Xmv 78),XDN,(R u78 Xmv 78),(R u78 Xmv 78)⟩,⟨(R (R (R Xtl u8 8) u22 22) u23 23),XCG,(R (R (R Xtl u8 8) u22 22) u23 23),(R (R (R Xtl u8 8) u22 22) u23 23)⟩,⟨Xtm,(zp true [31,35,38] [] 0 0 (by decide)),Xtm,Xtm⟩,⟨XgN,(R (R Xyz u16 16) u80 80),XgN,XgN⟩⟩,⟨⟨XjK,Xsc,XjK,XjK⟩,⟨XeY,(zp true [14,19,59] [] 0 0 (by decide)),XeY,XeY⟩,⟨Xtn,(zp false [3,39] [46] 0 1 (by decide)),Xtn,Xtn⟩,⟨XgX,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),XgX,XgX⟩⟩,⟨⟨Xto,XoR,Xto,Xto⟩,⟨(R u87 XhW 87),(zp true [19,26,38] [] 0 0 (by decide)),(R u87 XhW 87),(R u87 XhW 87)⟩,⟨XjX,(zp false [17,27] [46] 0 1 (by decide)),XjX,XjX⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨XaB,XcR,XaB,XaB⟩,⟨(R u87 XjT 87),(R XoN u8 8),(R u87 XjT 87),(R u87 XjT 87)⟩,⟨bk109.1.1.2.1.1,(zp true [26,31,35] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨XjC,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),XjC,XjC⟩⟩,⟨⟨(R u87 XgE 87),(R (zp true [7,35] [16] 1 0 (by decide)) u8 8),(R u87 XgE 87),(R u87 XgE 87)⟩,⟨XhQ,XDl,XhQ,XhQ⟩,⟨XnM,XDx,XnM,XnM⟩,⟨XcW,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),XcW,XcW⟩⟩,⟨⟨Xtq,(R XCB u22 22),Xtq,Xtq⟩,⟨(R u90 XcF 90),XCa,(R u90 XcF 90),(R u90 XcF 90)⟩,⟨bk109.2.1.2.1.1,(zp false [5,30] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Xed u64 64),(zp false [27,30,53] [] 0 0 (by decide)),(R Xed u64 64),(R Xed u64 64)⟩⟩,⟨⟨(R u87 XcT 87),XEq,(R u87 XcT 87),(R u87 XcT 87)⟩,⟨(R (R XaS u16 16) u64 64),(R (R (zp true [19,35,41] [] 0 0 (by decide)) u42 42) u106 106),(R (R XaS u16 16) u64 64),(R (R XaS u16 16) u64 64)⟩,⟨XcK,(zp false [18,39] [46] 0 1 (by decide)),XcK,XcK⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xma,XDZ,Xma,Xma⟩,⟨Xfc,(R (R Xxc u42 42) u106 106),Xfc,Xfc⟩,⟨Xji,(R Xra u22 22),Xji,Xji⟩,⟨Xnz,(zp false [23,30] [46] 0 1 (by decide)),Xnz,Xnz⟩⟩,⟨⟨Xas,XEg,Xas,Xas⟩,⟨(R u87 Xts 87),(R (R (R XAG u8 8) u42 42) u106 106),(R u87 Xts 87),(R u87 Xts 87)⟩,⟨(R Xtt u110 110),XEx,(R Xtt u110 110),(R Xtt u110 110)⟩,⟨(R u87 Xgt 87),(R XCj u64 64),(R u87 Xgt 87),(R u87 Xgt 87)⟩⟩,⟨⟨Xdg,Xph,Xdg,Xdg⟩,⟨(R u90 XlJ 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 XlJ 90),(R u90 XlJ 90)⟩,⟨Xkr,(R (R XAO u42 42) u106 106),Xkr,Xkr⟩,⟨(R u63 XdE 63),(R (R (R Xpz u16 16) u64 64) u80 80),(R u63 XdE 63),(R u63 XdE 63)⟩⟩,⟨⟨bk109.1.1.1.1.2,XCk,bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨XiE,XoG,XiE,XiE⟩,⟨Xtv,(zp false [9,17] [46] 0 1 (by decide)),Xtv,Xtv⟩,⟨Xmq,Xzj,Xmq,Xmq⟩⟩⟩,⟨⟨⟨Xtw,Xzl,Xtw,Xtw⟩,⟨Xtx,(R XEi u8 8),Xtx,Xtx⟩,⟨XbZ,(R XEL u22 22),XbZ,XbZ⟩,⟨XdJ,(zp false [27,30] [46] 0 1 (by decide)),XdJ,XdJ⟩⟩,⟨⟨XbR,XoZ,XbR,XbR⟩,⟨(R u87 XlS 87),XrI,(R u87 XlS 87),(R u87 XlS 87)⟩,⟨XeZ,(zp true [28,37,61] [] 0 0 (by decide)),XeZ,XeZ⟩,⟨Xfo,(zp false [9,27,53] [] 0 0 (by decide)),Xfo,Xfo⟩⟩,⟨⟨XjV,(zp true [14,31] [16] 1 0 (by decide)),XjV,XjV⟩,⟨Xfw,XoY,Xfw,Xfw⟩,⟨Xny,(zp false [3,5] [46] 0 1 (by decide)),Xny,Xny⟩,⟨(R Xdb u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R Xdb u64 64),(R Xdb u64 64)⟩⟩,⟨⟨(R Xis u80 80),Xsh,(R Xis u80 80),(R Xis u80 80)⟩,⟨Xbq,Xpg,Xbq,Xbq⟩,⟨Xmf,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),Xmf,Xmf⟩,XkH⟩⟩,⟨⟨⟨Xty,XqQ,Xty,Xty⟩,⟨Xgr,(R XCd u8 8),Xgr,Xgr⟩,⟨Xkf,(R XoB u22 22),Xkf,Xkf⟩,⟨Xmy,(zp false [30,39] [46] 0 1 (by decide)),Xmy,Xmy⟩⟩,⟨⟨Xtz,XpR,Xtz,Xtz⟩,⟨(R u87 XfJ 87),(R XCe u22 22),(R u87 XfJ 87),(R u87 XfJ 87)⟩,⟨XtA,(R (R XAp u42 42) u106 106),XtA,XtA⟩,⟨XtB,(R (R XxD u16 16) u80 80),XtB,XtB⟩⟩,⟨⟨XiR,(zp true [19,26] [32] 0 1 (by decide)),XiR,XiR⟩,⟨Xeh,(R XDe u22 22),Xeh,Xeh⟩,⟨Xfh,(zp false [3,57] [46] 0 1 (by decide)),Xfh,Xfh⟩,⟨XeV,Xxh,XeV,XeV⟩⟩,⟨⟨(R (R XlD u22 22) u26 26),XDV,(R (R XlD u22 22) u26 26),(R (R XlD u22 22) u26 26)⟩,⟨(R u87 Xii 87),Xrn,(R u87 Xii 87),(R u87 Xii 87)⟩,⟨Xkn,(zp false [17,51] [46] 0 1 (by decide)),Xkn,Xkn⟩,Xpl⟩⟩,⟨⟨⟨Xat,Xxr,Xat,Xat⟩,⟨Xkj,(R Xpa u8 8),Xkj,Xkj⟩,⟨XtC,(zp true [26,31,47] [] 0 0 (by decide)),XtC,XtC⟩,⟨XtD,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),XtD,XtD⟩⟩,⟨⟨(R u87 XgW 87),(R (R (R XwP u8 8) u42 42) u106 106),(R u87 XgW 87),(R u87 XgW 87)⟩,⟨XtE,XEQ,XtE,XtE⟩,⟨XtF,XAc,XtF,XtF⟩,⟨Xfq,(R (R (R (R Xrz u16 16) u64 64) u80 80) u94 94),Xfq,Xfq⟩⟩,⟨⟨XtG,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),XtG,XtG⟩,⟨Xce,Xyx,Xce,Xce⟩,⟨XnU,(zp false [5,57] [46] 0 1 (by decide)),XnU,XnU⟩,⟨XtH,(zp false [27,39,53] [] 0 0 (by decide)),XtH,XtH⟩⟩,⟨⟨XtI,XqF,XtI,XtI⟩,⟨Xcj,(R (R (zp true [19,38,41] [] 0 0 (by decide)) u42 42) u106 106),Xcj,Xcj⟩,⟨XtJ,(zp false [18,57] [46] 0 1 (by decide)),XtJ,XtJ⟩,XrE⟩⟩⟩,⟨⟨⟨⟨XtK,XDw,XtK,XtK⟩,⟨Xkq,XEf,Xkq,Xkq⟩,⟨(R Xlv u106 106),(R XDo u22 22),(R Xlv u106 106),(R Xlv u106 106)⟩,⟨XtL,(zp false [23,51] [46] 0 1 (by decide)),XtL,XtL⟩⟩,⟨⟨XtM,(zb 57 5 (by decide)),XtM,XtM⟩,⟨(R u87 Xgz 87),(R XDg u8 8),(R u87 Xgz 87),(R u87 Xgz 87)⟩,⟨Xlo,XCY,Xlo,Xlo⟩,⟨(R u87 XtN 87),(R (R XBy u16 16) u80 80),(R u87 XtN 87),(R u87 XtN 87)⟩⟩,⟨⟨(R XlB u80 80),XqX,(R XlB u80 80),(R XlB u80 80)⟩,⟨(R u90 Xnq 90),(R (R Xyc u42 42) u106 106),(R u90 Xnq 90),(R u90 Xnq 90)⟩,⟨XtO,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u42 42) u106 106),XtO,XtO⟩,⟨(R u63 Xcx 63),(R (R (R XoK u16 16) u64 64) u80 80),(R u63 Xcx 63),(R u63 Xcx 63)⟩⟩,⟨⟨(R (R (R (R u78 XlU 78) u80 80) u94 94) u110 110),(zp true [26,35] [16] 1 0 (by decide)),(R (R (R (R u78 XlU 78) u80 80) u94 94) u110 110),(R (R (R (R u78 XlU 78) u80 80) u94 94) u110 110)⟩,⟨Xhs,(zp true [14,37,38] [] 0 0 (by decide)),Xhs,Xhs⟩,⟨(R u49 XgZ 49),(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),(R u49 XgZ 49),(R u49 XgZ 49)⟩,XCn⟩⟩,⟨⟨⟨XtP,(zb 33 4 (by decide)),XtP,XtP⟩,⟨XtQ,(R Xrc u8 8),XtQ,XtQ⟩,⟨XtR,(R (R (R Xxv u22 22) u42 42) u106 106),XtR,XtR⟩,⟨XdY,(zp false [27,54] [46] 0 1 (by decide)),XdY,XdY⟩⟩,⟨⟨(R u78 Xbz 78),XqT,(R u78 Xbz 78),(R u78 Xbz 78)⟩,⟨(R u87 Xka 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Xka 87),(R u87 Xka 87)⟩,⟨Xkl,(R (R XzW u42 42) u106 106),Xkl,Xkl⟩,⟨(R Xmp u64 64),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),(R Xmp u64 64),(R Xmp u64 64)⟩⟩,⟨⟨(R u78 Xlr 78),XpZ,(R u78 Xlr 78),(R u78 Xlr 78)⟩,⟨Xnj,XDy,Xnj,Xnj⟩,⟨Xnf,(zp false [3,17] [46] 0 1 (by decide)),Xnf,Xnf⟩,⟨XtS,(zp false [18,23,30] [] 0 0 (by decide)),XtS,XtS⟩⟩,⟨⟨(R u49 XcB 49),(R (R (zp true [28,41] [16] 0 0 (by decide)) u42 42) u106 106),(R u49 XcB 49),(R u49 XcB 49)⟩,⟨Xht,Xoq,Xht,Xht⟩,⟨XlE,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),XlE,XlE⟩,XhU⟩⟩,⟨⟨⟨XtT,(zb 44 0 (by decide)),XtT,XtT⟩,⟨(R (R Xkw u22 22) u23 23),(R (R XCo u8 8) u22 22),(R (R Xkw u22 22) u23 23),(R (R Xkw u22 22) u23 23)⟩,⟨XaX,Xyg,XaX,XaX⟩,⟨XnB,(zp false [30,57] [46] 0 1 (by decide)),XnB,XnB⟩⟩,⟨⟨XaP,(R XxA u8 8),XaP,XaP⟩,⟨(R u87 XeO 87),(R (R (R XBA u22 22) u42 42) u106 106),(R u87 XeO 87),(R u87 XeO 87)⟩,⟨XtU,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u42 42) u106 106),XtU,XtU⟩,⟨XhO,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),XhO,XhO⟩⟩,⟨⟨XnY,Xys,XnY,XnY⟩,⟨Xdk,(R Xre u22 22),Xdk,Xdk⟩,⟨bk109.2.1.1.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R Xxy u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 XtX 90),XEc,(R u90 XtX 90),(R u90 XtX 90)⟩,⟨(R u87 Xiv 87),XpO,(R u87 Xiv 87),(R u87 Xiv 87)⟩,⟨XfG,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),XfG,XfG⟩,Xqn⟩⟩,⟨⟨⟨Xaw,XrK,Xaw,Xaw⟩,⟨Xkz,(R XrR u8 8),Xkz,Xkz⟩,⟨XbG,XrV,XbG,XbG⟩,⟨XfL,(R (R XBS u16 16) u80 80),XfL,XfL⟩⟩,⟨⟨(R u87 XjS 87),(R XoH u8 8),(R u87 XjS 87),(R u87 XjS 87)⟩,⟨(R Xgo u26 26),XDm,(R Xgo u26 26),(R Xgo u26 26)⟩,⟨(R u109 XtY 109),(zp true [35,37,47] [] 0 0 (by decide)),(R u109 XtY 109),(R u109 XtY 109)⟩,⟨(R (R Xin u26 26) u42 42),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),(R (R Xin u26 26) u42 42),(R (R Xin u26 26) u42 42)⟩⟩,⟨⟨XkU,(R (R (R XAv u22 22) u42 42) u106 106),XkU,XkU⟩,⟨(R u90 Xcl 90),Xpb,(R u90 Xcl 90),(R u90 Xcl 90)⟩,⟨Xmx,(zp false [6,18] [46] 0 1 (by decide)),Xmx,Xmx⟩,⟨(R (R Xna u94 94) u110 110),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R (R Xna u94 94) u110 110),(R (R Xna u94 94) u110 110)⟩⟩,⟨⟨XtZ,(R (R XzY u42 42) u106 106),XtZ,XtZ⟩,⟨(R XbQ u94 94),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u42 42) u106 106),(R XbQ u94 94),(R XbQ u94 94)⟩,⟨XmP,(zp false [20,27] [46] 0 1 (by decide)),XmP,XmP⟩,Xqg⟩⟩⟩,⟨⟨⟨⟨XbJ,XBO,XbJ,XbJ⟩,⟨Xjy,XBt,Xjy,Xjy⟩,⟨XkD,(R XpC u22 22),XkD,XkD⟩,⟨Xua,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Xua,Xua⟩⟩,⟨⟨Xck,Xqx,Xck,Xck⟩,⟨(R u87 XkA 87),XEj,(R u87 XkA 87),(R u87 XkA 87)⟩,⟨(R XgK u47 47),(R (R XwX u42 42) u106 106),(R XgK u47 47),(R XgK u47 47)⟩,⟨XkJ,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),XkJ,XkJ⟩⟩,⟨⟨(R XkK u80 80),(zp true [11,61] [16] 1 0 (by decide)),(R XkK u80 80),(R XkK u80 80)⟩,⟨(R (R u90 XcN 90) u94 94),XDc,(R (R u90 XcN 90) u94 94),(R (R u90 XcN 90) u94 94)⟩,⟨XfI,(R (R Xxx u42 42) u106 106),XfI,XfI⟩,⟨Xub,XoW,Xub,Xub⟩⟩,⟨⟨XiX,(R (R XBx u42 42) u106 106),XiX,XiX⟩,⟨(R XhS u94 94),(R (R Xxn u42 42) u106 106),(R XhS u94 94),(R XhS u94 94)⟩,⟨Xgf,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Xgf,Xgf⟩,(R XpA u127 127)⟩⟩,⟨⟨⟨XbE,(zb 35 4 (by decide)),XbE,XbE⟩,⟨Xuc,(R XCu u8 8),Xuc,Xuc⟩,⟨Xcb,(R (R (R XAf u22 22) u42 42) u106 106),Xcb,Xcb⟩,⟨Xud,(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),Xud,Xud⟩⟩,⟨⟨(R u78 Xue 78),Xrf,(R u78 Xue 78),(R u78 Xue 78)⟩,⟨Xmc,XEN,Xmc,Xmc⟩,⟨XfF,XrJ,XfF,XfF⟩,⟨Xuf,(R (R Xyi u16 16) u80 80),Xuf,Xuf⟩⟩,⟨⟨XfD,Xpk,XfD,XfD⟩,⟨XfO,(zp true [14,19,38] [] 0 0 (by decide)),XfO,XfO⟩,⟨(R Xug u106 106),(zp false [3,24] [46] 0 1 (by decide)),(R Xug u106 106),(R Xug u106 106)⟩,⟨Xir,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Xir,Xir⟩⟩,⟨⟨(R u113 XcP 113),XoE,(R u113 XcP 113),(R u113 XcP 113)⟩,⟨(R u63 XaM 63),XEb,(R u63 XaM 63),(R u63 XaM 63)⟩,⟨XkP,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),XkP,XkP⟩,XBc⟩⟩,⟨⟨⟨Xax,Xop,Xax,Xax⟩,⟨(R u87 XkI 87),(R (R XCw u8 8) u22 22),(R u87 XkI 87),(R u87 XkI 87)⟩,⟨Xbe,XoP,Xbe,Xbe⟩,⟨Xip,(zp false [51,53] [46] 0 1 (by decide)),Xip,Xip⟩⟩,⟨⟨Xli,(R (R Xqi u8 8) u22 22),Xli,Xli⟩,⟨Xuh,(R XDP u22 22),Xuh,Xuh⟩,⟨Xoc,(R (R XAK u42 42) u106 106),Xoc,Xoc⟩,⟨XnX,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),XnX,XnX⟩⟩,⟨⟨(R Xko u16 16),Xxw,(R Xko u16 16),(R Xko u16 16)⟩,⟨XdA,XwU,XdA,XdA⟩,⟨bk109.1.2.2.1.1,(zp false [5,24] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨XcD,(R (R (zp true [35,41] [16] 1 0 (by decide)) u42 42) u106 106),XcD,XcD⟩,⟨XhL,(zp true [19,31,47] [] 0 0 (by decide)),XhL,XhL⟩,⟨Xuk,(zp false [18,27] [46] 0 1 (by decide)),Xuk,Xuk⟩,XpF⟩⟩,⟨⟨⟨Xul,XxG,Xul,Xul⟩,⟨(R Xix u94 94),(R (R (R XAy u8 8) u42 42) u106 106),(R Xix u94 94),(R Xix u94 94)⟩,⟨Xum,(R (R (zp true [26,38,41] [] 0 0 (by decide)) u42 42) u106 106),Xum,Xum⟩,⟨XhE,XoQ,XhE,XhE⟩⟩,⟨⟨XhV,(R XqD u22 22),XhV,XhV⟩,⟨(R u90 Xks 90),XoU,(R u90 Xks 90),(R u90 Xks 90)⟩,⟨Xun,(R (R XyX u42 42) u106 106),Xun,Xun⟩,⟨(R u90 Xjw 90),(R (R (R XBo u16 16) u64 64) u80 80),(R u90 Xjw 90),(R u90 Xjw 90)⟩⟩,⟨⟨XiF,(R XzC u22 22),XiF,XiF⟩,⟨(R u90 XbS 90),XxQ,(R u90 XbS 90),(R u90 XbS 90)⟩,⟨(R (R (R XeB u16 16) u47 47) u64 64),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R (R XeB u16 16) u47 47) u64 64),(R (R (R XeB u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R Xfx u47 47) 63) u64 64),(zp false [30,51,53] [] 0 0 (by decide)),(R (R u63 (R Xfx u47 47) 63) u64 64),(R (R u63 (R Xfx u47 47) 63) u64 64)⟩⟩,⟨⟨XlF,XqY,XlF,XlF⟩,⟨(R (R XbX u80 80) u94 94),XrL,(R (R XbX u80 80) u94 94),(R (R XbX u80 80) u94 94)⟩,⟨Xuo,(zp false [20,39] [46] 0 1 (by decide)),Xuo,Xuo⟩,XqU⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbi,(zb 24 2 (by decide)),Xbi,Xbi⟩,⟨XcH,Xqv,XcH,XcH⟩,⟨(R u113 Xcf 113),(R XxH u22 22),(R u113 Xcf 113),(R u113 Xcf 113)⟩,⟨Xds,(zp false [23,24] [46] 0 1 (by decide)),Xds,Xds⟩⟩,⟨⟨XaO,XCz,XaO,XaO⟩,⟨(R u87 XiO 87),(R Xoj u8 8),(R u87 XiO 87),(R u87 XiO 87)⟩,⟨(R Xup u110 110),XEl,(R Xup u110 110),(R Xup u110 110)⟩,⟨(R u63 Xeb 63),Xpc,(R u63 Xeb 63),(R u63 Xeb 63)⟩⟩,⟨⟨Xuq,XyB,Xuq,Xuq⟩,⟨(R u90 XjB 90),XCf,(R u90 XjB 90),(R u90 XjB 90)⟩,⟨(R (R u43 Xel 43) u47 47),Xox,(R (R u43 Xel 43) u47 47),(R (R u43 Xel 43) u47 47)⟩,⟨(R u90 Xmw 90),(R (R (R Xos u16 16) u64 64) u80 80),(R u90 Xmw 90),(R u90 Xmw 90)⟩⟩,⟨⟨(R u109 (R u78 Xur 78) 109),(R Xyy u22 22),(R u109 (R u78 Xur 78) 109),(R u109 (R u78 Xur 78) 109)⟩,⟨Xcv,XxW,Xcv,Xcv⟩,⟨(R (R XmS u80 80) u110 110),(zp false [6,53] [46] 0 1 (by decide)),(R (R XmS u80 80) u110 110),(R (R XmS u80 80) u110 110)⟩,⟨XmN,(R XBM u64 64),XmN,XmN⟩⟩⟩,⟨⟨⟨XaD,XpQ,XaD,XaD⟩,⟨XjN,(R XDf u8 8),XjN,XjN⟩,⟨Xus,(R XoM u22 22),Xus,Xus⟩,⟨Xng,(zp false [24,51] [46] 0 1 (by decide)),Xng,Xng⟩⟩,⟨⟨Xbu,Xje,Xbu,Xbu⟩,⟨(R u87 Xut 87),XpV,(R u87 Xut 87),(R u87 Xut 87)⟩,⟨XlO,(R (R XAV u42 42) u106 106),XlO,XlO⟩,⟨Xld,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),Xld,Xld⟩⟩,⟨⟨Xuu,XoJ,Xuu,Xuu⟩,⟨Xuv,(R (R XzL u42 42) u106 106),Xuv,Xuv⟩,⟨XfU,(zp true [47,55,61] [] 0 0 (by decide)),XfU,XfU⟩,⟨Xuw,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Xuw,Xuw⟩⟩,⟨⟨(R Xfu u47 47),XEM,(R Xfu u47 47),(R Xfu u47 47)⟩,⟨(R (R Xux u22 22) u26 26),(R (R (zp true [14,41,59] [] 0 0 (by decide)) u42 42) u106 106),(R (R Xux u22 22) u26 26),(R (R Xux u22 22) u26 26)⟩,⟨Xuy,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u80 80) u94 94),Xuy,Xuy⟩,XaN⟩⟩,⟨⟨⟨XbK,XpW,XbK,XbK⟩,⟨XdZ,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),XdZ,XdZ⟩,⟨XaQ,(R (R (R Xza u22 22) u42 42) u106 106),XaQ,XaQ⟩,⟨XnV,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),XnV,XnV⟩⟩,⟨⟨Xuz,XzA,Xuz,Xuz⟩,⟨(R u87 XgC 87),(zp true [11,19,59] [] 0 0 (by decide)),(R u87 XgC 87),(R u87 XgC 87)⟩,⟨XuA,(R (R XyQ u42 42) u106 106),XuA,XuA⟩,⟨Xiy,(R (R XqP u16 16) u80 80),Xiy,Xiy⟩⟩,⟨⟨XkQ,Xow,XkQ,XkQ⟩,⟨XuB,(zp true [14,19,61] [] 0 0 (by decide)),XuB,XuB⟩,⟨XuC,(zp false [3,51] [46] 0 1 (by decide)),XuC,XuC⟩,⟨XcA,(zp false [23,27,30] [] 0 0 (by decide)),XcA,XcA⟩⟩,⟨⟨(R (R Xij u22 22) u26 26),XpU,(R (R Xij u22 22) u26 26),(R (R Xij u22 22) u26 26)⟩,⟨XiZ,(R (R Xzq u42 42) u106 106),XiZ,XiZ⟩,⟨Xlf,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Xlf,Xlf⟩,XAe⟩⟩,⟨⟨⟨XaR,XpN,XaR,XaR⟩,⟨Xge,(R (R (R Xyv u8 8) u42 42) u106 106),Xge,Xge⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,31,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨XuE,(zp false [53,54] [46] 0 1 (by decide)),XuE,XuE⟩⟩,⟨⟨Xiq,(R Xqr u8 8),Xiq,Xiq⟩,⟨XnA,(zp true [11,26,38] [] 0 0 (by decide)),XnA,XnA⟩,⟨XlR,XAZ,XlR,XlR⟩,⟨XuF,(R (R (R Xyl u16 16) u80 80) u94 94),XuF,XuF⟩⟩,⟨⟨XuG,(R XDr u22 22),XuG,XuG⟩,⟨Xmr,XCL,Xmr,Xmr⟩,⟨(R (R u109 XuH 109) u110 110),(zp false [5,33] [46] 0 1 (by decide)),(R (R u109 XuH 109) u110 110),(R (R u109 XuH 109) u110 110)⟩,⟨(R Xfk u64 64),(R XAh u64 64),(R Xfk u64 64),(R Xfk u64 64)⟩⟩,⟨⟨(R u87 Xjd 87),XCg,(R u87 Xjd 87),(R u87 Xjd 87)⟩,⟨(R (R Xjc u16 16) u64 64),(R (R (zp true [19,37,41] [] 0 0 (by decide)) u42 42) u106 106),(R (R Xjc u16 16) u64 64),(R (R Xjc u16 16) u64 64)⟩,⟨XuI,(zp false [18,51] [46] 0 1 (by decide)),XuI,XuI⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XmF,Xqq,XmF,XmF⟩,⟨Xlh,(R (R Xyp u42 42) u106 106),Xlh,Xlh⟩,⟨XuJ,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),XuJ,XuJ⟩,⟨XgU,(zp false [23,33] [40] 1 0 (by decide)),XgU,XgU⟩⟩,⟨⟨Xcd,(zb 57 2 (by decide)),Xcd,Xcd⟩,⟨(R u87 Xic 87),(R (R (R XwW u8 8) u42 42) u106 106),(R u87 Xic 87),(R u87 Xic 87)⟩,⟨Xef,Xpu,Xef,Xef⟩,⟨XuK,(zp false [3,51,53] [] 0 0 (by decide)),XuK,XuK⟩⟩,⟨⟨XuL,(R (R (zp true [11,41] [16] 1 0 (by decide)) u42 42) u106 106),XuL,XuL⟩,⟨(R u90 XmT 90),(zp true [11,35,55] [] 0 0 (by decide)),(R u90 XmT 90),(R u90 XmT 90)⟩,⟨XgB,(R (R Xxg u42 42) u106 106),XgB,XgB⟩,⟨XeL,(R (R Xzt u16 16) u80 80),XeL,XeL⟩⟩,⟨⟨bk109.1.1.1.1.1,XrG,bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨XjO,XDt,XjO,XjO⟩,⟨XuN,(zp false [9,18] [46] 0 1 (by decide)),XuN,XuN⟩,⟨XmV,XAF,XmV,XmV⟩⟩⟩,⟨⟨⟨Xbw,Xri,Xbw,Xbw⟩,⟨Xhk,(R (R XCM u8 8) u22 22),Xhk,Xhk⟩,⟨Xhz,(R XBU u22 22),Xhz,Xhz⟩,⟨XeR,(zp false [27,33] [46] 0 1 (by decide)),XeR,XeR⟩⟩,⟨⟨XaG,Xqd,XaG,XaG⟩,⟨(R u87 XcJ 87),XCX,(R u87 XcJ 87),(R u87 XcJ 87)⟩,⟨Xgj,(R (R (zp true [28,38,41] [] 0 0 (by decide)) u42 42) u106 106),Xgj,Xgj⟩,⟨(R Xlq u64 64),(R (R Xpq u16 16) u80 80),(R Xlq u64 64),(R Xlq u64 64)⟩⟩,⟨⟨(R (R (R Xgh u14 14) u26 26) u42 42),XAY,(R (R (R Xgh u14 14) u26 26) u42 42),(R (R (R Xgh u14 14) u26 26) u42 42)⟩,⟨XgH,Xqc,XgH,XgH⟩,⟨XdL,(zp false [3,6] [46] 0 1 (by decide)),XdL,XdL⟩,⟨(R Xep u64 64),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Xep u64 64),(R Xep u64 64)⟩⟩,⟨⟨(R XjE u80 80),(zp true [28,35] [16] 1 0 (by decide)),(R XjE u80 80),(R XjE u80 80)⟩,⟨XbP,Xql,XbP,XbP⟩,⟨Xdj,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Xdj,Xdj⟩,XpQ⟩⟩,⟨⟨⟨Xbs,XBl,Xbs,Xbs⟩,⟨Xdd,(R XCP u8 8),Xdd,Xdd⟩,⟨Xhy,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Xhy,Xhy⟩,⟨XuO,(zp false [30,51] [46] 0 1 (by decide)),XuO,XuO⟩⟩,⟨⟨(R u78 Xnv 78),(R XzQ u8 8),(R u78 Xnv 78),(R u78 Xnv 78)⟩,⟨(R u87 Xnn 87),(R XDG u22 22),(R u87 Xnn 87),(R u87 Xnn 87)⟩,⟨Xns,XBC,Xns,Xns⟩,⟨XuP,(R (R (R Xqj u16 16) u64 64) u80 80),XuP,XuP⟩⟩,⟨⟨XjZ,Xqy,XjZ,XjZ⟩,⟨Xfn,(R XDR u22 22),Xfn,Xfn⟩,⟨Xll,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Xll,Xll⟩,⟨(R u63 XuQ 63),Xyu,(R u63 XuQ 63),(R u63 XuQ 63)⟩⟩,⟨⟨(R u90 Xdx 90),XrH,(R u90 Xdx 90),(R u90 Xdx 90)⟩,⟨(R u87 Xjp 87),(zp true [19,28,31] [] 0 0 (by decide)),(R u87 Xjp 87),(R u87 Xjp 87)⟩,⟨Xlt,(zp false [17,53] [46] 0 1 (by decide)),Xlt,Xlt⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨XaC,(zb 48 3 (by decide)),XaC,XaC⟩,⟨Xlp,(R Xqf u8 8),Xlp,Xlp⟩,⟨XhG,XxB,XhG,XhG⟩,⟨XnJ,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),XnJ,XnJ⟩⟩,⟨⟨(R u87 XhF 87),(R Xpt u8 8),(R u87 XhF 87),(R u87 XhF 87)⟩,⟨Xfe,XwZ,Xfe,Xfe⟩,⟨XmU,XBs,XmU,XmU⟩,⟨XuR,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),XuR,XuR⟩⟩,⟨⟨(R XgR u80 80),(R XxN u22 22),(R XgR u80 80),(R XgR u80 80)⟩,⟨XaU,XqM,XaU,XaU⟩,⟨(R u109 XuS 109),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R u109 XuS 109),(R u109 XuS 109)⟩,⟨(R XuT u110 110),(zp false [27,51,53] [] 0 0 (by decide)),(R XuT u110 110),(R XuT u110 110)⟩⟩,⟨⟨(R u87 Xfp 87),XrA,(R u87 Xfp 87),(R u87 Xfp 87)⟩,⟨XuU,(zp true [19,38,47] [] 0 0 (by decide)),XuU,XuU⟩,⟨Xkb,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Xkb,Xkb⟩,XDX⟩⟩⟩,⟨⟨⟨⟨XuV,XEo,XuV,XuV⟩,⟨Xlw,XoX,Xlw,Xlw⟩,⟨Xbb,(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),Xbb,Xbb⟩,⟨Xne,(zp false [23,53] [46] 0 1 (by decide)),Xne,Xne⟩⟩,⟨⟨XaT,XaN,XaT,XaT⟩,⟨(R u87 Xdn 87),(R Xrx u8 8),(R u87 Xdn 87),(R u87 Xdn 87)⟩,⟨(R Xdi u47 47),Xrk,(R Xdi u47 47),(R Xdi u47 47)⟩,⟨(R XgI u127 127),(R (R (R XxT u16 16) u64 64) u80 80),(R XgI u127 127),(R XgI u127 127)⟩⟩,⟨⟨XuW,XrY,XuW,XuW⟩,⟨(R u90 XiH 90),Xqw,(R u90 XiH 90),(R u90 XiH 90)⟩,⟨XuX,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u42 42) u106 106),XuX,XuX⟩,⟨XdK,(R (R (R Xyo u16 16) u64 64) u80 80),XdK,XdK⟩⟩,⟨⟨(R (R (R (R u78 XuY 78) u80 80) u94 94) u110 110),XyL,(R (R (R (R u78 XuY 78) u80 80) u94 94) u110 110),(R (R (R (R u78 XuY 78) u80 80) u94 94) u110 110)⟩,⟨XuZ,(R (R XzE u42 42) u106 106),XuZ,XuZ⟩,⟨XcC,(zp false [9,33] [46] 0 1 (by decide)),XcC,XcC⟩,(R XqZ u127 127)⟩⟩,⟨⟨⟨Xcr,XDb,Xcr,Xcr⟩,⟨XiG,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),XiG,XiG⟩,⟨XaL,(R Xqe u22 22),XaL,XaL⟩,⟨Xva,(zp false [27,57] [46] 0 1 (by decide)),Xva,Xva⟩⟩,⟨⟨Xvb,XrO,Xvb,Xvb⟩,⟨(R u87 Xgm 87),XDj,(R u87 Xgm 87),(R u87 Xgm 87)⟩,⟨Xgy,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u42 42) u106 106),Xgy,Xgy⟩,⟨Xvc,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Xvc,Xvc⟩⟩,⟨⟨(R u90 (R u78 Xim 78) 90),(R (R XAb u42 42) u106 106),(R u90 (R u78 Xim 78) 90),(R u90 (R u78 Xim 78) 90)⟩,⟨Xvd,XEs,Xvd,Xvd⟩,⟨XeT,(zp false [3,18] [46] 0 1 (by decide)),XeT,XeT⟩,⟨Xku,Xrb,Xku,Xku⟩⟩,⟨⟨(R u49 XdO 49),(R (R Xzi u42 42) u106 106),(R u49 XdO 49),(R u49 XdO 49)⟩,⟨(R u63 Xbx 63),(R XEF u22 22),(R u63 Xbx 63),(R u63 Xbx 63)⟩,⟨Xdz,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),Xdz,Xdz⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Xag,XyO,Xag,Xag⟩,⟨(R (R XgF u22 22) u23 23),(R (R XCZ u8 8) u22 22),(R (R XgF u22 22) u23 23),(R (R XgF u22 22) u23 23)⟩,⟨Xbr,XzB,Xbr,Xbr⟩,⟨(R Xly u22 22),(zp false [33,53] [46] 0 1 (by decide)),(R Xly u22 22),(R Xly u22 22)⟩⟩,⟨⟨XiU,(R (R (zp true [7,21] [16] 0 0 (by decide)) u8 8) u22 22),XiU,XiU⟩,⟨(R u87 XfV 87),(R Xoo u22 22),(R u87 XfV 87),(R u87 XfV 87)⟩,⟨Xve,Xya,Xve,Xve⟩,⟨Xnx,(R (R (R XBz u16 16) u80 80) u94 94),Xnx,Xnx⟩⟩,⟨⟨Xvf,(R (R XzN u42 42) u106 106),Xvf,Xvf⟩,⟨Xeu,(R XCA u22 22),Xeu,Xeu⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,18] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,XyJ,bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u90 XjI 90),XrW,(R u90 XjI 90),(R u90 XjI 90)⟩,⟨(R Xby u127 127),XDI,(R Xby u127 127),(R Xby u127 127)⟩,⟨XgQ,(zp false [18,20] [46] 0 1 (by decide)),XgQ,XgQ⟩,Xrd⟩⟩,⟨⟨⟨Xvi,(zb 51 5 (by decide)),Xvi,Xvi⟩,⟨Xvj,(R Xpn u8 8),Xvj,Xvj⟩,⟨Xgd,(R (R XxR u42 42) u106 106),Xgd,Xgd⟩,⟨Xvk,(R (R (R XpH u16 16) u64 64) u80 80),Xvk,Xvk⟩⟩,⟨⟨Xvl,XpK,Xvl,Xvl⟩,⟨(R u90 Xif 90),(R (R XAW u42 42) u106 106),(R u90 Xif 90),(R u90 Xif 90)⟩,⟨XcI,XCh,XcI,XcI⟩,⟨(R (R Xof u26 26) u42 42),(R (R (R XpX u16 16) u64 64) u80 80),(R (R Xof u26 26) u42 42),(R (R Xof u26 26) u42 42)⟩⟩,⟨⟨(R Xhj u80 80),(R (R (R XBL u22 22) u42 42) u106 106),(R Xhj u80 80),(R Xhj u80 80)⟩,⟨(R u90 Xba 90),Xqh,(R u90 Xba 90),(R u90 Xba 90)⟩,⟨(R (R Xfv u47 47) u64 64),(zp false [6,20] [46] 0 1 (by decide)),(R (R Xfv u47 47) u64 64),(R (R Xfv u47 47) u64 64)⟩,⟨(R (R Xnu u94 94) u110 110),(R (R XxP u64 64) u94 94),(R (R Xnu u94 94) u110 110),(R (R Xnu u94 94) u110 110)⟩⟩,⟨⟨Xdl,(R (R XBp u42 42) u106 106),Xdl,Xdl⟩,⟨(R (R Xco u80 80) u94 94),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u42 42) u106 106),(R (R Xco u80 80) u94 94),(R (R Xco u80 80) u94 94)⟩,⟨Xgn,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Xgn,Xgn⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xcg,(zb 29 1 (by decide)),Xcg,Xcg⟩,⟨XfH,(zp true [55,61] [32] 0 1 (by decide)),XfH,XfH⟩,⟨Xcq,(R (zp true [21,28,55] [] 0 0 (by decide)) u22 22),Xcq,Xcq⟩,⟨XdI,(zp false [24,27] [46] 0 1 (by decide)),XdI,XdI⟩⟩,⟨⟨Xvm,Xrq,Xvm,Xvm⟩,⟨(R u87 XlG 87),(R XCc u22 22),(R u87 XlG 87),(R u87 XlG 87)⟩,⟨Xvn,XEG,Xvn,Xvn⟩,⟨XlM,(R (R XAC u16 16) u80 80),XlM,XlM⟩⟩,⟨⟨Xvo,(zp true [11,61] [32] 0 0 (by decide)),Xvo,Xvo⟩,⟨(R (R u90 Xea 90) u94 94),(R (R XAM u42 42) u106 106),(R (R u90 Xea 90) u94 94),(R (R u90 Xea 90) u94 94)⟩,⟨XgS,(R (R XyI u42 42) u106 106),XgS,XgS⟩,⟨XhT,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),XhT,XhT⟩⟩,⟨⟨(R (R Xfg u16 16) u47 47),(zp true [26,47] [16] 0 0 (by decide)),(R (R Xfg u16 16) u47 47),(R (R Xfg u16 16) u47 47)⟩,⟨(R XiV u94 94),(zp true [14,38,47] [] 0 0 (by decide)),(R XiV u94 94),(R XiV u94 94)⟩,⟨Xvp,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Xvp,Xvp⟩,(R XDi u127 127)⟩⟩,⟨⟨⟨XaA,(zb 35 5 (by decide)),XaA,XaA⟩,⟨XjQ,(R XpE u8 8),XjQ,XjQ⟩,⟨Xvq,(R XBv u22 22),Xvq,Xvq⟩,⟨Xda,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Xda,Xda⟩⟩,⟨⟨(R u78 XaI 78),Xse,(R u78 XaI 78),(R u78 XaI 78)⟩,⟨(R (R (R Xvr u8 8) u22 22) u23 23),(zp true [11,19,38] [] 0 0 (by decide)),(R (R (R Xvr u8 8) u22 22) u23 23),(R (R (R Xvr u8 8) u22 22) u23 23)⟩,⟨XgP,Xpi,XgP,XgP⟩,⟨Xvs,(R (R (R XqA u16 16) u64 64) u80 80),Xvs,Xvs⟩⟩,⟨⟨XgO,XyW,XgO,XgO⟩,⟨Xha,(R (R XxL u42 42) u106 106),Xha,Xha⟩,⟨Xnm,(zp false [3,27] [46] 0 1 (by decide)),Xnm,Xnm⟩,⟨XeA,(zp false [20,27,53] [] 0 0 (by decide)),XeA,XeA⟩⟩,⟨⟨(R u113 Xee 113),XpI,(R u113 Xee 113),(R u113 Xee 113)⟩,⟨(R u63 Xbl 63),(zp true [19,26,31] [] 0 0 (by decide)),(R u63 Xbl 63),(R u63 Xbl 63)⟩,⟨XlQ,(zp false [17,18] [46] 0 1 (by decide)),XlQ,XlQ⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Xvt,Xpw,Xvt,Xvt⟩,⟨(R u87 XgY 87),(R (R XDk u8 8) u22 22),(R u87 XgY 87),(R u87 XgY 87)⟩,⟨XjF,XCt,XjF,XjF⟩,⟨Xmd,(zp false [51,54] [46] 0 1 (by decide)),Xmd,Xmd⟩⟩,⟨⟨(R u87 Xig 87),(R XAj u8 8),(R u87 Xig 87),(R u87 Xig 87)⟩,⟨XiD,XEH,XiD,XiD⟩,⟨Xme,(R (R Xxb u42 42) u106 106),Xme,Xme⟩,⟨Xvu,(R (R Xqs u16 16) u80 80),Xvu,Xvu⟩⟩,⟨⟨(R XgA u16 16),XAg,(R XgA u16 16),(R XgA u16 16)⟩,⟨(R u90 XeH 90),Xyf,(R u90 XeH 90),(R u90 XeH 90)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,27] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Xvw u127 127),(zp false [24,51,53] [] 0 0 (by decide)),(R Xvw u127 127),(R Xvw u127 127)⟩⟩,⟨⟨(R XiN u23 23),(R (R Xzp u42 42) u106 106),(R XiN u23 23),(R XiN u23 23)⟩,⟨XiM,XAX,XiM,XiM⟩,⟨XfS,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),XfS,XfS⟩,Xzy⟩⟩,⟨⟨⟨XmA,XBT,XmA,XmA⟩,⟨(R XeF u94 94),(R XDp u8 8),(R XeF u94 94),(R XeF u94 94)⟩,⟨XnG,(R (R Xzf u42 42) u106 106),XnG,XnG⟩,⟨XdM,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),XdM,XdM⟩⟩,⟨⟨Xec,(zp true [11,26] [16] 1 0 (by decide)),Xec,Xec⟩,⟨(R u90 Xvx 90),XpY,(R u90 Xvx 90),(R u90 Xvx 90)⟩,⟨Xvy,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u42 42) u106 106),Xvy,Xvy⟩,⟨(R u90 XmQ 90),(R (R Xpj u16 16) u80 80),(R u90 XmQ 90),(R u90 XmQ 90)⟩⟩,⟨⟨XjP,(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),XjP,XjP⟩,⟨Xcp,Xze,Xcp,Xcp⟩,⟨(R (R (R XfN u16 16) u47 47) u64 64),(zp false [6,30] [46] 0 1 (by decide)),(R (R (R XfN u16 16) u47 47) u64 64),(R (R (R XfN u16 16) u47 47) u64 64)⟩,⟨(R (R u63 (R XgJ u47 47) 63) u64 64),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R (R u63 (R XgJ u47 47) 63) u64 64),(R (R u63 (R XgJ u47 47) 63) u64 64)⟩⟩,⟨⟨XdC,XrZ,XdC,XdC⟩,⟨Xcu,XDd,Xcu,Xcu⟩,⟨Xvz,(zp false [20,51] [46] 0 1 (by decide)),Xvz,Xvz⟩,XrS⟩⟩⟩⟩,⟨⟨⟨⟨⟨XbC,(zb 24 3 (by decide)),XbC,XbC⟩,⟨XvA,(R (R (zp true [41,47] [16] 1 0 (by decide)) u42 42) u106 106),XvA,XvA⟩,⟨(R u113 XvB 113),(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),(R u113 XvB 113),(R u113 XvB 113)⟩,⟨Xez,(zp false [23,27] [46] 0 1 (by decide)),Xez,Xez⟩⟩,⟨⟨Xaj,XkN,Xaj,Xaj⟩,⟨(R u87 Xfa 87),(R (R (R XxV u8 8) u42 42) u106 106),(R u87 Xfa 87),(R u87 Xfa 87)⟩,⟨(R XvC u110 110),Xsg,(R XvC u110 110),(R XvC u110 110)⟩,⟨(R u63 Xfj 63),(R XyM u64 64),(R u63 Xfj 63),(R u63 Xfj 63)⟩⟩,⟨⟨XvD,XzV,XvD,XvD⟩,⟨(R u90 XkE 90),(zp true [11,35,38] [] 0 0 (by decide)),(R u90 XkE 90),(R u90 XkE 90)⟩,⟨XvE,(R (R Xyd u42 42) u106 106),XvE,XvE⟩,⟨(R XlH u106 106),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R XlH u106 106),(R XlH u106 106)⟩⟩,⟨⟨(R u109 (R u78 XlZ 78) 109),(R XDA u22 22),(R u109 (R u78 XlZ 78) 109),(R u109 (R u78 XlZ 78) 109)⟩,⟨XhB,Xzm,XhB,XhB⟩,⟨(R (R Xnp u80 80) u110 110),(zp false [6,54] [46] 0 1 (by decide)),(R (R Xnp u80 80) u110 110),(R (R Xnp u80 80) u110 110)⟩,⟨Xnk,Xoi,Xnk,Xnk⟩⟩⟩,⟨⟨⟨Xbc,Xps,Xbc,Xbc⟩,⟨XvF,(R (R (R XxK u8 8) u42 42) u106 106),XvF,XvF⟩,⟨XbB,(R (R (R Xyr u22 22) u42 42) u106 106),XbB,XbB⟩,⟨Xhn,(zp false [24,54] [46] 0 1 (by decide)),Xhn,Xhn⟩⟩,⟨⟨XvG,XqJ,XvG,XvG⟩,⟨(R u87 XvH 87),(zp true [11,14,38] [] 0 0 (by decide)),(R u87 XvH 87),(R u87 XvH 87)⟩,⟨XcE,Xxo,XcE,XcE⟩,⟨Xia,(R (R XDL u16 16) u80 80),Xia,Xia⟩⟩,⟨⟨XvI,XpP,XvI,XvI⟩,⟨XvJ,(R (R XBd u42 42) u106 106),XvJ,XvJ⟩,⟨Xhl,Xzc,Xhl,Xhl⟩,⟨(R Xmj u64 64),XxJ,(R Xmj u64 64),(R Xmj u64 64)⟩⟩,⟨⟨XvK,XAB,XvK,XvK⟩,⟨(R (R XvL u14 14) u22 22),(R (R XBm u42 42) u106 106),(R (R XvL u14 14) u22 22),(R (R XvL u14 14) u22 22)⟩,⟨Xfm,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),Xfm,Xfm⟩,XER⟩⟩,⟨⟨⟨Xci,(zb 38 1 (by decide)),Xci,Xci⟩,⟨XnD,(R (R (R Xzx u8 8) u42 42) u106 106),XnD,XnD⟩,⟨Xbm,(R (R (R XAu u22 22) u42 42) u106 106),Xbm,Xbm⟩,⟨XvM,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),XvM,XvM⟩⟩,⟨⟨(R u78 Xaq 78),XAR,(R u78 Xaq 78),(R u78 Xaq 78)⟩,⟨(R u87 Xdr 87),XqW,(R u87 Xdr 87),(R u87 Xdr 87)⟩,⟨Xmt,XEd,Xmt,Xmt⟩,⟨XjJ,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),XjJ,XjJ⟩⟩,⟨⟨Xhf,(zp true [14,61] [16] 1 0 (by decide)),Xhf,Xhf⟩,⟨Xgg,(R XDJ u22 22),Xgg,Xgg⟩,⟨XvN,(zp false [3,53] [46] 0 1 (by decide)),XvN,XvN⟩,⟨XvO,Xye,XvO,XvO⟩⟩,⟨⟨(R (R Xjq u22 22) u26 26),(R (R (zp true [31,41] [16] 1 0 (by decide)) u42 42) u106 106),(R (R Xjq u22 22) u26 26),(R (R Xjq u22 22) u26 26)⟩,⟨(R u87 XbL 87),XBY,(R u87 XbL 87),(R u87 XbL 87)⟩,⟨XcV,(zp false [17,30] [46] 0 1 (by decide)),XcV,XcV⟩,XDv⟩⟩,⟨⟨⟨Xam,XzG,Xam,Xam⟩,⟨XhY,(R XqK u8 8),XhY,XhY⟩,⟨Xhv,XzR,Xhv,Xhv⟩,⟨Xni,(zp false [53,57] [46] 0 1 (by decide)),Xni,Xni⟩⟩,⟨⟨(R u87 XjD 87),(R Xrh u8 8),(R u87 XjD 87),(R u87 XjD 87)⟩,⟨Xoa,(R (R XAJ u42 42) u106 106),Xoa,Xoa⟩,⟨Xmn,Xxt,Xmn,Xmn⟩,⟨XvP,(R (R (R XzF u16 16) u80 80) u94 94),XvP,XvP⟩⟩,⟨⟨XmG,(R (zp true [21,35] [16] 1 0 (by decide)) u22 22),XmG,XmG⟩,⟨XdT,Xrt,XdT,XdT⟩,⟨XmZ,(zp false [5,51] [46] 0 1 (by decide)),XmZ,XmZ⟩,⟨(R Xgu u64 64),(zp false [27,33,53] [] 0 0 (by decide)),(R Xgu u64 64),(R Xgu u64 64)⟩⟩,⟨⟨(R u87 XvQ 87),Xym,(R u87 XvQ 87),(R u87 XvQ 87)⟩,⟨(R (R XbM u16 16) u64 64),(zp true [19,37,47] [] 0 0 (by decide)),(R (R XbM u16 16) u64 64),(R (R XbM u16 16) u64 64)⟩,⟨XdW,(zp false [18,53] [46] 0 1 (by decide)),XdW,XdW⟩,Xyw⟩⟩⟩,⟨⟨⟨⟨Xab,Xrg,Xab,Xab⟩,⟨XcX,(R (R XzJ u42 42) u106 106),XcX,XcX⟩,⟨(R Xkp u42 42),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R Xkp u42 42),(R Xkp u42 42)⟩,⟨XvR,(zp false [23,33] [46] 0 1 (by decide)),XvR,XvR⟩⟩,⟨⟨XnL,(zb 57 3 (by decide)),XnL,XnL⟩,⟨(R u87 Xjf 87),(R (R (R Xyj u8 8) u42 42) u106 106),(R u87 Xjf 87),(R u87 Xjf 87)⟩,⟨XvS,(zp true [28,31,37] [] 0 0 (by decide)),XvS,XvS⟩,⟨(R u87 Xdf 87),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u87 Xdf 87),(R u87 Xdf 87)⟩⟩,⟨⟨Xjo,(R (R XyP u42 42) u106 106),Xjo,Xjo⟩,⟨(R u90 XvT 90),XCR,(R u90 XvT 90),(R u90 XvT 90)⟩,⟨Xdq,(R (R Xyt u42 42) u106 106),Xdq,Xdq⟩,⟨(R u63 XfT 63),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R u63 XfT 63),(R u63 XfT 63)⟩⟩,⟨⟨(R u78 XvU 78),(zp true [26,31] [16] 1 0 (by decide)),(R u78 XvU 78),(R u78 XvU 78)⟩,⟨Xhw,XEk,Xhw,Xhw⟩,⟨XvV,(zp false [9,20] [46] 0 1 (by decide)),XvV,XvV⟩,⟨XeD,(R XoF u64 64),XeD,XeD⟩⟩⟩,⟨⟨⟨XbT,XhU,XbT,XbT⟩,⟨XvW,(R XDB u8 8),XvW,XvW⟩,⟨XvX,(R XCC u22 22),XvX,XvX⟩,⟨XfW,(zp false [27,51] [46] 0 1 (by decide)),XfW,XfW⟩⟩,⟨⟨(R (R (R Xbg u8 8) u14 14) u22 22),(zb 61 2 (by decide)),(R (R (R Xbg u8 8) u14 14) u22 22),(R (R (R Xbg u8 8) u14 14) u22 22)⟩,⟨(R u87 XvY 87),Xpe,(R u87 XvY 87),(R u87 XvY 87)⟩,⟨XcU,(zp true [28,38,55] [] 0 0 (by decide)),XcU,XcU⟩,⟨(R XvZ u64 64),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),(R XvZ u64 64),(R XvZ u64 64)⟩⟩,⟨⟨(R u78 Xib 78),XCI,(R u78 Xib 78),(R u78 Xib 78)⟩,⟨Xdv,XEe,Xdv,Xdv⟩,⟨Xmb,(zp false [3,9] [46] 0 1 (by decide)),Xmb,Xmb⟩,⟨(R Xms u64 64),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R Xms u64 64),(R Xms u64 64)⟩⟩,⟨⟨(R XkG u80 80),Xoh,(R XkG u80 80),(R XkG u80 80)⟩,⟨Xcm,XAo,Xcm,Xcm⟩,⟨Xjs,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Xjs,Xjs⟩,XkN⟩⟩,⟨⟨⟨Xav,Xpf,Xav,Xav⟩,⟨XmO,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22),XmO,XmO⟩,⟨Xhq,(R XCl u22 22),Xhq,Xhq⟩,⟨Xwa,(zp false [30,53] [46] 0 1 (by decide)),Xwa,Xwa⟩⟩,⟨⟨XnW,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),XnW,XnW⟩,⟨(R u87 XgT 87),(R XEy u22 22),(R u87 XgT 87),(R u87 XgT 87)⟩,⟨XeJ,XCH,XeJ,XeJ⟩,⟨Xhe,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),Xhe,Xhe⟩⟩,⟨⟨Xlg,XAN,Xlg,Xlg⟩,⟨Xwb,(R XEK u22 22),Xwb,Xwb⟩,⟨Xih,(zp false [5,6] [46] 0 1 (by decide)),Xih,Xih⟩,⟨(R u63 Xwc 63),XzP,(R u63 Xwc 63),(R u63 Xwc 63)⟩⟩,⟨⟨Xwd,Xpd,Xwd,Xwd⟩,⟨Xky,XEp,Xky,Xky⟩,⟨Xdo,(zp false [17,54] [46] 0 1 (by decide)),Xdo,Xdo⟩,XCQ⟩⟩,⟨⟨⟨Xaf,XyE,Xaf,Xaf⟩,⟨Xik,(R XEr u8 8),Xik,Xik⟩,⟨Xwe,XyK,Xwe,Xwe⟩,⟨Xwf,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),Xwf,Xwf⟩⟩,⟨⟨Xwg,(R Xzn u8 8),Xwg,Xwg⟩,⟨(R Xwh u26 26),XpM,(R Xwh u26 26),(R Xwh u26 26)⟩,⟨(R u109 Xwi 109),(zp true [35,37,38] [] 0 0 (by decide)),(R u109 Xwi 109),(R u109 Xwi 109)⟩,⟨Xlu,(R (R Xxp u16 16) u80 80),Xlu,Xlu⟩⟩,⟨⟨(R XdF u80 80),(R (zp true [21,38] [16] 1 0 (by decide)) u22 22),(R XdF u80 80),(R XdF u80 80)⟩,⟨Xbo,XCV,Xbo,Xbo⟩,⟨(R u109 Xwj 109),(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u109 Xwj 109),(R u109 Xwj 109)⟩,⟨(R (R XnR u94 94) u110 110),(R (R XrQ u64 64) u94 94),(R (R XnR u94 94) u110 110),(R (R XnR u94 94) u110 110)⟩⟩,⟨⟨(R u87 Xls 87),Xxq,(R u87 Xls 87),(R u87 Xls 87)⟩,⟨XaY,(zp true [19,38,61] [] 0 0 (by decide)),XaY,XaY⟩,⟨Xwk,(zp false [20,23] [46] 0 1 (by decide)),Xwk,Xwk⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xak,(zb 28 2 (by decide)),Xak,Xak⟩,⟨Xdp,Xqb,Xdp,Xdp⟩,⟨(R Xwl u106 106),(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),(R Xwl u106 106),(R Xwl u106 106)⟩,⟨XnF,(zp false [23,54] [46] 0 1 (by decide)),XnF,XnF⟩⟩,⟨⟨Xbn,XpB,Xbn,Xbn⟩,⟨(R u87 Xjv 87),(R XCD u8 8),(R u87 Xjv 87),(R u87 Xjv 87)⟩,⟨(R Xjr u47 47),(zp true [28,31,59] [] 0 0 (by decide)),(R Xjr u47 47),(R Xjr u47 47)⟩,⟨Xdw,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Xdw,Xdw⟩⟩,⟨⟨(R Xiu u80 80),XwR,(R Xiu u80 80),(R Xiu u80 80)⟩,⟨(R u90 XjR 90),XCp,(R u90 XjR 90),(R u90 XjR 90)⟩,⟨Xwm,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u42 42) u106 106),Xwm,Xwm⟩,⟨XeS,XqI,XeS,XeS⟩⟩,⟨⟨(R (R (R u78 Xwn 78) u94 94) u110 110),XDM,(R (R (R u78 Xwn 78) u94 94) u110 110),(R (R (R u78 Xwn 78) u94 94) u110 110)⟩,⟨(R Xwo u94 94),(zp true [14,37,55] [] 0 0 (by decide)),(R Xwo u94 94),(R Xwo u94 94)⟩,⟨XdP,(zp false [9,51] [46] 0 1 (by decide)),XdP,XdP⟩,(R Xsa u127 127)⟩⟩,⟨⟨⟨Xaa,XqC,Xaa,Xaa⟩,⟨Xwp,(R (R (R XBI u8 8) u42 42) u106 106),Xwp,Xwp⟩,⟨Xbj,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Xbj,Xbj⟩,⟨Xkc,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Xkc,Xkc⟩⟩,⟨⟨Xwq,Xpm,Xwq,Xwq⟩,⟨(R u87 Xwr 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Xwr 87),(R u87 Xwr 87)⟩,⟨Xdm,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u42 42) u106 106),Xdm,Xdm⟩,⟨Xil,(R (R XAD u16 16) u80 80),Xil,Xil⟩⟩,⟨⟨(R u90 (R u78 Xju 78) 90),(R (R XBr u42 42) u106 106),(R u90 (R u78 Xju 78) 90),(R u90 (R u78 Xju 78) 90)⟩,⟨Xws,XBu,Xws,Xws⟩,⟨XfZ,(zp false [3,20] [46] 0 1 (by decide)),XfZ,XfZ⟩,⟨Xwt,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Xwt,Xwt⟩⟩,⟨⟨(R u49 XeW 49),XAE,(R u49 XeW 49),(R u49 XeW 49)⟩,⟨(R u63 XbU 63),(R (R (R XxZ u22 22) u42 42) u106 106),(R u63 XbU 63),(R u63 XbU 63)⟩,⟨Xmo,(R (R (R Xsf u16 16) u64 64) u80 80),Xmo,Xmo⟩,XzK⟩⟩,⟨⟨⟨XnZ,XkH,XnZ,XnZ⟩,⟨(R Xit u23 23),(R (R XDO u8 8) u22 22),(R Xit u23 23),(R Xit u23 23)⟩,⟨Xkv,(zp true [26,28,38] [] 0 0 (by decide)),Xkv,Xkv⟩,⟨(R Xwu u22 22),(zp false [33,57] [46] 0 1 (by decide)),(R Xwu u22 22),(R Xwu u22 22)⟩⟩,⟨⟨(R (R Xwv u8 8) u23 23),(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22),(R (R Xwv u8 8) u23 23),(R (R Xwv u8 8) u23 23)⟩,⟨(R u87 Xhm 87),(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),(R u87 Xhm 87),(R u87 Xhm 87)⟩,⟨Xnc,(zp true [31,38,55] [] 0 0 (by decide)),Xnc,Xnc⟩,⟨Xww,(R (R Xon u16 16) u80 80),Xww,Xww⟩⟩,⟨⟨Xej,XBf,Xej,Xej⟩,⟨XfB,(R XDq u22 22),XfB,XfB⟩,⟨bk109.2.1.1.1.2,(zp false [5,20] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 XkL 90),XwQ,(R u90 XkL 90),(R u90 XkL 90)⟩,⟨XbW,(zp true [19,31,37] [] 0 0 (by decide)),XbW,XbW⟩,⟨XiA,(zp false [18,23] [46] 0 1 (by decide)),XiA,XiA⟩,Xsd⟩⟩,⟨⟨⟨XaF,(zb 52 3 (by decide)),XaF,XaF⟩,⟨XgL,(R Xqp u8 8),XgL,XgL⟩,⟨XcQ,(zp true [26,37,47] [] 0 0 (by decide)),XcQ,XcQ⟩,⟨Xwz,Xqz,Xwz,Xwz⟩⟩,⟨⟨(R u87 Xoe 87),(zp true [11,19] [32] 0 1 (by decide)),(R u87 Xoe 87),(R u87 Xoe 87)⟩,⟨(R u90 Xjj 90),XEa,(R u90 Xjj 90),(R u90 Xjj 90)⟩,⟨XdU,(zp true [35,37,61] [] 0 0 (by decide)),XdU,XdU⟩,⟨(R (R XwA u26 26) u42 42),(R (R XzX u16 16) u80 80),(R (R XwA u26 26) u42 42),(R (R XwA u26 26) u42 42)⟩⟩,⟨⟨(R Xcy u80 80),(R (R (R XwV u22 22) u42 42) u106 106),(R Xcy u80 80),(R Xcy u80 80)⟩,⟨(R u90 Xbv 90),XqV,(R u90 Xbv 90),(R u90 Xbv 90)⟩,⟨(R (R XgG u16 16) u47 47),(zp false [6,23] [46] 0 1 (by decide)),(R (R XgG u16 16) u47 47),(R (R XgG u16 16) u47 47)⟩,⟨(R (R u63 (R Xdh u47 47) 63) u64 64),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R u63 (R Xdh u47 47) 63) u64 64),(R (R u63 (R Xdh u47 47) 63) u64 64)⟩⟩,⟨⟨Xev,(R (R XxE u42 42) u106 106),Xev,Xev⟩,⟨(R (R Xbf u80 80) u94 94),(R (R XyF u42 42) u106 106),(R (R Xbf u80 80) u94 94),(R (R Xbf u80 80) u94 94)⟩,⟨Xie,(zp false [20,30] [46] 0 1 (by decide)),Xie,Xie⟩,(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Xad 65),Xok,(R u65 Xad 65),(R u65 Xad 65)⟩,⟨XwB,(R XEt u8 8),XwB,XwB⟩,⟨XwC,(R XCJ u22 22),XwC,XwC⟩,⟨XeP,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),XeP,XeP⟩⟩,⟨⟨XaZ,(zb 59 3 (by decide)),XaZ,XaZ⟩,⟨(R u87 Xiz 87),XCN,(R u87 Xiz 87),(R u87 Xiz 87)⟩,⟨Xdy,XCv,Xdy,Xdy⟩,⟨XhJ,(R (R XBR u16 16) u80 80),XhJ,XhJ⟩⟩,⟨⟨XwD,Xpx,XwD,XwD⟩,⟨(R (R u90 Xfi 90) u94 94),(zp true [11,38,61] [] 0 0 (by decide)),(R (R u90 Xfi 90) u94 94),(R (R u90 Xfi 90) u94 94)⟩,⟨(R u107 XdG 107),(R (R XBw u42 42) u106 106),(R u107 XdG 107),(R u107 XdG 107)⟩,⟨(R XiW u127 127),XyG,(R XiW u127 127),(R XiW u127 127)⟩⟩,⟨⟨(R (R Xgq u16 16) u47 47),(zp true [26,47] [16] 1 0 (by decide)),(R (R Xgq u16 16) u47 47),(R (R Xgq u16 16) u47 47)⟩,⟨(R Xke u94 94),(zp true [14,38,61] [] 0 0 (by decide)),(R Xke u94 94),(R Xke u94 94)⟩,⟨XcS,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),XcS,XcS⟩,XDT⟩⟩,⟨⟨⟨XwE,Xry,XwE,XwE⟩,⟨XfY,(R XDS u8 8),XfY,XfY⟩,⟨Xhp,(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),Xhp,Xhp⟩,⟨XwF,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),XwF,XwF⟩⟩,⟨⟨XaK,XoA,XaK,XaK⟩,⟨(R (R Xem u22 22) u23 23),(R (R XyN u42 42) u106 106),(R (R Xem u22 22) u23 23),(R (R Xem u22 22) u23 23)⟩,⟨Xno,XDn,Xno,Xno⟩,⟨XwG,(R (R Xrv u16 16) u80 80),XwG,XwG⟩⟩,⟨⟨XwH,XDK,XwH,XwH⟩,⟨XhI,XCT,XhI,XhI⟩,⟨XwI,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),XwI,XwI⟩,⟨Xmz,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Xmz,Xmz⟩⟩,⟨⟨(R u113 Xfl 113),XqB,(R u113 Xfl 113),(R u113 Xfl 113)⟩,⟨(R u63 XbF 63),(zp true [19,26,35] [] 0 0 (by decide)),(R u63 XbF 63),(R u63 XbF 63)⟩,⟨XhN,(zp false [17,23] [46] 0 1 (by decide)),XhN,XhN⟩,Xxu⟩⟩,⟨⟨⟨Xct,Xqu,Xct,Xct⟩,⟨XhH,(R (R XDW u8 8) u22 22),XhH,XhH⟩,⟨XbV,XDh,XbV,XbV⟩,⟨XwJ,(zp false [51,57] [46] 0 1 (by decide)),XwJ,XwJ⟩⟩,⟨⟨Xjk,(R XrU u8 8),Xjk,Xjk⟩,⟨XeQ,XxY,XeQ,XeQ⟩,⟨XmL,(R (R Xyn u42 42) u106 106),XmL,XmL⟩,⟨XjY,(R (R (R Xrl u16 16) u64 64) u80 80),XjY,XjY⟩⟩,⟨⟨Xio,(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),Xio,Xio⟩,⟨(R u90 XfP 90),(zp true [14,26,38] [] 0 0 (by decide)),(R u90 XfP 90),(R u90 XfP 90)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨XnK,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),XnK,XnK⟩⟩,⟨⟨(R XjW u23 23),(R (R XAI u42 42) u106 106),(R XjW u23 23),(R XjW u23 23)⟩,⟨XbH,(zp true [19,31,61] [] 0 0 (by decide)),XbH,XbH⟩,⟨Xnd,(zp false [18,30] [46] 0 1 (by decide)),Xnd,Xnd⟩,Xrs⟩⟩,⟨⟨⟨Xap,XER,Xap,Xap⟩,⟨(R XkO u94 94),(R (R (R XBN u8 8) u42 42) u106 106),(R XkO u94 94),(R XkO u94 94)⟩,⟨XwL,(R (R XAA u42 42) u106 106),XwL,XwL⟩,⟨XeU,XpT,XeU,XeU⟩⟩,⟨⟨XwM,XAU,XwM,XwM⟩,⟨XwN,(R (R XBq u42 42) u106 106),XwN,XwN⟩,⟨Xgl,(R (R XAt u42 42) u106 106),Xgl,Xgl⟩,⟨XnO,(R (R XyR u16 16) u80 80),XnO,XnO⟩⟩,⟨⟨XkZ,(R XAT u22 22),XkZ,XkZ⟩,⟨XiB,(R (R XAz u42 42) u106 106),XiB,XiB⟩,⟨Xnh,(zp false [6,33] [46] 0 1 (by decide)),Xnh,Xnh⟩,⟨(R u63 (R Xiw u47 47) 63),Xzd,(R u63 (R Xiw u47 47) 63),(R u63 (R Xiw u47 47) 63)⟩⟩,⟨⟨XeI,Xot,XeI,XeI⟩,⟨(R u49 XhP 49),(zp true [19,59,61] [] 0 0 (by decide)),(R u49 XhP 49),(R u49 XhP 49)⟩,⟨XwO,(zp false [20,53] [46] 0 1 (by decide)),XwO,XwO⟩,(zb 23 2 (by decide))⟩⟩⟩⟩⟩
      exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
