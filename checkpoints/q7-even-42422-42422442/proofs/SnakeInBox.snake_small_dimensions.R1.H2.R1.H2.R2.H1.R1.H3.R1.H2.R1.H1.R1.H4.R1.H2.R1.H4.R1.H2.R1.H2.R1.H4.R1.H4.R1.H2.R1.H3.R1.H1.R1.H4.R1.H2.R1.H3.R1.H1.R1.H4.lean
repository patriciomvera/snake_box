import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 1071947978161750054) (lf 57349)) (node (lf 10847144912192639614982) (lf 9371720687753653223440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 7527136367765052981292) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 7231889363602151653384) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 878304191582781456) (lf 1071971067906097212) (lf 110510650499205)) (node (lf 1400975) (lf 7600815246673852039192) (lf 1400975) (lf 1400975)) (node (lf 100949364644900102929432590) (lf 8855301948771138011194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 936842186350477324) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10805715087) (lf 878304193461829676) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 7084306415907579953182) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 8855446071655795523656) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 8781587005880947834894) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550660251) (lf 1008918479804039244) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 9372026940224896368670) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 950373881590972452) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 140750643003460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3318163) (lf 882798990016872490) (lf 1597587)) (node (lf 57727112241161) (lf 7822284257551779889168) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 8855364991469339918380) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 140746615652360) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 878304192119652376) (lf 8707800055974254477374) (lf 2885787659)) (node (lf 1581229) (lf 9371720692151699734552) (lf 1581229) (lf 1581229)) (node (lf 44535523155985) (lf 954865383637680186) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 936853181466918924) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704458261) (lf 1144021519279570988) (lf 5704458261) (lf 5704458261)) (node (lf 991287) (lf 8855211861385427648542) (lf 991287) (lf 991287)) (node (lf 680007) (lf 1080976068808933452) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 7010564470111323176980) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357582479) (lf 123158389522528) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 8264979106917989695528) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 129756532932668) (lf 778271) (lf 778271)) (node (lf 3457297) (lf 6567806592340562624548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 8781587021274110623786) (lf 13221666949)) (node (lf 10994736881380184383522) (lf 8265069165716397735952) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302231115) (lf 837769594302578742) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 738668406630367244) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 17043571204103) (lf 756694358199435294) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174620817) (lf 7379562404179991855128) (lf 16174620817) (lf 16174620817)) (node (lf 62128917192721) (lf 7822338327135587500096) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 140753863868428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671562903) (lf 927848738104918074) (lf 10671562903) (lf 10671562903)) (node (lf 8120508441) (lf 837756400163045406) (lf 8120508441) (lf 8120508441)) (node (lf 1826967) (lf 1144046255204139120) (lf 1826967) (lf 1826967)) (node (lf 16779215084) (lf 765702107344224292) (lf 16779215084) (lf 16779215084))) (node (node (lf 10805780625) (lf 7822104113566684741648) (lf 10805780625) (lf 10805780625)) (node (lf 1630403) (lf 7600977385056530694184) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 855758700151930888) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162407) (lf 882795691481989156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1153035865762168882) (lf 1122313)) (node (lf 33538124898317) (lf 6862900447727854010392) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344237589254090412032012) (lf 918834387595395126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 747687700647411724) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 1008913529518686238) (lf 10671480967) (lf 10671480967)) (node (lf 4094058533) (lf 918817894920978456) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556881) (lf 9371954901322555981888) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314385) (lf 7674611224670521081870) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307280490633) (lf 1008911880586788928) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 8265060166213724373022) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272277) (lf 17181696012) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1044928582776586282) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 7600878308063751618604) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1044923083607834632) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1153035864822644772) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1153029267886997542) (lf 1106053)) (node (lf 127005875314855) (lf 7822239221555506102288) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 8855301941074556616748) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 801715504489578504) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 918823943845543952) (lf 1071984262045827132) (lf 92919001391241)) (node (lf 1958055) (lf 756688308335345688) (lf 1958055) (lf 1958055)) (node (lf 114912858300559) (lf 8265042167208377647162) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 140748897206284) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 918841537910636588) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322675) (lf 8264898036627138740254) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 1144024264971583560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 801728704534691860) (lf 8121147447) (lf 8121147447))) (node (node (lf 10738679956) (lf 1144026468625399884) (lf 10738679956) (lf 10738679956)) (node (lf 140200686117051) (lf 7084324435803647606824) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056403) (lf 950352991003951142) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 140751448309840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1071950177185005610) (lf 1409359877)) (node (lf 7046766601) (lf 9371810759746200797200) (lf 7046766601) (lf 7046766601)) (node (lf 114912455598217) (lf 954857687056285740) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 8560172030501967134728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 878307490654584856) (lf 1153035866970128452) (lf 11476885643)) (node (lf 1384593) (lf 7600878297068635340824) (lf 1384593) (lf 1384593)) (node (lf 62128917192783) (lf 9371954898024021098554) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 140750239547404) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408787) (lf 878307492667850806) (lf 14295408787) (lf 14295408787)) (node (lf 3691323417) (lf 7084369466302363254814) (lf 3691323417) (lf 3691323417)) (node (lf 974871) (lf 8855446074954330406990) (lf 974871) (lf 974871)) (node (lf 2056379) (lf 855765297222090772) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140627843104910) (lf 1144046257687216240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 7527136365566029725736) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 17181597756) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 8560054952304818077732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1153051258388316202) (lf 1006706695)) (node (lf 12550774955) (lf 8855391997673941401616) (lf 12550774955) (lf 12550774955)) (node (lf 15772278987) (lf 7600923349557583544374) (lf 15772278987) (lf 15772278987)) (node (lf 1080992018976014504) (lf 936826793187459084) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9961376916589078724614) (lf 819744752982736926) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959873587) (lf 8265006119719660945432) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595533) (lf 9371864829330008408128) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 936836692953399310) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 102265521111098) (lf 12282159251) (lf 12282159251)) (node (lf 67624193466427) (lf 7600923336363444011038) (lf 67624193466427) (lf 67624193466427)) (node (lf 9076798002143725928598) (lf 140751649439752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902529118) (lf 1044925284241702948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100813457) (lf 9371630615761105649680) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 8265096200508301541416) (lf 55530505183301) (lf 55530505183301)) (node (lf 106994141370981130044981282) (lf 140746615259144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1071946878650122276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 1044939574134423612) (lf 40134926082057)) (node (lf 59927477723173) (lf 7600770210677578252312) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 954863184614424630) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144652) (lf 855774093314916364) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7600770206283894702214) (lf 1144003926154002462) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852154917) (lf 9371873814539030609944) (lf 7852154917) (lf 7852154917)) (node (lf 132505178546321) (lf 7600977402648716738632) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 882783596854083598) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972861642219094152) (lf 105564055994432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 8265069173412979130398) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 122605076447246) (lf 15101272217) (lf 15101272217)) (node (lf 141304358904033) (lf 855781796473192498) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274378863047984037892) (lf 8264898028930557345808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 819749698234925100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 738665109706276872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1153049058962374692) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1153035864956862502) (lf 1597573)) (node (lf 127005875298439) (lf 7379535378184181071888) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874249) (lf 8855337969871575646252) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1153019370268934152) (lf 7047274535) (lf 7047274535))) (node (node (lf 6198790635083801870468) (lf 107212048367632) (lf 1099008059235991612) (lf 6198790635083801870468)) (node (lf 12819194023) (lf 7084324427007554584600) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 7822338323837052616762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 104457765879820) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 6715389548831227346974) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 9371873843126332932172) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 6567779561946705330196) (lf 16577880247) (lf 16577880247))) (node (node (lf 1310868) (lf 113260637388878) (lf 1310868) (lf 1310868)) (node (lf 12953575583) (lf 9371720700947792756776) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 116009885728810) (lf 2056347) (lf 2056347)) (node (lf 3293453) (lf 140753461575790) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 8560145027595900534826) (lf 2483134469)) (node (lf 15637749927) (lf 8855337954478412857360) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035209) (lf 9371954890327439704108) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 8707800026287440527368) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217707533) (lf 927831143637172248) (lf 8781695128555888640080) (lf 42334217707533)) (node (lf 1974417) (lf 819738703118647320) (lf 1974417) (lf 1974417)) (node (lf 62127843418185) (lf 7527172407557188288576) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 1062963868517138444) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 532505) (lf 819742001653530654) (lf 532505) (lf 532505)) (node (lf 1777863) (lf 8855446078252865290324) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 1062930883168141332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805829777) (lf 5829855753602429288464) (lf 10805829777) (lf 10805829777)) (node (lf 12953575585) (lf 8855301938875533361192) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348696) (lf 1004417078864248894) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 801730897652367396) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1044932977064640562) (lf 10134560903)) (node (lf 129205167038635) (lf 1008885489422041104) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 864791192066850870) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 936830091722391564) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431691) (lf 864780749256523806) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089973376620322978) (lf 7527172385566955733016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858284177) (lf 927847084408291392) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074449) (lf 6272631653468280750094) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 900825489529700416) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 864777997927317534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 14160461836) (lf 8120901717) (lf 8120901717)) (node (lf 115457101795695841518534718) (lf 91270203015206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454617) (lf 7379409277394614468624) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 9371954888128416448552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 7674485120582419595272) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 8707718976887310499876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 936856480001851452) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 711652312061558808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129756332400842) (lf 1080963974181027894) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507057873101) (lf 1062939679260966924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 878307491728326696) (lf 44531361898505) (lf 44531361898505)) (node (lf 958525) (lf 9371900836136794882072) (lf 958525) (lf 958525)) (node (lf 8855378520966094717072) (lf 918844283200045128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880243) (lf 1098956382189092878) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595987) (lf 918844288233209928) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244511) (lf 8265096195010743402526) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 950352989795991572) (lf 761883) (lf 761883)) (node (lf 141303419248833) (lf 114359947362364) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1026915284316102818) (lf 6715389541134645952528) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172895966150788) (lf 7527109346167288709164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1153052357497307172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 8560090984400371990570) (lf 1597575)) (node (lf 22542605918217) (lf 9371783738148436525072) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 8855355984270085161004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 1044909887320457224) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 774708756306296856) (lf 140753863868476) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 7822194189957278826520) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 8265069188806141919290) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182222) (lf 129749620326412) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 7527046288075924013086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9371900864724097204300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1144050111280365750) (lf 9002749779680795328532) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960982613777399822) (lf 116559172272212) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 819747499211669544) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 1062965521945559082) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 8560172049193664806954) (lf 10000343173)) (node (lf 15637749897) (lf 7822338300747308433424) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 7084387493895012302902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 8781695088973470040072) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887797121270329483274) (lf 1080971123154092056) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174817453) (lf 7600896311467144855576) (lf 16174817453) (lf 16174817453)) (node (lf 62127843418129) (lf 8855337980866691924032) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946281) (lf 1062977062656868364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 3691192343) (lf 3691192343)) (node (lf 991257) (lf 7527109338470707314718) (lf 991257) (lf 991257)) (node (lf 2023635) (lf 1144030862041350228) (lf 2023635) (lf 2023635)) (node (lf 17248985325) (lf 1153049057888632852) (lf 17248985325) (lf 17248985325))) (node (node (lf 106113677910169) (lf 7084234350616960499728) (lf 106113677910169) (lf 106113677910169)) (node (lf 140750441922720) (lf 7600959370658021179432) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345441441) (lf 1062965524495695952) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 8781451909986754379812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 140749434224690) (lf 11208351879)) (node (lf 1417261) (lf 1143993478646005776) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7600977392753112088630) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 114359947362316) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892722831) (lf 918841536971112478) (lf 13892722831) (lf 13892722831)) (node (lf 499763) (lf 7600977376260437671960) (lf 499763) (lf 499763)) (node (lf 123709085556937) (lf 954868682172563520) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 747675607495917582) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520954929301) (lf 927847087293972544) (lf 88520954929301) (lf 88520954929301)) (node (lf 855786745484361882) (lf 900806794946347038) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 116012436029452) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 801734202898137130) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 6863008545114027376684) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 738678308946083848) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8560226089090658467876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 734173610343907344) (lf 1098986069003108412) (lf 92919001325703)) (node (lf 15906218149) (lf 6862945483724127797272) (lf 15906218149) (lf 15906218149)) (node (lf 61028331806735) (lf 7527136375461634375738) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 936839987327189004) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023080250834952) (lf 107213658980392) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4093943829) (lf 9372026936926361485336) (lf 4093943829) (lf 4093943829)) (node (lf 696403) (lf 9371873840927309676616) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 1153025967741452302) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 109962102505544) (lf 1269899) (lf 1269899)) (node (lf 69823350956063) (lf 8855446048566051340318) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 17181179987) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 17181179964) (lf 3195139) (lf 3195139))) (node (node (lf 10846928731713944436742) (lf 7600833256674315042832) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302181895) (lf 8855274919476792344620) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 747672308961034248) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 855775192826740774) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 1098969576328626214) (lf 90117)) (node (lf 12282306727) (lf 6863008529720864587792) (lf 12282306727) (lf 12282306727)) (node (lf 13893165191) (lf 7600923344060025405484) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 7674611221371986198536) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 864780748316999696) (lf 1098992666072973372) (lf 92919001325701)) (node (lf 1958059) (lf 7822176175558769311768) (lf 1958059) (lf 1958059)) (node (lf 100949364644899552838074382) (lf 864793391090106426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 1044928579017981964) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 864785697394393132) (lf 14026940559) (lf 14026940559)) (node (lf 3691405351) (lf 7379454321087469649950) (lf 3691405351) (lf 3691405351)) (node (lf 1744981) (lf 1008916275747618888) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 8781695092272004923406) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627475) (lf 1080976073842098252) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 1144001175227400222) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 1004417077119418404) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 1044949473497514064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 936842186350624810) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 8265006115321614434320) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 927836089292013612) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 7674701293364533772296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 864774695634100248) (lf 8781587032269226901566) (lf 2885804043)) (node (lf 1417361) (lf 6863008534118911098904) (lf 1417361) (lf 1417361)) (node (lf 53331750412361) (lf 9371900854828492554298) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 1044939574134423564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704425477) (lf 837769597188259894) (lf 5704425477) (lf 5704425477)) (node (lf 4362526761) (lf 774706005379743774) (lf 4362526761) (lf 4362526761)) (node (lf 778263) (lf 1144026463994839116) (lf 778263) (lf 778263)) (node (lf 2089211) (lf 7674647256766074994708) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282383) (lf 1144037463741677664) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292319) (lf 837761897721184296) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 129757338239036) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 765702100633337892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 1153035865225297962) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 8855364976076177129488) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893214411) (lf 9371783759039157452854) (lf 13893214411) (lf 13893214411)) (node (lf 8855486620552901755048) (lf 765690004797243404) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 878294296917508126) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174817425) (lf 7527136356769936703512) (lf 16174817425) (lf 16174817425)) (node (lf 101553901283135817486237712) (lf 8265060184905422045248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662171728) (lf 7674512145478718750734) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10268893319) (lf 954870335869190202) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 950352988990685192) (lf 2023623) (lf 2023623)) (node (lf 17181868268) (lf 801730904363253796) (lf 17181868268) (lf 17181868268))) (node (node (lf 12953329817) (lf 8264825971336519286800) (lf 12953329817) (lf 12953329817)) (node (lf 1663171) (lf 8265060171711282511912) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 882780298318807048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211559) (lf 936838887815741476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 1153055656971763762) (lf 22541666230281)) (node (lf 59927477723179) (lf 7084261376612771282968) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 8265069186607118663734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 765702099425329164) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 1080971123556745246) (lf 113810124955783) (lf 113810124955783)) (node (lf 4094058517) (lf 9371864807339775852568) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579089) (lf 1080969471739166784) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248952553) (lf 801718803024461838) (lf 17248952553) (lf 17248952553))) (node (node (lf 720660063086346376) (lf 1008913531800387648) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 8855355976573503766558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 122606285078542) (lf 14564368585) (lf 14564368585)) (node (lf 17249067249) (lf 1062942981286101034) (lf 17249067249) (lf 17249067249))) (node (node (lf 1466531) (lf 7379454313390888255504) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7822239236948668891180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 140748226887688) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 8707908128071660404772) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 8560226090190170095654) (lf 1138821)) (node (lf 12282290311) (lf 8855256889685120040976) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 864785694508711980) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7674647250169005228040) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 1008913528579162128) (lf 1099005860212703292) (lf 110511187435657)) (node (lf 1564815) (lf 9371702677753190219800) (lf 1564815) (lf 1564815)) (node (lf 131405666967695) (lf 8855337977568157040698) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 97860561813516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14027071633) (lf 927836092177694764) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 8855193846986918133790) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 8265069198701746569292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800691) (lf 87970862825492) (lf 8523800691) (lf 8523800691))) (node (node (lf 10738679956) (lf 954876383787122766) (lf 10738679956) (lf 10738679956)) (node (lf 12953575607) (lf 7822194198753371848744) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 116009617293350) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 1071984265401319528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1098971775351881770) (lf 2483101701)) (node (lf 11342766245) (lf 7527172381168909221904) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906181) (lf 9371900847131911159852) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 8707745983091911983112) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 900827138058944536) (lf 1153049061109858372) (lf 13624500363)) (node (lf 1974441) (lf 7822239225953552613400) (lf 1974441) (lf 1974441)) (node (lf 53331750412305) (lf 1080966173204283450) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 936856480001851404) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268876933) (lf 927848737836482614) (lf 10268876933) (lf 10268876933)) (node (lf 8120623145) (lf 7822239229252087496734) (lf 8120623145) (lf 8120623145)) (node (lf 103367511432038938879508502) (lf 1008919574282502222) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 882786895388966932) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751548574) (lf 7600923341861002149928) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843297) (lf 17181696060) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 8707628904894762926116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 855781789896507442) (lf 2617319431)) (node (lf 11611234443) (lf 954842293893496848) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 7822284278442500816950) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 1062927584632881164) (lf 1925227) (lf 1925227))) (node (node (lf 9961593089371192508422) (lf 878301993499017246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816619585683) (lf 8855301930079440338968) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858316945) (lf 7822347334334842257472) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107217) (lf 1044923084010487822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 107214866939962) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 7822284265248361283614) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 116009482878988) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1062939682751217700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15101075617) (lf 6346391609265000529936) (lf 15101075617) (lf 15101075617)) (node (lf 42336097181701) (lf 954855488033030184) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 639585917903945736) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 1098968476816998436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 1062953972912341052) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 8855446061760190873654) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 882795691481792524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187857) (lf 1144021518340046878) (lf 1187857) (lf 1187857)) (node (lf 7852154901) (lf 8265096191712208519192) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353681) (lf 7822338331533634011208) (lf 132506252353681) (lf 132506252353681)) (node (lf 1990771) (lf 936826793187835918) (lf 1990771) (lf 1990771))) (node (node (lf 972865490711134344) (lf 107215269593152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575917) (lf 8855364983772758523934) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 1004407180038225934) (lf 14564270233) (lf 14564270233)) (node (lf 17248952545) (lf 1098976176351641650) (lf 17248952545) (lf 17248952545))) (node (node (lf 95119098552453) (lf 8855193839290336739344) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 9371765739143089799212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 7231862342004387381256) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 8781713118765142343716) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 8707908129171172032550) (lf 1138823)) (node (lf 8486322021408760414342) (lf 7822257235954015617040) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 900814491527741484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 855758700152324104) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 1144021517400522768) (lf 140753326932028) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 7379472332187444281368) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 8265060181606887161914) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 107756703416332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 6862963501421172195358) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098997070630109380) (lf 8265096220299510841420) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 738671706776043540) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 113262784872526) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7084369471799921393704) (lf 17114341567) (lf 17114341567)) (node (lf 1126021966727823514) (lf 122606955495466) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3326221) (lf 140753864228980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 8707718980185845383210) (lf 4630618117)) (node (lf 11342749833) (lf 900799098364952592) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443769540) (lf 1080958476622889004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 9002947931467330224136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 927848735823216664) (lf 1153049061915164752) (lf 9887652990688889487364)) (node (lf 12953428137) (lf 7084387477402337886232) (lf 12953428137) (lf 12953428137)) (node (lf 44535388905489) (lf 7600959383852160712768) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718415) (lf 1071971067906097164) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 100066497855542) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991297) (lf 9371765731446508404766) (lf 991297) (lf 991297)) (node (lf 2023641) (lf 1008922872817385556) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 1098959680723976212) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329823) (lf 6198790635077291409424) (lf 12953329823) (lf 12953329823)) (node (lf 17248559295) (lf 864783495485456424) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 950373883738456132) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 7010564478907416199204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 1062947375842558002) (lf 11208302727)) (node (lf 12550758539) (lf 9371954874934276915216) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 9371810780636921724982) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 90170691190796) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 878307491057238046) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177395601554) (lf 7600959361861928157208) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353743) (lf 9371873836529263165504) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194345) (lf 738668408241160206) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910025) (lf 900827140743299136) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276715) (lf 9371810767442782191646) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 14965768204) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985975) (lf 936839992696242214) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 123708011454609) (lf 7526983229984559317008) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 1080956277599633448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1152999579059339272) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 7674728330355460833316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 1044942872669356092) (lf 84122371432583)) (node (lf 11611234469) (lf 9371657641756916432920) (lf 11611234469) (lf 11611234469)) (node (lf 129756131049668) (lf 9372026953419035902006) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906726093) (lf 1071946878649925644) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361882121) (lf 900827139132686376) (lf 44531361882121) (lf 44531361882121)) (node (lf 303125) (lf 1008889887468552216) (lf 303125) (lf 303125)) (node (lf 8855446076609906966672) (lf 8265069196502723313736) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846315699) (lf 140747018305550) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 954873085252239432) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 8855392005370522796062) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 14161281084) (lf 680011) (lf 680011)) (node (lf 1157564758318907584) (lf 127554087092284) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8412490009117514285188) (lf 6862963493724590800912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 7600896322462261133356) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8781388844198808289288) (lf 7315693637) (lf 7315693637)) (node (lf 3375433) (lf 1153055656032239652) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8707664936990316838954) (lf 1204363)) (node (lf 57727112241189) (lf 7379562399781945344016) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 918828890037256236) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1062924286098374664) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 878296495538143256) (lf 7674728344649111994430) (lf 7379454317793767399556)) (node (lf 16040583311) (lf 8264916047727113371672) (lf 16040583311) (lf 16040583311)) (node (lf 44535523156041) (lf 8855364999165921312826) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 130849266171916) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 94568939716652) (lf 1220629) (lf 1220629)) (node (lf 532535) (lf 7600833264370896437278) (lf 532535) (lf 532535)) (node (lf 729159) (lf 8855446073854818779212) (lf 729159) (lf 729159)) (node (lf 8121131113) (lf 1153011674492731412) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777367054) (lf 116561319755860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 7084387486198430908456) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 1098994318964588586) (lf 794719) (lf 794719)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 1153029268155433002) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8265060158517142978576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 7822257256844736544822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 1153049057083326472) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270128132100) (lf 89620399194136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174653585) (lf 8264979098121896673304) (lf 16174653585) (lf 16174653585)) (node (lf 62128917192777) (lf 900825486644019264) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 140753058463756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080563207) (lf 878307492936286266) (lf 2080563207) (lf 2080563207)) (node (lf 4362412057) (lf 7822257243650597011486) (lf 4362412057) (lf 4362412057)) (node (lf 1728663) (lf 1080987063925211232) (lf 1728663) (lf 1728663)) (node (lf 140754267570412) (lf 1153051256911921172) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 123705863954585) (lf 7379382255796850196496) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 8855337967672552390696) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 140753462091886) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 8560145031993947045938) (lf 13355835527)) (node (lf 33538124898341) (lf 6198817661073102192664) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 7822338321638029361206) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 127554087092236) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 927848736225869854) (lf 10671480971) (lf 10671480971)) (node (lf 417829) (lf 7822338305145354944536) (lf 417829) (lf 417829)) (node (lf 132505178579145) (lf 9371900858127027437632) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 7010510423617259749390) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88520954929289) (lf 927848738507571264) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078634) (lf 9371846796239801221150) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901705) (lf 122609505796108) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 93469226270762) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 352291) (lf 711647914015047696) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 7084369473998944649260) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 747685508200841224) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 8707800041680603316260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187370119) (lf 878288798419763216) (lf 140750642249788) (lf 110511187370119)) (node (lf 129753983303844) (lf 7084306412609045069848) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929465414) (lf 7600923351756606799930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 801734195516096524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88520417992841) (lf 819749701120606252) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852236837) (lf 1143997876692516888) (lf 7852236837) (lf 7852236837)) (node (lf 1745107) (lf 8265096218100487585864) (lf 1745107) (lf 1745107)) (node (lf 7852679253) (lf 7674728318260832927758) (lf 7852679253) (lf 7852679253))) (node (node (lf 1532059) (lf 109964249989192) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 1008893186003435550) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 950352990869733412) (lf 614427) (lf 614427)) (node (lf 3252619) (lf 936853186835775550) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912192706764834) (lf 7822194185559232315408) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893181639) (lf 837764096744439852) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 882796790993616934) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 140748628918310) (lf 90119)) (node (lf 11342766215) (lf 7084369458605781860368) (lf 11342766215) (lf 11342766215)) (node (lf 15503777927) (lf 7822284272944942678060) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 878307490117713936) (lf 140751447654460) (lf 110511187370117)) (node (lf 1564839) (lf 8264898033328603856920) (lf 1564839) (lf 1564839)) (node (lf 114912858300615) (lf 9371810782835944980538) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 1062942977795899404) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 878307491996762156) (lf 10805715081) (lf 10805715081)) (node (lf 4228309031) (lf 7527028273677414498334) (lf 4228309031) (lf 4228309031)) (node (lf 64327135043605) (lf 1080973869785677896) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1153049057485979662) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 112161125761100) (lf 12550627467) (lf 12550627467)) (node (lf 12953575611) (lf 6715389554328785485864) (lf 12953575611) (lf 12953575611)) (node (lf 1826971) (lf 1062972118612672548) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 1062963872007028816) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1044928579018129450) (lf 1089541)) (node (lf 7046766629) (lf 8855301925681393827856) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013061) (lf 8265096202707324796972) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 1153025967338799112) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 864780748853870616) (lf 1153035866567475262) (lf 10403045515)) (node (lf 1974445) (lf 7084369463003828371480) (lf 1974445) (lf 1974445)) (node (lf 62127843434569) (lf 8855446063959214129210) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 1062953972912341004) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876947) (lf 878304194132918326) (lf 10268876947) (lf 10268876947)) (node (lf 4362526745) (lf 9371720695450234617886) (lf 4362526745) (lf 4362526745)) (node (lf 974919) (lf 954876378753957966) (lf 974919) (lf 974919)) (node (lf 2056435) (lf 9002812830075578630164) (lf 2056435) (lf 2056435))) (node (node (lf 8191075032088930599054) (lf 131952335061104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 9371783751342576058408) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 130856044576828) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 7010528450110397169700) (lf 3375385) (lf 3375385)))) (node (node (node (lf 882795696851320965) (lf 3309933) (lf 8707908131370195288106) (lf 882795696851320965)) (node (lf 90068884532266470469812234) (lf 927820696129224720) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 78069352218636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789794827) (lf 774708756708950046) (lf 43432789794827) (lf 43432789794827)) (node (lf 1080969475229286544) (lf 7600923333064909127704) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 114912858317001) (lf 8855355995265201438784) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662138960) (lf 801728704132038670) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 7379562407478526738462) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 116007604027400) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 90170691387428) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 8855121781696298680336) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 918826691014000680) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 936823494652559368) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227943) (lf 1044925280483246116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 882809985133166652) (lf 40133852274697)) (node (lf 59926403964941) (lf 7379409281792660979736) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 927841586850152502) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 801730896981164044) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 89620801847326) (lf 13892706439) (lf 13892706439)) (node (lf 7852236851) (lf 8855364980474223640600) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353737) (lf 9372026958916594040896) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 7674647253467540111374) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969714099905612644488) (lf 1080969474624847936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575931) (lf 918821193455861790) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 950352989393338382) (lf 14564368537) (lf 14564368537)) (node (lf 17249067233) (lf 140748898172970) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351717) (lf 7600815242275805528080) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 8781695104366632828964) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 8707800042780114944038) (lf 1204357)) (node (lf 15503646887) (lf 819734305072136208) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 9371810775139363586092) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 8560090965708674318344) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 1080971122617221136) (lf 140753058463804) (lf 110512261177481)) (node (lf 1958079) (lf 6715389545532692463640) (lf 1958079) (lf 1958079)) (node (lf 131405532717199) (lf 900822188109135930) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 936846584397053964) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 927848737165393964) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802505322663) (lf 756691606870229022) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 8855365009061525962828) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1098966279941685268) (lf 8523800631) (lf 8523800631))) (node (node (lf 1310874) (lf 1008919577168183374) (lf 1310874) (lf 1310874)) (node (lf 106115691372703) (lf 8264916056523206393896) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056395) (lf 122606687060006) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 140753058922600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 140748897353770) (lf 4630585349)) (node (lf 92919941079177) (lf 7822320286348798918672) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 8855446056262632734764) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 1153029265873731592) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 909820593553129611) (lf 918823944382414872) (lf 1153052359644790852) (lf 909820593553129611)) (node (lf 1581201) (lf 8264961083723387158552) (lf 1581201) (lf 1581201)) (node (lf 62127843434513) (lf 9372026955618059157562) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773452495) (lf 140750642249740) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295441557) (lf 1008913531129298998) (lf 14295441557) (lf 14295441557)) (node (lf 8120623129) (lf 8264961087021922041886) (lf 8120623129) (lf 8120623129)) (node (lf 1777875) (lf 1080977168320561230) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 936830091722719252) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 139648916504696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 7822284270745919422504) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 936853181668393022) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 8781415881189735350308) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 882803388063383602) (lf 2617368583)) (node (lf 15772000427) (lf 9371900831738748370960) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1071934784021839884) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 837759151492251678) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213631667) (lf 864774699392434200) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 8265069192104676802624) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194349) (lf 1098966279539032078) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282224791) (lf 1144016570873266234) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232299) (lf 8265006123018195828766) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 122606552645644) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544365527102) (lf 1098968479770247204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677861009) (lf 6862900443329807499280) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 8855446054063609479208) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 7010402333927667777544) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 140748494700580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 1098982770468175932) (lf 79791760533807327459983364)) (node (lf 59927477723149) (lf 8264852997332330070040) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697860) (lf 1008906380142968886) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429720636300764741676) (lf 936838887815544844) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 837761900606865448) (lf 9346855575561) (lf 9346855575561)) (node (lf 499749) (lf 8855392002071987912728) (lf 499749) (lf 499749)) (node (lf 8855446076609906966728) (lf 8265060189303468556360) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577896691) (lf 1044913185855340558) (lf 16577896691) (lf 16577896691))) (node (node (lf 972865490711117960) (lf 1144019869408149568) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 927828392710619166) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 1071979316391034894) (lf 761931) (lf 761931)) (node (lf 17248952513) (lf 104464342564924) (lf 17248952513) (lf 17248952513))) (node (node (lf 125905692598437) (lf 756683910288834576) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 7084387488397454164012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 9003074047650059616292) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 8781695105466144456742) (lf 1204359)) (node (lf 1384489) (lf 8855274904083629555728) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 9371846803936382615596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 882780298319200264) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 1099009158747635772) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 7527046284777389129752) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 918836586618650682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 114354578489356) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 7084324430306089467934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 972894631594852500) (lf 8855392030659290234956) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 7010501419716539875348) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960965571011592206) (lf 1144027568137027662) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 8264961092519480180776) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 950367284923760682) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 6272640672762163413028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 1153025969620500522) (lf 4630683653)) (node (lf 15637749925) (lf 9371846788543219826704) (lf 15637749925) (lf 15637749925)) (node (lf 7969930299079227113608) (lf 9372026947921477763116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 1153035862943596552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 1008913529116033048) (lf 1153052360450097232) (lf 9887797105876965343236)) (node (lf 11611218065) (lf 7379535382582227583000) (lf 11611218065) (lf 11611218065)) (node (lf 62128917192781) (lf 7822320312737077985344) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 1098992666072973324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 107214598504502) (lf 1237015) (lf 1237015)) (node (lf 335897) (lf 7084387480700872769566) (lf 335897) (lf 335897)) (node (lf 1777815) (lf 1080980466855444564) (lf 1777815) (lf 1777815)) (node (lf 17249034477) (lf 140747420958740) (lf 17249034477) (lf 17249034477))) (node (node (lf 15100813471) (lf 6346364587667236257808) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 9371810772940340330536) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457315920) (lf 1062965523690389572) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522847) (lf 7674647265562168016932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1071954575231516722) (lf 13355786375)) (node (lf 15772115115) (lf 1080943083460100112) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162629) (lf 8855337975369133785142) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 93469226123276) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431687) (lf 900809546275553310) (lf 113809185431687) (lf 113809185431687)) (node (lf 1089973376418857106) (lf 8855337958876459368472) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 8265096213702441074752) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248952559) (lf 7674584203072756809742) (lf 17248952559) (lf 17248952559))) (node (node (lf 1677893641) (lf 918839888039215168) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 7822320294045380313118) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 122608297689100) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985967) (lf 1044926383753330726) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8265006124671624741008) (lf 7822131135164449013776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115943859833552900) (lf 9372026945722454507560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 666607515668217864) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 8560172045895129923620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 13087211555) (lf 1062957271447273532) (lf 92918464454791)) (node (lf 15906218155) (lf 6346436649659320827928) (lf 15906218155) (lf 15906218155)) (node (lf 129756332400836) (lf 1144014369366933558) (lf 129756332400836) (lf 129756332400836)) (node (lf 15906726061) (lf 140748494503948) (lf 15906726061) (lf 15906726061))) (node (node (lf 1225023080250851340) (lf 1008913530189774888) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 958501) (lf 9371954879332323426328) (lf 958501) (lf 958501)) (node (lf 8855446076609906933904) (lf 8855365006862502707272) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 7674701296663068655630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 954849990474891294) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 116012436684880) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 129753110380604) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 7084324422609508073488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302198343) (lf 7822257251347178405932) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 9002749773083725561864) (lf 7315693605) (lf 7315693605)) (node (lf 3408201) (lf 765703200144965670) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1153019372550635562) (lf 1335435)) (node (lf 2751782921) (lf 7527136352371890192400) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 9371864818334892130348) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1071931485487333384) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1153029269497610302) (lf 1138699)) (node (lf 1071961176328683662) (lf 8855211858086892765208) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 927843785873408058) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 134148203708428) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074131) (lf 107213927415852) (lf 46730922074131) (lf 46730922074131)) (node (lf 450601) (lf 7822194193255813709854) (lf 450601) (lf 450601)) (node (lf 974937) (lf 1008918474770874444) (lf 974937) (lf 974937)) (node (lf 13872496543863466164312) (lf 765693304540315668) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86441664369572064459407374) (lf 1080987068958376032) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 7379535391378320605224) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 116012436029500) (lf 778319) (lf 778319)) (node (lf 3326223) (lf 8707610890496253411364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 8560226092389193351210) (lf 13221568645)) (node (lf 1400875) (lf 8855355968876922372112) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 8264979114614571089974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 1153051256106614792) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797121270329483268) (lf 107212585238552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953395345) (lf 8855274908481676066840) (lf 12953395345) (lf 12953395345)) (node (lf 53331750363153) (lf 9371846814931498893376) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913489) (lf 1071986461069115404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 3691241495) (lf 3691241495)) (node (lf 8120705065) (lf 8264979101420431556638) (lf 8120705065) (lf 8120705065)) (node (lf 1827015) (lf 9372026976508780085344) (lf 1827015) (lf 1827015)) (node (lf 17181917428) (lf 1153052356423565332) (lf 17181917428) (lf 17181917428))) (node (node (lf 123705863954577) (lf 7526956208386795044880) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 900812292504485928) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 738665108095467528) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309861) (lf 1153019372147982372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 8707718984583891894322) (lf 13356032135)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 129753110380556) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 954870333990141982) (lf 113810124955787) (lf 113810124955787)) (node (lf 417813) (lf 8265060162915189489688) (lf 417813) (lf 417813)) (node (lf 114912724066449) (lf 8855446067257749012544) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248952557) (lf 7674593210272011567118) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520954912905) (lf 954868685058244672) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 7600977379558972555294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 129756532932620) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 855777398426681386) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 9371657637358869921808) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 7379517379178834346028) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 87970057519112) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8781587017975575740452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 774708755769425936) (lf 1044949469739221052) (lf 110512261111943)) (node (lf 1400999) (lf 7379454317788934766616) (lf 1400999) (lf 1400999)) (node (lf 100948774286038799349235726) (lf 7822284280641524072506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177933) (lf 93462515236876) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956873) (lf 878301994438541356) (lf 9731956873) (lf 9731956873)) (node (lf 7852236821) (lf 6346436652957855711262) (lf 7852236821) (lf 7852236821)) (node (lf 1728707) (lf 954873080219074632) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 8560226076996030562318) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579283) (lf 1144024269602144328) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 9371954882630858309662) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 116009483075620) (lf 1007643) (lf 1007643)) (node (lf 3293443) (lf 140750240350270) (lf 3293443) (lf 3293443))) (node (node (lf 10847144904496058220550) (lf 8855211853688846254096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 9371783753541599313964) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 1044926379994873894) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 7674701309857208188966) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 7600878292670588829712) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 8265006130714777223212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 1153014972222357512) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 900827137522073616) (lf 1062977062656868412) (lf 110512261111941)) (node (lf 1368207) (lf 8855193843688383250456) (lf 1368207) (lf 1368207)) (node (lf 131405666967755) (lf 7600959380553625829434) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 1071950177184858124) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114909770817673) (lf 918828892922937388) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638307680295) (lf 7600815249972386922526) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 9372026963314640552008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 738678309751390228) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 112163273244748) (lf 10805797013) (lf 10805797013)) (node (lf 106115691405471) (lf 6862963506918730334248) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728715) (lf 140752454975524) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 1071971071261786192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3440993) (lf 1062942977796046890) (lf 872488965)) (node (lf 57727112224777) (lf 864770301345923088) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8855392013067104190508) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 7674728314962298044424) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 864774695835664408) (lf 8707800059272789360708) (lf 13624270987)) (node (lf 1581225) (lf 7527091320773662916632) (lf 1581225) (lf 1581225)) (node (lf 44535523123217) (lf 1008908579166224442) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194319) (lf 1071961172301299724) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108257235091) (lf 864791194952532022) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705079) (lf 6863008537417445982238) (lf 8120705079) (lf 8120705079)) (node (lf 581655) (lf 9371900865823608832078) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 1153019371074240532) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104918) (lf 131954482544752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 7379562412976084877352) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 130856849883196) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 7674611236765148987428) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1153049059365027882) (lf 1105927)) (node (lf 10994736881380117200906) (lf 8265096187314162008080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110232232) (lf 855761998686830604) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43432789794823) (lf 878296495940796446) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 918839885153534016) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792527921232) (lf 87970460172302) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 7527136360068471586846) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 122604673794056) (lf 2023575) (lf 2023575)) (node (lf 69827243729007) (lf 936838893184614436) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12953329809) (lf 684626316250775568) (lf 12953329809) (lf 12953329809)) (node (lf 46734412161093) (lf 8265069178910537269288) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1062924286097981448) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 1062939679261163556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 936853181466918972) (lf 40134926016521)) (node (lf 33538124849165) (lf 7526983234382605828120) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 8855392018564662329398) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 90163980304396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892837519) (lf 107212987891742) (lf 13892837519) (lf 13892837519)) (node (lf 3422855189) (lf 927825094175735832) (lf 3422855189) (lf 3422855189)) (node (lf 123709085524113) (lf 1144019866925072448) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952529) (lf 1153019370671587342) (lf 17248952529) (lf 17248952529))) (node (node (lf 972865490711134356) (lf 1080971125838446656) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738222026797) (lf 9371864810638310735902) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 116008006680590) (lf 15101272265) (lf 15101272265)) (node (lf 17249067201) (lf 97867272781874) (lf 17249067201) (lf 17249067201))) (node (node (lf 3020234789) (lf 7822176171160722800656) (lf 3020234789) (lf 3020234789)) (node (lf 125907840311429) (lf 8855256905078282829868) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 6567779555349635563528) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8781587019075087368230) (lf 1335429)) (node (lf 15503515783) (lf 7084387473004291375120) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 7822320301741961707564) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 9002812823478508863496) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261243017) (lf 89619862323216) (lf 1071986461069115452) (lf 110512261243017)) (node (lf 1958031) (lf 6862963498122637312024) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125297862) (lf 7600977394952135344186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 140749434142732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 9371702681051725103134) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 927853681478058060) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 6272631656766815633428) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261716) (lf 1008919579315667022) (lf 1261716) (lf 1261716)) (node (lf 140200686117047) (lf 774711502937882664) (lf 140200686117047) (lf 140200686117047)) (node (lf 1663131) (lf 950357389318963242) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 140753327358060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 7674701312056231444522) (lf 1409392645)) (node (lf 11342766217) (lf 8265042144118633463824) (lf 11342766217) (lf 11342766217)) (node (lf 119311039013001) (lf 1008900882584829996) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 8560226073697495678984) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 24740152582155) (lf 918841536568459288) (lf 8707908152260916215888) (lf 24740152582155)) (node (lf 1974465) (lf 8855256894083166552088) (lf 1974465) (lf 1974465)) (node (lf 53331750395977) (lf 1144016568390189114) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 1044949469739221004) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235077) (lf 1080963977066709046) (lf 117108257235077) (lf 117108257235077)) (node (lf 532521) (lf 8855256897381701435422) (lf 532521) (lf 532521)) (node (lf 1827033) (lf 1144027563506466894) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 1044916484390223892) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805829785) (lf 139651063988344) (lf 10805829785) (lf 10805829785)) (node (lf 175926223028284) (lf 8265006128515753967656) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 950373883335802942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440927) (lf 1153014974101405732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 936846584397135922) (lf 9597689991)) (node (lf 102815948431499) (lf 8855446040869469945872) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 8855301946572114755638) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 81367887151116) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 878304192522305566) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 9371810764144247308312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595529) (lf 8855365002464456196160) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 140748226936846) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 1144021520219095098) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 8855301933377975222302) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 116009885581324) (lf 5973385289) (lf 5973385289)) (node (lf 14093884494345342271550) (lf 140748495519780) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123705863905425) (lf 7084261372214724771856) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926090784102505085681668) (lf 1008898683561574440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 7231763262812585050120) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 7674701308757696561188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 140750239547452) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 8855148807692109463576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114362968260804) (lf 9371954895824997842998) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175177963) (lf 1044925280483049484) (lf 16175177963) (lf 16175177963))) (node (node (lf 44531361898509) (lf 864783498371137576) (lf 44531361898509) (lf 44531361898509)) (node (lf 499733) (lf 954846691940007960) (lf 499733) (lf 499733)) (node (lf 8265082710607389065360) (lf 8855355999663247949896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443662515) (lf 1062927584633257998) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 9371873817837565493278) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 140752454795278) (lf 1007709) (lf 1007709)) (node (lf 17248821441) (lf 107762877497404) (lf 17248821441) (lf 17248821441))) (node (node (lf 774711505958748292) (lf 9371702673355143708688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670170696942895236) (lf 7379535393577343860780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1153051257985663012) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 801734196187250730) (lf 1335431)) (node (lf 2751782949) (lf 837748703581650960) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527527676485877768) (lf 7600977387255553949740) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 936823494652952584) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 878294296514854936) (lf 140753461166140) (lf 7379454317793297612932)) (node (lf 12819193999) (lf 7600833261072361553944) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 9371864826031473524794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 127550328635404) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013723795) (lf 1080958479508570156) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 7379472335485979164702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098997070630109332) (lf 954875279242330188) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 1080980471888609364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325111) (lf 8855256902879259574312) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 1044951123436044330) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 747687702123823140) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 7674728333653995716650) (lf 4630814725)) (node (lf 128104447385737) (lf 7600977371862391160848) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 1144008871808794668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 8707908112678497615880) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 1080953530968047640) (lf 1153052362060709992) (lf 81000834017446539126980612)) (node (lf 16174653609) (lf 7527109335172172431384) (lf 16174653609) (lf 16174653609)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 140751447654412) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 1144014371850010678) (lf 2080579607) (lf 2080579607)) (node (lf 991273) (lf 7379535385880762466334) (lf 991273) (lf 991273)) (node (lf 1728711) (lf 9372026969911710318676) (lf 1728711) (lf 1728711)) (node (lf 16846332141) (lf 1153035863748902932) (lf 16846332141) (lf 16846332141))) (node (node (lf 88521357598865) (lf 6862873421732043227152) (lf 88521357598865) (lf 88521357598865)) (node (lf 17248559265) (lf 7527172394363048755240) (lf 17248559265) (lf 17248559265)) (node (lf 123709622460577) (lf 140751649931332) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 8560090981101837107236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 1098976173398392882) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 9372026932528314974224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 900819989085880374) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 10737909772) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 900827138461597726) (lf 10671497359) (lf 10671497359)) (node (lf 8929061901273685835922) (lf 900803496411463704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595473) (lf 8855392024062220468288) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194321) (lf 8707601871202370748430) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330573011789929414664) (lf 918841539252813888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 8855337962174994251806) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120967257) (lf 116011630624780) (lf 8120967257) (lf 8120967257)) (node (lf 141304358887615) (lf 140748629737510) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1144006672785539112) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 7674512142180183867400) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 1153029267752779812) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499207) (lf 878285499884830736) (lf 1071964470836232252) (lf 110510650499207)) (node (lf 130303739125925) (lf 6715371531134182948888) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 91263491948556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851336) (lf 1080971124227833896) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 958485) (lf 1080947481506611224) (lf 958485) (lf 958485)) (node (lf 8855446076609772716176) (lf 927851482454802504) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 8560145012202737745934) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1080973874818842696) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 9371900839435329765406) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 122609506451536) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 134151156957244) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 7527046280379342618640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912860231) (lf 8264979109117012951084) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3424585) (lf 801731997163995174) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 855777391849996330) (lf 1597579)) (node (lf 7046766631) (lf 7600923328666862616592) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 7822347323339725979692) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1098953083654209544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 837759151089598488) (lf 8560226103384309628990) (lf 1006739467)) (node (lf 1417385) (lf 774702706844860440) (lf 1417385) (lf 1417385)) (node (lf 62127843434573) (lf 8855392020763685584954) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 17180360716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704425491) (lf 1144008874291871788) (lf 5704425491) (lf 5704425491)) (node (lf 450585) (lf 8264916051025648255006) (lf 450585) (lf 450585)) (node (lf 729111) (lf 9371954907919625748556) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 801722101559345172) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615247) (lf 123156242038880) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 7822257249148155150376) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 122609505796156) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 8781397866791225835556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 8707800044979138199594) (lf 11074183301)) (node (lf 10994520700901422022666) (lf 918813496874467344) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 8855274924974350483510) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1153052355618258952) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 16174817449) (lf 837753101628162072) (lf 16174817449) (lf 16174817449)) (node (lf 62127843385361) (lf 7600977398250670227520) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 140753326931980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 918841538850160698) (lf 10268893331) (lf 10268893331)) (node (lf 8120705049) (lf 8855274911780210950174) (lf 8120705049) (lf 8120705049)) (node (lf 2023647) (lf 1144037459111116896) (lf 2023647) (lf 2023647)) (node (lf 17181917420) (lf 747687708834709540) (lf 17181917420) (lf 17181917420))) (node (node (lf 123708011454623) (lf 7600743184681767469072) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 1013431976446263456) (lf 74770817318920) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326245) (lf 855774093315112996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 1153025970157371442) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 6715326495137909162008) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 8855355989767643299894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 17181179916) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 1008895937332641822) (lf 13892706443) (lf 13892706443)) (node (lf 958515) (lf 8855355973274968883224) (lf 958515) (lf 958515)) (node (lf 132506252353741) (lf 1008911877701107776) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177937) (lf 765690006005432334) (lf 16175177937) (lf 16175177937))) (node (node (lf 119307817394325) (lf 954870336271843392) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 7822338308443889827870) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901657) (lf 129757338238988) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 936842191719497770) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 6862945479326081286160) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 936836692550746120) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 9002947946860493013028) (lf 3375425) (lf 3375425)))) (node (node (node (lf 84122371432581) (lf 837759150552727568) (lf 1062963868517138492) (lf 84122371432581)) (node (lf 1564843) (lf 7527028270378879615000) (lf 1564843) (lf 1564843)) (node (lf 100949364644900102929465358) (lf 8265006138411358617658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 855777391849848844) (lf 16175177901) (lf 16175177901))) (node (node (lf 114908697059465) (lf 837764099630121004) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852040213) (lf 6862945487022662680606) (lf 7852040213) (lf 7852040213)) (node (lf 1990867) (lf 9371900862525073948744) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 8707800029585975410702) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 1008918477656555596) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1080950780041494558) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 122606552842276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 936856485370658884) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 774698308798349328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 7379562415175108132908) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 765686707470549000) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 1062940778772791334) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac2f4521989fe1cac37a51e58f6647941d7521789f6145a90ac3d70a25484e265844308dd46f609e91bca42310fc239520f89f6144a906c7230e79482e416882aa3e7169c39191f2a41304b428b52078caa1b248d05205822a0b3a901c1372379026e2d383a90d4a1d7a04cc0990012026a900c7230b4e0ea43ad517f8c2a17ec8bf51ff8d1a1b128fec51f0b6147ee1649058a3f31aac35785e8a3ef13e48fac1210a1547ce3528758a3e31c8c3ad51ef8592412a8f5c59f23d547b64348822a36b167c8da438d8b520e340a681a6a3d716c44118869236b1eac43391b4a3d301cc03f90fa81a7052c06940cd82fe03340d251e79056479641687e2a3c704fc0a18022a3c3208c8efc86910cd477639491db8cfa1cfa8ecc59f0e1a0ddc3a551d78236062a8eac1810b5243541ae8147029a0b4a8e9c82321994746096818aa39f0bbc0ab51cd8b3e1c341c0874aa39709542f451c98732053486a51c78ab216c28e2c12b024a008a8e1c5a30b8147061fd843aa37313e42ca91b8a37f43dc28551bd8b420dc40b98196a37304848dc481388321fd640988650fe946ee27c854d2373142c8dbd0f721991e9e40988650f4d46d60cb85290e9546ce30a8758a363030c07b51af905a1eca42fc82b105a217a8d6c8690fbd46ae0a28715062546a60a090d4a25f168c89741e9806e07a28d3c5630a291f061eb85148c4301bc3e088610f01187e310861f0a91469639787150eb501760ef862100b9468e2fe8640a34317ec34541fb860a184c0fd519f8152164a6f6c2451bda0bb470b519d8db217ec30d82310c8145a60f19168a337194c8cb519980ae152288ac5310a6644528cbc0a3048507ee0eb821703f5465630c8434a3271f2c3db519183c61bbc169518f83c61bcc16947ef90421fba8c6d1670f6d462e328866ca3130ffc0115187814202ea85ec653217946162888702a307158c2a451818bf619028bfc6c90c85017602e8212a1ff010487f4185830a060c011478d90c61e328bec7cf0ef644b23bac775000d1de63bc8006a2f721544215179877a17dc28283d4a17f077485f517788d2164a8bac58d08e107d60ee860103e945ce303917183ba07d28b7c05b0a910fc61df83f0a2db01742a4516b8c1607c60ee81f0a273077489c513183ba44c28b4c1152285459e43087c0a2cb0774021860d03e9458e30a86408f8b114405d477b8ef61f12120c6510481458632b86590b25457e3798740842317a401182110bd2008c38b915d829e0c5a0fbc1dd0c161bbc0fb800d05a5456e3e187cd90c61f328acc17b06b9455e0ee81f6a2ab1f2c3c55153877e010c30683eca28b0efc021860d07dd44de0ec81fa9c4f077430081f08f9721843e54245848a077489b424583ba09e41398e311c2e37147019145048a389c306829f03e945461df83f10046453e2238470a29b00541ff8133229715ac21d5149a1f6063a8a3c66d226b02ec719c8450f2320843c84e0b8ac6145a6ebc78f0eef21543f642459b8a00cc13c8e3108ba17cc1de8e1704e6380c8a280a10ca2076c12c81dd053e07d42e7860b1c6619b441f88430eee1dec3e587ed048a0f541a1834b0a0a382c89a8dd6a28b028432881db04b207740068025008600fc7138dd7077a17cc22e80bb0f161e3c3bb877b0f961fb412283d506860d2c2828e0b1c66450e37782d4a283028413280ba83df07740f7513f83ba010c30681f2a27b210c3ddc8550f7544ee33180ab04ad44de89b8dd705de385a89cc60b0dde0b5400681f6a26f00fc0fb860b1c660bc470b5135822a0b52419c77b10661722899c7cb10c220fa898c2cf05a200342e781f6a25f15842df512d83b601340fe512b8f3e44a643487aaa24f14ac3d7885d103544965bf8a55018634b2891c6ef0e0529de19e8327067e29da890c1e302ee05ec16a511f809618440fe511d971e18ac609511b99760cc456b51198a5e14b40bc91178156164a88ac5a30b7216dc3ac858d091d19263248b0316b218a45ab47f990a21fe2889c5a30ace139c2df51118032002430483ee81a7034c88546498c922c343138b0a8c9318ac3168b7e8c8f19242e58646a21f168c27d85610a9144362d184c708861242885c175034943a62d290e89f2b07640eb81db1f294426215841d0a91441e32e86b4a20b0d84881c7330e6217a2880c17d035a10f60bf8022886f10f42988436a1ff0efc288860907e1197e0ee860d03ed197632f865d0b2543f62b58168a1f705dc0bc8022a1f315ac0b550f7904a43d64328812a1e705fc05650f188821182405c44b092d1dfe3bf880a8a4714a4291874aa1df16941fd8443098a1242876c72921d709241af50e987f61252873c3fb0b46133424850e58e5e1d72871c5a309b216f2870c7290e81437e221846ca1bb169c38a872f0ec20a641af435b8b4205cc38f819902db1d2c3d9882d10e1058e0b6853502c50d661ad859106b105f60a3817d0359436e2fe863ea1b319cc34185e8a1af19d434285e8a1ab06040d350d3835e432a868c3752189433e35e86bb210d43362cd854d0b2a16c2865c175034d43268648331063e3142864cacd218f0c6c55850c5827a065a861c597096e1182860c59b098215642da50bf807e07da85ec1db068e090285dc11505a542e60eb81e89cd739ac018802b1b8539ae73580271bd5) (ReplayFast.packedGroup 6 0x1c1c53ac71f02e629d2969c61103ff07640ff45ad8b3616b2968c13d032f16840cb45af8b3616ba967c01b05a948562b19214a59b05d40d792cb8282069a3a7c59f0e9d43462d090d0a367169c8d952278b46489a94cc76b25314a7e2b5929ea4cb074c932521d83664872902c1e32409469e27d91a6a48b169c92252478b46491a8bcc03522f1466e0ed919a81a716a4069510b8b52442a8a1c1e3228543962d390e49017169440543e9877e0fa21f7c3bf07dd1bd627f86f48233140408c41f383ba07ca109c1df0425170e2d185c28b7f168c2df45bd8b4616f228cc4fb0a31145627d8514889f0f0c22743eb877e0faa1f6c3bf07d912462d284908b8b168c2e244078782101a12bc1e104ad124e2d28492891f169424744958b4a125224bc5a5092d1d862d387608eb3169c3ac475d8b4e1d7216ac1e305a90b5e0f182d685a7078c16942cf83c60b3a168c1e305a142ee0f190ba835716a40d550cb8b52432a0d2c5a90349069e2d481a6835316a40d4475b8b4e1d6a3afc5a70ebd45ee2b3917aa4630e64918438d83660e3290cc70f243144ee0f0913aa1c7159c871417d8b5205f2964c023238a04fc0b252498b46072492452c78b460724275876b0b854b160ba92c3829a0e8c0d6c5a903594b061fe8548a57f06542bd847ca57b110422f52bb802a04ca95cc44308e147d627c859523e94ade06b8181073a16a40d881a8820f041c04c52b58e7211d2959c5d70c8149c627d870124e146ce38991b28cdf19bc92f52b18b4a0fec2a440cd8b5203328bdc5a309b216fa3f6d17b0fd94abe30086428feb1fd420952ad886e10d42fe86190c8143560a090d48b63166c2d852ab89d2022c0b2854508754aa62d08137032d4a9e3ef83aea54b1c9c39285e8a54716443a047f790ba1fda950c6790cde17a294fc141036e022c0b251f38ec647ca93ac723075249d22e0c5a30ed61702433c8690b3e219c3a5529d8e3e167c1be870d0e9547ae8f5929b8a3e14740b652998b4606f492452978e2a169c34683a50ec14a56360847b0cca4842949c5570e3e0dfc8f552918cca1cfa947c8030fe5142627c8508a51b16a42b481bb0b81144e289921507ba1a2a945c65524bd4a26314862d18214a1e1fa8416a50b030c601528380c2022c07b89f4a50312d425d84a918022ffc3bed0ef1805001e00388210ef949fe394927ea38f16848e3451789f6145a93fc39f24e943162d08381218949b62d3926ca4fb13e408d850aa4f71c1438485491bfb05145ed482d8a8a059240bc82d102d1f9e3238f8c8f471f9c3d14df39c7237cc10d8dfc900721a440152798ed6496293ac5a724e9485627d92148f8313ec3e052778c5a156c03383f5094e105a93ac7630d4a1d72427c851109d49ce33e873aa4e30f7428951a5899e43a25c7c67d0e812e262d1839b0eca469253ac37f02db167c0b6438f871e49ca188cb8f06222e240e1833914e948c62d4814d030206b25c8c627082d2e2e37b9220970f110c2c94b85887e164a57ec17b0f6704b40c74311a4aa2e1c5c48b85071a2bf45c585a3248e1dbc2b48a75026e0c449398b9106fe3df2188cb89170a0e3457e81730b422e3c1b6838f032e2e443d987070e3e20b4438874a861f0c3c2a38310971b48c438e4b8b97122e141c68afd24aa2e1c0b98b8d0b362e3c9388b8b14ea04dc9398b910e0e0dfc38f816d82da065a939c71523e12e2e9388b89170a0e3457e9255170e05cc5c68b8f0aae0ee43b38b9106fe1c7c8f58595171649be096926ea4e32e241c58b84a4df05142b28166a3e3169c3b391f0a39316a48e4526d87364692935c11b03212e265c78333171149a62cf870706e61c7c3a591ada35a0eba933c08b21f149962d187712491498e87d8188a4c343d442c525780fe01cc0114e0b89f6382a3ecc8650fb148b627c83c70a0d2e1692b8b8f170a48b40e19262a4bb1aac92f522da4ae2e3c5c2922d171a168c923856924c548b692b922d17221d9c391925d15fa063492b8b8502f62e1c1bd83931ef948b65c7859b170a493457e922d24c2498e1968a74a4c3062c08d8b8f0aae47445c591bf89f2165486686fd237d48b65c2838102de05ec8628b870f661c7c91651e9a3d2058a92fc70f0e2617a292ec1b30b4e48741ca85470eb547362be91cca4b713ec09685178aca145a92cc5a309ca159c2de5257970a2e3c1938b88a4ab05ec0c65253823649462ca86fd23751f963f387e4a49f21bc404c851101149360ba818ca49719f42718470a49313ac2e152478ede170286ac5a907424352922c7650b8148e62d181b52471490e0908156a4830bdc0ab438d82ea0e322d6c555097616b28e5c729239548fe27f8592a3970e5c1ae835f059a472a91ec61b0c85482627d9208a47743ec0c65239829a0e8c865523781b6008a91ac38b077148ce392873ca463149420b522f80ca055a8fec5a923f948b64168871239948ae2aa84bd0b5d47f61c390d49057036487747ab8fbe1f8c434882d0f5620ac8fe8196a38f471c09b882f032e1ed63f387b4a4533ddc17a8f44a44f13842df52258b221cf2911c2fb1f791ea642e87a8a36b21a48da52218e521cf290fc7df0fc621a441687ab1056065c2b885b0a35b46b443350d38b5205041ce90d2a35316a41ce91a8a43b169c1ca90caa3db47b43d5521b8e5a)) (q (ReplayFast.packedGroup 6 0x240c48281af03822c544fa92851802136c3be843b086e14f41fd83fd07b2300c95284ab0b5e2e149cdc80910514e0624c9380a72b149c23e537f893a4b5a9a2c31121bb0cdc6054863824a10dc43183d921b94bd608d937ea50b12dc2a685950b5e208c4019129250a133c6018441018611f4293819502de063a942c4b70a9a16542d7882310064a1441288530ad610d41e292c9a68e302a942c3fb250a4bd2940c3c50871430e60488530ad6301c60285950a9a4a044fa84c12186302c2d79387104644a49758bed02ce214c0a2814117b62c54941c37b24fb05cc968527b82864b22861cc07180a4a0442981af162a49f486184f325060fec2d28c0718124a044fa84c118164e1c2a685950b5e209c418882510a615ac9a383c50872189437e871d24f614ec87e50c3980a49f46038c0918164a044fa84c10a9a16542d7882521ea1ff4411880310a6430c941c08f0589430e6008c0518124a044fa84c110a615ac2ca854d1bda430c97a9344a4fb301c604928113ea13042a685950b5e20bc3d1882521ea208c401912910a61df493e9283272949f62628c03272630342d387232732149c0ca819b02de15ec1b6847f0d1a1d8493e85390b254e669c98c0d090221a494b813d17b54e56603928113ea30242608c0b270e15342ca85af104a43d49ca539788861acc247539590a615ac9ca9345886a0f149a253958a8a43f25c2c43708760f6c1f9853707fe43ec5c2847ca187214c2b580bf018603b460183fb092210d421f83c521854e4e347848108fe149c9c8c57b03294e3e1fd84f2a71b1a343b052819812214c2b581c101164a04605938702ca4e2e0a2938986422f6a9c3c54d02364ba2986c6550d154a0642981c1120624142549281096a300c60080d501a2471498653858a86125a9c1c7230ec64cd2991c0652645069e1d381a6a70316bc41290f526ff142c9bec6fd18154dee2c68740a6f32024437874e90270f1c2cc88130a114dde061835aa6eb0dfc95453738de642ea9b8c6a7091d4dbe23d924f0e914c9e09b80c302ae1ea4993536d81c6442a9b5c86b21ea142a9b4c4cf26394d9e27285670b7d4d960ba9363829a0e8c0d35361829a442a9afc7f708290c4e0a68715074e0c4a9aec55d0dee14641e2871b08314d6e2c68472a6b3082438b8622a6af00f404953558d661c5496c534982f61ca49a452f782e64bda9a9c04f01254d4609b80c310d14d3e3ad875906da1a340cd847f269b20243d8534ba54a164a9a4c73f0e7a164c30186590d1549f62338741031e1bdc93e531b8ab24c6a9a3d0f5268b1bf42835343888a17a29a0d0d9088a11b299fc47b267b15e43a4533b8afa1d2a99cc25306bd473689491df218b473486253378eca1c8c99ac71526670e943ad477d817e030c3be53318ac216f2997c7070e914ca605f9328a65b06040d6532b8072024a994c0c31806110c3598492a64f1ebc4038868a487154c9215325826e490a991c5590c4e106420b85270a4a055c282871ca643024c01c818ea63f1c7c32ec7070e95123632e848d089d4c761fd8490a637048497452f587e60fec97a5319888e11ba98bc3f508f94bd697a8c02971b189c5c6511f829e447a98ac0d909254ad690a83d725694c4e3538492a6231bdc3a0530fa1ee141a986d21303120f6c87d530ba3c216c2984c509260f43d441285b0a60b0f1c284845f0ffe2052974c59525d12a4628490f5104a16ba429cc0b06722a423fac599078e1fd4284477f88f61b043bf8852a607051c01153018ab216d297fc53522154bf60b7817b02ea2fb458a837b032d4bee30483eca5f3110c24752f78e3e0dec0b652f5888211f2979c57b08f94bc658a92ef82ea0622976c5f121714bae0bd818aa5d316bc41290f5257d4b9e2d790f70a151726391875c800f001c2e452e584060c5a8aec20722b94b7e96f871ca5c7189c20c465f8086197a970c7230eb54b7e2928412a5bb209c2da52dba252208c2da52d98e461d6296bc44108f54afe37e850aa55701041f6529588861242949c4670b2548ae347847aa43f17fc1f451bb8f2202f28cbc039007a14528a8c14f229b01542a4511f8292008a880c59d25294376020915090d3167495f451389f6144a432c59b243d1eae2cd87aa90c700248a648618b52440242ec56b2555216e0b9929290ab16548dd485183864932424c39721b90d6e1bf835a908f166c91541e98bf207a2420c1d9232d20f6110911e8483076c12041998b4206620fcc1d903f116d62cd85b483fb07640fe420183b20802121c1db048508fe0ed823e848f076c12343d1877a0f421e9c3bd07a50f3e1de83ce87ab0ef41ea447d8b3a11f2285c4f90a15141e27c85068b67166c2d9474b8b3e1d2a0cec5a1033906562d08194833716840cd474d8b3e1d323a4c59f0e911d462cf87508907167424144818b3a120223dc59d08f511fe2ce847e8f0b21543c2481d90c620723bcc8630ef11fae43187ea8f73218c3dc483590c621023ffc8510ffd1e8642887a08a572174295483190ba216a40dc86510351ff643287fc8fab21943ea457f90d215fa3eec7dd109120863ee883c8fe31f743f8479b90421e6a3c3c8210f0d1dd64308774903f2184423479590c21e522e4c8350b91207641885c88aff20742bf481b903e15fa295c81b0a55206640c852aa5ab) (q (ReplayFast.packedGroup 6 0x17a29dec9fb0dfa30228fbc1b3122a430441188252252477c87a93c30b2a4ef48fb53c398562f8c8628b1ca77b245486093bd0dfa2fa29dec8230dfa300e8ef9129186e43149ba491593f6300c8e9491398024ef448a891327814ef69de889911364f029ded3bd2372244448793c091fb0e3c9df832d11f623f49e0c39325154efe1c7891d12362fa4945836d07124b440b98bfaa517483439187670e7e180c8f8928b0eb94ef637b920d8ece48329ddc35d0e7e1bbc606c6030e0530163838c2e9807477c8948c03180a431460653b9852a0c5a9dac28f091d4ec60059148a72b1cbc1ae539181864e4423f537583662c8a9a8c1b31621218e030815510c50fce1f983fb26a2308a99fc25506bd4bc60618194a1871ddc1e84dfd82e64dd2606c1c71401302e0e389b49813071c4ff4c05838e27c2601c1c70366272a600cc01153215646124c018aa6153454d4bff8fe21efa4fdc1c713f51aa635686a90bd12f6e30283ec90a71d643ad868d06da430c240477d90a61df40968bda82ff05fc06e81a497db101c2a44bdb9bfa06423becdfd10a61df42b491c3180a1df499f876b181237f43be8c0b10a615a49228c0d0e0e1544600859917da046c37e850b21ea216438e83370c4e0c841888bff17b6023c9d64bed9bfa1df460588530ad2491460687070aa216fc60092eb17da1bf4978871f0b3e166427c877d02e60dfc3a5886b21ea206c2838441078e300c2668bfea5ef04f497b538b81864c5a9c4c50724c3498438e533f980a13e46fe88530efa15a48bd85bf17fe126426f84c70a9e3024601859d07ea49146058c0d0c4e1c1c34790dd25bb201c436933ea1bb1fdc2958417026a4ec2861c80d0f6a06626fec77d038a214a603d39503292c5630483e89207111c239477d90a61df4605890324de4e224fad20b0b6124160a180949207214c3be8565180e04b40d781c10a2a485c58a89f5181618242ab90dd062237f45ff84bd0b6a208c41391290fee4e2c5ff83c510a61df409692dd0aca240c482816900c2020c03c841507da43ec1f983f51806169426493b5218605cc5f64dfda1ba0c443be8853025a37f460553b78e5e1d829dacc070aaa4b74429877d0aca13ec48189050a2a0f1420a83f307ea152460184c90886123c2c9861d22054ece2a1843aa5bb214c3be812d25b94ec6030816aa75f080c11d53ad828a05aa9d4c3fb091d4b76429877d181215946038515242e302c1e286f70aae4ea45ff84bb0c4e4e9496e53ab828605929d4cc0b10a60cdc1888dfd811e214c1908dfd21f94e9e90b85150dee0f1496f53a590621fdc96f53a3a41616ca9d0c1c10116058a9cfc6a30eb119be33c866ea73b14cc2a38164a733151c0b353978b1e11c29bec60907dd4846061819897170fd496b477d97161df45ff8c07180a16542a688532422046c6058a9118024e5c28590f5104a16bc24c84bd094627d49be8c02a72f1bf46024a918b2a153425783c715214e1e06a8022a6fb110c095921308e219ec1f75307a60e142a9a2d21308864c4e1f7860508e14b260d6926381b6038401152118efa2ffc6038c050b2a15349088c01095e0f1c96485aea4232e2c3be8bff180e19f4908849909464ae46015211971619f4908877d17fe301c60285950a9a214c2d78825104e43d43fb93130a0e0f1486f8c0307ea302c0b18061082e18b4188808300f2498a989d37d18094a562648443262548465c5877d17fe301c60290cd1046200c94a89f5097a4d141e283c7180219f486f8c0307ea4e1c58a80c3242211f29c3c1af10a54e069ad8740a68b3014603854d0b2a4334964d2c91049437e26490dea6530e6c3b052958382214a861c52707ea065460180bf25292e2e3be8bff180e301460484bb18164e1c6038c050efa2ffc6048c0b0b2a16b441387f71062189c5c584bb0a9a214c0b1806121854bf6102805e81a702240b140cd8282033406991c48deb0b3437a52f58a6215140b44b8b980e1df45ff8c09097630142a685950b5e209487a92f510a607040d78b151716301c602877d17fe302403084bb0a9a16542d788270fee20c460586272187105c29286fd0e392e2e603877d17fe302425d8c050a9a16542d78825171630041e392c8971727d4603877d17fe302425d8c050a9a16542d788271062208c401912910a64d1497e8c0b0c4e05a4296852f0a6214cc5c58723218613d4221859302de4ca405f9380a65306540cc813d06da4b945ed4b8b980e302c2ca854d181a1dcc383885b0e3a2e2c5f650c38e464ca4861939718054bf64298135028a2f6c97e818ea68b27d4603877d17fe302425d8c050a9a16542d78829109e20bc3d188270fee0c440339344a7031acc24b53458c56106420b80f70d8a0f1c1f983f5017e1a346008c032503110c24b50c387ea4e6242ec60d07e11df68618c07180a16542a68853120624143be8085011601ec4fa92811816498c08d91c50dfa142c87a882510ba4a1633e84db229d498e481890524c54a06481890510a6021403d90fb170b05740c7485d980212dc2d7477d980a16542a693450c7a1df408d93811206214c9a2863d180a1df442e8c010ad610ec60583fb180612749c34863a502142242ec67d09b6218a3bec8530ad61df40b2885d0a8a05044fa843b162a136c9428c008efb214c2b585950a9a) (ReplayFast.packedGroup 6 0x99412e906b28f63efaa3ec26b1f4524ce1c7947d126624d4945547d87120b244a4894b251551ee32a860728e6455aa3cc1dd03c23ebaa3bc23303dd51d630381f0a8e7003c008925ea8e315848e1546f83664932a36c5570b6151ae2b685ae813714cc04d54698b2e16baa33c59728cb12d42d740e381c603740115463807e010c28a54618bae18fa9f1c13d0e12155c1c093e323db47b42d8545f909e1b0a3d7c7b110121ebc2d080c307ea14ac2b9847ca8bb15e423d41ab8356163c2a28496a46f435c39f41a9828e4bbc8658175035204c40a59236a8b7112c0115459892a124c2a2858f03591f062b187c0a8af175431f5455826206429b9c35f26e60d6221ec147035606a40a5843ca8a7497c3af5451a43649763ad925d0eb9513e2ac85b0a89b18c43dfc8210f7d512e38f93baa5a314d42a2843890c7218c96854498806035424854478be242e48c681fca88b1774381540d811a5032a08d44528220b9c1718f44a88b3c247b382f91e85510e3b691daa88316440c7543f8b2a4c1a5ffcbff07a150f60d992ee828f051c865543b8d121cfaa1cc68908e550de318806f286b1e1c41d5433891613caa18c44108fd50be33f873ea85b09241ac542b8b1a1d72981c14b260548ae258844107ea48aaa14c0d70351509e26a85c29e430b8479054258d1a1d622e2c56709ce1712a11c6271f19508627085c2a83f159c27285c4a83b039c0d4541b878e3e02a0cc5dd0d15505e0bb844f0b2550565f3819ca82705dc0c554119e160b84783532787ea4c9aa07c7bb0f1d503631e84e9086d502e2eb8702a577002495d5409807e501e3059156a80b002c00d8132981b483439191f10e7e1bb46064aeb8aae2baaa01c7250e7d500602083f0a64f019499353ff8ade16c29fec13d027229c2575c5510abe2baa9fdc5990a15186630c86170a910a6e14d8490a7f3165428553f78962204a699caef0ab234ca14dc29b091d4fae09981770319488e3588492985b17f46165063a0c64fac9119058a7d70b941748fcca0c73fcc8319098a7d34f949f553bba77616ba9f2d3e505ca4fa29f5cf7727d63daa9fac115026543960bd90e4a7e71ca41ae53f1878e14229f7c6ef21754fb6051823ea7d70b847a653e985f63d0a9f2d3e51ecd4f9e26985c2a7cb0ba47a253e38ae215bc0b6506385c2418a9f0c24906c14f7e26f85c2a7bb159c8e153db898216ca9ecc08f028a43e29e9c17b2729469e1ef8131234d4f4624a85310b79300e6018432a787137c33e917523b54f0633e90dea777219c41153758cfa11b2982c00b012547de31386c6a3eb153c9824c2d8bf61d0a1f9c77d03960fca5f3d34d09010fce1f9877d03662f9c1c791f7185a2a6c58f8c31185e1db409b870726ea47d28fbc38f036647dc54c8a9d14ba2a8454f85950eda216c9ba8a8ea3ef0e3c0d991f7163a30ac6138c29026e1db49ba92d517e947de9a8876d26ea0e3c431833923ed4dd60bd872907064eec9105351867230ca992cdfd02e60dfc38f87ad0f5e1f643d491cf82ae473c605c2dd06a12f9e6058be717ca0c846174be783662f9c54c8a5d151a4c8c5504be7a77e2f9c866882322520ce49e94be797ce4dd4196935097cf1ca40bd8be70eda48841c2835d0dde43125f3cc3517ce4c8e86691eda39a208a872c38506b9431685d818e981748343b387230e7e180c38185e50bc64f02601c03d07e10e2690687670e461cfc30185a702f60e24872835f23e219540f0853924be30061e1859297f31a943af4bdd8d4a43924fdc82f0f4603da48ad3cf17f123f62ca85ae90c747b486643f38efa072c9e883f318021df447e838f10c62a4c54c8c0b15421654423882710622a7c37e86270e0e1c72431c77d07e630044fd88632182209c3d487f71062130448a806526464c949ba4915a636304a47ecc0111fa226444d8a9315322a3425d8595036616bc52e88232252477c9418a8f070a4a2c8628aa091fb06cc47e891517ba43049e18c2897bb433448a8823104e44a48ef8c0310621fdc3d4932317ba2c5a47ec8fd277f30a41968be291fb433441188fd22524efc9ba4bdd97ba431460a53d7878e41c29eac3930d661d7a9e6c54703594c8e2609322a77b0dec604c173104644a496843f38efa0fcc6008c0927a147d653a8bf6981306cc2998c091532297454f8595219a208c413912923be20c49e68a8d071e2a8438391f510b61c745478629277a0c429e6d0c5154247c41b6838925a205cc5474c09867230229e1c82323be44a40d988fd27854ef629a853307064b924fdd3bd13f523f64119129065a23f49a84c098a6a14cc60493752182208c89493bf180647dc1c1831704064f32601cc0317d14f4e9ba8be917f605cc1bd92a887e70fcc9e8c91315354f3619a831092270ce461743f38efa244c600877d03660fcc54c8aa114ba16549e68a8f279f05cc1bf871f23d54f3654c8595219a209487a91f52797142c9e4c11b278f05ec0c751f58dfa2a7a1f9c77d07e6218c4fd90c1104a43d48fa51f7986e4dd46fe8bfaa37301f4043802293f746e44fd43f38efa47dc9de83f310c70ce461443f38efa130437b90c1104e1ea441290f51046200c89485950dfa247448d8c3726ea0fcc09b8dfd17f605ec39483830e820d7c1ae865b059a04840ab833510c60c449e2c6390c76)))) (q (q (ReplayFast.packedGroup 6 0xeca3b41a7829a069a0f4c1d703d106e60a081b8aa77158428a5539838a526aa42c569290949c62b19270aa1f1c7c1b9865c8fb70d443ed87d9235e21aca875537a3ca0662a2dc4950926100ca2d553582ea06bc0c551fd8b5a12ec414884f0d8d06e60dc91fca30713ec8c1553389460fd423d448d8b26029c24655318392444aa97c4412905416e38f905aa85306c40ba9428aa5b1dbca38439387260ae27f6cfed05e2424417a8fc69fdb3fb41769090aa570efc1e184e308dd54a62b0920e9fcb0f0c1e084d501b212427cfc3bf078217642e8856709ce10cc21a808d0c81243648689210d1e24626f9cfe51be608841138f9ea9eb1374a7a55278c4e3c0aa92c3bf078611caa91c5a52a01548682982db1f8d4ba62ab92e8aa3f1c1ca25551d89ba11baa8dc23303e5546639e95178b22062a781c68f01863c0aa8ac18d0b221cfa80ac8bd0c4e22aa7f2ce39202a08647f25513864224b2a88c5410b2525d64ba899ca90f13a4a7a547da90e51f2a87c1732a1b0dfca85c74b2a1314a40cb550783ca3a141348e70aa0b1ca439f55038b4e13f41e094f38e2a53caa80c3c309fa53fe0bd87290b2548461bf9210a9fb13249bac3bf07864dd2a7dc56d08fd0b1e2b282c6a9f31c8c2d394f7878613f40ba8592a9eb0efc1e0808b0ad610d29ebc49b27ad53ce0a28548a0ab09d43454fb99f720b6c16c8fc89f733ee41769054a9e3255c1e3895ea9df03442258490a9db080c1cb8316a9d714441f751c78ad24912350c56f0afa471a1f9c1c307e51a76350869d0bd1537e10183149adb1a3c0618d6c9b0b3584a6f8daa9abf0fbc2374d4d9b0a354c6a682691abd53a60f181e106c120f60ec883ca5fb14f42a092fca9cf351c6bf82191b1953960f082570bbe008aa71c597279d53862d385a30dba1dca14bc29706c1537e1338d86a9bb05cc95454db8c0208dc01d81f29b0b361413582671b4553663c387bca9af17543454d859afe09b46c254d58db20b12a69c5850b0643aaa53c73d294e1d02a68c9dd14330dc450c4d638186358aa67d4b316a553361bf8c38a9971f3c309804d0ef60802109c053042553263288242a98f165442d54c58c9a19aaa61c03901294bde38692f6a983102427654bf86f20ddc1b98b26a97b503c05954bb8b2a4f3aa5cc37f17692c3e1b98b0ea96f0e041be8b34a96b012ca5454b386f63212a58c305226d52be3298242a95b0134a5454ab809a07e25d2c379174952a630981fc8cef19dc2f454a78cfe1dcaa52c04d0c2207f2a51c5b30b6a15b428d847c91fb153447e54a183fa527e318949d90421f228c9d1930485526e2b491c2a9330bbc1798fcaa92f00cc1e88dd70169525601590b8a27b17d4a49913d0cd5513630785f1289a524e01890b8a9231fc43c4548f83860642913c569039e489aa46c0c309564b6c0cc548387ea128c23e547f81ce48c267accf519de128c68653a5896a4e92a2fc49f094a33b29d2c4a9097633a267ac49d095e33d234fc69f0802123a9bcc0dd21e54a2e0e29366a513155425185aea3e315542da511d8ab6189c9d2505b89521a3c82d87490a3a14942d7939b08f5416e43788711012482c23d851b0b5d3e6e347922b0e1a4de26fdc56500fe04bc0b24901807a17fc21683ec84ef196c30382770d151a9613b947485731d9c15c92e6858f04b428a42b9858e0ae494587230bbe17443b3875d0d9a0a8434546618cc23e6c10e8dee8cc3085c1118dfa858f1c8c3b382b9251647c42e8875d0d120b1c1c48660858f1a2415c928b002217448ab868905724a2c8f88021058e1c3c1c786a51202399247fc55711fe16d27dbc84f10511a9615c928b23e20084387838f0d4a24061c482d691ff517c41446a585724a2c163876706b2240480e9059068e417a15cc2c70ece1c8c3ae81e303ba078415c8e650d4a3eda15cc25923e21c4c3b382b30572520c47f4fb7854e245c48d82c723e21c4c3b39483062218a47db5019881218fa47fc2c703c2078c1ac81dd20b640647d8947f11fd416e1508310a03308947dbc1e103c60d640ee8fb720a2416c80c825b068e23fe15088fe9f43181430487429eab1a0c39f4de19bc23d5410c8f489cf70c44944911d186539967328fa1202e099c73d4fa184b609747454e659f423ec41308e64a917522c7d78e8904ce40b2a45d48b04c2096c73a548ba9123f32a43d4871f86097474a548784c2096c736547da0463a041338fa69f57397c1338f4e9d0b3a147d58e7d04be399a7d5c26528f93a1674c8fc704ba409a738ce7104c2099c7d54e719d0a096c738547f9f660d1c7d0547b84ca41fa818d04704b63fa2364c6c9230119860f086612062095a973c7230e7d25d64d0862712e941a60ae8090a06b0d2c81a5031803e497a606c54d25cd24ce499834f068a4092499d069069640c2163c7670e461d7414187670e460e3c49982c706b2169c8f885330a723034a3f928b054251eaa3fc3c3077e164c28a8187077151ee47d82c911fd24ce8f887670e461d74499825907121cfca3d948728fe40b43b387230eba1cfc32a81e104ae007c9455487868a0d2ca438267050639faa43c2831f4924ce4998389071e521c94583211245522674f825d2059521e1c48933071e0c84492548583a2491aa41cc2d0c81520672a825b1ca551fe12c834f1d22) (q (ReplayFast.packedGroup 6 0x1c4416a4819828a4e6497247e7abde574c40c83390ede072c92385670d6e0a9caa087e693df189c9c4485d808621724efc3eb0082064240cc1cb08a22064923876f0ace582c4f78aed15aa0a9c4ef49ef8ede072c2e186df2a2920660e58451248e1dbc2b3960b054e0ab404c881913de328c69e8de293df2924518960f13d52066228960b0b86157c9f386df0e7e1c8c39489ef0e0e0d0440c4b9da68e20124efca870c8e55ba40cc137173e206453a8de300ca2e7240cc4f90b42278c4f289df08820fd40b9871f2ac220625cfc13714ea2e7a4f7c5c309322f549f389ef177e583c51a8ca380c6378a5dfc1371946293469395b119fd27be4f78bbf00ca378ab07c3c700d238b2b06c0691c7534de04c8de297ab191c5ea8d072ade34dab05cfa107d158262e696078baa1902b02c03f22e1580e3019054ac0310c432355ff82ee0b5aafed12929b957ee01f9386abf3045416a55f78e2e1c4486b55f5aad21d02af9c5d30bc21a2aaf8c72704ad57beae9952d839654b2af6c17904ad57ae1ff9182a833173ca0c55e98cb6095aaf3c1e305960842af2d1df0cb9574e15395d2abc7189c85955e18c1a42faaefc17b0e5e0d7aaeec37f13e5576e01f8132abb3030c23e55d7809e0242aeac2ef2131574e19c833715090526187831702920b52ae8c6b309e5573e09b92f0ab9b14bc2c955cba2865042ad8c1732b6133ee2a8855b19f557261ff843aab8f1274a3455c58e1e42ea9c3c60722ad03460689386ab87093c1af55c18c1645c2adfc403092d56f638394beab73510439f55b187ea563aad6c0e50045557e17c8fe0a53f155c2cb95b0a43b071c0c84931859a1c0a497c37f263d1f6e35187230eb219be337873e899f133caaf41b98fb656f40dc896519ba259c497811b025a033466b95ad144924be2cb92cd125e56dc1cc95b8925f12bc25b8cb9253e28920dcc321028248740dc838d259a0db4635892f126230fc63985970aae1c1c38f93bb095e12dc62a8a0b019a4a7aadcd5b9190156f63ed946f2b5d56ee24e8cceab73155c1b683a72a3e3392ad8c6fd261d1f6e3ed8cdd2b6256dcadd95bd0dee56e43ed8cdd2b6256dcadd86fd2b7b155c2cb8cb9028a114498795b519ad56eead887db2b6e0514ade812d2b7556f63ed8cd70dfa56c43ed8cdd2b6e05142ab85970b62209487a93fb023656ea9c7c439271e10daaddc56b066e05a40478bb0ab73496c66b55b78642313aadac565025a55d4ad9d19702d1214e0618852ab631f6cad7c339159556b625b92e8ab571814a0055a9878e42a264fc707193d4c3e25783c7261e16baaccc6b30ec216349b5c493092e0fec27b51178b4e1cbc88b835e9a7b27ac0328bba8fb71f6cacc4c0ba7f60bbc6054d3186fe1c1c38f86fd26d61d2a64fc4af2775216e2578a308fb7070c42d926f0fb62de45b985970aae433441290f50dfa141c19b83c716164f645ab47db838649bc1c795a3193e34f46988ca50e0e0dfc2a886fd02e61c7c3a5886b21ea4fec17782dd0fb5327e2cb8c9f0236523a64fc5570b62209487a8c9f279e4afc69b4c9fa57e327aad1c1c324a9216e42d8321165d216e42d832118d5216e2cb85570b62208c412912921ea216cad483932b4556a61c4832118e5216e2ab81c327c6216c0bd92eb23a2046c95f8c66ab4f10fc24855a58236063a289c5630a25565e19b9596ab4732b49418c7290b7216c9f18c3eab431a843a5559f8b9e17743458740ab3b0dfca25559b8cca4c42accc3370672565e1538a86ab2b1bf491654bf826e29d2621c62721b92d0e1ba837118852ccea5f8b331685564e0e49254ab23159c26691c0ab1f11040618195269a11f29f0c17b0e524f82ac1d5831ee9563616a8318ab171c5c200910eab1304a40988022ab0f05ec1cb90ec90cf1f7c2be8866ab0b19742be92a8ab07424c2dd907eab0305cc1b883672a6d55fe9c483210c4e313a9c4c55b0b320f1c37e9388a5c31d94970554b88820fd4aa5557d873e1cbc829505d8e121c1c629505382f643aa819c1790319406e80d903320ba0d2c835501ba0a6409c1a2901aa0a70d3c1a39052aaf70f0427e8548a82f006c2809416aaf3199c3615181a30217eca6b557785120a143b05575858e159497d9208a4f714d493d5573880613b209fc27f04fa0c5a08cc13f02314e662999398aae3050c02f556f878e18b4855556d82f2112c056556b83c6077c18a55698b220632416c5311059559e1ff805e96670dc45995565887610d4ab1c5ff07e1290625c84b5093e2902ab0c4f90b32206a409c4b10c4e204aaafc6a727515576383955b8d1e1d3caacd24f286137ee16392091bf64beaaabc145011205aaaaac3a50e2a0514972555381be202a464c8c91196008a501c37106ea280aaa8c14300f60592aa7c12d032155368e192018a664802a22c5cd28894c76268931caa971c1c38f868f26dd4896912818caa931c5438782d2aa8f159c26685beaa8b03643598494aa8716649f855418c52189c53e4b3386de0dcc599513d84d644f2a9fc1c123a14f0e3b593c2a7ef153c9fb40cd83620332409c54f10251fd62a787f4a0ab196c82a54b786ee52da67ad3a519e9517e254945eaa7b17f48b15069807241a2606c5951819526617b94989a672bac69954eb8c1253aa364c6150d914de62259378a8ef) (ReplayFast.packedGroup 6 0xcdc5d55657866e2ec2b2ac337174d594e383964306fe594619b8b9aac9f1dfc230964d838a4952ab5c6fd273e1f9c199877f08c215a40e285bf093255ac67292df197a4f64b1cc337176955ae27284d3197a334c1e3938b2ad64e3ab15c3c7271d574e3bf84612b4b1daca9c5595864228129cfc4610efe4e663b29538a5bf16641e3862725bd4e3e2a885990a0d4b063919620a3971c5c9604c0b81861104b1c4b9d89fe1c442a449efa4421ca439f860302f627bc57e870293df180ca7488598bae178c8e5446186661f9c3bf95a50fce1dfc5ce939f2b2a1f9c67087070efe11842b58c0b173a27bc07584510aa24e649bb808f02364fec87a88590e3a18941558773271e43fc91055958fce574a9cfcafd19a92e763f395d3173a1dfcaaa93998fce566a904d2970d892e763f3877f08c215ac6058c7f19c24e645ce4c0b8dee1bf49048cd4973b1c7c32e886b21ea1f640b984610efe1f9c5ce8cd50aa2302a5cec321189a04b49bb959a88c31f9c230872313de32dc259855b173a33542cc83c70dfa4b7c283862710223374401876306424e2c6268ccd0e2a4e7a5cec7e70efe1144b2495d288c327bc3f38cb70966156c3bf959502f61ca457e8cd50b320f1c37e8b9d0a0e0cdc6668321102a2ebc2d28c4d0ffe0514b268461016258aab26c43f0b2614e4a7655958fce338465b855b0efe114463f93990e3e197443590f506423134b24959519a9592e38a839b276d59262b2812d2aea465cb1356478c0a0fa296fc55b25bd589e0a2816893df589c4f7562d825a4e825e4c56b038204b48d39551058e0efc5e4562786661f9c3bf95a586420cdc6269555175d566e19b8baeab170fec268956493df0ccc4f7555b872e414a9bbc145011e43f25e4d0fb2a7d27be3f38a2319c21f9c3bf911519aa1c1c0e09377037227bc65b83211792499aa12c1c103214dde19b82c1175d44560e0954e97930514626477f8fce2f243bf9114a5631d942de477f86661dfa873c70726ed300e3b584d326611dfe19c877f159e4cdcb19477f86721c1c6018ac50882030c250877f158e16645ce8ac124f22b2c347955b08fe0e041bf8805154a2acc3fe95872c4d2e762cc8551078e2e749c5477f8672300c56284a101861c1c454877f158249e48d392711596556c1c0837f154a2acc0bd87292c591dfe19c8c03158a128406184410e0e156c1fa938b100e20c41ad8ab30e52439c565868f0c4e562c3bf50e78ed64cc436f873e98070ce422892b1158e13e42cc94251582439c55987291806189437e833909f216648738ab302f61544383871d10b243d4ad293fa98070fec2668567180610cc30496290e81439e38385a102e60dfc38f835b0cba02fc43590e7087e206aa12c33925622b1cb2394251595562eacd871ca5630ce4454958b1582469c93892b1156605ec394962d2c670c8455252b18ac213ec38388a511520c841ad92d5154a02fc09a90e725621c44b19558b8672158427d96471596229445485a30ab6189c1a88ab302f61ca40c785930262112c224958908060c84552911f0a92562c38885e90e0254a4302874086a31c1c0b9837f0e3e1974435886d0fb220c438e82f105be0d42b23c45124f21dac2698ac1266212cc56383c72c1642a288ac333222958663bd878eab2b1664aca55a7a4aa2af2ac9c6f70e39509638389eea52302fcad351158fce2f2419c8451137254c40e492c715822b2c31384b125222b14b0c84d5222a2b1a948d53115824b1c56584b10c4e072422083f52b262b3c3918765248a4a4429994250efd564ea988ac10962552cac98ab2900312e4058880108c559162b384cd0b79590e25c80c32ab558e60cd934d2c71590638a83a527cd4b7e283881521ea1fe442c92deac7f1cbc88b963d86be58ee331844ea1e312848785115878e4452b0cc1c92c3158e6250847ca71712cc220938aac6f1c1c1ad4bdd873e2f72b1ac561242d58ce224958b0bd158b6a74839723960d741af85d504a658b28c4c3c1231150be3b5942e900303d43d18800ac631ca41af90ed04aa1a2ab17c79f01ed58b616695e6ac57561c3be557ba54a55ea601c4cd07f6159c6019590ac5318142fd8432ac4f118c3be5625878e12cc7c085b72151588e3c68782ac431c541d2876097f31c541d28bf8ac3f030c6e953e78ed22fe2231c4b90162199c231521fa25603d288acf7f243e3e0a351c7690d46134c9f391150b791d6638a8758ac3b206c3d6561b878a117ab0cc4d5225d585e0208bdaac2b17ec31f561388825582b08c83d0096188203ac0750045583e2c7818eabdf1c043428740ab0b44a48ef9584a4db1d8c936466f8e461d8c33791f2aba70c8462640d58e461d8ca174075a23e081c03a80d50806017aad8d0ff0e8155ee39f873d0dfe435aab7c1790b252f263f38bc8aad7202440a45218882200c2bf852125ad4e669cc8c7f06f232a29ccc37106fe33829c4d11f2bd52f26199833915911f9e3f3948517914d1e2e885d90c814b962ec85e30e3255ea69ec5d30bb618fa698c5d10bb218fa693c3c3089647125eac1790b160514ab5957b22a247125e4c7e7038649543f38bd5025a0e4c153811b179133fe2e985db0c812f2619b8bd117922e842a885991a61328e81991c497ab523c3f34bbf828a0c5a40cc819024a080c5cfc317061e))) (q (ReplayFast.packedGroup 6 0x322c044807300fe033c03a83332d262ec4204864725ba06243be81ef1fce43ec19b88f09fcf3f9c477528989464d7c9444c8b85520cccb648075244e322cacd56ab8d1a4b02645c2a9191553d69748cd699170ac4067840900ea5b241998c8b02c6046cb6b812b268a3d24b6c832b29e93d2625d96bc99175b24b6b83332d92322c24c94f51e925a5e0958190a9eb2eb4974811b02c54b760c685912d2d3d2619980cf05622ec4204864705461df40f78f489fcf174c2f2895d0e061bf40f38fe699175b2419980cf05622ec4204864700ea489c6458f8309765afa933ce2f1fb2086480551fd8c4e47f2930c55b19ae332c31383f508260f14880868d0d1e4b0466d4c43a4c2142a067c07518861374b6494f501160ccc08693a102560aa404592dd24ce033c93d52dd866e23ba621c333056232e46218cb52d9201d49138cb725ba046c09592e9268a4c1e2548cb2a5bb034cb2a4c43ad9201d49d596c900ea0ccc4a9895124ad01d6b6483330b4201d4b1693070ab65aac6618cc10ad2471c27585bf09f23324662849909aa1c1c65f83f50d1e310c96e56df8dfa204a983c07506664c1c889846119615aae03a8460ac5b553cb6454cd8802152203ac33300ea5b7403a94cd0b564c1c199929f0642312a03ad4cd0b564c1cb6483332c5a255c4aa8cc1066e2ea4aab80d30a62046c095812525d212642518075197d5a463b0868d17161acc665562d8aae165c2d59307095e0ccca66929f2c5a336c3839690ac5b16ac98394cd06665b2494f83372aaa2eb2a66c5ab260e5b2420494cca60f0cccb558333260e5b7cb6e96c92c5a5b7cb71833301165ae425a832102c6046cb6c56e3811613a42b5816302d61514ab296e1808210d2b6fd6c92dab05149335691a4aa567463e562dac5a5b22983c3332d224c1cb6a569186665b240449654a60f0ccc6589691196a1bf42cb85572d92058c08d9306ad235b240a29690adbb0c8462356db866e2ea2b6cd2e918955b5e0968162ab7712d4add56d58642311299cc1852672008a9bfc7050a5214943848197188e0db43b0868d0d664dfc62456d3914a22a456093412d5d46669d391992d5d564eac9873cada31c8c3b191daad9f334c96a8c7aad871c54391836d0ec21accb618ac4991710243b98c8aa6831374046921507ae1bfc21b863926824f12b66c4b124561a3c22083f5100e4dbc2ba852aad9732f496a8c76ad930aa4b5956c786722b0ab62d2970d815b0e94b8b8aad8354ac4b356bf8e464e0cb108cb90d665af62518ccead7718141f856b983723312b5bc17b29d15ad656793e3154952ce9cf94b318a55ace19996aead632b2c67295bd19015abe19c833714f54c4ea989312ad5b097c7ad56ab88c2330ab54d1b32c2b585486d873aa9df0c9c19f8aac826b04d40cb4075a9de01d2994c71526514c4e270818d0b1e4c4ab53c4732d4b0104a7556a386ce0eba09ac1352cb95a8625d85b4ad3f1f743e44ba586e22e92b4ec51525f6485ab4dc461178527d64fa87e2ad3300fc0f75697831a0644344858f02561d04a758472a68b132c9a255e59bc63d3c10c8f5690af215c2b795e49e93079c7a45695851e58825a1c37916855a4e0c4858f24955a462b28dfa9f6f3edc36244eb8ed613ac2e1568f88c22b42970d2450a664b82b46c63d0ee55a2e55093e3151955161fd9544ad13078c0f08358ad0f00fcae056858dfe597a55ad255156949ce3b1872324e55a0e1458760ad031c743839638882b0fd424d8414acff046c069567d901a1ed40ca51e98892123a64dc32d08c2311a645c6471f1a2ec6313862d1761321e64384bb0946326a643cc870952322a6afc18902c647a42c7807f0ba6357a8f4d1e9031159ee19b8bacacf3163c0c65677a2ca11cab3ac58f21f60f9423751998a6a597202dc05b233159ce622928318ed59c609b966f98f24b546645313a62611bab36c4e1225d59ae89580f6a43f487c0cc56698ba2008a1f1c3e30a31599e3f283aeaccb137c2df566382e64842b30c3e5232e518c02251e5a3ca065a5c5c49b1715597e8fc9620acbb080c38a83a5062d55ae411956b02d94eae1eb82c6a6574aec9955257aa7e159409682c702f205dc1f2802324ae4eaab2bc5370b25594e1eb8563231201dc21a564f87ae1f0498c9388ac87030ca9b55d3898e16faadbc17b0b254d7e9af8826a713469c9c49588aad715c42d852df8d665882409c4b125bd1f9e0b9837129191dfe08d92be88c31dfc23081c52a9e0ccc40984610efe15a40e287e72c9e31f48e385c119b6335c383837f2ad632d42ad957f8c4e0d42ab5d1132a8e2884b218ccaa99b0b1caba812d007a058a9cfc3812999204e199939f0fce204c82e95d32ad60c84abf8c44aad71f9c3bf8461273e574c199881320ba071488995472b6e56549f883211892590c1bf925518714fc61908c5290270ccc3bf84610ad207142df87e7028a059c0b5811b00c2204c273955709d6595a409c77f08c207140a2856902d601840b3811b066616642a887e72ba6594cab593f110261bf4285881123be4954b2dc92f18ed4fc63bf8461038a1f9c08d83330b32154465c93f11022477c92a892f1901595eb2a88132cad55ae199939f0fce55ac5145653aba61dfc23081c506664e7c3f3954727b258e4b2b92552cb2594c19b89e0acb3) (q (ReplayFast.packedGroup 6 0x4ee64b6892f127148265cd892f176947de0a294de887f2a8c0cb843f21bf0e6c0bd872906be4ca438a8145277110fe3948859032e0704414884f019e16ac21f8773175a1cfc33293c7023604b48fb94f4887f1ca442c8409032e070441290f51046200c06785570cfa1d0437b93c7023604b409594eb27f211cc86f8a21199610fcb7251998ba2178c381510180f2589a5d6c4bd0976289242cc197038220a4427882521ea208c8ef8aa3019e440442c872327064664aaa86fd14422eb49048cd6a333155caaa967b27f2046caaa9198a41313043149208a333155c0c7858f2cf62bc41e284730d120b1242cc859019e2a8c41191df032e440441290f50aae466494285950dfa142caa0c11b26ee4e36b28892f2c714e2633e84db08d94a1666d892f18f9498627f8702a333596c65e48599546065c0a2817b0e52216438a911d87364ca49dc835e90b305ec39494e9019e2a8c41191df032e440441388310aae16ac9e3815d025604940af885902f61ca4a74867d0e821bdc88e928509b6462421d86250c7a5a0242cc77324423d5442c41198596046288ec2ab2ca9440692d82c70dfe18241df83d712a22bf463b892f197a1c8cb2f41979052213c41388311046200c8948aa3019e155c2d5819303aa550438a93890e464664158926125ba05cc19c8acb158e1bf431384bb223a1c741e285290a4a484c0cb8ac506da4e34880526185621c8c2d38829109e209c3fb8823100605ec9e3839b2a0253a49e9811b280a4aec16580230082484c7a492e924c14666aa080cf1546064c2d581d527121c8c2d38823100613ec1588339159646640c38593087e110c56292972a65466625d8627104e1fdc418855723314e26aa081930b56033c0ea8aa327120ac419c87231052213c41290f50aae2b045658ac709ba1bf419b8af114f60f14046921308ea10dc56286650c4a12a4b625389aa82033c3918aa30e2a169c27d9675030e164c1e1844714f24e24b69c339114959d63e08a78aa83033caa0959386722b3aaa0c1930b56033c0ea88271062208c8ef8aa30aae24bcaa0840925ba4f1c39495932b5f138c33e84752d4a1d02ac9d5930c4e56baaa0c82323be24bc2d595410ee659d496e968b82f61ca49108f5529d2216642c8702aceb0ce4b695541904a43d42ab84e30cfa492c23a858d078a55043a086f715e2566e19c8ac6aa83138c33e84750d6e0f5caa053a78fee20c42b293a6ab271d1438387732b25565e2218492aaef110ca249674aa830ac465c548d8d121d025c3ccbd1966169c3918b86a5bb0ce45594aa386422a8a95fd577047549ce2ca92bea3e711d4238851126f52a8e0678aa303820ccc8edc339154946fe2ab91bf18cd2a8e1998aa295535b9c0c74aa38aae033c5028aa3189e13042da882521ea064c2d581d5104e41748ed8c4b0b2a1bf428383c51052213c41191df124e24a49e38c3902e624bc6298723031e2aa4b7351db858e496c3e083c50dee4474622505d823604b4b6c4af18b2a141a555c4432cae125a554c6650d0619cc36191fd24be1a3462287612d7a0db4a468c4895470ccc190867d019e155c494892715520704271924b154a11d42c68445026e2a8c61c92d518a649cc8f9860924bd2a8e9e387410236144437b8aa29553033c554870523e64172554c0cf155230e4502855715565b446294aab82e60dfc1ad948d017e4a546244aa9832616ac06781d50cfa155c39487410dee4f1c08d812d154750fc625469f88861324238467b8c7a10ca338c5a5170d033e15780ce899f110c26744c58b4a110c264869f21be19ec338959a88c71db433e91db2bfa1d0a067c0cf0672070cacb42558886131496e40cf8aae5bb426085b5104a1ff441191df100644a419c839303865bc49f1892f112e033c5548aa3070a1694394817b20a65a2cb798aab09f6164c21f8443154e165c23140cfadda13042ab85b52de21c1c19c88271062033c12a96f4912f030c9c9425582f60e0c394835f0386095415395410c8e1c7437b82f505e21d043528fc484ab05ec1c1872906be0954129835d05960b34a7481c3054e0cdc44b8af0adeb033c19c96ed0982070c15383372de62a0a067c5572dda13042da882323be5bc4497833903860a9c06756f3a7924ba2b78c1c307260ce419b82a715155bbe37b83b724415bb60e381c306720cdc15389b295e349c48d3821095572aac9f18af0ab5b037cad656eb8d125ba6951818eadcf163c23956bf8a86017a9c8d6bf27215b960619482adc71994360539189564e42b6bc0c32dad2e360328b8cadaf4e44b5fc52709015af622184c527515a9e1cf925cad2719f422184c921be1a7c8ed8fa1254951ae3d891291012208ca35847cac5b169434f959aac57048460655fd8b1a11c426d85910b1a5a9c0c74c078956165c2d788232252200c603559b8bd2440c91f535f8ae216ba603c4410186301a96ec3d708dd19e639f873d0cf21c0a7f3d60f08dd322e2cb8557095e322c2d786fd10462b1cafe8c7c9917165c2ab84af0b5e208c412912921ea58ac56394dd18f929e619c8ac0819f0cdc53c4075ad92322c19980750112033c913959a819f58b4b648c8b00e601fc067807506663f9c96e80890236102403f93451e924ba4b3d52dd8812138c33e924b26ea11d422383ef0ba647127f3d62d2d92) (ReplayFast.packedGroup 6 0x4c1a350d20b235e513c2b892a882db156409b83810e1a47b4350857102d9228e86690f7154520ae2ac813718a247b42b8856f0b2a31a41c086db8e1a05b234dd3a310e118f62a6882a8a431ccc34d83f689a3200c89480c30336066429392f287f304dc0cd43f78b4a110c264965725f10f3626086da826b155c9394123866618f40cb80cf0246070409a83f70aae0f3439195552c421accb289659066e05cc60389e087ef033c0cb863d024604d439185572dba165c2d88823104a209c894880321ea20c41fb9577253e1bf4190967327f64e3c61c811b078a05cc9bf871d066e1894a6f808f25a10fde06781970c7a048c0e081350aae5b742cb85b1104644a4a7588271062200c391925b025a1c0437f8321140a30e4493817323f24dfc6038c49066e537c1fb91a707f6023caa991e321f90fde92d86f70e3a189416395b522a6151c0ad92be826b1c8c2ab85ab026a49b499496b90d1a0f342cb84b50b6220a4427957d2af21df21e6c145066e59745d4413582f61c8cabe839f24fe4f4c86286ef2b3d048e31e8723032e033c2ab85ab03260754606813525ba322cb6383210b2e16c441290f523b60ce456386fd0a162bc408f8123078a0f342ab85970b62208c2d596af281a5ae425a88a3114e1c5440181730b420e94268962104062b14346814908824b5c290847f07ee0fe406286eb0e42001a645c7230aae5b1c190859714f216c494f8c8b1046312c1b688030e2a5a4209ac1930b56033c0ea863d0e46065c2ab813524e2158c88b833911522b0c45285970b6220943fe938309a2597c56295bb0dfe11048ae4135981a033c31e81970aae5abcb6391170672165c5608ab30b6205cc411912910065b0c09a4c0d819e065c606863ca2bb1d0490786652c3541762d3817b0e4613ec2c9839b26521accb1f4c0d8e46155c2d596af2d8e165c2d88829109e445c936932920ba5ae434693c70236566c25a8c0d0dee1c6cb718740a22f0ce4b19505d89f605ec39194e90b4e54041cd871522ba445cac493c68db7479c2da463d8666065c0678557279618f436d905d2892165c2d893b9104620948ef90f5250a1bf4aa093faa0bb1b6c2ab812d20ba165c2d893b910464ddc8ef938ca0bb4ab49bb96da8db71b6ca2493410b2e4f3c63b929f18f91b6e36d85972c924ee236dd649255918f69e58197019e16ac394863d0ee6488439f860315fa1c0c37793e1283118f606793cb038255ac0cb958515fa18f42b5817b0e5253a41cb835d06be0b2c16682530cf24f1c0ae812b2312559437086db2b6210e231ed3330aae165c2d8882521ea56549f884b727c6417419b86fd17264e3c047863d078a4b42ac2c33705562ea2ab5c0cf032e4f2c57e81c12ad60aacb2a929f2cf54d069a08cbcaad72bf450e8cb1198212f4b7953cb832e033c9e585ab019e065cab587732b0a0ce41cb96b4ab0b4884394873f0c0605ecb18556b832616ac06782b103a94f2e9e5859725ba4f3cac955458d4204dc2ab87072b0a55aa38cc545062d134626895448c3b187438c557798fa4a0c62554eb92764a0c49454df97364a0c5c953b98aae16c4411912927724f8c9e78c38a89331e466494bb19814f2eb388ac2a77332149418c52a5c70f1c97152d18ad64b440b453a781da38929a0d29f19b54cce62593e319b54ab666493e3188d48fe141835ea413111c0564c018d1209ea5d8c4fd18012eb62ca90cd104a43d49e54b87898216d2551d3c72442046c415c6f727f110fe26e856307ae1f0490a934126324ab403b9588832f0ccc0678557032e43342da843f10560704b688bac905710fc2d38557032e16d424c90cd1546033c2d5819303aa2ec4415895d12be335c39196a1095232d46659213088651249d483db07b243ec91f86a89057169c3a285b5093213ec3918b8710565a847a496c112ca484c221944907ca43ec2c94b878e461c5495a9332905713ec24c895312a232e42548cb32aee2e1a21fc557032e16d486680cf1056070421f867d175b21649d58bac887f126423a84710886537c21f83d7143612ac659443f887e2882415c197019e16ac0c981d5176248242ab85b5219a335cb5084a9196a20ac6655209819e065c5d885ab0ee6155c2da84991546492c90496a12d61492e0bd93a6a4132ec42ab81970b6a033c9048255249612a4b5853a7831e04c409491f309f61ca491094e90dfe1444287846f263216041e18023223e436438b84050a912ec60c985ab019e07542ab81970b6a43345d8524b958a04dcb675209958204dcb654bb1893219f4925858f031e47ccacd4bad9442130466b4859975a286c2608cb8887f12ac6654197a4121c8c0cb81c11546033cb68843f0dee1d043449555058910fe2ab80cf1546209c0cb885924125b440e08bad274e10fc20487f71062209487a882322524ee45d886470e3a0cdcb3d96510a5214944f093f902e6065420b82ef01da3a5a9dccaa3032e555490453a78aca0b1c09683e5274e540c0c78627176205e40bb89652202008a904c43f032e209487a882323be2a8c06785570b564ee494286fd15e24fe419b94eb241153d62398475088613d2a75c11b078a063c0bb96e70cfa1a0c3b995d522861c0c38891f6a9bf12f42518a1ea773033c41191df087e4ee40cb8aa30aca0b1c09683e5077e0cdc90491012291))))) (q (q (q (ReplayFast.packedGroup 6 0x34e40e18251024644745c784ab21b92e3e0918d390386094488e90a302e63344697871f23d646d42ca88231a4a479c5c750dd8246070c85190dd21bd44766578c83193a0de487ec4ab21df134486fc82321f9428e1bf90a2a1bb44a4b3184d121470dc46734d3981d616ac0c98d389eab16ac0c980eb02a234e60ea8393052d33ee96d94dc96871d94aa64b3396862cca578c54d27f104660c181188e23153457846f58e221bd2632c55719f530e62a7954297af15acaa84bad8d9e54f257ec55b21b92a8e25686c48f5f129c3d74931a8aa48ea451d68923a91d7e03291ce8d634e143af42cb8aaa0b2a231c5250ea10b2e25e80c325090a5e0c985ab01d607541288123052e1ac441190cd194226644cd8d391a660dfc49890fd0eda5a4c692429784a2048c23186b11046479c165825511460a5c3da887315462bec5738af706fe030c255868f18712a8e2ac90c10b6a12ac69648a3957e430465542cb9a0a430456b4297852e0b2a358c1930b5603ac0ea8123099214845518afa8a4305cc8ef91290e3e5432264c12304a2064c2d580eb03aa2afc19a82a71745118e0c985ab01d6118c0ea42cb9a5e37f45734297818605cc9088195026e2bea128c2510596070414b81230386289c394817b0636283438a814522390b2e09182510382070c14b82ca898b0de4347915c85971ca40bd85ab11220b2c5228671098a2bf427f877324423d5438142cb94b2289c1bc82cb104620bc8e687e5141a561c87289fe85974334525812d275643bc8f88a32852f094414b90df052e05ec394839f247e05ec394839f05960d721fbd0a321421ae484f42cb8ec257149e3429784a2070c14b83f70e5205ec2d582cb0b4a19c4a8084fb098a228a14bc3f7052e09440e1812302f61ca4a7485ab26fe31942d286712a0213fc26287730e7e1ac486c44c588861ca4a7484c487ef09440e1812307ee05ec39494e90b56339c4b58bad088619c427d88a3098b19f42648521098a1d04304962c87ef09440e1812307ed1b6e09e86da87ef1ca40bd8ce718a22eb48e68671104613ec8668cd8852f4ca43948251038605ec09185ab052e0b2c33883f709f6228e3b9968a8597094409182cb219a479c451837927192e3e9d58cf6914734e49d58d08859709440e18729024616ac16593c7023604b4692854d10aa228c37b8b8f0ee50b2e411817b0e5253a42d5924b06da0de41ae89af059a0b2c197933317ae4f1c29c853f0256476c15587731ea90a5e394817b26fe31942d28671052e2aaa632cc65104643348f3938da1fa33dc9d58d24a1fb030c25590fd0b6a15c42b6851b03324d34aec4c65a49631929bfc37506f231d2632cd2f239a3192994c2510386048c99442979e920a5c1ae53418a3e4bca999c14502f61ca4a74839706be0c5c129820b238a4f1a994c72902f616ac6738bad0ce20fdcb5e84fb0ee632ec66c855511452eb666880c309564c444118bad2252200c9c98ce2a62343348f8930799b24eac65d4bad8e5219f43a086f715fa33642a68baca5f315c42d952f3818659f423f52dd818653ec95fc0c3095643f42d9836d10461d8489488030d1a4e4295ac54d05de0bc4a1f52adacce20ba271d1cd09c54a161fa946aa4e71a0423951b586f246d2925c4ab09a1148e0cc819b0afa148a8f3c4bd23e143f625585b309a2208a433c3fd08652196358849684a305ec128872f10ca0e6c91f932890cb048c1288389219110fe1cf93b684a3048c128833115f609440c985ab075a07541988379087e219428f851d0a9a0a8c54c836b23ca219c1d7486584a20eb41988865087e048c87e515da252477c3a6874f0afa542287ec5ab0ee6228c577443f90ca09440c985ab075a0754198812306f20eb42d58773117a22ec394843f0e7e2b5c3448555153e0ed4872c36b075d21961288331024621949e3811b15de2154394867d2621219612881930b560eb487e81d4876b0de43ef87e310ca477c90593ff0a45094609183b5159a0ed41284bcb8802554a128c123278e046c1288aef0a9a5bbca1f425182464f1c45d88bd02f604c4094872917960e0c1ae835f21ca1a24127825122ba1d02872c72909f605ec54f90f7076e1cfc92584671b0a164a5e5c729076e48848c890e489c7208c2d943b589c62f2c1da51e3804200440994d87822a576a5e5c1c70ab2048c2d58ce70ee605b44518c5119b2042c9254aa3866a0a9c5eb43b589c64f1c1da81930b5607542ac81231262209487a8335076e2a8c1538bca876b064c2d581d51b0e04c40bd87290d1254943a0873f0a221bfc38083b508e60d7422384452bce42ea8edcbb10b26111c22282109b0f13ec0c985ab03aa05ec39490f723b6488439f86ff1b0e164c233924b23c5361e6d582ed1b0d478e85d83b106b9476e0c985ab076e07528aec6ff0e0208448c850f7a81257ec3a04931a19a16d469a84c114950f8ea0383e322ad20ae69684c11489138e87b81c7024605ec0c790fd09c6339c41587290cfa56bc1cb835d0e8211d41ec8930a1fb05ec0c784e30e52477495a95aea1ef064c2d581d50e52510a877c4ab0946292c3e08a32a18b27b40328bbc9e93140427f82d29917557c8424c698a6e124261cc74d0e9e15f429485252829303637b8854980f43bc14796bc914f110cadf470d8e1a3d2465c470d8976) (ReplayFast.packedGroup 6 0x42b26e8cdd1081e3bea701d037081e380a735c02d1cd555de0918460aad70f5c2364aab8b4a2aaaab2c3a901ce1d842c68591092e15140d6536d82864db28cfd13b0cb6467c12b555f8c521b12aaec4f3242a13d2aabc37506e23102aa8c0312a9b194405080bb2a874554121436383c607841b1554189fe0b520d3c175034d54f602994c2aa2f33145a7950d88c2338aa84c9cf08c22872a7dc333063628326ebcdd7017553ce2079496a9d7169ca79546b82ea234c46890faa8cb565451340a5814a05d407454498dfa065aa21c569039e555a884c6172212191a840d081219e41f435c907ea103420484486bf211d507e7e682172009293684c871b2119292e16f82f51f61292611a8e268707045485d838305a9291e01181852b8528862fa826b292527562928748938307242df4197a89228844e081c3032d2706525946b14965124510838d13aa065c09189c0832f49540cb4a3982464952509c4b50b651dc63b8941e9383072c5234197949651944ea94431426512451089c10aae53ec526892f10e2482c0cb8a39055e29224e0ca4b29d6270409b94fb25aa2932a7dd449071e2882a75ca47289252145105465a88651241c68a209493165ca328a48a3ef0604a7549f58aaa12164fa83ae880f05148fb93d900f20b542eb84ff0de615242c98485080d53de05f935ea9d70e7487654e9836a4932a48c1b5238550fe1d492cca74715a42df533ba476208a516c5572616543a1dac7df076a1eac8ef851d26750e661cc92cc941305348da4197832e53a24f3c3a32745065e52594eb032e2924a488a4d287e521452385571426070c4f3885113a9279e1a883210c52189c5048a2d27b2279aa27c73f2be2537a42bc14300f643e238ec5570e0e189c42f88570e3950fe4e0944f29222934a758a1306fa0dfca1f54eb82f651bc4ea818d03960944523544fa9222934525944f142605eca3789d52a8a291c0e5818ca89f1c7c32e8871235e37f44ea838d289d50fe4ea838d1411065e0cb867d287e1d0c3b694e9a8922882a6fd0931f9a097c816543f8cfa0634afe858f0e7e1b9c238419794964f0c523819713aa06cc0d7943f138134e669c8521104553660ac811102655246a24839314412d0e0da8b42a8d72704a27c32d141151261998a4aa88728241908a4aa79b4f343b0543f867e2882944c55507ea4a228bed17d10813c367868f0b05ee3dda786c2ef05e23c32a0ec5ff07dd415e22a840d07a13eee12c868a89871aec23c84c285d70b9c1758f4c9ebb3c947b68345069e3d6a792c34506963d72742cfbb1d0a415c17d82e11e493eeea0e8fbb1f960bac7d84fbb85c60bf47dd541d9e223c4c1728f18a0af3a1478f82e91e653a1617f82f905ce415a738c01300160242731ce851ce209b41318e62a82b1aeca6253ffabae013c96680e8a67b00b499e806ea7f3028c8cd80cb0f361f42002c1fd000a090a2e2c1bd0b894fc62b59189004601ec21a53e189ba469c3e083d7263204a4b2995889a6f03ac0328d36a7ab0e44a0e53cb89c24c4c0c681910b1e010423753b9902230e2989d66d26250e561ca82b8a76f06c488553a3829a039c9cdc17503591ceeb2383eb07d2010430495170e7524160b3890502c537ee2b28bc90382495c6fd539387464b329c8c12d03864baa8c5c25f23153c6e9c893931e360b8c7de539385f20b8479353919f9a3cd41739058a71f3884207907aa71b0ff421c5385806e1ee43f581e90cce0f429bfc449092d4d7e24f955ca27b117489e53418d1e48ea99ed4d903d14cce8b291710c0210e2994d49107a1217e2ab86270b5a217c38e531183ba59a48b8530782e604f41bd819ca5f30724a3852578382495a96ec049004e03b403752db8bde20f420bc3d10fd61f0a0a9c55d0a4e054c20b4d779aee3eec17690569aef0b6416d8fca9aeb35d46bb8592a53716a4a7b52858256523a927d23f23c2543a91fc5570b6948ee40191df08fd48460e1926ea3b700ec0fa51bb8cd646ec4224bed866a0cdc54f461f8c3e2fb28eac7230eca1cf2893c3ad06664322423c175036206323a5c597096e16ca2bec3ad00e911fe240847f0a4a4cf22bbc57d0e9621b4438852b235e15dc0ce457d8afa15d4893819c8ea306d49b3457b89562e3c41192f9108d120e0cd81990a4e14a42bd857d0906493c3a84d25904634928e7c1cb238546d60da90caa23b009c2f5845d21bf103c1e84f5581d6216465b84bf19b9148e0b98371033113261bc8522852f048c26482970386479c8669306899313240e18823225220ac128812319064a0c6288f5521471acc9604f5584a2048c641852119cd1326411912910563d5407581230b56064c0ea829709924a0c5588715076e4f5269cc1730e3e4a6c2da4523a3be44a42914c85990a1a3c6404d258336066428f935e971f200c89496d6908f16cc2da856d268120ae0758123171e211c25596d11055211e69c81232146211c47e8d25275647c467b4847908e34e40e1812319a20dc441787e521bb0d941d750a3971e1c8c4238d3921de070c091837b06e2314438a96210d1a4b749cd9310908f2e3c69c81c304a2048c6418c9d0956030c85184d1104623f465093ab191a211c16585710331428e39180c309560dd462087152c421a3496e92bf101a200c2b887b51046065428f85b4971f)) (q (ReplayFast.packedGroup 6 0x4f7e3b792f10ef94d9e4ff89b5065a27c2978c325067e2fa25f9c37506f22faa184c30917e548d639196a897e74cdc61b8bf3152539ee21d843707b646225f9d3370ede52141c681cb15422c942418bf325e20a9c73d83110c8e0ab403480991c7534f68a89197012124261fa84a50d1e5174997430986121df43b781cb24690c261848909122f0ccc54f4909921a34f448b848308122424184876f0716508492a82a71efa34dcaee4d3d9a7a1dbc4864fb9a4aa2fea69ec9170906102448481370b5651c492a8d3d1852306c39dc3c70e763e025f9c4830812064c35b876b258e2fcc1558d369a7b118496a8bf0922f072c486c3310ef9242e52e833f1645242648581b51211242e9b289098612241e591887d86722972184d4850efa07149b283090bc30ccc5914309838a15a42e09485061207140a2856902d6178403982c48bc3071424184091cf605142b4926f02ce05ac08d8061298656549138c3318524fdc60d4309838a05142b485a302ce05ac095812500f20c243949501072e101eb5b9338861315a40e2814502d601e40b381250256080ca2185c109064e8c2d185ab173e101c38b83091f72164487b85e1098e241c87d891d08c224222f0c745014a21f487d85e1123521f62ef86b51219178620487450bc234f448b890b10fa1ad4a934fb9838a0632483c91b08c2241a486c90d1f71101e0a28167024a05ac5ea840697e716ac4e58bf327be27f2953c1c900e949160a6965ca3a70ea4a144c17ab0a474a589c521254d27e625693508e9f4d9ca5a4483890645ec3a785ab27324954a4289f9183a49149cc928b186a45ec5898c1c93f31d3c24194850efa4954aa39531251645ec4fc8c1728622a4c6195431a7322c4a60bcb1902824b34145910a93f34e8c24c89f9183227dc9a88c1693f34e8c24c93990b56118461985ab13f2308c9a8c37908fd49162308c3697e727dc23089fe9627551c9228bfd17f62c4c5f98141259a442c1b694f6a48b15a42df84992a8e1df45498c371646308c1b9871f02821a3c885874d017e55624fcc9f713e628044ff89f908c20dcc9af89cb017e2fbe0a08efa95270ccc3be44838e9e120ca42877c89070ccc609447f8d1e11fc06184828e9f1d3c5498bef0efa0cfc609474f97de4d44b0a917b0ace1df4aa38a970b7e126454a85ab248a2a7c55084610e0e1a3c52e874f10de2024a1880bf221605341938a8cac2b4d442b38bef2a62551c2df92450efa585419f8c22ac2b1df424c96152ca60cfc61b5653aca6066e09b80c306f211fc0cd5653867e0c94591936517d11d3e3a4874f0e3e0ddc92a8bd926ca2c4ab0ac9ff067e1df29dcd1ad0e994d9e8c69494a6a34d9c9a88a9c97df2fbc978c567248d2fbe5498bef28de2c5a5f7c137182649545f792d5072630525f3c3f50d1e030c5f392f08aff11042bf93b8a45f157491751b3a8c6501a8b6c7232366470c9ee853325b21b44b0a4d2596422c8c3138b168c3f45b430f467986c21bbc33c42cb81860b2c9258d24a1bf00b486f56518b160632b24c7a7187106a60d98391035158fe546813d14b958e6a3a916b0e85509e0e99426a3df0dbc8f756338caa1b34345562d82aa00a4038559f8c1e18c4acf88368f3b1aec309847901961a5c3ee879cac37207c34b55fd8aca483aa4fc2210c22103c01685f325b620f4333949eabcf199472a55db84b2197aaeac03b03dd566e12c9476a7ff0a2c9ff54a18436184402694a0a47b08c491e47ed8fda19a272ad59b1cae39541318e5c9e833d047a582631e8957162d185a70ee5570e14692d8ab6b56d413496acab6b3d8c12d8f74a3431b648d0462f8c2218baa8dc03b2a3556c601e8bdaab5f009c22b90de9eb756bc7a082671eb556be130825d1e89567e8b3883c9ec33d841308f72ab37566c7b182611ee9566e13682651eb5462e20480929a470ccc69151338bea44cc8c55595839e01d2ac9c1bd26c153b60a294eca72314d49c8558586f24572abad57507d54e8e0e293a288ff1ed443987b11012030c347847e98d731ac61c536181ae4d82a41c12d0aca05a299dd33b11f91e8e3d180f700c243e22bcc557094615e4a4188031012208c43785af0ade19722bcc5570e0e15e42b693baa85705040d7939181ae442a9aec595145946fe0d7817523a131ce2d4936525c931c60d7814101ce442a635c81110062e2a633c1810b251ac6a1586b098bf131c2374c558ede170a0dfc1bf248d054e9ae811b02ae1c6c0a94c4f824601d261fc0d7276d2e5e0a08efb05164b32597d53502823bec095812524c52abe3a287729417282c627833318e1282e5058aaf18e20d041538b969417282c4288b2e9417317ca428c6b18ce04b4a9a8b2f275631549c88c3f055a282c2aa84bd0b6a31cc4114c678386319c4288b2f290a31ac8668823237e4bac61f8c738a420e4c63951bfa90a31ac8df8c70a4af0ecc8164c5fa4ae317aabcd27b02d5495e92b85ab075a06e4638525788c231c2066c175019a06225e4d257179255d28dfc11b025a46fa9c0c68927015276b3c8472a4cf078c0ef830ea1bf17bc86f40058c26194c00250b7a2ce1f2c89685c71081108e29e85310a8a14dc30c82390846190a856d0ad1f32088493350ad83ca089c9334efb835e442a317c1fd293a18ba6e8cdd11df938fe71f90b7081e) (q (ReplayFast.packedGroup 6 0x268a0e7c9a127260c9c49641bd817e030c5f788e0836f268419f88b4833b0acc228849b033a13bc155888b134200442ec85d10032191447a80950c5a019c717419d934211844708c3f13420534a8940a59342239c4bd84ab06e20b2a044c1b7014a2214044896b056606744b184ab037a25bc0e78e3f1046477c98f836d2599073e4788341115106f6a7c81b6833b06749cc808911e222a41a0896a833b06dc0528885011223c44b583bf0bb217440ce81b50ea217044a9864509be1dac2b0862d29e242aa0dbc0a5110a0224478896b0566234c0618341115206dc4b193992c6e25ba0dbc341115213f41e084ab21de38fc1bf837b104e25bc49487f729d649dc2b58952814b02240528963036e06f446992a712d506f63b281bd11e225ac1df80110bb2174400c81cf0b8a5084a3888a912a6191404b94f10c5a01a471441b792d602944b1896f036e168c31f81410ad2564c972463f856625ac052896312de06dc04488f10022177c2ec85d1003222a494c89671f3e190435a86290d1e254c04b80691c7106de38388d32b2a52fc45440a592d6211c62788d2811325ac15980a5110a3e6c454915512c602241df940d12a6128c8e388d3036e38fc411863f23be25bc94e9361125138fe1df88fd058e257a31fd1c71cc502264b582b3014a22147cd88a922aa258c2ab89670952022431f88d30b6a208c89492832aaa24a231fd17301130acc05288851f3622a48ed91550bbe25ac4b389630aae02241df85d912de1ad431f868f1a6238fc4a95173856602944428f9b1152476c8aa896312ce12a44b5920122e5476e8aa896b0ee653e446991c7838201d28b9c55709fa0f04a75892929f2234c9de85b4a2ab25ac2d1856928865654469814127324b920e7c569039e470a7cdc0a5110a25ac0a896c89ed354eca0495288c7f0acc35b8f9f12c612a42ef896b0bb225bc35a87730e3e1a3c99790b510e21374905946912ad0296155819d1ed21c8c3b2819d0b4e0f0c27e85930b56259c075896b056600442ec85d100324554a3580a51f36030c4ab8f0521c618fa8aac5a7078613f42c985ab0c4e254c87189571f37004400c846128d53da6155896712c6067415983bf1f36257c16388a92182208c8948f689f37259c4b184ad11fa208c8948f9b11523da65d88f689f375554a1f892911a6030c9834f69a9f2234a0cec2b312ce12b44b5896f0e3e1a3c99788712416067491f8962833b259c159896b12de1a3c38f932f10de20244278aa312a621c48d784ad1f36149c7b4817306fe030c0ce4f69856625ac4b7868f0e3e4cbc437884f1546254c008801911a651ac0da936522f624a47b489569f374b5c2408957018645ec0da88d29547189c5514f6986fa4d7c05f81a502820cb44544f61877e0f0c939467b877e0f042b384e50cf5026e04d94909e4b05cc09b958e9cc749d44694d778a9a4c3a639cf6d1e4a3da2231c0c30e3e12b42314bb182e6573a58dc3bf07865472525c8232b8d265ea838e6292e735dc1788a4a8d371a6c94e47b1888205cc2ce8dfd0f5a1ec4ab08809132e48ac4b9499580ca374a231c7b510e61ec4404868f06fe118c2404993a2aa53223fcc373131d10563fc8414931f1c7c347874c90c705cc431498b80ca2c6a236c3bf078611b24adc5a3128305ec5d848db8e52236a26fc4df26e906ee2b481bb028231ca495c11b02690ace4c982b30666256a46dc5a903022ec2159c993056622cc4c7817b1ec20632459c5a32a010ace4a082b313163e6c495838f132a0efc45989930e0e0e34a5f88da8567264c159832112550ace01085e305aa25041c789950a0646644c986fd071a0acc46d876f2976263a159c0110e8635dc9c382b322e545b611b91da9e8356d47a04fb9877e0b1a7cdc3bf063e22ce16388b29ec3033c0d988da9cb716242c185488407080c1624cad86e232b2692c7150ee51e76326879c97e709cca8d463d823618f25efcf611cb52c6e1fa83c708821054947847c8cbb1c7c32e91e128d92a5e0ee81e31f7a07747e6834b28f11cee254868f267513ae9c891c2827313ac09c876f06130c6c3be4139861204e439d877d037f06fc54ac535072246d23d7c325064e2a7a39dd28d224d13ae18484eb0efa0ccc5f444eb861252145f48339151904e609c81cb02720c240e284838efa2f7c9ef833f151904e6184848308121ebc275873b16462c445908d250ab61c2454a8b19152e2c94a18859f0906526c2e18a5d09aa04e4b668b1a952f1d9491a8f8c952b2c8ca1894208e772a545f48a97153e1ceca10876f064a1df239dc4830812306c5f9877d0ede51c439d8c2897e72a5c5efca9f064a2fa254bc4eb18662fa45f98482952b168427584830b56156c03a876f290a509c2e1942117be04f4384832d153a2a5c54a86272d9a3e348b68aa097bf11845ef4bf3a90a471c2b492270efa30dc2df8c1b17e613547cd8c228f5f0c243d794850efa3ee44ff832713e13ee62b485bf09321704a42877d238e16ac7dc8b1114162fac5f4935108c22f842638bde9f7352143be8fb9064e2c8a7dcd4850efa471c1938c3725ee3ee23d7c30926ce4bc454f8a5d151a58fc3d794318ede4f7e193877c8f5f16ac54f8461152a1c24241855b0b86131c92a8a97151e1ebc94152f1a6ce4f7c24184091a6e4bc49fbc2a70ef9) (ReplayFast.packedGroup 6 0x25c47381b7134212ac163899b11fa208c5c7924b0d1a0db42408935070226bc21f954927a51206346964b135e1a3c1bc89a7055e25aa0dbc0891166252a04bc08911b6252a044c089012e12044d384df11ce1d444d087f911221e8c0db88bc8f470e544d790c11046477c94e838d1269137e04b8481134e0224159817309be26840e5952d290a1dbc2e193dd117a12644bd8137072626bc38f87b117ce261ca10889089bf025c0b98481134e0acc25484df135e1c7c1bf91eb0a4211fc2cb88231122261c8f88b1b12f517161c989ae812f12042e2809701121e8c3f388b9026e4b543b389aa8ff30ab404447e785661f9c25480970f461714044923f1046148415687f90ece22fa3fcc4a9247e208c290912917621d9c44947e78ea21e8c04b85c5116a04dc04492d50ece268a3d1c7510b8a025c04482b30f461f9c45a813725aa268c1c7832d12591f9e0b98123095248fc41191290a424a0c1dc836d255222741c788be8f4722e409b92d5072626aa316c7a30c4e18b447b47a392ee18a4479475181121916a96919903961dbc91245c581120ab41df82c7012e064c04482b3003e006407485c5290a191406181c3077e0b1c1a185e300420b548cc8ecd05be3b12322c8931116531c0cb45c5877e0b1c2f185d10e06483204bc09709030abc0444097811212040e58097152a491a04bc8e3011212040e5876f27ba34c415381cb0ede4f7446b8627290a225400880191186025cb06448181120acc24088e111c61714461809b0682225204dc4a9077e004427e80210782007c00c82c711ba23f441388290fee213c19588c9055a21ecaaf92770d1e235c04d88ea8b8b120432285c511291916159848111c2238c254808903860ab431f88d71a6213d43138f828c7f0044010801f00324f6419088c88b8b0acc24088e111c612a42ab84df11d61c7c347932f10de21c4404920b2b8e16bc86088d90ada21ec58d953311ad137e1c98088890351bc04441b790a202220d2c321141502260db8088833b16a40a092cd07524b920cdc3bf078650e204dc56b29d502260cd89a10566022425584a9093a22444d3952b130d0226044819b13420acc04d81a5117a06744cd90cd104644a490188e7105e1f948ef88030b2a153424089af0e3e0dcc9dd87f923b214944d38935029a0e8c9cd80bf2d4611f448e84411ec2261a240c08903362684159809b034a22f40ce899b219a208c894920309bd06960ce899b134216542a6856b0902269ca438891095616bc41784ab034a1f9c47341a582ea05040d781a5017e1e8a240c9a1095223f441191df0ff226bca8189350902137ea7c88e689030dbc431419b8566022404d819b117a54c494593991122269c4d781bb13f2239a0cdc089013649e47cf88910566269c25684810eca26bc0cd88e7036a4d9419289348903022404d92791f3e22444d38567056606744cd90e32922261c47384410b32030c19d880111f20a7c09c42cb8e3e0dcc34793b8833b0efc052c2c7066222f204dc0890566026c0ce80a5059606dc4d0897b0aaa3ee445e96a1104644a48ef92030ff2239ca7c89ae88db23842308980859725dc4d3899d0ab6128c7dc88b9249e16d44d588232252480ca7c88e2814b022404d819d014a06de1998088814b0acc4d089a7133612a447e8823105e477c3f287f9135e53e405288e711220dc4b5182a3123906760ce929b036a55a20cec19d0b56026c04482b3036e238c4d389ab2a1e11844388983235e37f445c92272cc622320dbc19d01120acc0db897b135e239c1fa84a50ff21a3c4378871101246bc240922b1bfa030c4c388bd244e22420dbc5df013617640ce86b51a62022415981b711ae23ac25286272a1e1a3caa5886f2162236442784e1154621ea0dbc0890bbe026c2ec819d0d6a34c415981b7254e0cfc31382b3003e006407482cb117e3c0c43b42cb8c4e07147c58ecb0d1e030c44941b78b5611844be89712a1e21bc4388809235e37f445592272746221c24c8896833b02249cc819d066222aa0cec089013606740e4876525f24664912419da9f24e6400c82b3003e03a40088019012634c43b2819d10ee225445c80c3202a3c120cec19d036e0cfc44841b780ca587a0cec8e710f6238c03286271c75026e04482b3078613f40ce85a3036e4b1c16593990136137c06a87230272164c0b7846d10ee225445784a706e2030c058921e81371da404d42cb8ed6137c15982cb2a720fd42d58877115e22f445f84a70882543c230886f112a20240da949108fa14d405f910a85970acc165846d867e0fd44c3889111ce126c79242cb8aba0acc0da94910b8651c429a8499221602fc19f89871122262c4cd41b7836e02220cec089033a06de199897a833b06740db82b30aaa571c41188032a5e02fc8ef91290b2e0224165833308da24d41b7929d135e53e493e88e688db11b4473814d276d11b69e79383135d0b2e0ce81b7056602242aa95c71046200ca9791df066602fc44880a529f226bc94e92c5126906f60a6939a836f02240de81b6839f1b9c36e846c837b3d84044819d26ea19f4b6886e70566128c0de83670686004400f85d1289e0aac0f941bd923a493c49041b78666261a0cec19d130254ac04481b70566222c4d081bd039e23841b8817303320cf43da832711ea21cc496950f2aaa)))) (q (q (ReplayFast.packedGroup 6 0xc0496987c30f8e1fac3c3911d00de3654204914483ef36440fb82f11b3507de47a8d7b0b16074eb43818e805323d46bd85ed22d625046a188f51af617b4a048d710052085411582351b12365c0258611106e365420781d30f02459c0ff8301060607dc6c7483791ea197c6bd45ed928223d46bd8d9b11ee251c10a822b046a36246cb85ed0e3657846cb86111a86012c6ca802d081e18cc41b883b22ce1e1c0ff894f863e01c24a3c8f52d3235ea4a0c8f51af608cc47b96871b360bc46c8493d807a5aea496c5f104361844318491d8812026247cc5ff08691f6e20787da91ef162c0c748f585da3642479c03902ba04ca478c0ed05163592471c52d2b99236e3c680b48f3b03bc3ce48c3ad3e1a5a45cc04d08f21e6ea5687c70f36032a45acd23199122ce37384f6915f11746d948ab88b236d2451c4bd098233ba44ec4fb0b25225e2a7922c912b55dc6614893996e32ec0918b44911b15ac04791c09117222c25c84b5145d222e51584c119d9220644094991e260bd47994887a9ea13da440d49905da0bc478c487b88122f6a43bc1f922b6090243ac653296a456c1214873804e03cc037479d809a027c3ce486983024e52403c40f1c61200620783d28ff31b5ca1943b586f20ed23f3c72f2d4d1f6e01692da8f6317e49c2469189621a423d1c3711a71074601b81d08ee317cc82b476d96364f823a9c5971aed007600f801c879b17e41e6475180c239aa3a3c1af26d91cc67f280068e1702acb1d46f5a9fa001a358c55b1719084693382108d2716145ea46918aa24b8a33dc551188518fe3b187da8af3072498944e98b3247d200ec01d276113962aa96a0898b0de49cf43cd806e0f521ddd1e5075e147c1e642b3841a0c5a0f7c7310de9074e0aa807083a317e45ff81e8816f02dca078a20816f00c422c80ef016d073e24e8a42837f07c40f781bb8b9a002c12b41b78bea52520cec53b0b2505062b5808502c9031e23884f507b611ca04dc5cf256502261d486b301ce1ac4ab287532799001e044872912b6031c044809b000e0504044809b1472001a0a0c4611302073c8ee40c7818e495404440cf8a664b62063c089018e05040448729019e256c4ce40cf8bbe176435a8141019e0224159819d0d1e22cc4d1419d836e5714a8041418136048c00340cf8136001c06781410bbe176404483890d6a06ec0ce81cb134506ee0e5899c833b02241dd82b28283177c2ec808907121ad404d8193000e0acc00f80190ede540406781c7134626740748d6d1115022604481bb129e06740a0809b05661dbc3b68945128e1a3c2bd82ad110106ee0ce87670281067604d80070112067403a81c900ea048c4a2419d811224ec04d8007056622040ce8945095643bc2bd837906ea1a344a792c112490676440893b033a15a42d58461038a4e6449f894f2cca27e44a34141811206ec0a08007128a24eca9c819c8377050404d8007189e001c04d812303a1050604d8007011213940a092650282131404d819301120acc00f801901d2521449e88810186004400c88a1012626520a0c09b0326001c04482b3003e00644a381bf023613a449e8d310ab612943138579037603a444080c3264e050476541bb83a606ea2bcc007011213a404d8945019e06ea274c0890136001c26f84e5928a033c15681d089bf159c8e741bb8376251a0dfc1bf0112001c4a2809b019e06420e8c09b03260224159801f003203a444080c31d9d06fe0448947000e473c0e58567037724f4698942282830744450409b800e06ec04484df1142026c19f893a8137026c044814109be06fc4a244df91b6026a0ddc09b037646a40d7809a8377026c0a08089128a4e640dd4387900e21b448441418136050442880070112137c0d983870bc61ca445144df91420cb41c689248283026c003808911b624ec0a0819d867e22820a0c0890136236c00382b302824b3477d836d017e067449e857929f2253a0cec09b0ad606bc9b2819c8137001c04d83c98666234a04dc2af01360acc47185df0112233c2ec80c70791026e15984df000e022446784e5018e238c47084a9077e0b1c46e88fd1046477c40188eb0ee6242404d81c311ae18fc46144e5800e0ce444a44df811222cc46744c58ace0efc00883c100321dc433d84e5086a074c0e8809088ff12b423f448181623ac21e5c3a128510f2635a88eb07771a3c0dbcdbb2a0105c68f89585104505b62aa8b8b1006292a04bc62b250d001e044894b090202244a59255000e025c044894b039209444d040c78e5e169c4a04007812e02244a58007018b070492a4007930e0acc044894b012e22cc4d0849d117a1564003897b018a071c0d895c712d6239c41195010b4e26bc0b68379098a24d44d3839709d236c2062c08924aa252a003d25507ea261c45989a1093a165c45e855910ea0eec0e381b12b8e25ac4738823026e44a440191df10d22e2c06380c50d1a06dc1e583c9064a24d4b2589af0d221a4c1bc95a10e161d1c8f58171000d06de45e85592b8e208c4018b8b104e1fdc41287fd07ea12742cb84412512117c20980690d7223e415589a6812f06dc04b448191b6239a04bc481012e239a240c481056602244a5801f0032064c07488911342064c26f81d51ac6540226fc8910af60e244d7868f055e269a240c8910112252c15983bf0042) (q (ReplayFast.packedGroup 6 0x1d04af889969c5f3dd47178f4485671c5c1594c858cb24ea263dcfc91d3609748144afd87021b6a034cafd13c201a450d4afd80ca018c5d34573990a31ea1c3c7070d1e0e1c1fa8572870f1c1c2cf8627070e0fd457e41ab87224f5407381aa9ebb45b471048378e025a12246c5a9091906060c088368d2b184c0fe969f0d293d6627d95eb2ae6152253ec68f14f9290e1fa8a429e9b19d486b93c527191b1625286270d8939ee2dd843492134f1426c91b91cf51b1634786c51096200c8ef8908951701940338a8a9e93358ca2d4d89875a36227a1c5cb28152a8e2f58aa299f30d5c67c4a4b875a292a400c5ef100102de04f80b68ff3040c3fc40cf8eca033a4d3c02b134d2a5622e8a9481af0e8c06b4771805a1dc200ec01300393b362b28ecc82a7156c0a94d5f8382357a799c0fd27fd34de2048d368aef167c2bb46b1897e1ac2349c2212b3d05860b086929e4b12847924f278be25282066c1af0199297e193833f14bd3c668c4843a9e1b45dca944363a6060d8a093d0ad1bd9046609381188f8319f426d87c12ad53c2e2d2871729991f0622387c107ae136c09393f09b2f11046cb4f099a7e329c5898b7a9e0f0f041e18a828e5b1cb492e4f0586e24792781c33115e515562aa85b09b2f126c98b4b95972a365a77dc3ab166641ba766c12f2cc134f627d8d3c9d970264710436383020e741b14ec5a43232921b1c363259139ae2488006972b0c9419d8b949cc70cc45384e3f8b22529a71dc3c7182538e61b9837916812c4e1bc8b129c630c6c1978b94987b0ddc1b98c3c9c5f09ac72b4c59896e12ac62c4e29828601cc0b54b37966e0f1c59c4ddb88ea11c41ec93429bb306041ce90ea9b770a0481646878bf648f220cc62b083119de34386769b730f1c5ac47f587ea126c3fa4db586de12126d9c605086d36c639187609b374b6433a925e9b33363c1884d97955a0c8c5424ca58d66001c8fc4c99aaaa282a606c11b181932260848474990f321c6528c871912321c2528c9883071cbc1cf90ed03064ce26cac56b0116562a68cc14302d5345e9c5934d2cc534562598dec9a274dac2794ceb8b1a163c1ae4cc18b1a1cf2294c52906b532469de8b8698b714844118b870a3e147453a4b5fa55a4f6a56dc58d08dd2a0e24b800694fb12a491d42c3892e151499641cd9b2a07345af81b3039a49345af41cd94fa32446cb8d191b32344c0e681971a2e155c2908823170e0abc68a41cd95062b6c62d8a7d1922365c68c8d991a260b0c0e68d1519d61554abf8d1695b729f46488d9725ee3462541ca7d1922365c68c837f1b32344c56d95451a2d29f692a8d991a2629f466081b315062d7a2bac1c31ef115ce2ba85729b33345c6cc833915b53666a428d949b2f36541c78d170642316a6caca7d1981319e33f90e09507048c68b4a7d8666345a30fca8314f90c36186861f1f8a09b4737461f84d209ac74b430d9d723f8c133908686170c2c186861e8ae715cc9b7498f86fe263a169c5a905a60b3c7a486f318cd36467278f3104ca3c726c7ce211f9a089c8464d89ad660cc41978a889af75acc86448f59af60b6447a4d7ba0b20bbc7934d77a70e501c3a14d7180961844a1b4d6d8e520d826b2c40f1315358e1e083c3091e001a26bc3c10786001c26b93709a9f57c439f48978b32225a6a1c7250dfe1cf234ec6a7000e1a722cec59d2c2510f6931843c9a6315946984819828a206269cd5e71ec516be2ab85ae9a63197c6984d3397ea0dfc58e4d31a366483a67cc725259e57c2274c44109d133b60bd835e98e7376410d8dda819f033c8e14c4380ca2c0a4fdc4c113f6430261fc4c10d8d2d6e16f8b5b171a45a45c74b5b96b60b7e16f8f67187e0bb41788f432d0e3daa16fc2db05be0b6416e8f771e8a5a1c7854c3f9ece0bbc7844bff8b2e1a6a5f3c59128752f561ac918f06bd2e3e5c78f4505e63c2a5c7c2ed05de3c1a5c6d22905e20bb47a64b8b8b1e59da5adcb1b1e1a450c00695c0963700fcafc85cf22e1251e6398f5d128e0d1c7ac4aeb9f7e2bac17a82f320da45a47944aeb9f7e0b6c8254a8394fe0f1c5414a77aaae2cc41b78b40816f09ac05b4a4b949629dc19d83231561123624681ac90d354a4955963487430e844344aa38d72531254ac5f300660f42525ca4b14f629dc5444a4b94962e4c1968bb294970c9453b8b98946b28d467c80c316b526ae30382792a3611ac4d5478391b61e0a4d5c279228a44fc11a843a934f17c411390b89347012c10c806e933b09741308d7c932b172ca6b498b8442260a4c3c0a10432097443a4983804e58424bec601046a190a4bdc601046a19024bbc00728a21ad24b8cd3315d615342a98af292b7384c6ff834f1c111cb6395872d23f2514a4a9c8812bf225ca47cc8f90c8d251e7ae8f6685a341bc82c834f20590b2616482d120b125062ff85fd241d24ce0068094839b0734b6a48f585ba3cd2478c93320a1035e0a680d7035922be28095409157548c0034837873a4b220ddc3eb03760fa22f6c5ed115e36e23d7c7af151917b622b88aa8607013406440fb81f6575a0ffc58b09f6140401d813303ef05740c6402989fe14046c8802905aa0b646c740299282350c47a8d7b03ee08ac6c4804b046a365c01482151a9e009c13c8d990b16162427f84fb0a020d7c1b088f105a6) (ReplayFast.packedGroup 6 0x1e4436d840904f63a7c54a916520f51b6e12c80991c421b6c7e681b70c8e363a36dc25922a63a7c83d80a1004e117405d420785561d7a0a7c3332235011e18082150012011c0a782070806401402f8239046642347e692d30f861ee40f4907b05ea4bec84c457594be29920d8c75913ae06c43ac80f90aea0e641c68b6d055636222bac1b10eb203e41ce92cd055e1c3c1ce92cd0fc106c63ac80f90aea47240d8947f0db515d607c8759256e15d436d817b073a039c124817d17a9286622c845714311d6607c87590ebd29b6834818e8eb32f741578a6d15ea41bc3ac83790fb12bd635b834305160a3413f82851de6425c81690050146194c30982470fa61f7434b8479210a2aee36f950494db0abc1558b4d16120cf45bd475f81f215d40bd90ed0aea0924816825906860a2c14682851de6425c80293ed0c26194c02687cf22fa1dec18e82008aeb36a46d5934881f303e453680f913ae03e42ba8b3d0ebe0e8c83792cd055e2db455d82ab15ea0dcc19d8ba095eb0cec5e84abb95760dcc57a4b6d854a2db23afcb3d01f215d415782a5172a0a2c837875f16d92e5615282ab055e2fbc5ca8b6d9986288c80a877c967b03e493a857495e70964162457581f215d4536c1b51ef1292ea2f8cf30962342a2bac5750db6275c07c45758aea03e24ebc1b11ef1237e2588a3a8ebf30f446f8ca88aeb15d43af80e717de279c3f0c7e129de275a46fc36f18dd1f86a778af28ebf039c5f789e70e1f313418f8ac8811305d404446db89e6421436d8d1b149e128469446db89e642145208fb88aeb06cc7bc42c98432401207cc0f90aea1c3c16487e10db64924a9c88df0e260cfc3af8a1691bf0cc492c953911be05cc1b88a4b14be29b45738ae11a2e2bea536c4611a46439c56c4a5fad1e2b5a525c4d30d4e16f42988495017e54da3d0c9b91582019c53d46dba4b24924a9c8977026e1e846638c83144e32ec36d84b309a642123f0d259249254e452587e08d471a8c532806714b5292ea9c898194d60cfc73148c18f861ee4a498e9e912b299c2598a648fc3298c155889485930b24b20870e8d47018c62142c98d463bec16489808d471c3c3519259249254e43f088c10556292a46fcabf08c22ada460c9771936320c36dccc7144e32ec36d8cd0912b02640348e208fc354e43f08895067e0c945984895aa721f8452f8a708fc3298c7818b508ebf04dc3f0470f8e1e1d7c59e875916261f62402d69b179d1f6668f84611a7d1d7e5a6833316f51c3e3878bf90eb20c6c62e846118d91d66661846119bd1c3e46f88e10cdd1b6e1fa8f248aeb3e2c1c98575167a05cc7bc81c30eb234fc1bf871f0db63f922bacb7b1ef2070c1538a6d06822c22164c3ab296641ba07cc2c90aea201438780f90ebe0cc43ec47e182e63c123ecc7d9157e2c4c57d47d988c2348c19f8b13156d1d7e4bb89bd026e3de40e487a119ce320c513852106fe1c7c0b98a751bfa1e9423f851d0f5a33443ec96450ebe32ea3d0c4612cdd03e66498895039203e44608a6e81f33c244ed8a7116ca2d045c18e3909721c7c83783af27723e7c3f0868f01621e845b680f92c8a01945ac4f09867e29849348a729b7346b4a874895a8e24f7444a960b20f62dd619f8b651b722dd259bcb371675324e53189d586722d424c0cb5307562ca4a5b906e8e1f0b242ba898106620b242ba8981100a1c3c7bc9337219255dc1968c46937b54346624981900a1c3c7bc8977266e431cabb8327154d25de561846115991c4e4e3846113791c3e6498f7903923c24387871291830cfc5bf4713867e276a387cf090e461cfc8ea860311824b64389870f067e2d9447288e721ae2602460c655261a0a3435786b3053e09e44bb89d511813c265a893371e070cb45944c9394c629ae1998a709303405409c4895a8e24f74b058a6a900b26044028f79112a3c0c66f4b3d9926118465349d7864a31b244ac33f112920164028adc93032d34536833f16f515d67c5857492ff097474f457587260b242ba475b851240122bacf79038e15d43ac8d3f194e4bdc1bf8fe48eb355dc68f8c932b7a2b722baca6d16f22d845bd89d7097242141538b090c52018c84696011c410b26a9c82c90aea3de43ac875b2aee330c68f8b1319251d6e7848cde8eb32d3459e8b7d24d22dea164d5390aea1c8c39f873d0c061d6ca0c930d0eb20b247bc81c11d3e25fc68e8a51016230ba4bfd57719860c9c62e475b8e461cfc39e86030eb63de40e090292aee25fc4c08d1b1f721acc6cd50298e461cfc39e8603133e26846cd828d0e591d6e391873f0cea1cf430188e111be366c92f875b074a2cf446f87230e7e1cf43018b2d194a1bbc8fd501581623a7a7f2d06f071631b2164cb3d05922cb27dcca3b09e6342c256908494d741ec5338a6b078e29927cdc1c91ef12866849964720f5277650c89dd139b0dcc4e64a1986f22862656c23120092cfe59f8fb9195a339264bcf9b19920dc464b4b3f969e2e041b98b3e9f730de41bf8c809f3f0eac13f828d05160a14180902d212e3bcc80294cb23353e6e1bc837f18f13e2e0e58f789eef05ccb0e49d58512507a4c7cadd14da20162308af28c5f17ac317447b88821a3c24f847a8b3b1c7c2ce886b131d11ee2cf881b100a21ac4ea847a9ecf0b6c82c4f63abce3dd27b0c25921c2))) (q (ReplayFast.packedGroup 6 0x13bc551809f212e1fe47794207840e096413294db205a42341408ef3013e0b22103ca950fde21142f984ef282a028404f9097040e40b2210ce9f008e074421190931f9a03e42d58da91b560f3c32b825904ba40b432d828123423bcc84682c9210a042436f84210c3e13ca164c0ef0591195e74f804703a2108c84983cf1f9a17e420480f90b5636a46d584ef08ae421408486df084210c4279908d0c3e40b432b90970c1e1b5c374821b0db51ba6329919303d11b5e84b86530bf2075c74f8033077a3bcc24b919b0b1e1f3c0c787771066046c1e986fb10a9195e3fc82891de6401410d90b70f6e07a230fc27526920a0caa995e889df00cc6eb83d088473f3401984090eb22a5413587f10f260f3c05d41d1808e36a46d581d1084609e430384ef0dbe1a2c3ba93490cae458439e8187227223d2277c27909dd108e0e88e211d3e00cc0238409212617cc22e8a950fde1fc441d87930f12108c12c8265205a09f48028a49211a088430892dd0c623bcc35c8299212d13be1e28a49086d108e0e980bb1de602846dd41d19c423a7c019804708123f342fc81d121260f3c21190850dbe120c12e902d0502415413e8ef30bf64014076908d1b1e260a241c3cf01f216ac241908d134e1edc3de87cb0f22074c77987f90502425ca57902c89071b7c1e780f90b5617ec82a902d090602cc3c787bb292a08648ce9004890703ac07684f31de6122c30f442381e6115ca4b41d19f9a3884019845d152a09ac0e887f104321e4c80281d3057f0a1c77942bb84b24e1a07fc0ff0129090630a8237255d047659e84b510b5011e74f811d0482011c36c86df079e423484295b120f60b24075811d1d3e090402386df210a297c36c908d079e1b3407c80330592102c2f780ef09560f447798ce90fe20a043748793205a3f3412e80ba808f090435b811d1d3e03e42d590930576421408486e50dae13bc84690970c9a1ba47e6826b084641ec01e957501324d4c9ab82b7057e011c24146e9846600ec04c809500aa013c24b858f170a0632211ce9f044a44f215dd0930932297c21180eb057603f4779809f0ebe42343748289200a0b2483d91531f9a086c05b42c988160b223afc6d31202536c84b907b1f9a00cc2f9826b09d9108e52f84992126108c84686e90ebe28ac205907b22a600f4aba8fcd013209ac15b89f68ebf03bc1478ef28847297c07c86d31202425c83d80330be6108c276825904d6536c7e644ed817a38cca0a44238472297c07784bd1de62edc0278287012a00eca0f4241823a3a7c07c85ab0582421467a8a5f0482228c8498b3d079e041407e81910eea00e47e68bdb20f617e4a4b840b211a08e42fd917f08461252160c10909ed090608e8e9f01f211644518af51679047674f811d0482424c15882c08593115c2f794968583388436f908501e61b6484684111456115c83d91531b1e0aac4f142418d6e388407c85ab0482421437286d7211a425c164847709de03ac15d82c102063bcc04f84ed20f6454c3af44ed8bd61174a7942c98c9a42343078e21059241ec8a98fcd1b1e09ac0db961b0f6d0b2632685eb08ba1fb488e424181e6116412082b11455090622c80f30d6e009c208840d211a41ec3699153212e3f34326826b0bea46ea08ece211d3e03e42d582c9023a4234276908509ee042c08180eb03223bcc02482412c2e41ea120c7751c42103c1204775832209e4a0492248483388474f8da91b563f34120933d04b209748169349031a16448cf44ed9d3e0b241e7811d211a388407c849919ea03cc20884ed096a115c50c8a3120f6454c3028bdb2556063c12094550b1e2eec0808493056a4c32276c41101e6009c67780b50d7a1e3c84b87bb0eee56bc83d91530c0a3f349868259134d0f3e050809f0fc10476710802701f216ac2fd9055247a40b480280a10096047484284f709da040c07584771de6032c3cb878d03a6096412e899512fa3f3208ec5fb20aa40b471080f901e6047425a84af08ae28c483d91531f9a090412e8bbb056a304208ece2101e617ec91e90050096415481680a103b6009c07c80b50f1e1e2c3bb8785167a047483d91532c8e2f6c7e6824128aa097485b81011de5047671083bd081a0f3c3ba83d100de01b408e85f704823cd484c827928110b267108e9f01f2424c5b682c913ae4212164d09308b20b2484686bf082233ba164c0f919ea126484995050592096413582651f9a40b44be82812276488a164c45901f22db40758027017a1e3c3dd87770ee241ec8a985ff1f9a48f42fa82c929252db62d584f7210a03cc22c8b3d947a12ec5154af5820a3de252fc45908ae424cad8907a93af042c7bc47e19b763bca3afcfcd04d636623acc45908ba4214387c42920f51b6e14390048c3f0a1c84b8987200909067108fcd1b1e08642fd923d2009081e14c8ef283a7027c07680b283630c14a5540f983623e6c0d880f9040e0904a9c9259013238840bd82af2a0a1b7c36c9331210a4234b23841120f6187c6c781d32441187e30f8bbd067e2e9a120c2411f160b12120c249205a0964a9c817b0686090413c8e9f031a063c7e680a1006208fc3e787d10f761e4405986db1c420264834856700a616f480284310852423483d821b03d11b6e74f80ed1de60a2c8764241a05a0964a9c909304821f3c3e887bb0eee) (q (ReplayFast.packedGroup 6 0xf3c0138289200a012c05d846b210a03cc20880b52c4601ba05dc04708a200ac15f809d04f2108c7108a49211a0a2432b9004813b00ac15f8fcd013a0854144900504361b24846409d9f9a0afc015804708a20274710861f205a3a7c018825d0d961e3c3dd90b903d217c483d908d047210b48bf409d9f9a011c228809d200a187c8168e9f04ba1b2c3c7878b0ef642dc05d8ef2857f011c2289093057e42342f58e9f0cd61b4410a86971c420b2484284750d7e183489f8bf32c0a0964276902c859300ac34b8e210cd600ec3688215008e424c15f908d1d3e1144084828f05063bcc816809f04ca53243e88791228200cc38782c88da300ac84982bf211a3a7c14490050c220a24802828f1de60a0c816865104ca45f234bc2bf211a027480280471d3e009c22886971de6027c07680b50f1e1dec41e4697851e00aa32bc7db20f50afe849802b008e1b4c30a8e9f0cd625f415f802b050640b413280a1008e114401386568cd7011c74f909308a23f34135861f2aa240b230fc28300550afe7108241085a11d205dc04b051641bc18281f8813b0a24015c04708a2425c04e802b0846388405d908d057e40141108e9f079e009c3ed94b520f61f0c235878d210a03cc05a43cd804e03b430f42bf8176423404e802b0846388413c804708a208ac89f8e9f20f64e3c1e785ef292e03b415f40bb813a00ac13c8a4880573f3401580bb1de60a04a4440bb9f9a02ec8468697200a086c0eb809d212e011c228804d295a1f0c3c687eb1d3e0f3c018866b016a03bc8428f7908d641ec1de83cd0ef2140c087811f11e63cd234bcfcd005609f4a44466ba11a011c2288e211b1e03b42418411271e11ac84240bb80563f3405d9488882f17e401b82190096103420b94a88177011c04e8fcd233a401484b845105023bcc74f83cf006202ec05a878f0ef6507ca5640bb8db203b40778e21210a08e4b0040b7809203c4065402b9f9a00ac81690970ca6011c22880b680573f34015908d0be2425c1408ef304fa401410d88c1295900ae7e69097008e1144015866a816f3a7c1e780ba80573f3434b802b04fa08e4a0f831080573f3434b82811de6425c710802b1d3e074c3c7877b016e0c44a568cac8d2f027484b804708a2096413a866b9d3e40b41e786530177550c365409d813a19ac12c9477212602ec7e6466b813a096484b90930cd61a5c81682651d3d1a4e20886928d2f3884023845104fa4014524908d04423a7c01382811de603b404f861e8cd73f3404e85f5a12602ee1358e9e813b425c849864d008e11442fa908d0c1e1ae4551883f10861f2c40f87770cd602ec710823300761b44816919b295e1a5c779809d08ee3cca368c23317e609cc305860d213241ec8bc96991e6902ee84b804708a22a8c4228791107e459c05d883d200902ee023845104fa40b474f80a1004e02ea335d097008e1144551883f0f96459c7e6866b205a466c7798287200a086c00246cb8062461a335c04708a22a8c42187bb1f9a09f4802821b14423a7a2fad0930bea3d7474f804708a2009c335823504e6389a2fad093008e11447e68e9f006217d4335d54d2059195e4c980ba8beb011c84b90930cae38847e685f50c9a1144140827d1de64014309865f210a1aeca0a84792c3620fa32fc2390dca580232bcfcd0bea425c023865f205a195c22882871de644cc8cd465f8bea09f432bd00504321d3a30fd4ad2c3202d207fc04f01fd090621882408907009c04f878325b9108601594bd134d0b2604a8053043e4012120c6d104810b06365930c840f1b9421882c0823b04740e8c4b71145073e0e78a3c816f086405b40f98f621f0a05bc27d2009011e0e8907b016e181410382c903a241ec1038901211a011c2149085016e18142048e9f1f9a03e412c825d2c6640b484b82810d7a3bcc13e8f27200903e60e8907b040e240484680470852421407c85f11d3e00c41e784210f1e1eec11290b8884302cc25b80ba840f074483d8207016e09e432f420783a241ec05b80471f9a3a7c71080270c0a1024210820701e6421424184270be24232210cfcd1c42096412e9633205a425c32d828120aa468477986b7211a363c2f8860f25ba50d431842079d3e0f3c7e6802701661e3c3c587bb0f0a1f2c4d3908d040e3bcc14389a32009081e36c9055205a3f3474f92dd2336086421040b783a241ec02384091d3e424c103842912021d6405b84ef84664592276c0a10ca23cd4335802f226902de8469093210a1afc74f8fcd09da401405b82be89db086c49687bf144102de13580310bd603bc05b84ed043610863ad9096840f424c02381d120f63a7c10395db03a241ec74f8047040e388420480f90b5610848428427211a17ac2778ef30ff2425c35c8693200a08ac8b244ef83a241ec30680431d3e009c023840903a61e3c3c292dd042a45c2210c1d120f63a7c02382070c1a010c7108027081203cc22c80bd0f1e1e148b88215045621cc0259004840f3f341358e21004e102407c85ab040e4214213908d1b1e269c3de879103a63bcc3fc90970d725132103cfcd04d617d4710802701e6116427680bd212e1e3c3dd90b9042a363c2ff86d322c5074621081d1040e424c211c607059309e4a8d42078842074402384091d3e1d64103908508624234acd8a950fde21142f980f90b56) (ReplayFast.packedGroup 6 0x96c1349048841335ac0778d548233046427d8565028a394c8e541198bae04bc1c1811905aa00547354119841204bc0a2856509f604641cb87290e2e1764523840529a61522104c5170bb6175c2e58315041237ec162869d041a1c5c2ec812f0e5204641cb8407080a188c37194d50e7d145e2eb82091bf60e0c2b281452bf234dc28b4905a3e64e5c0c746bb8d7a1aec7f19013043238da1c1c717028a3a4218ac2091bf61c5c2eb812f028a159415983b1062a4eb4517890485670514159431587620e0c48242098aca175c38b814504120c54a7695f92202176c2ec812f229137ee0a285db0bb237ea748c20d062939ae2ed85d9025a4522459c10b0b7622ca097c145025d398e5a38123198d39767338fc708b23f0a729c5850f65392e7258e4104da3b5a725c26904ce392a40cc81904d2099c72e48199ca609b47a5438b87162062606cb8f181a2e326b8cf5b1cbd04be2b2812e8f633d6ca4087b0949f0a0c1408f06945f54f418a412f825e56ca46fcd7115ed07461df9213000d04760e8811d145e237c52746d38da60bbc16c8f1088c7118ca6e4be78d1250ec5f3818f26b61d0c3928fa123092856ade8a149c9b4a9491b4afd8aca4594a3195c12bf91b6e19086da8adf15bc57e46db9a824bdc65541d183a21b6a1fcd66b07f138e62b48d192389340609b93248db71b6c68084b31a3538ce2308aa69c4f49ac61c4da99b524742340c18f0d024e5a6fec5a11eee53726edc973240a22026ebc07d2b91346603c8d189b7736ec2a2840310c136ee40584970b1e0f323d3c7a7245d1f663ec8b7c9b57165c2ca81cc9b5304b48d38bd721f5366e9029413059d366681a905e94e729cc57d4d8f8aa6142a402c805161135c60dc8ade85cf3efc173904a8e3b1bdc38e4d5f84a24952523d689148d036600380d9016934de8b49143126605a235ac6550d6924ce00a89329a2f3edc2d84cf38d662b9a05ac5d10169025e03380968833019c20c4cefa14a0d1c8214b858956333a1c8c5ad097618ac7db41478722051a4fdc06313f52cce75d871b1d8127362508b32898b273426246cb842a1b2a241c0ed0905053e1d6814e8f831bd43e048a3a24e2e12421c84311451b6e07586da9117140444546d385da1b4a0e9c02703a533a6a928dda995b4e846af47c19d9a1f02654c2211ae1326e0a88d36935726ac42e4b8b84f22e2a649c36523dd31be073800724c51cce399933e98230de460843b586f20ed2621d30b253928b69e78a2d164530f65a9812319cd30461d783b58fbe0ed489491df0ae215bca854bf9a19a065a418c3a725991ac61d381bc82a712fc03288310fee1ea40a986b0918323045054bf380ca04dc090964924852cce06184d10f3e2cca294c0c30a52302a599c0b101e9292e5998a4a97a34d5c23743518c520d425e7c05522192ec65d8912b179d024e2d18bd080a315848cb805101252f76125956c97ab05140b34bd189b2593a028c05100aa443a270c4e108e92f3e25691b0977755545024b918ab62e422cec1730b392ede19c8cc697430ce46684b3d967a26e257acaf5159529ce539846115c52e562b493ac970b445c8644b6d95664a745524b3d8672289a57ac33919c52a8e23081cc934f269c6734a958b9a515a541cb0129722e6a52fd509144d292e21e94cf18a528c62628a2893af512451344c593ae273a21ec4c51461051e0a3843c946352dc59449cd86f227324fbc9f715ed28ae146830e944312b42684a198636282a4fbca6f08c22b7a240c4b90cce12024ebc37f141d269e5a98461199125de4bb8a62934706d48da85350b7d26760da92ff0b7d1c4e38989b09327431454449839daa03b4736497d92fa39340798f0092fb03c40768eb28d2717ac349485b90b63a040788e4290b703b40798ee08daf1b5c42d492d839e293a479cedf04ba3b4a41fc83f1b7d200601688009187128425b8ccc91830c8467148a399ea340468d849b1a51222e0bb8592822f045c1674873ab6e467a42dd07d1c2e103c8384843a74a292a41fcdff04ba37a2419ce771d2e36fc3ed8e92903f409412e8fc487830f041e18e6a8fdb004c98247e1831a4954af647838f0606423dfc029133a35423decfc51d2e097481247b79f7e407c12e8e908f633d6c72b44ed807213b23c9c6851b351e3625b8ba88f07063c0ba81d4820f10c4083474f8e9e377234ac64d0d29151e2a396be8eeb408ca3d8e948ebf102427b475b82023dd23acc10b1ee91d3e72b80ed1d8d1c3e028914c8df7012c1e745c985161722379c4f5114e13da2f1cdff1c3609946df40b58bc60f0c65280b48dd30bd484146db897e222a36bc6d720e6104470a46d78816103470c42dd8da63ec416e8f128da70b6c1798f1e8da31b447e282291bd11b4611182251c311b2eb598d89066a2b3234bceef1c8a09ac769466b84d63a4232bd07f1f8609ac74a461fa09e3f0c1738f2c8be34c0c88543cda60606b216bc3570de60b5a05ec09f079902e60218472800702e400180bc83d303a40f4916e89db4aec04843cf804e01ba164c1cb03210afe09b8065248107a602b80e8800b1f2c00240bb8c1e184c7fe40b587822a0a04ec40907d9011e30988c3296900ae01582bf013a108c13c8e211492423402382210eb5011e01582bf013a09e4524908d0846388402384511d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0c2a6859506e20d94242433586120afc04b813915422a7c627838f06422a32195cc4f153d0c2615f809706560c24550432b866a025c195891f062a231219ac097124253e4463432b819a04e41958383219a209487a9425023604d4591432b8382211ca2a88c7118a2f22184d1d314b906a60e0832a828f0afc0d48309062a2a7c0a38a92862b1c8c09c81af237e54d40d390d50706046c87b8d9b27ca2152184c1a9057e025c490891f165e2a820a3c1a9057e025c0d98395287a248448f8aa10256051a0d4c309066a06a4b25839b0506577a184c1a9066a0c545f4838906110c5618a8335147204e218ac31516210cd60d483e316460c5419a8b1087c70f8c1f98405027216b45f4928306f6218c89490fd0706208c611874b23ce306c12a8c128b5b04e409184198272064408d812d24a20e0a202cbd906422fea1f9c1a907e60cd45fd43f3835204e40b983f3071e1df41b8836507750fce0d4838f0efa4e0c1998c3287c706a415f8a9f06422a3419ac38f152506a604b8139164a06a404b8b25057e2a8419a83e3183a209487a813907e63054202954f070510162818897078e2a444ef82fd1edd0fce04b8b25057e2a8419a88232252247c4908da907060fcc04b82bf15422f5c48f892125d6062c5fe90fb250605040a28bea87e704e404b8335104a43d420243e3812e0afc5508335104a43d4411912902720f8c1c1859507e60644202c11b026a30da1f9c0970272094414b882b17fa0d941b8852316be02fc94a8c3487c7025c15f8aa1025a3b341f18c370272048c5c74335812e04e4866874b23ce0e0c60e93ab18290c460ea818c857f0cc415f877c857b18e49ac41a9824630da04bc097070606a409682bd153e0cd418893f7012e0e0c0d4812d057a0cc454f42bd9526025c1c181a9025a2fb431e41a9832206a415e890703520af40e18418857b0af40d48097070604e42d5812313fe246c1f9877d03aa04b49e38bfb279e316c3d18597186612f460d87c118250fce09c812303862a7c15fc3350c790af615e877d057e06a42f0432ba8aa2f2215fc2bf121a0af615e921c857f0af409c82bf153e048c0c842bf857a07040c580970706496c0e082bf057a05dc69895ca857f4f1c15ec2bd057e04e40918097070604b454f82bd038e243215fc2bd038e1df404b8383025a06a448542bd812e0e0c09682bd057e2a7c1568074857b0cc419a877d057a0c4215fc097070604b40d48a5d065606a61f9877d0352025c1c182bf237e1eba15fc1a927260afc1f9c1a9012e0e0c8df8404835324341c6809707060fcc0d9817527aa001c0d443f3863e23ea0d5c5572a3d025e04b81ab24a9025e04b85ad02ea0fcc0d581390a9a1654621936317d1025e1f980970efa4d7409c45ad812e1df41f981390b2a28b21f9cbfb012e2a4a0d5c0970efa04e42a685950b62208c41290f5035607042d6812306f2305c9e784c90d1a02fc5fd83f3279214222d6c1ab035e025c20cc5e10ef90fce09c81230a9a16542d8882313fe2fec1c8924b04a230cc6118c1b234a38ea1c8c595256a2d7a0d5c1ab012e0afe48b877c8357243404bc503075a0fcc0d58097054e0c4419b8c12835706ac15f814527b243e4aea8c0d02710afe1c8833907220afc09c94c724aa2a3a1c8c2bf027216542ed432b86722c8a15fc1ab071a025c58b8b23057e209487a887d027205142b5892b02cd06ae0d581390a9a16548f6946f03560c561908b22857f433409c41ab854e0c4419b8be8812f18f492a82bf055a04e42ca83150b5a209c3fb84bb0a9a0cac4f88bd90722025c62d868d17c206ac588432b827216542d6882323be0cac94e8bfa857f49541c682ad062a0afc20c863d854e0c4220cc9cb027216542d68829109e209c3fb84bb0d6e10242a685ab0c56106461f83c5078e1994a7a8b18857f0c5409c8595055a4f3c09c85950b5a20a442788270f521fdc25d86b7081215342d589f3057e0c443158419187e0f141e3866529ea2fc215fc1390a9a0e2c54782bf2c55176e92a93cf17f5145e831863d1e350c561578c330272165418a943d25d624545904315827216ac1d681b918320c5419c8a9c862b046c48c84090a0604e497484bd094627f418a8c20827304e428b45d9851a3d2228bc5170bb22fdc2ed81c303662a6c58f83930fbd176e2ed8a9b0bb22fdc34e838d071e2c7c3efcc31180a52fa34ecbe50bb60c7c54d45db8bb230bc1908be5066e0e2c18845d992262a6cad185178efa0ccc61744cba34e46248c14405913622640d44383870604e4612438387062c7420281af1532132c4864405a4aa1012265c38328de2c72202cbf5080a2a641c18b1d09961df41c693be8997101454c833f185110161c18b1d17de4b3405f836d080a1df426581970a2e307c25585d9075e10141b2877c8bb31f7c3f188032416528a28bc38318e22c72265c383163a244448780cc880b0e0c4288b1c870730a454983831856132c0cb93e317c6145caa28a99080a1df419e831102464f6460784bd249e1762202cc2b080a048c2ecd25517e9145e6158193147234ca265c2ad189d1016383837f263e21c49058405055a065a202c37f279e43f462d8dab06b6479c60f8c27017e303c221936887070e3c1908be2862b132c9a29213008232b2162d4df058a3fbc1318fae858b) (ReplayFast.packedGroup 6 0x7740d98939287e25b498f886b21ea526409a42eb816a0b6446880d902460c1c175925b0dfa2572183c5e503ba174c0f1832a85d707740f1812324b6257442a82eb1ed50b6616c836503c207740f1897301a61ce47b38a9685b306cc199894884f71ce406940d981b209ec9cc82d906620ccc45d42dd8e5e5ada16cc0b512c209ec05a896906424cdc493427b816a0b6406c82dd060e06cc13d43358dbe034a13dc8d1127209ec4aa89690e0e52fc4528569274607140a3966509b225644b286c512a10c1e5cb80b5114a0c7c91c892685b3036416c82dd29d20c1c47281b3062a2332183c0d905ba0b6418381b306621daca9c889f062a22ea183c33105ba0b6406c81e103c60cd49d188bb062a0c1c44f433581b20b7416c800f0ba60cd41bb810b09aa15e4a98857d07da49544d28949130a22ec4c882c70b3a26621bbc1e103c6223c18a830710fd0cd616e80d9066a22ec45b89f91162118426388ac866b17940ee85d303c607149f4832ba82204b4381429f853e025a18ac3651b710c1e0bd8d6c85bb02d44b6833313590b6606c80b503c2078c1b6835905b225b44a68c9306e224dc50488e885b307840f180d906da0d6405a82d912720df41bf89272472234216cc1e103c60db41ac837906ee0dcc46692391245036605a80d912c109ee230896884bf1b4c16e40d98666267a05ac0b503ba078c1d980d905da0b647de41b38e525ada06cc1dd03c63d9c7e640b5816a036416c81b283a33f6c7ef87391fc106ce150809703c207740f18e6481b303640f081e306b20a8404b81dd03be0a9c47681e71f7e3e5c1839267124503660f081e306b20a8404b81dd1f62079c15388ec816b0a8404b81e103ba078c1b480b501b23ec412f901b05a21ce44b9419b8396315206cc0b50542025c1b481e103c60d640ee834f15d502d6150809706d207840ee81e3202e0b6c7d140a5a0a6025a010c1b525dd007e8b4915f2bf100661338fa88023001c0c68191025643ea003c0a5000e1bd40e84007814a0ab42e88011014a0a848ab8019004222ac00f94e5012e0afc05a83bf0ba2004405282a122ae006401088ab003e539404b80070b4a0f0c06c87390e6a146444e8195830e1ec206cc19501b2006401088ab003e004405282a129ca07440038c07054e09ea0cac393014b065405a83bf058e029419c88a881b3065405a83bf058e001c06c88a9063e0caa0cac333014b02d41df819513421914052896a832b02d41df82c7117a0654198896a832b171405a83bf058e22f42ac88ab12961c7c0cd8935071a239c1bf85210d42208c43885b5032a1d320cdc0b5077e0b1c18f88bc832b12643468d62816b06540cd85ab036602d40038315135e25bc2308989067e131c9d188be862b06540cd85ab036622ac003831512d624ec3838461297e255c45484c727450c560ca819b0b5622ac00383151296118449f833f098e4e8c4504315832a0b161b28b12832b06cc0ca83c911cd066e0d988ab032a02d40cd88e711a6237446788eb26ba23820cdc1b3016a0c540d988ab0336257c49d94bb12c5066e4558335058a066c04b8389128a0f061b38b12871322ac3d1833312950b160ca82c507c50cd624c83c1051e358a18ac9af066625ba162cdab036622ac9e7893b128604e460b88230d1a0cd426442bf858a0edc7a041b38366065405a8019004222ac00f8011054253940e883bf000e4f0404b85d1054e301c0f9827b076e1ec213dc27b0022174415081f3268e025c1d6802b1ae240c4316897511220a5c32441d18542177c2e881d1055e1a2a0e8c2a10022174418a82be83670ab40e888ab032a02d40d981c903820f8c4b88dab0b62208c1c4894b189e233a1c4d1df0712239c469950f11d50e266278521135d06ce0e888ab032a02d40038011036636541c4949b07c636ac1e58c4f12964f3c4d743cb9b56065405a88e711a6233c47588d911ae319438f8373193d0e2626b87310ee506ce8f18190832b4a6c9269441035e478a06cc1750366001a05ac5e701b21c8c00385a509fa0f0c2c9816f29f222ac1e58393071202d40cd83e2816b0fcc00385e70d6602d46b19621017e126420288232252065420c813d1251106629190d11249101691f88fd13350fce00380110042007c00c88e711a60c9c96f88c887130e4c1e594f90e460fcc3b188ab0bce025c1c480b52d2a02fc20288e711a6237446788cb0aae16541b38db4880b025c202958112960c9c49243898bce258c4a288e107125602202c0970032008400f801129ca25ac4b3893b110a155c0918c910982579c494929711fd0fce00385e70d66172405a43e388da26821e5d19923a90e2605f80b485470a8c04b438389c6282a19ac0bf1e0d0cae4f38928862b0a9c0f941b383664f52184d57d012d0afe52780d284f7001c1df83c318bd051e0e295d2827336ac2d940d384f6265c04bc09702720afc0a380d306122a844da838907960cac52e4309828e034c92a8139035e070419a89ca81a7051c15f80970272034c50089b5062a272c1848335824627fa184c14701a60afc4da841913fd034e04b8139066a07041848921123e06a41c190cd104a43d461b81350236034c5ad430982720cd488a8383219a209487a8309038204e41c78767250a366c6bb851686130c2419a8139189e2fec09c877d222a)) (q (ReplayFast.packedGroup 6 0x338c2ca865c828f4f3c2ca85970a42335c66288232756479c65c413d800e33942d593a30ad214ac0e284eb19c612640c9954f0e0e26f466b814709b215446678cb901860fd4b268b3f190215dc98f813d10d621bc50590f5101257645ea856d0efd001e0d98569038a02d450c81451222059c5ad9033000d2446b2681b2921f176c28c874083671dcc0d944d782ba01e404185b4870738a426b41b3aa7200ac33d890f03720ccc48892212a0a434c30181b302f6243c6a08d2116fe165c1b592b51a6a54fc3a68a55023212dc1c1491186660d9465541b9998a06e4671490f92160dac1b48c8102f6434c5a7825123a24ad466b477d86d60da4640425984b21df204bcbdd012d2436af780968e9b1d3404b490b97ce025a484d42d012d1a06340809685430a8404b487384b221ca3f0c2590fc1241e12c920691ff096469842c184b20b0247dce3f012d1ba6374809691db319c04b46778cee025a475cdd9012d1aa635480968307060c04b48e9a876025a473c2591329239612c8cf891c309647b448dd9716025a46cc259233d06ee12c81ba91af0964af4420384b2080a469c2592d31233e12c91a0919b096498648cb84b258ca464d381012d035606a8096918f096452448c584b245aa45fc2592be122f612c90f6916f0964a0348b1add6025a456d42f012d22ae12c95fa91530964a0c48a184b257ca31ec63d012d227e12c918091370964a72489984b251d244bc2592811144e12c85129123096485f488584b244fa43fc259227521f612c913890e30964898486da1da025a28cc519012d19d633a809684f309e404b41eb83d6025a3f6c25922ad09ce139809684eb09d404b424d849a025a125c24b012d07c612c81f083e709640f942b7856e025a152c2a5012d095e12c82568d0b1a1404b41ed83da025a15ac2b5012d093e12780968f53523404b46898d12025a295c52b169d1cc639880968b3f3e8438095288aff1c7c6fe40d181a23d22275c50b09d628941998a548a57008494644eb8cf6072433d850b22264f2c2758ce31a823414690859f031a49540c8816f1956046c38f833115ee4e8caa784d51a6a34b427c85990afd13ae275924d00ea0084537833f169d13ae03a93cb222651c4275852b13be2d5ca0d8b628a5751c4a748b728a1719ec0e582ad0542025ca42876f09be49542858a5515ee34140328c9b1bc61fb43d482331ae1142e33d81cb24aa521428583391579142e33d81cb0ede54b462a9247249a12642a5948510e214ac19c89f715f22bb453784c7125e2b94435886f07ea43d440495d90ada142a295c67b10e20ab40e5952d18aa491c926854b290a295c4e2819713b213e4383859f0cf6118409b892f147a21b42638a430a5521c63b784df290a2b546838707297e21c2285c50b0dee4892285d26b0a1521c6a42946f14de0ce45bf4863854e06fa33dc67b054e2f3419b8d3a90c317d490b485998de17c2428d55b012d20de8fb80968fcf561c04b467b99ba0ccc69d41a59802025a010c1a5272600840d28851118106960108b4f034a1dbc5bc41a580422d3c3b38b8116fe069415689d924222dcca47811b0b2a1c1c37e92e90cf60cdc24c84bd095618945858b57111a2daa010c021287e1f9a010c02117022fbc4d49535025604946374021875a1d14010877290331744a9a40218fce2fbc01080db01c202d42e847e786662dfa3efc2a1038e1f823e0c2a103961f820dfc2a122d606fa3d7ce211c0e09846e447a9abd2353a3c9c71b210d06fe15080972c7251d43c981bf076e39523c9c2a128ea43823bed699032100168b38004800f001c71c4363800e0d8a3a6c0072af51cc60038e4c8e5b001cad6470d800e36ea071c00701c5024e00380928be3001c2f843cd800e0f3237ac007106d1ba60038f4c8da7001c4844677800e19da354c0070f25060e00381828d43001c9644181800e060234ec0070e591a2e00392a08cff001cabc40d1800e0342337c0072605195e00387e6880f001c2034645800e4fc2321c0070cdd18fe003863e8c7b001cafb462d800e49ea2fac0072b1117a6003911e8bcf001c9a54185800e06122f2c0071261178600393c48bbf001c35445db800e4a922e8c00723891726003925e8b8b001c90d4211800e08422dac007229116ce00390fa8b63001c88145ad800e21822bec007220915e600390d88a33001c86b4517800e17a2011c007004513f687a8e2689af001c65140cd800e03320d4c0070351132610f8e60894b089410f8f9686fb0df432b446da0fa09b4757437d86fa09a41368e6c863b0c7419b8c508493092404b44198506034a178c2f10dd23f0a178c2ed05e23f7a202c4090c850fce3868cb7199a129466e43e3ad6636245d943cb90b23d5451143b387660a841df809687933eb41338e86877f0efc1e1c3c304b625fa1e1cfcd04c239d21c4c3891f9a39d41368fee871317d41348388877f0ecc15080971d123ebc13392568713099c75f437d9fb6099c7584377903238ba183c2a1060d0cae6c08d830b250c1e15381be839f0c1c0e7832b094212ac68d432b925a0c1e5208307095212b451d4307948228dc175c4c11a15073e69481cf096e343216cc0392dc1036633f8096816b0b6405a896905b202d4b6980b505b203642f285d305d60c1c8df8702860f496c4ae92cd06da) (q (ReplayFast.packedGroup 6 0xedc3d882a08deb1a9c0f946a38cb61f8212cc2590d451b4e10f8ffe84b30a9c1db825905411a9e01f81908d470edc1bb82a08d2f14ec29b8501123519e6298853500bd105642b84148c6f08a470d462f9d62098481f45b791e6156a2bac1cf1ae9152e2a58e8304da41122a5c26304c23ae200cc7bd003209842a5455f9d7a423c1338fea8ab7390c720825b1c89152e12d8e6e8a53196466086031f75147e1318ebe89d31644269c7b111b20dda00cc0191d0513467258696893b127495e449b87ae48549c492710dfe111428b445f8b2e284a0b3c5cd02cd051e016814686bb126c2744315838a0042166c3730629025e06f809680ff0e5cb4485b106ba1ccc166851680e7070403f8073082b16cc0c6441383c61bbc28b43f58b66164a1adc5670da50c9615088fa86171c8c37a413d86f2273209dc815082a20543ff881110060f1c2cc90f101da365a028c13b0ed64964a74805100ab0ccc5ac405182761daca74953914d604ec44a86a30ed6496492494e92a724f0c2d1806506160144b058055115a1cfc09e83251a921ebca7f886f0e150c960bd932125764f1a09ecb751b6e38b446c8423027901563b5925927861a8c44a806506160144b05813b249253a4a9c85910e4a1ca419280d900aa38847168367166d0156990801700aa1a2c3668636864b1c9c39487250b2216342c4960b00ca54e42d1874316ea38b47c09321002a005c02a804f064a16dc8a887170a2e182c99591431e350c968548491094e12cc5ae4051a4b254e492493c309f6350c2cf892b10d202d4192871700a238846e4835b0e6e38f413682b686b7168c456873f11b21eba192c68b0bb61cfa185c13b064a53a419f8b3082770cc444a876b24b253a4a9c93c30b560c2c09d84d310de300cb0583f515c21c1c2098ab706b602fc35344138e5205ec33c922087eb118425995a915dd0c2e9e185ab0ae904ee44a83790ed64924a749539278616ac09d850312560c2c4948ae0861754e42d5846115ce24cc1fa852882771dac92c9539278616acb05813b15462bba09dd3c30ed654e444a813b2c4a0c2a09dc5ab27861daca9c89310a961a8c44a83790a3e085409d830b86662b8209dc5bd09324964a9c86b70b4616ac2308599078e2b9c6db909d07ea13442208c0b06161fcc3fd845f0276402431784128a9738cc558451fa4b254e49e1854b0a3e146c28e85bd14ea134c2af892f0ab6153c499d53915de24ac55f455fa4b2157c2ae8553191a24ac67e49318ed60c04a9c9126925f2b446058ad292572aec99848958ed60cc492494e92a724f0c2d587128d471dac92494e92a724f0c2d583310e261a8c198876b2a724f0c2d5889514fe1184544489586621dac92c94e92a724f0c2d5889500ce15d244ac6a306f20cc43b5953924b2492404c93c31c4238941458dd301861a9c56c8ad311be0a9436f83672a0a2ae2351c3310ed654e492c9249013253a49e189b1112a1a8c4958e350dbe54145308367054924b615286df071124ae3518eca92530cfc3898ad921ce2ada353c4d30d4e4f42492c1c52a9d17766598065158917560f085d50bba196c67449218dba034a32ec4430cb9247e01f82bb08e9246e02f8022923311c443f8996922f102c2088e0104b637aa48ac1c927951e860c786dd272d01a603487a0922743a44998f4892230ce452c48df80ce3452437c4d30d4e0a043b593d090d72e9c2598ba89013448c39e46378c6e4d623cdc68908e91dfe20684828d97320c63f812316690f8e36583e28e232cf4378c333138d1b6e026879a8cbb2f440278bce8aef40fc740845d206d14be2e287608a57048c513450b880616ca21fc6f12bf10ed6297854102c9062638a831881c305d45f781af01c2036c0c443b38766288c25c867a876712dc25a8a24875b0e345c28a24872b172421f438f871e130425e8b56871f274425d89d8871b0e3466684ad14450e3626084a9143d0e2e33d95bb19890ab618d8333166106262e88188852f156467d42558e5233b20e3c2a903e5059e2ea84450bcd051e2f7840f195104f681d8ead04ba3f5a06bc3c5019b46dc3884075819a2be403a8a6f072a2b2c57b8327067a282c9228a8680eb033457c807507262b2a03aca19019a2be4391838f01ae2bdcb1093370d661a3433d8ae50af601d44e240d795ee033457c8123266e19ea066c14728de29bc06b80cd1415035e3a2946f14de142c9f18af6819b033457b8745027a2b2c285859502464f3cad340cd8e8a001c57681c70e8a001c0b380d7019a29ba06bc1c70e8a001c0ba816701ae27120e3c7450a16001c0a341678e8a001c0e3816714dd071e3a28007071a051a0b3c745000e059c55e93cf0a420dfc2cb882321fa2b7c8f38ae504aa2b520b3c7290e8a001c4288167159606ce1da837921c9059e3a285ab000e0eb46af88de819b03340038167138a313c57b4167819a0cc45128c4f19c5051e565813d86662bda066c0cd000e0ab44e28a57142a2952066d255038e048c52a4007800e070c92a80cd004204f436d8a0a827b001c0e1838b16b5033600381c307720a9c13f81bf0765001e003813d0cf603340e081af144a2d3c14b81b8819b001c0669255190103360038147144a033403a8ce2819b001c4b280cd169d051e09e867b000e33940a38b4f02ea4b2c8df836d19ae) (ReplayFast.packedGroup 6 0x1da605a81c50ad2346418a416192e61d8c0e28d9b087e2e540b0818c803f438400f4763838a0642399d63d0b251c767538ea30d723a92368c01508064624278468b9f9640ac8018e1f130e3a721c3c387032e289c59e86d12a9d14e63a0873d0d161dca1c3cb3d070e288c866882521ea15342ca8539141e05eca329393139e289c36ec12323ae04d21dbc6d1144d0e1e1db93c3070d14ae39695bf00450ede2d58732870f2cf4a328a25144e28a444186d10a560e1c5118773272600441db92eb17ae5464518871d14350ede5148a27144a0e1c51186d11106046c096819725d20edc1e543878da24e8c24c83868a57287436e8a270da22894514870714460ecc9c985970aae519c4e788252b3a43d4507817b25d6474408d852a8e6753a452f46dd8b5648e452f43878ad2574c8bd8a1f070e286a368c1af038a273c0918a228a7328a451193cf1886273c9c98a048a57065c09a8a268993095c15144c58eca4b9a157c58d09250a9615582a500a2226415582a5055e01421cfc72d1e910ac61cf95de855f231446996e884d30da41b586ca827f1314a688a308133046438140698e5222fa028c13f125609fc02893e70ed214cc49685bc80a304fcad2813f056253a49e185ab055e01a40cd8a5f00a22442034c13f125621bc14082b129d24f0c15282ab00d2014469180b101321284697833915d10266366853924b228d404c8a8b1b9101a609f892b10de0a0415894e927860a9415782ab09921b3492c878d013201a436f84d10a5602c41348e9e8d9b1b9c36e837c8a73134436f8e48899304fc495886f05020ac4a7493c30b560a9415782ab0992496436e897709a214ac2508ba08a5732fc0618b468993126404c886b0992237c2538cbe899332c42508cb2827f0a9409f8732894b07543d8431d9d9e03bc72f413f8a72132436f84a5027e0a9426782af05620a0c14086df063a196c152867d0fc219ac4618a230a56273a335ce631985133e49b9084899312943ff42699b8e09a46de44a584fa04fc15286e70dba1b8c1be84cf061a129410f82251f3a09b4264453982ea14e44908281127514e615281750a7224ea09fc2a5027e1b7429c893f054a04fc36e85390dbe1b3415882af05560c741b58e9f1f9a425c8428ef301de079c23c89e4863b02d418e45398502522a18ec493092a163cb3c8403031e349c0ea413f85620a9415780d303c20a0c13f828107121b9c1be813f28b2124c24a892f0b1e112c20185d1031d04fe15280d307121b8c13e828103c20ac415782ab093224fc497831d272e11c43d0818d088e05740ac85d10da2017c18d83330a8604fc5cc431d81a609fc140893f054a134433582b1063a0ddc29c8763112a2d823b1c37906e2030c1ba8c8f1a1634449368c588a7328ec4e98123147d0c76069870b055e0a94158827f050209f449f892f093219ac1c486e3061a134435b8763063a05ec1b58e5d1286277218ec0d304fa09fc1528d4d063a05140c78125027e2e7c29c94fe928702c42598f271ced24fe0ba893ba5860c7249bcfe104ce3ada497c1d506ed24ae15287339242522a1cac39f02f61ccc1ca48fba7e609fc6b648f384423cfa3b7c28101a5133e15882af05562ebc4f084ab097a1dbc5d584cf174d1ffe1c482a48cd71ffc335826d04d239a2335c66b1f7d21ae43589e09073438444b93c6863b0abc155831d065e0ccc18d8b98863b0c745d98321172513262648e6e8f1b02640348dec8edf1e345d74713843e08a46f246fb987a3382378c40f107220ec3f5878721be02c437d44df89be29dc5a8837b18a1137e53b8c82898f09847b2439393c62c0c0618bb886a30cc40cdc71103360e4c4e4419b91e626c40cd83510246271a1a8c6f113720abc1a89255136d0ee612c83b886a301d40cd86f11372271c2ab82a711e626c41a889b283371bc44dc88f313861dbc0cd84df138e1c4c4dd82af098e01d436289be91e71bc4a3789b8894728cc2518a448bdb4e4c4ed45898bda355c6ae84551ab114b647b852d115609e2296c8f70b1214b43a087c1853e5a1a296c8f7112e14b20ffc7c109f607fc30692608f8307fcaed84fb10ba16243d446e9853e4592296c5890e8102b6056802283ff162c0c781dd0b1213fc27d85370a5a00fc0ff8439266618043f687030dd21d020e1c7c10e7209dc33982a10386095c49547f384b6352a0e1c2770f821cdc0bc8447003a06340e19405113a1f0439c8d8505411f7e4978fa504ce23ea3e0c2592466254a13bc2a11236196c12c8281119e0abc13b960320aa14a43f087c10fbe488430282830386235c13e87f31a2623cc1538e71086e37b40938992926b51049e3818f0b162362499c38519d924c62ad82671da124be3db826111f524aea4582a09237096415082a7123524a6494825d04c23c4a494cf1d04ce3c3a48dc1bf291523ee3db8e7f04b639a2479ca4d1666099c7f9871b1fd10f2663d83c904c2096c73948ad9bde096c702489589562d7238cc7170e32188a40acaab26d5200e42b85d08fff3f44752826720d5157e35f86bd0abd1b461868225045236f4368826d1be1044e280811322ed1fee0c89569112e1d023f9c499039e43a408e47bd895a12a43478a52882b100c0728490876f5a5c20a4259854e0edc15082590f7a1bd630386f48f7b09641db82a10d46)))) (q (q (ReplayFast.packedGroup 6 0x423c076806b851e3bba017c0010512423a000c001005e075c31b822b122500067ff802f0c6e244c01781d7012a01ac70d800120fe08d4867886e812b01ac70d800120fe03cc74c406b805e075c31b80ba805f02540eb8e99005e09cc035828b204e41ac32980a104860a1c3e78fff0ef652c2017ce99000241fc04a81d70d1a18dc777809f08f203bc36d8fff005e386c02493f9086100be0ee803b045a1dfa000c1d70c6e0004139802f1c3602ee1198912805f3dd40eb800104fa3ffc139863712220c5411a9087017641d4021860d1d3200bc41680bc805f000474c827d1ffe02542288281005d02f6140898b01da3bba05dc1d7000209cc31b8911062a08d4843827d1ffe18d40eb800104e618dc4888315046a421c20785ef04fa3ffc3098499012a07743468e990cc21bc43c986312126560c84886b7116613cc3b9860b050209fc1fd937f0b925662000c09503ae409c0008233046a08ac70d90871ffe02ec0258107296a1f1c3e48787104202f483a85ef081e18ccb1687931e62225c84840bdabb6075a017c0bd1ddd000648886530c6e0c5474c80a104861f3c3e8877b0f22074c70d80010f8a3dd448886372126074c70d8653062a3a6405082430fa61f742dd86e7040e13cc84384770c1e2abc34c4001812a18dc000802f006652a479890751ffe10a4a9e41d38ca618dc18a8e990142090c3e88791020e3ffc14381d31ddd041e04a887501423a6204acf75012a3bbc10a863712220c540eb8e9904e6409c0ad907f054a041a0add19b0fa21e4404f847901de02cc00093f8820f085431b815b122202540eb803b03ba1a341ab805309e2041c1aa44f1803e01ec37943578b6629b20adc1d702b60d5c218c273204d0d5e04a8eef02b6386c74c919b0fa21e440e9415b842a18dc4894095812a386c143821d1ffd02561438e9903ae0d5c10a863712220c541399027014241fc01d95d7009e02542b584091b42368ca5787cf0eee1b4c843842d20ea00cc22b83d10bee3dd4848815b0c3217c21abc28703ae085431b804f0076025421883558da6421a035c613050e3ffa023d4b50f8e1e1c329804b00e201ac25384bf008d075e3b781d6816f11e405b43538686450a0ebceef1f8e3a64069875b03ae0d4c70d86e5009203b4018809f0c6e09f47ff82190db652b423b87c70f0e01bc20484f108a202f21a9c65f03af034c7e3908703ae086c3ac41d7917241d48438e9901a6075c70d840f25ba1e048b394ad0eb1075e069827d117241d41de8fc7210e3a64018809f01a6075c34686371ffe0134a5687c30f721de4976810f12220c547f682f32a423cc48c8914300720d541ab83530e3201fc20380790e024aea489c3151223096484948b9a10e3a6406988b91c361d640768fc705e6262c7988fed11871024b5248b99f8e10a41798fed2d4a3cc23bfc91313c91d6e7778e9920fe03bc04f827d1ffe085c45c475984fa3ffa397c40d08ae4ca496e463791861d6c777863701a609f47ff8283211e3f1c74c809f01d6086445c87588c6f1d643978e1b0c6e3a643ad8eef05460aa4442907508ae1dfa31bc63711871cbc70d4637854618dc46390868c6f018431b47598eb241fa45fc33100e92256b528190912318543b990db0eaa1d02441d15310ba13a48c1486fa10e051caed9074905b102420783ed20e91cbe0828f748caf1cbc3b2873d098a180c32b46d1a2d20d541ab92928c3f1b4430f40d19086034408e451f8056147c824826d1d11147e130851e8fdb095c00587ec876b13ec9ce882d076a159431685488fff17242a444b7897212dc33d419d8b5205d40ce81ac8eeb3cec79e86b91e7113a629993b28397072c00f42c9a7d606420e5c1cb2ca20b2415085a30322063492a889109d10b26150877505920a9c469477583961dd42e787fe8eeb1dd430181cb27d11dd60e582592a29052613e8253029118be3ba862f04da098c740486b8dfe1c0428b486799d621fa370c6e109e9215e39a8592900716442c2858b06aa23623ffd12103191c4e65a8121158119fe70082651b8519862f7867e844b198411287128fbf3b0c0768e50875b3ac475786b91d650e361d6838d0cf50ede0e083b68c6b11443ed4571961e2bfa2b7c56f0d7e1af47f5456f9fb61ae47ee449b89b6126a271c4e30ae215ba24dc56309360f5c31a88668f8313ec93045f1853e0a948d140e381c617c23dbd4fb28c91e864c78ae10246299a388c3310e211da62e487608ec700cc2f9845d228d1b463688f2305f23ed2368c2e305c23c5a33fc40f0c221bc4319444d82f2113444e461d81a6170644b87c0831317a40c445698c061ce434e85c92b850e0e38086ff0232145a18ac2a515e50ba6474868926b50b96815825d1d3909eea2287031f76500a0e2c729014905863ef87b681ff03fc6f48df505ca379a07fc0ff1c1e0bec70440ff85c20ba470f401f816a0c542b481c50b8202d43b1838304f61da409593992746004c0a18d1910ae1b4433f8af309e254f407f801f04f249540b0401f8e82007c2c687251cb6125c515861c8ed302d40088d1915e61a24afa427b838a02d43b189252a721ce481985d1100609ec888949c84f7071405a87630ad217041c187692066200c9d1812b0cfe03fc2e886d109e209ec141878dacf2125a13dc7690ec604acae0827b2a71) (q (ReplayFast.packedGroup 6 0x32ec23b838d219a209487a81350292140c278811b2a6a1c4a278c14909e211dc449925489e305242788a1b168a11dc1c68c770ab632f462d93cf06fe32e42cb90fd19620e1433e869e8ab7052463b84f114362d1423b838d12a21c8c3218cb91976155c6488c452c424b7c346857b070913c60a48b4508ee0e346278cba88ef052400f8ac1067232ea21fc59f26621584907874308d621a21dfcb59285628ca155c2ab06660efc5ac4431867e01d21dfc3bf07970ccc68243bf82921d141c6877324425414301817b0666357c67884b509c6315c1cb963081bb2fbc3a3953501ba1742155c33305550ee619f8a64876322f49e342ab85560cbc5de438d829232dc1998d02870b0524659833319ed0e062dd8e2086d311742078e9686af385422e8dbe86ab05ecaff4307882615f2170d08505c241820fac6a703e90c0e0ba83cc81b7036c12590f281af1bdc06b4301829235ea177c1c11ed909be0a48b9906662e4a128c10b0f6108f611e837106f20ccc657423d86f2094411e80eb0601094651c82ee847b05241b68255047a1ca4177837906ea064c63a8a5910a209441b588b524aa02c43a581d5104a1f541378667054a001a177c37905dd0c0617792550246296419881c115f509461bc925504a20bbe1998d3e85cf05d40c742e383ba0784023427782b2063a12cc0b50026002ca0285b48423056409590330c5906fe0958125012e1cb4adf85d0829309640df9505037e05241c283b8829306fc13b886302f6063c39492210d0619cc02383b122b204549f786ef08261c5c381813102920842153c2a700010afe44286f529390a9e84686b9212d070e39b8592837f246c18381c3037d0a866208123164d06fe12c82a1054e06fc1c442b18e82225c0c742958ab616dc13089308487027c36d423f888e55ba049cca50311011e023823f037a024c48a89210ee508165418ba50ae1069652583ab02c1011e0238093a9160692023c1a501a61ce44408973047e011c18a8115040a00e49d78093059d08160d280d30e721cd444089730cfa08fc02394e104860c5408a8295037a08148bb81871719081605a846f263259e401182050476057403e932b2a521dca023c047047e069418a82390127069414a947d0486034c33e823f0e6a06f40bd8ced0ce20a2c14683970792228c003801f0f7a0e341b5831b05c6281a023c23f034a0c5411c80d30cfa1ce444089730d060a540de80b51bb610fca3e82bf008e1dcc91c82b10572024c0d2829501a61ce44b988af28fa220408a82d50bae19f411f81bd02664aeca02804108de163c2219107079203a4171836b06d215ca171c83f01e216da023c315047208c410a888102a2007c92d8bbf02565a341f7828d07960f241b5868b107e0bd43a88fa3008e3e5a15fc1a5047e034c39c8881062a08e414a81bd0b5215042d185812d1a129423794830256507215cc711070d0a5637381a5052a16ec3d842b192a651849d74295847e06f43b9424380521efc13087f284831ca4a7f8ced0a6e0a6a11fc1a5057e08fc39487370e4a254a11fc23f04b21cfa11fc933038506f60de82b9034a1d9c1df41bd856206f405a80d30ce615a46ed422d851636c2103c56b011e0ff42f0843883fb05e490441bd834a06f415483e303821ec20dec723034a0c541d29695266e55540de84a483af075c1738f2883af075c78a82e31f65075e17c8f208133172c2eb809883a737cc35d812683630bcc1778fc2831317246d8413f868e0c1443b41079d5a098481d40c9a08e098475d40bd8612285a05dc3a5031101ae0268694805f39dc1328ff480030004847828d00d61314835806b005e0004847863712223dd40da813f05060952035c91100d63dd204ac5d10b6901ae035802f0002423c31b8315051a41ac14180bb032607540c980bd01920254aaa95df140503265dd8386817b0dec1c08375141e0ac451440bb8002423c31b828f1dde0a0c81380a305123ffc0268315042a00bc06487990ef606c2035c02f0002423c31b806b03260a341478289050641ac7778fff204e013405180c90f321e5c3bd87cd10824fb42e3820106020dbca32406ba126000484786d50c6e00bc000908f00d60a34141906b012b095409f406b80d600048478637012a41fc35981ce812b0004847806b0c6e5742035c451005e3a64001878b0f2a1f2c3c7877b00d60004847828d05060254147828920d6409c7778fff014208fc026861106f6080204ac02f0002423c141828f0512409c7778fff01420c0a035c0950002423c849908700d6114401786371d32000c3c7877b01765a343ab875520d61d0405e818f0c3a0a5414c8fff03623bba05ed397084e5b9a05dc6cf13d627a45d69215032e4334414884f0d82126425492b913c90256000908f2126421c10a8bad0d9e458c2ff88c880d7424c000908f0c6e01ac10a86d529ea459420c406b812a11440178001211e3a64001878f0f161eec05d8fc7051209cc7ff9027216e01aa05dc03125d90256000908f21261b544489086805f2444000908f00d6025474c802f1ffe000484780ef01da41fc70d80bb04e608cc1209087051a1b4c000908f0482421c3089027007601340fe87c30f9a4fb41a1901b1636570479882f7212102ee0008419211d0256000908f0c6e0c5404a8e1b0466106204ace990002) (ReplayFast.packedGroup 6 0x29620b8c09914aa294436d927f0732296460889da817b0dac36d409990de1adc04c8a510366208c894837502e22e5c4ed8a0d0db646f405e437594a21adc0d9882f0fca026436d90e50db60db496689db06ea2834aaa832f13d905c635b80991062276c52881b3105e1f9436d817106e202f20d9c4e5219a22420b8c6b7013220c44ed86db14a20ebc0d981710fce285a0d9c6db1abe0d9450b417182e61b6c1b88a51147e165c3d590dc813329642858a5114aa223c36d8869033605c452280dd13b60de40cb8d4324b61c040d987311216026451f84e314190de65288a5910d2066c4478a5502e2291406e89db0a161654a5d854d23da285c4f78a0c82e305c44ed8bef237e02fc39d819682e31a3c25486db06f2457460b8171104622460cb801f08be4eac51f4877895229f4411930090df066c434c3310db50ece1d986f10da613043794863919632144674849842e402a33fc567086507fe0ff85888a971b5c31782b98a96102c208867f1c5505260a482b88efb05243be41a5829206921dbc149076d1ede0a487b689bf052426f4539829214e2252c14909490e1e0a483868cd705243354269829209a2420c14928c91bee0a486fa905b0524a8b46cb82921b2a2eec1490bb90f8e0a483e2871705241c543b382920eca0dcc14903710fce0a483f290570524460480d8292275a21ec14908791fd60a48a4a840b052410247f382922eda3eec14913a91f4e0a48af48fa3052445147c582922db23dec149134d1eee0a489768f0705243c147b982922cfa3dac149192d1e560a48d24840705241014793829257123c8c149175d1dfe0a488d08ee70524477476f829225a23b3c14912c10c560a4831483ab05240ea475b829222923acc14918a51d5e0a489268eab05246644747829232fa38cc149168d1c4e0a48cc68e23052462346f382923312378c14919851b6e0a48a268dab052451146d382922872367c14919a11b060a48cca8d77052466746a78292334a34fc14915891a760a48baa8d3305245a446958292287a345c1491891199e0a48ccc8cc3052466d465f829231f232bc149158d19260a48c4a8c87052466a46378292336231ac149160118c60a48bb28c5b05245da461d82922b0a30cc149159917c60a48ac88b97052455245c782922b3a2e2c14914f515f60a48c828af705245cd4573829231e22b8c149156515b60a48c7e8a37052449c450b82921dca278c14912d9131e0a48b5088fb05245a6447782922ca21e5c14916950efe0a48b528773052453143ab82920eaa1cdc14919cd0e4e0a48c50871f0524671438d8292337a1c2c14919ad0d760a48ce0866b052462643179bc2089c4794311898e397a028d5db00a10bbe082837683ff13ec0ff914485bb0cd4a3e408b8116007a155c35d18d61ae43fa41e9829216a418841998b1a1cfa0b3c08f003d053e8ea84c50eca180c34e40c5a752007a02ac4bf2bc5007e00f847700aa0f2a00fc0b50c86007a02ac477063611dc02a833318ad016616e8656803f007c2788d0880ab11dc02a801f0666342202ac477029e031499b82ab00aa01640b340c588ee0ccc0cc84770662031456b4199a66e0aac23b838d0e460e9496f8385095206645ac8c8d06e20a5c0f48ad68333052499b838d055611dc6278199077107a61cd82ee80b30aac39181e916b2016451941e98e460aac1c686b70aae07a44e8838f170e20a442786b72aaa588432491fe83d31c8c155838d0d6e048caaa92df0c8e0e4c1c284f50c5212a47c1416782920e34532872315ae313c4dd80598186146a02ac14905560e3402c805514ca07a40a4872305560e3435b89bb03aa11f202ac2ab08ee0efc18b8055071a048c2d38723146625e42b68cfd09f61594096925b070604bcb4e94eb02ce142c415456d8e2a0e342ca92bf0a374b7c1c24317877e0aac1c6851b146649bc18b8bf88a371c8c35b847d89823b2496f84f4877f0524155838d03823b1c0cc8c4f0737070423b836524aa32320ccc1c101d60e341cd90cd077e1bf441290f508ee0cf4578967f160501660a482ab071a01640cc8a65137607a66278ad683330e340f4819908fa2744866812324de065a23ec1e9071a066418bc82521ea208c894847713a2148c0918a1124de05ec36e8196833305241c68c4f038206640c841e988ee0e340f490cd104644a41df8523062e32320f4c7150b4e33f427d8565025a0b1c92d847d003a07a40e0889488fb051427d8f0b016a496c16386090b8a4b7a1cdc9d111aa06a45aa4059871a130402c880d105e2e1c9ed851b0ada11f4851838480b303ac15587b500b215c218bc17b109101660a2847705561c541c6872300b215cc0918523191a05ec1cd835f05260c5a2b9c2ab0af5066608d812d24a22d5202cc14508ee06340c8816f02f202d42e88059062e0db40cc80548ae3052423b81d514ca148c55a42ab8d621c8cb4a401f82920aac00f838c855711dc155814f82a2053a155c47706662b5c23b83330ae60aac2b88c8d2976553c67e45718ae215ee02a84768ae70aac92a457185564932271c4b509c50aae2788477055632341b2857116262d6200fc01f029e11da155c14908ee0aac1c6801f029d0aae2b884770b560aaa2b8c477035e053a2adc5bb031913c61998477829211dc65a8cbb09e246fc53c44778292))) (q (ReplayFast.packedGroup 6 0x3a6c8408692855f0a940c4831500a203fc000802b04fa0a0c140824303d20abc17180ed1d3639dc03586b91d2e08d42138e6705e60bd472796a51d3901ae10a806b0e8a142a171c0ff2bb61342157c0ff000236fc13595db1bd1090e1018dbf1c3a37e43ce8dca840703c40798e4483d3385c11f8eea83130a940c441e7850606920dec10b06ed069674d826b1f91062607f818900160104021841901a60644a20810b020207241be802b278e246443f8257092609fc1548843032b142c3b0960909d1062607f8189032a066c1f886092a620ecc015419b89ba11c49cb91752cf2063c15881c112324fd447d4195a28a0fbc1f5937d008e173431f87e10216453a0c4c0ff031206540858101039224148a980d306fa4bec421874105060aba0cad033112a576c7b0418981fe00acaed80b52a620f5c2b183dd01a60ddc08583b321fe063c9e380a902ee095c78c82a92c0d03fe30282a5033613ec07f8189037a3eec0f3883f05c645840d28bdb00561ce40ca8e0a834b0f7ca2a801f02162a540d241e78312071e1548884837b062407f819b0c0a0f940e38046834b51f4208801883130a9407f819b09f61814aed804705c6232c4548fbb0cb24584a7f8175224206240d28203037a0a2c18741bd907e01443a785b7047e03b46898e7d0b760f0a0c4c19b03120a9402880ff0c0a576c0de883f0b6e232c7dd823f0cb2344c3b2948a83131c8c147828b2d2a1d7439c925b0fa103fe0cd82a50c0a0784140865b20aa11ac23483d7003e079c02883f504fe0a0c0c4800701fe168c0f440ff926a22ac00f84fb126a53fcb52812d11b201d4472806501fd079e0cd8605054a4154234846b050213ec075802b0e6a09f414182a9110a21cc6a986db1ad2539c6d382431b19066e30281e7228a0fbc1f4800b0082011c32d819a87eb12fc70b82ff847e12fc77542959fea097473b41e7854a181420481e708d6109c47388a11f764154b5d95ab10ba00642ed86590f7e20fc004800b004a0b8c2c982ff1cce0fd4028831501da085414a8f45050e067c7cb80e9107a012c26687c703aa1e1c0a8807087eb042c7a242ffa0aa0fd4727905529161ce417f82e48a670144689874f090716eca4543f59252097417f902b06f31ce4a4542e39aa6364c12e8d7e847f03c40768e9483cf1b4c60386d3047e05e40bd88d702ee0f6c0f38289008e07742d9918913560a3c33c41e78da608fc152802b07b6079c2d582e303ba14cc2d942e3847e05e40bd88d7008d08fe152802b0e6a576c23488e300561144204804703c20a043c991770a6e13fc6a28d7d1aa2359c21d857906f2120a0f3c2e3054a1b4c015873507b611a422884090dae0784140865b047e0fd4aed88e30c36164c6a38d531ad235fc0f384828c3714dc27f8d451afa1b5421d8579178e0de630d83788daf1cec36943f58b0a162c1ed8469047e1b5c4c683f485c70a94369802b07b60b8c39a86d70dfa1ceeaed80468dfb078414085b30db645dc6ce8da508f2359a36dcd9f1b4e11e46b446d78e6a19cc1ed84690026005c29980470502095c0bd827d0d2e5444ab3453387fe1cd41ed860503e608ac4d585330cf25a0c28542e380560f6c234823f922a0c542b385a30ce61cd417186d507ea53fc11f8dd711ae08d402346d58a6e13fc2f0843a8da756ac42e802b0e72220234ac439003d062e0c586070cb61fb2340c4670cd31cd4439463f80d21d0226dc4db003d17b60e580748bd716ec1d945598d723874800949f20ed06de8c681b68aa337747b9840f1edd14162f58668828f3a4c0a38e9689cb3bb42078ee889c704047bc44a38bbe125a0f4c58503d10c663b083190fe9126e02584858c22086ca2343c1897212b45e043b78b7239ea1d9c50b07631c8c3a043999e5e41cc282908a86f308646c543759c3a41dc207908886a337e47fd840f1ff90aee21b86d7003d066e9e3825680a301441e09254832f103c00f418b8e520ec20a0c4fb1e19026691088ed0a15014615d839906f2066c04c80b500a20d4436a83b70da6553c0a08197101a1d4c00f414183162f5c0a085b280a302d41a8805106f2066c09681970dfa046c04c86d515e243d441282bb0da615441ba92e92b8e0ecc31f869487830de41e0819a85770de40cd82bb07830d441db42bb86ea0de40cd839905c6004439185a72a9e0aec0c686890f52162c2c7949d032211c4a2296a507b2106c21287fe8577004c00483af008e0aec45b8740875f235c12b94450e810e661bc819b028a1eda13bc1430b6609dc0c64029805236bc1a38d9c870f0ea414082832799026602883750b562d0c04c887905c6118444440998132053a1bcc33900a10dd61c38351866601420d9d591003d05c603e801e8293046c9bb801e81ab0fec00f40bd8ace007a04cc099074a2102028c6db00a202660e5835080a31b6c528809914aa014405e89db10d2066c06a8a590292285c9e787a32976165c24c8197147e04b434041498f6e01443f340d580a2026406a8a54817b223c43480e10335014604c8a550db6052450b805106e60dbc52c93831419014652886db02e2066c2ac80bd013229544478485075e16542cb87e3032e28fc905849b00a24f042519300829305c404c8a5524fe05220b8c171141a0c6c36d4171817a05c450b85ed0132295436d83c12706) (q (ReplayFast.packedGroup 6 0x3a4c0168e670bf200bc3a8840900de17ec1188e7700e20f441e984510a0622a417a87031d3901c63f487f122ce1e244a781f880df01ac0758315042a00cc02480ff1d2600b473385f90ea23a5c03787e90fde1fc48b3883b0f1220f40388e7705123a6c30783390c6501be017803301fe00b41528e931cce01ac0758e9705ea3a74301823f017e437c22896031f760b0432c853280d701440588051017e0434154805103820f8a017c03301fe00b43a8800101a600bc035837d081a01bc140820301f101be00080d300de03cc3b88777101e103422a84c303cd01ae016803300d606f4069805101da01be14084d080d701bc07f802d000200bc15280330ea2026c015811f081201ac075810301f313440248e6701a6000413e82831cee069410c8621296901ae73380d300020c5410a823105060a0473b81a509a201ac07c94b4823f0a9404d80ff0162221a04dc06f054a026c27380cb8552191a04dc02d01a6032c000406f81fe00b4000802f01a600cc186840f003e01bc04d84e701970f94028409b81fe00b41868033000200bc20780d3054a026a058c10b1cad01be016830d006603fc000802f081e007c06982a500de139c04dc02b04fa0aba037c27d048500be749826b1f8100b607f802f005a1b7c36c82ba805b03fc016806f023d00b60f2802f0cca026c13887d7102e00cc0658e770096076407f8e93005a0ef43038315042a08d474b8833107a103c30885ef08a21f0c3e387c91f761fac3c388210c962004038962d0c6620742cc86f91b1d01be24c81e5005e199404d82710faa213401980cb1cee012c07f8e93005a03ac0818e4501623a5c0a3840f044201bc3c09167295a1b0a058c10b046a1bd204dc033019600bc0aa88c701fe0aec05883510136040c272409b81fe014403380af0312026c7769025051e0a2c1ba8653296a1f0c3e68247068623c4455887d1e5e0bdc845418981fe0144057840f107a07cc77487c320420a3c14587cd06ea4194329824706860d3c82688ab10fa3cac17b90788163062418a821500a202c405781db1ff63b647fe85ef051e0a0414590df20023fd47fc87e90fde183c32987cb1076091c3198343069e1c6c7fb887d2005076e18a82150096076c776828f211252d43e387872c5a22ac79741db80960c5410a8051016220f43ed87c70f0e58b44558f2a831303ac0818ee91dda359476c41558066032c07f80ed00a2055446382bb021606247a880ed13162f7a0c4c1db00a10556017809385521a92017c0cb006603fc000802f01260aec152815500560abc182818904c90c1601980cb01fe024c000802f05760a940aa802b055e3a4c0c481f2855f0abc7498ffb20e607cc075898a855f0994075810b055e3dcc6b28f50855f3a5ca4f8e7684cb0c54141828104863a6c7228e971cee1ae403542438502014404d80ed293e3b620aac0ff01260aec0178001019600cc0aa801f09ce014414083e5013603b40588ee90fb63b620aac093005e00cc07f81551d26076c0f9c05101da0a0477441db81fe0aec0c4c10b0aa1055607f809311c200bc0008033081e0da474b809b09c2073415488d3118a0e6204dc05101da0a047764093805e00040658235062a0a0c04986e50dc63a7c8029097210a1e742718ef2812708d418a80ff012608d4323897b09ce159c8ca4093805e08d413f860103ba00ac036c09b0a165824049402f8002032c01980ff005e012c0c4802d03b6180411a831503e603ac01f8d91048618bc3b8840d0fe21e240aa806c848708d4121831483b703fc0008189019600bc019949f03b5062674982652041032e115827d062a032c0c4824382163d8a0edd02504ca3a5a0c4c0ff023f231c15d40cb84562262019c033019620fc07f88c7078500ce6df80cb1bfe028441f85e301fe385402883150162085411a822b1c3237e430880331b960a3c1458e1d1c26194c18291370f861f343f58247068606244ad4033819620fc18a82351c3208ac6fc861101fe38542f782151b7e01440588dff0142076c2f183bd006644b402687c30fd61de41ea88ab023d0626455887d1baa45e470f40cb9b7e351c6a282af0502196c6e58189119e032c028831501de08d470b8de905ea0bcc16d8e1f1baa1b4470440cb855e0a046e581890cb609f46fc804d0506387446784511b7e027c07f8e15006603ac1218e1708f2032c171c8db0f2d062607f82bb05c60aa410a80ff1c2a38642f782af1b7e0a04019805101621d3c13e8df903121f0c3f583d10812388407f82bb1a8e351434088b2823f047c6ea42af9b7e03fc000835704fa37e41578e190702085414181890ab238743e1864d106a14121e1c24305750e0607f8dbf00020abc15d82e384860c52157c26b1bd209f46fc8235062a0a0c1408e1d1b961e7470b8243821637720c4c281294a372a07fc0ff000206240288315055e0b8c6df85e304d637a4115828305021d3c121838103d10b8e157818901fe0f0c2e682e31d2a3a7c2dd8e568b9b0f0c157818900a203fc00083e584fa0a0c140874f048607a42dd8e9e8787062402880f301da0f941e1451f8b760e221f2c2af03120144140874f03d216ec77943c38312014407980ff000209941578d390c5e16ec28f42af81fe0abcaed80d285c7000418a80d3045600bc11a80510932080c079828f1d2e) (ReplayFast.packedGroup 6 0x1240699153118e040c15c802c80930a0c024802f00ee0a9403f80690e82182c15481f0809301c403b8499009202da03fc1e10932002c00d80d1039240ca038c1e1005e0a940758077093201c43a08f6121c21634391800b00360a0c0dd931507da03442b08cf5128207942754071805e01dc24c90ff162a4bec2869197005a211c9e38895138209a2017c077093200bc8a780710c7e4e5c23a96a5031d01c603f8499005e01dc02380710466011c00f95db0a9501c60238885191201c203fc07700930a94065402f854a00bc39485910b1a01dc24c89150092063403f810507e6321c1b3802c80ff011c1419314805f0a9403b849900fe00bc01689150092011c14080a906d60fca054c671088631a203fc67300fe01ac023817b099101fe2c78499015211bc0e3804680ef040424c807700fb576c0ed407782020c5403b8499008e07842ea87e1050209fc0cd931908de2b6c7f382570b1e219c08a807f02c20c0c322840703aa01f41db90e282c30b6409585350ace06b40ea407f893201dc0cd8fe7008e040418a816108de163c2ea931904ae1a0c0f083ff07fa174403f87d08337040403b8499062a05843418047050207841ed84690336235c05481f30a6e14f41fe85e683e7126403b8101062a058402385d5050219f41ed84690336235c1eb828304fa09fc3418051044e07cc2d485410a7e160c18c820883e7011c46b801d0152006c141827d0d06078418a81f304620882113c01d003645a41138231811e04ca0e7c5d7039d089e05481e1044217840f98793246508860f084e90876188c2ed911883e7178431c81cf89fe179a0cdc27d04fe07840bd8729278e094c47d8115080e01f434b92fd29fd058602385d512324e5c23a90e1278e182414188fb27de104c1fe82bc820301dc24c8049008e07843b68101123211d40cd8041278d040603b84990092011c2ea87e1038207843b68259020104f60168dc904ce37da080c0770d06126402480470baa07843b68069099209fc8ac880900ee126402480470baa1324141868303c20e5448a8081854a142a03bc13d00a2126403b8081118e576c21b4081827a014403b84990102063408081cf01a605840f9870a82c304f402880770102063408082a502c1073e09e8051054a12640e7865902c1073e7dd88cf1b6505860169531263a05841b5838b0952127c378416186d60e2c3a384b50ccd02062c585850b2205ec269813d00a20a9424c8077010222a42c28187126a522c39c8160832b36c42854161a2423a12040c17b02f21644a9882a50712034c20c827f09920aa40ca4077854a020408280772066063492a81770b66226c0ee88a101a504f60758499054a05840e785ab0396159c95885bf036a07e4416821516fe34846a0813d1a59085607581cf0b56072c0fc8431105907e625c84ad03cf343c56c833f0e8d0586075831509320fec10a81e702c215ac446962910c5079e24c81f303f105860f981e7054a2284110828b01ce09540b084a5029e1ee210ac49903e603ac0f382a5042a088414793a90792112435e88cf0031088645088e711520fec8748491119a241c359858d0c0a180c33f8538842b12640fcc0eb03ce034a0f9c281050643a20f3c3fb0b4a0c540ed8233046a220c29a91c083cb157c18641db862a08cc11a843683b31b9c0ec4109821208cc18a41d989e60a04141936a83873aac6e28eaf032f10dc0cb41bd899a007a0d2c55d0f4e14220c4c805160a048c5e24155863e0cd20a3c56b003d047e2bd85c50d3a18d4231862c821f05ec1b04103820a395205bc2ef061a0df40168437003e104420580b681ff201c85340f9886e007c6e884110816373a05bcdc304da38aa058cfab1ef1026e6ac8267065501c621b854b003d01be2ca930880d70aa4024810b031a0afc46e404980921e6c024891f1fcd0126aed82b522c900ce3b0850a805f04140c6402d81fe00cc0168751054a00bc024806b01363f0476980b100de0aeca3e85fb00e20f2422b809f01da0b8c05b406f813600b40588049006601ac76980ed00de0142058c049006601ac016809b1da603b4028802f015e00bc024803300d600b404d8ed3013e03fc7e087511f86103422b828300563f2439c80b71f961e642fb90c2813700bc016803301fe026c32d80b104fa0a0c05782bb119e1144015873905ea0bc483c9003082e4252058c02f0136196c0358049006600b4028831501e603b413e81e91ace35a411d88cf08ce0bd477882db0386200c77140af82161a8a04dc049005e00b4019809b044e086440f919d0529026e024803300d600b42db80ed00a2097407f90210bf21d44397947d00df042c7ad406b809200bc01980ff005a0a04143828f05160f240b0806b0206014418a806f05ea0de4172406f842a02bc7ca87511f823e8c7cb83bd0ca6012c30994b50f861f343bc8247021e0d0c1a78fb100de207437582d480df17dc8a18fca80d700b4017828100920a9401980ff057651f407980510552011c44f4049805a399c01780491c8a0a0417a83791d39012607f8e93005a399c01782a5006602fc035823f0092007c2078e970d0e01ba038c047119901be2fd8d511aa60bd417982db016a3a747278e8b22d21bbc9f7839700de0a7432a86150a2d01be368905480930a9403580eb062a0854019804901fe))))) (q (q (q (ReplayFast.packedGroup 6 0x43fc0c7407f917e1f4a03ec0430c1a45c403bc01b053d00be017803d2aea01ec03b815d024a02d4819802280ef00bc01e957500f601c605a85b4806706c478b82ed1e5900be019801b00e200bc14f84ec805f00bc01e803307e201d630496e8806700bc27780330e821c948708952806700bc277807100a202d401e806121fe1bfc97d95b9031e1e0c2da93c7224210a420f858f02ea1dac02784910066187a038c02f020a06340c890ff254501262b7821b201a1ae48074033842a07e406384a11a5900bead88429127a1f44017808d07c500be05a801b0c7a158c06c802f053e34f2017c5a30b02160c2c285a50aea16a42d181d4803700bc00d803328fa094400d802f00660b74069948b0e6a011c454804904aa043c9e3839721750126017801b006651f4024804705ba13dc18a87b100e2023c01680d3114203841344071805e006c019947d0092011c16e84f329161294035c0890a15012600d802f006651f4241801b0f6200ce00d802f054a01c40c880750846181c0248315110a042c03580332c123eea024c07500e20644154823500ee01f439c85bb0b72485c024407d80ee08d403a8607084601c40c7817702f21614a2082a5003601fc03e85430a8a1cf40ee90e3099609ea03fc077046a01d4211807f0ace576c21c407f846a01d4211801b00fb007caed807f005901de11a82a900ea108c0168071031e05d40c8801b03aa23fc97a807725a2007c03e807f820e032420787ae80fb0774038818f02ea064415481d5054a00bc00d8075084608d447f92f500ee00cc96884f509ee19cc303858f278e510439c807d054a142c762921909461724116407d90e24b7c285407790ba4514235914a80eb01c40c89441054a006c017862f0e7e042408585bb062a1e0c11a95db25a2221a038c2a5003600bc44b88bd2ad222ac054862e80d311acb5d40498846006c017803300fa4512019c43700e2007a00dc01b0b1a163c0c788bd0036163c0c7827f10fe33ac14182a52cf2163401780330e7e1d041be93ef0b76592c28540338036163c0c7827f10fe33ac08a828104fa0a0cb3c8663015616342c0858703c200bc034873900ea012401980af25260c54467823a806716346758115009200b40198e6d05f63ad2024c10500fd00ce6758115054a163403b8051055204140168ded04ce3e6401980411fa6359402485fb00d900ce2c68033004501de075807f005a01dc6f6407f82ba00e41b181d480eb01a400d858f031e09fc43f8ceb022a0a0414182a52cf2198c055858d0b02161c0f0802f039216ec02880750e66233cb18839f0092181401c80f91bda03b40e14075803601a40e587390b1e16342c0814100ea1f4203bc26701da3b5203ac01b0b1a161c2c786712cf2072418a805103c209fc0a785bb0396063c43f8ceb022a0a9433180ab005e07bc099835b0072007c0168ded00ca01d41b5807e80d3006c152802f0a52119c267401b805e024c03b809b0e6a133c049809b0e6e1cd4034801b00165104152872705060a0439281e1015e02dc0e581330a2610fa063cae1192a2d946908bb11a1d02de18a801b00160a94689857908d62f2caae84f5040e04ca04dc07701260a94ab487230136142c1c4409b805e147c1be407781260a94a209569005e225c04d80a92bb601dc15488d2815317ac3a1409b812622aca204093818e062c063865b0fc20a040658093016e078413f819d03aa135c06580b7018e196c3f0828104fa0a0c152809303c202a439e80d1013624d40ec81870d0608ec40a81cf0bc21b82068c2a50f2502a606382810196014439c813d015235bc0768d60815302a4063c0cb012602dc017873f0e8203446a686cd06fa222c0ec828304fa09fc1408473033a031c0c6818f03aa5a940ae84270475031e23981e102f205ec12b80c7007a10a429584f4818f142c3b085430a8e4dfc063802281a31d0441c82b1112e05e43c188ff075d032e1548093805e0c54065865b015e1f84082802d0126026c6ad82671b05032e18a802f0e82034408588c506f902de05b83150392032a068c7fb06ed02de15485a3005e02dc068809b0a5a19a4aed807681a316ec065c18d03221a8c951889706ed02de2d1873f0e7a02a632d89350c061f840c387c10b25026e017837d0cb624d43f081870b26026c6ce40338a8e00ca03fc5dd0b8e1b1430c4077862a08d403b8233005a076c0e1801f04da03fa03bc46d215d01c6016807103860984701407180e241f2024c04920f901c67578261207901267ec82671d5d00be017804900e24f0c2d18077003e014425f8499039601fc221865d005a02a4120877c81530a0c140849280ff01dc00f802f00a212fc02480712786072c03a84a71a5a0cfc35d407180ee007c0178051097e12f4152867a809301dc0178049054a0472024c2a5039601dc00f802f00a212cc25f86f308623482017c49900e20a04024810d009200b401782a500ee007c0e4807f0cf612bc1b586f280ff12c425d836b0de1012602480710cb604143f0407180e2012403b801f00fe17ec30280a9020a1ec2054c02d015202dc2068fd504b640e205bc8ad005902a648b802c80ff00bc02488cb00e20a947dd865900ee126498a884303921ec2038c2a9009200bc15286071f761964465807709324c5442181c90de901260178077003e) (ReplayFast.packedGroup 6 0x6c134423b81fe050434a40438086011c03984db0b820824055850b0e85010e1168047041208ec0218aa88477011c00d829f2b8108d6286850f155108ce11380c7072e4fba115d46301a503f604280fc845303548f4421b817a03541544217861201ba0c5c6a7253a1a2a0adc39d121103f603d80228167092403740b18b7e04fc25f80bc813f050c11d409b843601ba049c1030a29012e6df80ef1b9500c604d8092804f03fc00f4005800e09ec68584ad027d000e0c582a50062378c0018e5f00a2009c1408f6504ca0284134827901663d3c3c7878b08421e147c685fb050e3d5caf2800500960f3c7c886150809000e09f818b054a001c7c786bf1f1a00c46f18f791cbe0644b3c826d08b211c413480030f1e1ddc3b88f81008243fc2ff8f9322e20bec7a7403183163de409f8e5f00623e3c13682708063397c07e8ecf013e108c7a780b1006209d40598f650f16056c7c882891eae085c85b418b857604fc25f84b90982170c256818b1a160354b3c93b50639062e7bc813f24aa493472f9679063a01bc819846f01e60a046f18f65009e062c1a380e905363df209fc13f057107d612a806e832f07c405e413f803604fc11982a11ebe09e47c286511cb202843b191651efd04fe13c8f8505423d7c7b88ddf03ea3e0c0cb822922ca0adc11580071ea61ae40258f87027e0a347bd41f5846a07d20cbcf831bbe065c7bf42a185420ae67a382ed1ee10a8600d827284c702f42df425f928e08f61ac806e816f072405b40d783aa035407d80910922161c387406f81ae15f419c806e83ef07242e141cf839e00bc00f40d7866201ba05bc0bd016d01be160806f03960ae2064c6b3019501be160806f01ad020e0fb88f68023020c03c80c9002101be05a806f047a0b8c0d782d8847b496c0968565232e1bfc0c785b5224201e457e825e80df08f413182a100de0cbc5d1816715220bdc3a942a1816a0b6a11ec0b524a60644037929f00f602142da40d78582098c18d80d7054208f461d42a184c60c6c8df82a12a9d08f6131831b01ae310449180e105420596935925081af098c16e80d70236494419780771745035e06b82dd02ca01bcb13814705ee2a4206bc2dd02ca01bc0a28753028e05a2037c1af00de08f4104822d01ae2aa211ecc9502462ce20b2c2dd02ca0644037c11b00de494464a416585ca0b742ca814504c60ad40b2823d0e461c5495f92df193908f62d5823d05d30e4415d42e585ba05140b2939316810596928929f0236051c0b242dd85ba0b8e131954f0666328216ec145035e520c16ccca102462cea131c5ab05b21b2c93582b504c615cc3a5882521ea553c32f81350af9098e16e851b0022002400982630cbe064408d806e85bb0b642d586cb0a360b6e81981910ba201e45ad42d98a36038216ad03310310b0655f83330ae10afe0ba80ab031e45a418942bd84421c043a1423b82021522037c85500de1bdc1e2823a85770a9400342b9994e0ccc2b642b5803609c2158c0d5092902de05b85be855f039c96142a9803e558c0e342a381aa1242075c0eb23150a56075875e83e703ac0f9409181d6024213dc0eb09e503a607580e883ab03ac48e410d81d60752028c10d00a106a60d480508117022c028427185460142135c4d500a1042e08580508383070402841c983920142134c2b500a103f607e805084cf211c0284263825a0ed209fc263027d04ee2a7813a8133006c04c426586223de2130c061062d097610885688307006c0c1425b84122412037c54d00dd0966393844c84af165c24e42538036242a128c01b0e99091e00d83248487006c354424180360ba211fc01b0f3508ee00d88c884630824238422d803622c2113c01b10d9088600d85188437006c41b421580362432108c01b0ce9082600d8688840f006c34241f3881213d20f8c40907d1079620483ee83b710241f541d98812191a00fc43b003d073e219801e838f10d400f41c387be007a0ddc427003d06e6214801e83630f5c00f41ad87b6007a0d4c4dd003d066e215801e8317107c00f4161883a007a0a7c41b003d021e043801e828318e400f413d87ba007a099c3d9003d04761f0801e821f18ec00f4109885a007a083c425003d0416217801e80f701ec00f4085810a007a081c563003d04061ff801e81ff0ff400f40f986fe15fa068c01b0e6101fea5f851d1a0100860d48050800f034400d807f000e1c8c0e5802111d206e2078c40110c9036600d87e681a303c406c876501a1036606c873d0e4603c206cc0d901e3001c45f40d98e46036419393351415036606c867b066217b206cc0d900361bdc69a8f43288a2154973811b0d0a104c47a40d9816a006c391890d0e9a1abc06540d1804201fa065c01b0d524b9a064c15d0b69031e1248360816f007c2738050815f1bdc8ea40ab80361a241d8407389b2007a010c00701561c8c00d838f004219ec03981230f520634344882b0dee163c239926f078a03341c240ab800e0ccc197831b19322f4a039c67b037202ac0288333038202d4690954f032201cc69a811b04222a4487c801e8157008400381b90cf60ccc0758723032634843a58823225202ac65591bd0a46282c96f91248157006c18440a99d524e9c77c409b813637040778dcc813703c40798e4681273bd475080ed1c45023e00d890e811b)) (q (ReplayFast.packedGroup 6 0x360f681cb001902a68e4806e805718143048740801b02a400682710056053c15282810506041c08e81ad033a094a083c00d050209fc13e80a904960784138802b029e06e4181805f0b6655c4055405f831a063c05c810d00be1742054c02b036209c4152827b00fa041c0dc800d0496070c14181e1029e02a40f981a1031e1cb487f814a815300ac0d88271054a09ec00681c3050607840a782930522125c386858f00d31ecc112400d80fa09c4130800d00d20a94146827b0d6601f413082710ff200ac0dc850b0151003603e800d011b1814069400d837601f413882a5011a09dc145826100d250041f8944103220034052810d05160a1c0eb8145173d075e16781d6837701f41308271054a09ec04680e5091209dc01581c3016a16cc136408d816a00ac0a7807d04c209c4152827b092e163caa981b9020e06ec116819d011a052e90b85f500be052c05c8b8c845b00ac0a7807d04c209c4152827b045a125a0ddc02b029e01f41308271054a09ec24b81bb045b1814304937a837700ac0a7807d04c209c4152827b092e16342c7828506be06740e187b3045a043412f85e50416366a0cec58f2802063a034c06906da01f413081bb04e20a7c152828f04f6121c3598255040a01aca20819c80d302d403e826100d2034a116c2a504ee1c32034c02b029e09c4152827b2aa60db4034804100d656ac09681f3044b04340c640698c0a0a7c1b681bb0056041ca2080a50422089490b818f00d205d410294731b61089639c824305ce08120ddc02b037208b40dd807d044909de14080e704c209ea129c49704f508b6015814f04e209f41448287054a08b413b827b2c1e125a116c2a5045a094c138802b029e0a1c144827d04ee1e3413d427780fa098623580d2845b094c01581bb00fa06e41164253805606ec0dc807d044a09c403e804104fa0a14069806b00d204b4086422d9bc20984639417d82fa0b4a015c02b04e107ce2c781770a5500ae152825300fa07cc14a844308d6034c0f0824904fe0a04141824d01e2229c9408545273609b42c885b300820f9c01e85430ec201bc11684130a1600aa136c18d031e06fc086426584a21ab40654253853e072c1f1423d8c1208be008809c804f050401341e5891609ea056c5b30159068600a81290b69056e31580671c1a38641a58e0482b353fc037411780a6024205cc159021901ae08b806b003201bc05c82830586163400d80a480d7039c05c40198172039c08b8283003100ae117802a80330d0c03580b9003215140ad8199092d01ae05c811703421b9c03541a185065162035d4e900d602e20adc117017200642a280e704ea0a0c40588d6822f53a408880b9003202d49bc866f007e24840354111803205340ba9373022e036c03740b9854a02e206dc1e505a102e6133801129d209ec08580b90032052c0a692cd02ea08e411f80db03d200c442d834726e601ba06dc17501b502e600c81750172036e0d0818c8173006429d817500221c2c2d485930222053416b81e129d2052c9668267054a001c13d8239047e006c00c85450a6a099c0ad80db00de19bc05c8041038d08e601c8077012108be05483451dce3a3c0768e1083cb079411e41959bda07a4018802d868e216a00cc02d032a0062016d39b005a4b3401c90cb047203ea0cad39b005a4b3401c90cb045e03ea00cc195259a00646c3830f0fa108ae25684c118c500669cd8267236a0a9411590cb005a4e6c01c92cd01f60a940038281051e0a7c1e480190d7a51f2016c02d2736039c0ca92cd236a099c08d826d04a60992136c36506d607160e2806e84cb1a7c2f886570c3212ac974425384a6096e19c838c84a74ad4120c3390c6d08d611a8006847f042c13d8dec846b12dc26083650de108ae073801104f500b601692cd03db0a7c1f140f39cea37dc0798fe083cb07b46cc41e383c60784b44806f05a207940f6c347068a40720f2c1e303c25a240378d9905a106a60ad806e832b05d40948131016a1a82085c007096e12b417540b980c212fc17f8031068a01ce77280ed1d19010e05e856103c9004615282b50022096c1049397031e11c49bd823f118601cc0a38253017a142c7a184450c12104c021967880e7006c14f8072813f3c0477e86b91dfd01ce1048011047e11c49bd9397031e230c2c3825b0c121c0c37682530f2659e402094d90a9202d422381010ba20f8a021c10d07420afc3e8401d828e15940f240118022082405a801d26b611cc5548903048252742c385810b1e110c37385bb021607cc140827d008604341c3850a8087057c0ae85d10a8e027a00ec4650022082405a80430322063c00e95b90b76042c0bb81750dce0434140828304fe09f403981ad03e6125c2a1819480e716d429581f3029e06e4ab840438036010c00880b50a22230c02080730352053c0dc824b050209fc13e8303015655c42e840ab821a0b22021c2090e864a8c2ad80aa8023082400d804700860044115937b017208d40f681e508e508d6104804704564decb3b422b808e082403b968722ca2aa2008c209002208d400885610157082405587430dce142a008c04700360044374920e80230994104822b008e570405a801104ee520a132c047041208acae082650086094c373826d0a2211cca4e84430b7607ca136c18f032205d42dd810c84cb) (q (ReplayFast.packedGroup 6 0x4e01280310026005c181827f037201f4069403180fa0124069800d009a37b402185ff007a00b401282a5053e09c403e81e1049a092c124827f0d2e00c404a830300be027c2d3811d0ed2442405c9440813f081410c850b1fc1017eab48f890ed2142a026c049008600f401682a5000e09c4006807d097e12e425684c1056205844c68d0b08e24e5c06984472c1e017c13f806a809300f4152800704e2003403e8275009200b413a8271001a37b44be885b012a087402e4043807a00b41528271001a01f40218275009a37b4093897d10b6025402ec87501460284724404d800e012625f84b9095a130415880471a15010e01e802d054a001c14f8271001a01f40e98043009212b42608bc680930034152800704e237b404f80ed0759010e012800d092a0ac4acb80970a62100c021403d804a003401e849509260ac4acb85310806112c021c1db013a174c3048860807b00344ce803d005a0a940038271001a01f4021829d04ea0134024805d1bda025410c8982812b3b740768e78809301244248fd880bb0044480404d805a010c14e824900de09d4125803d004a0a94003829f04e200340e5804d00ba0fdc01881d50211017603781e106de081413780bb2c421cacafc9440809b00b41528007053e09c4006807d0d3a18d42e280c317623b7476a8f011dfe06dca5a4043807a00b41528007053e09c4006807d06da09fc021804d0d3a18d40e5805d0b890136021803d005a0a94003829f04e2003403e80951daa3e640268fd90c52131c06186ce809b0764084821d1bd9010e13f803d005a003403e8043012a3f7476a8f991f4e184c026919b0f9e1dec1918200812b00f4152829f001a02540ec8109044637b204ac07d001a00b401e82a5000e049c04a81b900910256016800d007a2122021c271053e072c13f836d007a00b41528007001a01f4021809514b62884061879f01ea3b7476a8f011dc2261c07b409584e20a7c13f836d007a00b41528007001a01f402e833f1619017651080c30f3e03d476e8ed51e023b844c383f88087072c021403d854a001c14f8271001a12fc15881cb007a001c25684b900fa062425684b900ba011c1e0405d8676011c56c403d801a09fc4d1824900de09fc13a824d03c2072c152800704e212fc00682b1095a12e414f803d0d321a743a3869f026606c49cb917500c604dc360818f0ed2154c08d86a702ae14843d2403d801a0a940038271097e0ac40e584ad053e00f4021c331150100f6124806f04fe09d400682a5000e09c425f82b1095a00b401e833b14d100f625f83710062042438e80ef1db6087c77b402d854a001c14f8271001a0a1c142802d097e0ac401e806f020e010c02e82130396052a02ec043050e0034152800704e200b425f82b104fa077c012820b0396042c0fe80948087041c01e806f050e0034152800704e200b425f82b104fa0a140ef8025053e010c105805d0226042c0d885b303fa0f340554113800e190425f84ad0972044c0fe81e68227082c0ef8023022e02f4006801f0a8a16b42d1807d0b66044c0c4c0470e8d044e006807d0312063c0698031022619dc1b983710e562dba0c4c33115b1017601e806f050e0034152800704e200b425f82b1095a12e430285ff026642041b287468087045c0378007097e003402e814b008602f42ff801e80870034037814b000e12fc0218641003d052e00384c1095a199c115836f0061041e143800d054a001c138802d097e0ac414f820d0602001c26084ad039638c43334053a1020fdc1a3903f207a1ae4820403d84fa0a1412a402d80fa09f40698605050a0a1c0ef8025053e09c4006803d005a041c0378189032900b613e8285050e077c1388053041e00c4016814b00dd062608b80f382ba04fa01ec287001a09f41428271007a00940ef80530b6900f60c48030804b0a94003829f04e2003401e8041004a0a1c142827d006203cc0c4c02d023f4f1c03740f3897e12e425681ad056206ec5e0402d9bda00b40f4402b80fa322c79b40258082583c0158025054a0a7c138800d00fa07640b081ad091e042c019402b804a010401e800b00120a94003829f04e200340ec819b02c206b4958802b2c1e072c9e394e9091e01bc102811e80570034012829f054a07640d681610082001c138802b03ae06ea015c00d004a0a7c15281d903364ac40d681610b56010401e800704e237b4031960f03964f1ca7487bb091e29cc037833d06e629c423f8ae6804b0104006960f0462010403e800d04e20a940038025038612fc019402580820a7c03e800d04e20a9400381ed2882064401e800b001200949e380f30b7200ac3b281f129d2081403781cb054a001c00f80d5023f0f04074811f06ca07a2079cfa1032e16f2012c0412882009401581f0804b010414f807d001a09c4152800703da064401e83c503e6150c06a83c1047e009417393c700de142c15280071b624b040c4880504fe09bc22f80d31046209433291290ffa4a0c12b8b06804b00f4012800d00fa03ca0f9c041001a09c4b079441032200f400f8147021a05d447140f381e6404424d90b283db010401e8127097e06b40dd80d503af583c24741bb898212b425c87471a16072c19d8ad883730824017419d8ac21594086418582ea053e035818e829716c4052411d8b9214ba083c185044d) (ReplayFast.packedGroup 6 0x2e62d580cd039a0ba41b980b90415033605a925b02321c040408250806b005c391803524b61d0409c86651052213cb5581d2806b02d437b830b1062005c0e6829b027213e42a68855019a2094414884f2d5600d400d801703a60a442f981bb07a2044c0e19555021506ee2cd87ef108a19b4390864f103605cc0dd424b82e60dc4125415786da0ba20a5c15705750046008814b0575056e0ad82ba8267004409982ba824f0aec0088126822f0aec0088116816302c415d40058576004400241db8022076a0f8c01103e1073e00881ce8223044415d410982120aea154c011055100be008802e858721dc15d4107820e0aea160c3f505750a9e15382ba85570aac15d405580aa0aea15fc77505750ae600887a0856f004433542a588be0aea09cc01102710a8623d82ba853b2e4415d429b802236aa14ac0110fb10a4e0088a728523345c15d428f80222012143c9fb0575054e0a982ba84ff0b2c15d427d80221fca13dc481057509de9a082ba84db00443de426180221eea05cc0110171095e2ce82ba84ab004424640ab85760044055425399220aea127cb5f0575093662d82ba84970eec15d409d813a0aea124c0112b5508fe23f82ba846b557c15d423390be0aea118c69105750236008808c845b5b7c15d422ba3fa0aea113c813057501b603682ba844b0044a0b4223a0b60aea10fc011280108769ed82ba8437004487f42198d1e0aea109c6b90575083e008844e841700445b3420980221d52102c01115b9080e0088d1c8403004468f41cd802207320fec0110e3107ee0088b6483f300445b041f380222b820f7c011154d07b60088c6083d7004438941e980221c420f3c01118b9079600886f083c7127c15d41e189620aea0efc4b50575076625c82ba83af130415d41d38d860aea0e1c62b0575044e31382ba821700445e240fb802229fa06bc0110c3902960088ae28143004453340198d8e0aea00bc01b057612fc08981cb03860354089810b053e004415d8499097e02f40e781cb0386168c00b80190142029200bc2bb097e126400b8039018b583c062828f0545005e15d84bf0932035c07d8017054617f42fd937a838700440fc82ba82270aec00884b909821bc41998d1c82170aec0088499098212fc25c82630216051c0e98adc82170aec00884b9098212fc24c82630de202d402681131ae6070c15d80110972130437884bf0216035406e8b611626347c18d94eb18b9074e15d80110972130425f849904c60cc437841c386622b720a7c1750746053a0ddc01106662d920dcc36500b106de03e8032808700b4021405786da015a0d8c15d2c1d06b619684768347046c08f419f802221ea0cdc3390c61065e0bd847c83131a6409186ce8307004cab6417b802205ec3784181838217c20bdc461071905e6263838d0022064c33594e30df5000e1478002809707a4101804a82d3068c03540a5814a000a0b0c2830005055e35b86b4802f1adc00b414b8d6e0792099c6b70529049e35b94c0823b0d0cac641178d6e09ea002c6b70009044e35b823482171adc085406f846601ba063c0c700dd044635b901882131adc0ec4099813201ba083c6b7076503de183806e81eb0d0c26f40ef830601ba076c8eb00dd03ae676806e81bf214403740db921201ba06cc343087902ee1a187c481730d0c3da40ab8d6e3d62052c6b722c5028e0c0806e81431adc47c409f83de01ba04ec6b70f290246a82806e811b4174037406d8d6e441a02fcb8900dd016606c806e80af0294037405380b201ba026d25500dd0126918806e808f48840374045868645a2021c22700dd00f6394806e80630d84037402d82f601ba012c39d00dd007e1a183aa803b07ac0224019817a071a00bc6170c81004e127806e800f1c3c075400380260a0400c80130502009403e8003011a0272001c0030b46004c140828b004a0a9414f8271001a01f405e80070396268c13185bd01f6005c00f82a909f600b4074801d01a500b62ff80572212190200ec4fb02f2029c42b40178a6e04040748179014e215c06940078026003406a848f0006039406f8025053e09c40e580910436583c05a85f4800700b41528007053e09c4006807d002e12fc25c84c1000618142ff8133178600bc0e94003801a0a940038271002e12fc0128003003a042c1f880d50206073a00ec0130502006603e804680070a94009828b053e003400e80190005007600e80130516029400b8281005a00941528271007a00c4088819f031d00c60f18007097e066c084810d006216cc0c3805702d100c608680310172063a01ec2a500260a2c14f8018806301bc06d818f024a2e7c902401d854a001c1388017097e05840098281001a01f42c6848f008e042a00bc01305160a9414f80310086005c00cccff00d9005e006801305020a2c138803d002e0c24037804300620094152800700fa014c00c810d003a1cd43b08543008e06e404e801e803300641734043807a004c140828b054a001c00686050bfe014c10b403d854a142c018c01305020a2c016800d00fa3f848429011216a429482190bd0f9e1dec0fd4017801a04fa009c00d04e200f40098017006201f409f810d02ba00ca00bc03d054a001c14f8271001a12fc25684c105622f1c1528007098212b4333833d1a55004e138829f004a00c40098b970121)))) (q (q (ReplayFast.packedGroup 6 0x16c0d786fb08fa5aac0b6405b800a049c0f0813e80ab006435388310d31011e002817b03be015406f804680ab00140bd8597032600640e086fb03121c5439192be808f00140bd81df021605140a3808b02d5008e09980a4803f00141bd8c0905490066002807500b606bc011805501b21d1400f80190396011c0e0801b00c6429400682c700de16640bc81ab032d018e02d87450396020202ac00500b6051405a8055028e006403a81cb008e06bc011871f0e8a05e404081970e0e048c2ab923f0b2e018ca25869910460db42d280d523be1d243468b9d00fe1c5c1068f0b0a02047203fc01b044203440cc8743185a182c0df813880ab001400c807500b6072c02381c1035e008c3a2813302f202040cb87070246155c02a85970d36512c616847706da0acc088405b803201d403f81b500b501fe00280750046006402385f10b2e018c9e7869b0d3e0ee44f385ca80eb00140118019056a076403a807f0cae021c2f8824d11fa0ee4411817523be4d8c05d4087a9d201d400c805a80ff006403a807f0be2021c02d407f80fe06440948131003201d43ad82b50046093403183b90d3e05340bf80e280ff006403a85cb00fe021e00c8075032204a4098875b2066216203fc0750046006497b83b880eb553c0028023056a0764037807f11fa208c8ef80b500c6093400d871f00ea1a64263932f0d1a06342c781bf032101d60028023056a0764037807f11fa208c8ef806300e901fe0e5807f26ca065a03fc1cb0ece008c19a80e125ee11f203ac745004605d45f7936301ce062a037c1cb0046190c1268063079631c43604063800a165c220822280b716ac13040238032026c01185ab03960982011c7450045015e04c806f023d011e00281d903be0602014c09b0036043413840238036047c01e802d00b5006600d8057003200b401e811f00de011a00cc745004600a400c826702f2065c09187dc80af1d1400c8080804f07c40d1860500e9008e002801902a200a408681d900ee008c013859700ae09bc34d809a80af008c19483410725009e011801902a9008e002807700320544014810d02ea076496282af017e008c3c8866700c609dcb174023850e0b0c34e4019805206d43ee8005004600a40da80190482166427c81c903b20544abb8057004e18c403183291bda0e4c0ea805901aa0dfc07c929107f1009e0028029039206d400c82412aee015c0118027017a044c06a807f00fa08dc0e3407f800a00a40da801904820484abb876f0392006c011802702a2015c0898141021e176c0ec808f00c2021c0b8807f0b6600cc9fa80c6811f001406a80bd039207646f681c7043e583c9da87de804f2fcc0024023805206d43ee8005005206d400c82410b320724abb813700ae06f41e381210349006600d80290392158405a80e500c2018c03280190b7600346a1859f01a208ec0cd4019800a00a40e480e500ca018c03080b50ac207642d181352aee18c4013814b030e008c09e821b0bb61d04047889d0cca084407881b30c4a027c4258018813f14848e6809f072503c63a280f10d9d052e0028561005207240ec81b70a2904d601481b50fb903c60a5820f0432029c4be4023825204c40e381190202096401140e5800a00a40da8561039207640788ded005e039490740f1805206d400d81c9001a05a4072d53b0fba00a40c3801b00fe00f403740df824e04fa06bc1e1026604fa014c0050052035c926818d009a0644120816f0e3e046c27c859905420ce426386cf01be30e4290881080af001400d84c70d9e095c11f803d00ad037e0de826281af096c002874503be0544014897128d2209487a8597249a06340268191048e4f3c08d86f727f60f2a050c1d90215016e037809880530ad405a90332ad259e40c882150bea00a40c8804d003644bc0068169008a0a7c16f4029800a1d140ec80811f12094408b80e501e1001615a8005005209f406b4029800a072c01481cd237e016a014c005039607940eb801b11fa208c412912921ea02840fe80df04121c8c10b82b7250604fc01481e881bf00140f2801b049a4c8c01e80df03d1028600281cb03ca54d408d813503d5001600280a081f7051c15440a184ce028419880fb0666080a07dc1cb03e6072c00d800501f502861988005014207340e1801b03e603ee19e826901f502862d580a103ce00140dd804c814302840fd8005038205920f3c3710b2a05cc3d596a3000a09c20e1c0b5004106ee0e082b880b70adcaa7405189f6179402d8050834701040ed4169a41e54a40998102812704cc006809282af07240c84139854e0afc17c8fe91fe2084c7f74113817a06f408940b9828e02e208cc10310d6483a089c0d5039d02e60b393ac814b035408b4035a5ce032c332868d03a5001618d8331006a02e40028205014a48e405040a582264cdc0524113858a0162002c059039602d400281f902260b141004113839602d40028203067a55541474005839606bc06e80048173079c0e581ee806b00d405c410b822e04fa05cc33303d900d619880b9006a016205cc5ab002e02e4391810b0022043409f8029a5be045a008c723029a05d496086b1074e095414c80110051042e05c808d03e607340d19250817302e402c40a9809202a40b4811e8173029400b924f03e500d62d58035019a073405c81572599) (q (ReplayFast.packedGroup 6 0x8401581d905e100ae00281d9004e006c13c80190e46006c05a8741000251143058f4306ca09cc01680f6801f001415a81d9000e02d406e8021004e00ac0078019023e0d94000402b800a0ad40ec8032804f01f40f881a3031e187c2e79120804300140e581d9025a496c16386ff00fa08f4034861f025e0d5200fc005016a0ad400380dd03960764001801f025a0b1c040802a803f001400c81d9004e007c1b680210372006401882e906362cb2018c01906362caa010c0050032076483883c716e2165c4fa401f8036071400c800506ca419c8388373078e2dda003c2b5000600940038003056a009400d808913ce008414f801e804b260400c401f800a07640ea8ded11be0194545826f150a2ffc0024007836a02c2001c2b5000a0064001801f03b204fc020827b00fa07fc01f82730aee001c012837101d6036c04b829f0b1a045420a9310800f00fc0c381dd051600dc2c68007006204542ec4007800a00fc0ee81d90b4a0a3415884951e9214c42a18125022a001c12282c1069601ca020c0050032007c00181d900fa583c08f8371004a0a2c01bc28d09250096002909b21421174750401f8006003e00d8278800700140ec813f0326007c00d8037001e0104124819f033a03540e780b50006009414f86c8801f007c01b86052c1e000c24982a30922195411781f10a621004007886b242d000e00d8003003d00de069801b02c2007a012c0411e920ac40d081a2803f00140ec801b004a007c13a80371bda216c022828d050a0ac44be809500ce0172022c00503b206540fa4037800a00640ec813f00360a7c00f8275008a0a34144803706e203ac2c69441082a057411c4037800a076477a8fcf2136401c0608037090a1b2484f40458562124c0d881d4803f00140ec80450003007c00040458086006c05980d280870d9400c4025803200140ec828b017e1684012837102e6148c84d8dad20ce487c3d6845b08a6117440d90a1069a09d481740258516010a010c0ed01ce1634024802502fa06a200fc0051d2a11748384019803e0114010812300320132022c005003e118401040198042064c00c8045008e065c262826c808f0014022805b03c201d400f8021008e16942d58597024615548198077104a209c3fb81912ad21cfc3a0806f01021bdc11987050a4a1c2414e806100fe1d6c32b85cb0a1e17d409885e90156014203fd5690e820a5c1b6808705061d82022c005003e00840229577032101de00285ab01ad011603b866500b601d400f80210326011c00c810900fe065c13691d5008a022c0e481d5003609d412e815b0ee5022e35980ce80ff00142cb822a80b7016c2d5807f0102011c03a872325be1f42043c25f008a063c0bb835280ff001400f805b03be155ca3488250042048c2cb801b00ea05cc2d0801900fe171c14b813f1ef235e41a4800d10363e042298e5e80ff011c9aa801f00b6155c010807f04a60ad203fc0470eae032202dc0210326011c00c819700b609b203ac005003e0084abb8047003201d403f954f2146198203fc005003e0084abb954f00fe01d603a80b5000a007c01081cb2aee40cc0bd81df0b2e16bc41290f50dba4ba40bb811b01fa058a03ac0050042072c0bd81df003e165c2d788252aee006403a954f00de198203ac0050042072c0bd81df003e165c2d788252aee01bc03a954f00ff007c190864880eb1c8c96f804680df13f4002401f808e00641cd90a3003e018e0e587d080b702f40de92b0803f00840bd801b072600641cd801f042d008602380190042131c044839a8043016c023801900c60efc391802107724b7c0d6402180b6018c00d8019077e1dfc023832108ee01bc1e5802124b604b4163812f0dfe1c041c18093047a177c114406f800a016c0318197064211dc0ef822d00de05249744063808e0224002826703b2011c00c835d09e202042cb85af01ba209c2e3806300ea13ec0818d43065a1d640a68f0b057a034203ac00500320d74133804709e203742e381d926361982031c0050fee006403281530462198202dc0190b56016ca74826c80b700140e58b43098e0ee402d8561017a0904057822680b700140e58047098e1dfc1dc84c523aa1d9495882070dee06f413282270481011e02394e9008e16ac00c826d00b64b8414680ce80b7011c0e581c900b6018c3ad83390edd018e2d5801904da1314108820700a61c8c99b87650396032c2e4868d00aa131c23b832d0771016e02385ab003209b499b868b06421b3a02ac005088207640b992f30a4e214a023c2b50032011c0cb805b06b9011e002811703b204fc02a8047003206bc031839b0b8e0cb43ac406380aa016e1d4818480ab001402a80470032016c37d82a50036208c0319577249603d410b4063808e131c190847680b7028400240558d9e011c190868a808f001400c8055008e1a9c33381df0312099c0088058808f015402d804700b200140f182b50022043202dc0550032053c37d4055800a01540bd81df02160ad202ac01900aa1a9c0d3869880ab001402381e326ca11f41dc84c700360154093800d0efe00641df92c10d561abc98d81190795015600281e3027d011e023805500b6018c05c936500df131c19b863480c700140f18019035e1bec23e84c7054a20a44279555258218d4346823480b7001402380550032) (ReplayFast.packedGroup 5 0x3605a800f0396000e08b80dd0005002e009811f002602d4017802300860034005800101d2012a006c01b0396008c00780b5005e004c0068071003a00aa001c00316f5002e00585b48027006c0e5800f016a00bc011811b024a04ac09685d116e240cc0af80310066004c02180350095004e00d85b3002e004c0c180ad022e37b42c38581055203fc077811716d22df4036821912f900ce00d81cb001e02d4017811b025a2dc401885d12066057c09585b30046029c0198035812e045a019c00105522da429b853d02b2164c021872300c22df2018c13300ce00045b4402f835e0b52011c0b5004606bc5f795352066013c2e84023802e072c0178023007200ec0428133006500be00781cb00f200aa011c00f039600bc1638b71016a16cc041802316d2045c0028167005700ac5844023806205140e5800f016a16940008023026604145ce94eb1e1615245be8221013a2dec03280908063072c007801f16590016020854f008e019c024800505fa141a007c03700b202d415a803f043a2e5c414884f0062072c00785a70e464b7cb1083a5006a1a3435581d3044a199408383532355003e01f800300862e0c007805c807b010c02e4037972e007c0018b30805b072c04680cc8033011400c801b006e00f4016821700ad00de15a804300d10066022801f0036013400c8723042e31b401b817325be34ac021805b04e100660268193052a31b400c8058808b16ac0e5804d00c61d9426288bb040e084412185c90d1a011402980550392055c0fb9471023609ac577805115cd0156346872300aa33ca029c05300c5011603184c50eca072c2d5804d1176090c3468211040e17243918193016e01bc00b8ae7008a030c9a7805527fa017c558406f837a0002031c0630b56072c0c980190525018e02c806280330b1400c406984960062002c13b0009019e155800480cb0b3400c406184fe006202ec24f0031016eb21801880a331ac002404d88c20012024d3d70009011e1e38004808b110400240418b32001201fc597000900de1b880188063077c002402b865e0062013c3310031007e18d8018801f0dcc00c400386660062000c0030002003c15882a32c1e0a34035400f81ce000e00c800f00062602007c0050002035415a81d9028e003c0e380f3000203540a3800f038e021403d8070801f003c000814701aa073c00085ff043e0312007c001025a0312003c1af027d0006002801900060ad400380b501ba007c010800f00560764013801b0062162400080d306ca004c02685d102be100ca7582ac80630014010802b03b21994103821100621bdc7a1873903a2104c1704031800a))) (q (ReplayFast.packedGroup 2 0x9c400781cb002e02d4011800b0012005400280010202000c0a382a9038e496c096807d06a6187a000c017039604cc0038000800b002c0a18015001202d400680a30003072c0998001001600240078b6900422dc40ed8004801b002c00a80090046005c0a38101001a03ec0e3925b025a00b403e91910c3d) (q (ReplayFast.packedGroup 1 0xfc01e4005803e2ab2001d23913ce000c04080a9029a099c08b83a304ce005c842939b050233ba001c267002e00045a181a7002200a2000c0190036) (ReplayFast.packedGroup 0 0x270032000401294e9000605d4000818f00d60db4002809b04ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36400 : (runProg 6 (evenMask 217) (s36400,get4 s36400 0) p36400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R Z7536 u94 94),(R u1 Z3 1)⟩,⟨(R Z962 u23 23),Z4812,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1827 107),Z5465,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6811,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z4008,(R Z7784 u94 94),Z180⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4945,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2021,Z5713,Z2021,Z2021⟩,⟨Z2776,(R Z6965 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u88 Z387 88),Z4328,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5807,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2989 126),Z7160,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4632,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,Z5309,Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z6326,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7382 u16 16) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7598 u94 94),(R u65 Z32 65)⟩,⟨Z999,Z4862,Z999,Z999⟩,⟨Z1870,Z5490,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4080,Z7804,(R u1 Z200 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4965,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2053,(R Z5740 u124 124),Z2053,Z2053⟩,⟨(R u87 Z2820 87),(R Z7010 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4368,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5218,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2216 43),(R Z5832 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),Z7240,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z755,(R Z4700 u124 124),Z755,Z755⟩,⟨Z1614,Z5368,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3395,Z7412,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z7620,(R u65 Z70 65)⟩,⟨(R Z1064 u23 23),Z4884,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1892 45),(R Z5660 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2676 u124 124),(R Z6886 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z305,Z4190,Z305,Z305⟩,⟨(R u88 Z1246 88),Z5012,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2069,Z5762,Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R (R Z7036 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4528,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1433 28),(R Z5265 u124 124),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2237 107),(R Z5870 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7294 u16 16),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z814 78),Z4745,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5390,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u110 110),(R Z6723 u70 70),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3498,(R Z7454 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7722 u64 64),Z141⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨Z1965,(R Z5684 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6932 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4236,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1312 26),(R Z5033 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2090,Z5782,Z2090,Z2090⟩,⟨Z2883,Z7101,Z2883,Z2883⟩⟩,⟨⟨Z606,Z4570,Z606,Z606⟩,⟨(R Z1517 u94 94),Z5287,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z7327 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4789,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨(R u113 Z2517 113),(R Z6774 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7478 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7551 u64 64),(R u65 Z19 65)⟩,⟨Z971,Z4843,Z971,Z971⟩,⟨Z1837,Z5469,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6830 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z4018,(R Z7788 u94 94),Z184⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4949 u124 124),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨(R u126 Z2780 126),(R (R Z6970 u64 64) u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4340,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1399,Z5203,Z1399,Z1399⟩,⟨Z2177,(R Z5815 u124 124),Z2177,Z2177⟩,⟨(R u43 Z3009 43),(R Z7177 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4648,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1602,Z5317,Z1602,Z1602⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R Z7387 u16 16) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7602 u94 94),(R u1 Z37 1)⟩,⟨(R u28 Z1009 28),Z4867,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1876,(R Z5496 u124 124),Z1876,Z1876⟩,⟨Z2646,Z6864,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z4084,(R Z7822 u64 64),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4995,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2057,Z5746,Z2057,Z2057⟩,⟨Z2827,(R (R Z7015 u64 64) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z492 78),Z4476,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u28 Z1421 28),Z5248,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2224 43),Z5843,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7257 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z774,Z4718,Z774,Z774⟩,⟨(R u87 Z1618 87),Z5374,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7418,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R Z7629 u64 64),(R u1 Z89 1)⟩,⟨(R u87 Z1070 87),Z4890,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1930 109),Z5665,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u124 124),(R Z6895 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z321 u23 23),Z4206,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1255 26),Z5016,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2078,Z5767,Z2078,Z2078⟩,⟨Z2867,(R Z7062 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),(R Z4542 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1470,Z5270,Z1470,Z1470⟩,⟨(R u107 Z2241 107),(R Z6026 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3232 u64 64),(R Z7302 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z818 78),Z4750,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1743,Z5403,Z1743,Z1743⟩,⟨(R u49 Z2505 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z7458 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3881,(R Z7771 u94 94),Z161⟩,⟨Z1113,Z4930,Z1113,Z1113⟩,⟨Z1975,(R Z5695 u124 124),Z1975,Z1975⟩,⟨(R Z2755 u62 62),(R Z6938 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z348,Z4250,Z348,Z348⟩,⟨(R u26 Z1316 26),Z5041,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2094,Z5789,Z2094,Z2094⟩,⟨Z2887,(R Z7138 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R Z615 u92 92),(R Z4578 u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1524 26),Z5293,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2275 107),(R Z6136 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3298,(R Z7345 u16 16),Z3298,Z3298⟩⟩,⟨⟨Z906,Z4794,Z906,Z906⟩,⟨Z1778,(R Z5451 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6784 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7482 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7556 u64 64),(R u65 Z23 65)⟩,⟨Z982,Z4850,Z982,Z982⟩,⟨Z1856,Z5477,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z6838 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z188,(R Z4040 u124 124),(R Z7792 u94 94),Z188⟩,⟨(R u87 Z1185 87),Z4956,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z5726,Z2044,Z2044⟩,⟨Z2801,(R (R Z7001 u70 70) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1408 u92 92),Z5210,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,Z5822,Z2201,Z2201⟩,⟨(R u107 Z3041 107),Z7191,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z4662 u124 124),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1606 87),Z5326,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z6414 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3378,(R (R Z7396 u16 16) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,Z7607,(R u1 Z41 1)⟩,⟨(R u88 Z1022 88),Z4872,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1882,Z5502,Z1882,Z1882⟩,⟨Z2651,Z6870,Z2651,Z2651⟩⟩,⟨⟨Z263,Z4094,Z7834,Z263⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4999 u124 124),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2061,Z5753,Z2061,Z2061⟩,⟨(R u87 Z2832 87),(R Z7023 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4500,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5255 u124 124),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2228 107),Z5853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z7261 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z805 78),Z4734,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u88 Z1659 88),Z5378,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6608,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,(R Z7435 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7700 u94 94),(R u65 Z116 65)⟩,⟨Z1077,(R Z4895 u124 124),Z1077,Z1077⟩,⟨Z1943,(R Z5669 u124 124),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z6911 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z330,Z4214,Z330,Z330⟩,⟨(R Z1302 u90 90),Z5021,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2082,(R Z5771 u124 124),Z2082,Z2082⟩,⟨Z2872,Z7069,Z2872,Z2872⟩⟩,⟨⟨Z565,Z4554,Z565,Z565⟩,⟨Z1489,(R Z5274 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2245 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3237,(R (R Z7311 u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z822,Z4775,Z822,Z822⟩,⟨Z1754,Z5411,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6742,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3524,Z7464,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z165,Z3885,(R Z7776 u94 94),Z165⟩,⟨(R Z1121 u24 24),(R Z4934 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5702 u124 124),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2763,(R Z6942 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z360,Z4276,Z360,Z360⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5046,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2098,(R Z5793 u124 124),Z2098,Z2098⟩,⟨(R u113 Z2934 113),(R Z7143 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4592,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1575,Z5298,Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3310,(R (R Z7364 u16 16) u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z931 u90 90),Z4801,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1782,Z5456,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6789,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R Z7487 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,Z7583,(R u65 Z27 65)⟩,⟨Z992,Z4858,Z992,Z992⟩,⟨Z1863,Z5484,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R Z6851 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,Z4062,(R (R Z7796 u64 64) u94 94),Z192⟩,⟨(R u87 Z1190 87),Z4960,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z5733,Z2049,Z2049⟩,⟨(R Z2813 u23 23),(R (R Z7005 u70 70) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z455,Z4356,Z455,Z455⟩,⟨Z1412,Z5214,Z1412,Z1412⟩,⟨(R Z2206 u110 110),Z5827,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3047 u124 124),Z7200,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4682 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,(R Z5360 u124 124),Z1610,Z1610⟩,⟨(R u45 Z2334 45),Z6434,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7613,(R u65 Z63 65)⟩,⟨(R u88 Z1034 88),Z4877,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1887,Z5653,Z1887,Z1887⟩,⟨Z2664,Z6875,Z2664,Z2664⟩⟩,⟨⟨(R Z271 u14 14),Z4108,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u88 Z1242 88),Z5005,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2065,Z5757,Z2065,Z2065⟩,⟨Z2841,(R Z7027 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z522 43),Z4514,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5260,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u107 Z2233 107),(R Z5861 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3195 126),(R Z7286 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z809,Z4741,Z809,Z809⟩,⟨(R (R Z1674 u92 92) u94 94),Z5383,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨Z2480,Z6658,Z2480,Z2480⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R (R Z7704 u64 64) u94 94),(R u65 Z126 65)⟩,⟨Z1095,(R Z4902 u124 124),Z1095,Z1095⟩,⟨Z1959,Z5680,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R (R Z6926 u16 16) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4224,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5029,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2086,(R Z5776 u124 124),Z2086,Z2086⟩,⟨(R u88 Z2879 88),(R Z7086 u94 94),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z592,Z4562,Z592,Z592⟩,⟨(R Z1513 u94 94),(R Z5282 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6078 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,(R Z7321 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5443,Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6764 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3982,(R Z7780 u94 94),Z175⟩,⟨(R u88 Z1134 88),Z4941,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2006,Z5709,Z2006,Z2006⟩,⟨(R u126 Z2771 126),(R Z6953 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4304 u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u26 Z1324 26),Z5053,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,(R Z7151 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4610 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1582,Z5303,Z1582,Z1582⟩,⟨(R u45 Z2309 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z957 u23 23),Z4806,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1802 43),Z5460,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),(R Z6797 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,(R Z7531 u94 94),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R Z7537 u94 94),(R u1 Z4 1)⟩,⟨(R u87 Z967 87),Z4838,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1828 107),Z5466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z4010,(R Z7785 u94 94),Z181⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4946,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2022,(R Z5714 u124 124),Z2022,Z2022⟩,⟨(R u126 Z2777 126),(R Z6966 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u88 Z389 88),Z4330,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u28 Z1362 28),Z5199,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2155,(R Z5808 u124 124),Z2155,Z2155⟩,⟨(R (R Z2996 u90 90) u124 124),Z7164,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4636,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R Z5311 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2320 109),Z6328,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R Z7383 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7599 u94 94),(R u65 Z34 65)⟩,⟨(R u28 Z1003 28),Z4863,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1873,(R Z5491 u124 124),Z1873,Z1873⟩,⟨Z2626,Z6857,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z4081,Z7805,(R u1 Z206 1)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4991,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2054,Z5742,Z2054,Z2054⟩,⟨Z2821,(R Z7011 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u26 Z479 26),Z4470,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 Z1418 28),(R Z5219 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2221 43),(R Z5836 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7242,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u87 Z1615 87),(R Z5370 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3399,(R Z7414 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),Z4885,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1918 109),Z5662,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2677,(R Z6888 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z309,Z4192,Z309,Z309⟩,⟨(R u88 Z1247 88),Z5013,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2072,Z5763,Z2072,Z2072⟩,⟨(R (R Z2864 u24 24) u64 64),Z7047,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4532,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z5267,Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z5978,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7296 u16 16),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z815 78),Z4746,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5392,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u110 110),(R Z6724 u70 70),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3500,(R Z7455 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3868,(R Z7732 u64 64),Z158⟩,⟨Z1104,Z4927,Z1104,Z1104⟩,⟨Z1967,Z5688,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6933 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z4240,Z344,Z344⟩,⟨(R u26 Z1313 26),Z5035,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2091,(R Z5783 u124 124),Z2091,Z2091⟩,⟨(R u88 Z2884 88),(R Z7119 u94 94),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z612 u92 92),Z4572,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1518,Z5288,Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z6108 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3292 126),(R Z7328 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4790,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5448,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z7479,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,Z7552,(R u65 Z20 65)⟩,⟨(R u87 Z979 87),Z4845,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1849,(R Z5470 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4032,(R Z7789 u94 94),Z185⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4951,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2032,Z5721,Z2032,Z2032⟩,⟨Z2783,(R (R Z6983 u70 70) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z399 88),Z4342,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1403,Z5204,Z1403,Z1403⟩,⟨Z2178,Z5818,Z2178,Z2178⟩,⟨(R u43 Z3011 43),(R (R Z7179 u16 16) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4652,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u87 Z1603 87),Z5321,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2324 109),(R Z6366 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3372,(R Z7389 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7603 u94 94),(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z4868,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1877,Z5498,Z1877,Z1877⟩,⟨Z2647,Z6865,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z4088,(R Z7826 u64 64),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4996,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2058,(R Z5747 u124 124),Z2058,Z2058⟩,⟨(R u87 Z2828 87),(R Z7016 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4488,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 Z1422 28),Z5252,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2225 43),(R Z5844 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),(R Z7258 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨Z1621,Z5375,Z1621,Z1621⟩,⟨Z2435,(R (R Z6600 u64 64) u94 94),Z2435,Z2435⟩,⟨Z3460,Z7419,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7697 u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1071 87),(R Z4891 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1931 109),Z5666,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z6897 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u23 23),Z4208,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1292,Z5017,Z1292,Z1292⟩,⟨Z2079,Z5768,Z2079,Z2079⟩,⟨Z2869,(R Z7063 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),(R Z4544 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z5271,Z1471,Z1471⟩,⟨Z2242,(R Z6042 u70 70),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7303 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),Z4769,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1744,(R Z5405 u124 124),Z1744,Z1744⟩,⟨(R u113 Z2506 113),(R Z6739 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R Z7459 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3882,(R Z7772 u94 94),Z162⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z1981,Z5698,Z1981,Z1981⟩,⟨Z2757,(R Z6939 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨(R u26 Z1317 26),Z5042,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2095,Z5790,Z2095,Z2095⟩,⟨Z2893,(R Z7139 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z616 u92 92),(R Z4580 u124 124),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1530 26),Z5294,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2277 107),Z6140,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3304 126),(R Z7351 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z921,Z4795,Z921,Z921⟩,⟨Z1779,Z5453,Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6786,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,Z7483,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7557,(R u65 Z24 65)⟩,⟨Z986,Z4853,Z986,Z986⟩,⟨Z1858,(R Z5478 u124 124),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z6848 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z4048,(R (R Z7793 u64 64) u94 94),Z189⟩,⟨(R u87 Z1186 87),Z4957,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,Z5727,Z2046,Z2046⟩,⟨Z2804,(R (R Z7002 u70 70) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1409 u92 92),Z5211,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2202 u110 110),Z5823,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3042 107),(R Z7193 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,(R Z4664 u124 124),Z724,Z724⟩,⟨(R u87 Z1607 87),Z5353,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6416 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3380,(R (R Z7397 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7608,(R u1 Z42 1)⟩,⟨(R u88 Z1027 88),(R Z4873 u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1884,(R Z5503 u124 124),Z1884,Z1884⟩,⟨Z2652,Z6872,Z2652,Z2652⟩⟩,⟨⟨(R Z268 u14 14),Z4096,(R Z7836 u64 64),(R Z268 u14 14)⟩,⟨(R u88 Z1238 88),Z5002,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2062,Z5754,Z2062,Z2062⟩,⟨(R u87 Z2833 87),(R Z7024 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4502 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5257,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2229 107),(R Z5854 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7263 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z806 78),Z4735,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u88 Z1660 88),(R Z5379 u124 124),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6630,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,Z7436,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R Z7701 u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1082 87),Z4897,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1950,Z5671,Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R (R Z6917 u16 16) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,Z4216,Z331,Z331⟩,⟨(R Z1304 u90 90),Z5022,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,Z5773,Z2083,Z2083⟩,⟨(R u88 Z2873 88),(R Z7073 u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u28 Z573 28),Z4556,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1503,Z5276,Z1503,Z1503⟩,⟨(R u43 Z2246 43),(R (R Z6068 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3238,(R Z7314 u16 16),Z3238,Z3238⟩⟩,⟨⟨Z823,Z4776,Z823,Z823⟩,⟨Z1755,(R Z5412 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6747 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3525,Z7468,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3886,(R Z7777 u94 94),Z172⟩,⟨(R u88 Z1122 88),Z4936,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5704,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u126 Z2768 126),(R Z6943 u70 70),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z366,Z4280,Z366,Z366⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5048 u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2099,Z5797,Z2099,Z2099⟩,⟨(R u113 Z2937 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4600,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,Z5299,Z1576,Z1576⟩,⟨(R u45 Z2306 45),(R (R Z6258 u16 16) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3315 u124 124),(R (R Z7365 u16 16) u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z932,Z4802,Z932,Z932⟩,⟨Z1784,Z5457,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6790,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3652,(R Z7488 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7584,(R u65 Z28 65)⟩,⟨Z993,Z4859,Z993,Z993⟩,⟨Z1864,(R Z5485 u124 124),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z6852 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,Z4064,Z7797,Z193⟩,⟨(R u87 Z1194 87),Z4961,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,⟨Z2816,(R (R Z7006 u70 70) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z459,(R Z4358 u124 124),Z459,Z459⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5215,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2212 43),Z5828,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u28 Z3067 28),(R Z7201 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4684 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,Z5363,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6442,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R Z7617 u64 64),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z4878,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1888,Z5657,Z1888,Z1888⟩,⟨Z2670,(R Z6877 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z272 u14 14),(R Z4110 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u88 Z1243 88),Z5007,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2066,(R Z5758 u124 124),Z2066,Z2066⟩,⟨Z2843,(R (R Z7030 u64 64) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z530 43),Z4516,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1430 28),Z5262,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2234 107),(R Z5863 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7289 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z810,Z4742,Z810,Z810⟩,⟨Z1678,Z5386,Z1678,Z1678⟩,⟨Z2481,(R Z6708 u64 64),Z2481,Z2481⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7707,(R u65 Z127 65)⟩,⟨Z1100,Z4921,Z1100,Z1100⟩,⟨Z1961,Z5681,Z1961,Z1961⟩,⟨(R u113 Z2714 113),(R (R Z6927 u16 16) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4228,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5030,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2087,Z5778,Z2087,Z2087⟩,⟨Z2880,Z7087,Z2880,Z2880⟩⟩,⟨⟨Z596,Z4564,Z596,Z596⟩,⟨(R Z1514 u94 94),Z5284,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2250 43),(R Z6080 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3260,(R (R Z7323 u16 16) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4781 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5444,Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R Z6765 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,Z7475,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z176,Z3984,(R (R Z7781 u64 64) u94 94),Z176⟩,⟨(R (R Z1146 u70 70) u94 94),Z4942,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2017,Z5710,Z2017,Z2017⟩,⟨Z2772,(R Z6960 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z384,Z4322,Z384,Z384⟩,⟨(R u26 Z1325 26),(R Z5055 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5802,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2956 26),Z7152,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4612 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R Z5304 u124 124),Z1584,Z1584⟩,⟨(R u45 Z2310 45),Z6298,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3322,(R Z7371 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z958 u23 23),Z4807,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5461 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R Z7532 u94 94),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R (R Z7538 u64 64) u94 94),(R u1 Z8 1)⟩,⟨(R u87 Z968 87),Z4839,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1830 107),Z5467,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z4012,(R (R Z7786 u64 64) u94 94),Z182⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4947,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2023,Z5716,Z2023,Z2023⟩,⟨(R u126 Z2778 126),(R Z6967 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4332,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u28 Z1365 28),Z5200,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2175,(R Z5811 u124 124),Z2175,Z2175⟩,⟨Z2999,(R Z7166 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z664 109),(R Z4638 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1600 87),Z5315,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2321 109),Z6336,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,(R Z7384 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7600 u94 94),Z35⟩,⟨(R u28 Z1004 28),Z4864,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1874,Z5494,Z1874,Z1874⟩,⟨Z2628,(R Z6862 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z4082,(R Z7807 u64 64),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4992,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2055,Z5743,Z2055,Z2055⟩,⟨(R u87 Z2822 87),(R Z7012 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z486 78),Z4472,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 Z1419 28),Z5221,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2222 43),(R Z5840 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7246,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z772,(R Z4710 u124 124),Z772,Z772⟩,⟨(R u87 Z1616 87),Z5372,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6590 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,Z7415,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3816,Z7623,(R Z87 u70 70)⟩,⟨Z1067,(R Z4886 u124 124),Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z5663,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2678 u124 124),(R (R Z6892 u70 70) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z315,Z4194,Z315,Z315⟩,⟨(R u88 Z1253 88),Z5014,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2076,Z5764,Z2076,Z2076⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7057 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4536,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,Z5268,Z1467,Z1467⟩,⟨(R u107 Z2239 107),(R Z5994 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R (R Z7298 u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z816 78),Z4747,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1731,(R Z5394 u124 124),Z1731,Z1731⟩,⟨Z2486,(R Z6725 u70 70),Z2486,Z2486⟩,⟨Z3501,(R Z7456 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7769 u94 94),Z159⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z1970,(R Z5690 u124 124),Z1970,Z1970⟩,⟨Z2734,(R Z6935 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z345 87),(R Z4242 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1314 26),Z5038,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2092,Z5785,Z2092,Z2092⟩,⟨(R u88 Z2885 88),Z7122,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z613,Z4574,Z613,Z613⟩,⟨(R u26 Z1520 26),(R Z5289 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2272 107),Z6118,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3293 126),(R (R Z7331 u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z883,Z4792,Z883,Z883⟩,⟨Z1775,Z5449,Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6779,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,Z7480,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7553,(R u65 Z21 65)⟩,⟨(R u87 Z980 87),(R Z4846 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1850,Z5472,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6834,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z4036,(R (R Z7790 u64 64) u94 94),Z186⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4954,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2038,(R Z5722 u124 124),Z2038,Z2038⟩,⟨Z2787,(R Z6986 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R Z401 u70 70),Z4344,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1404,(R Z5205 u124 124),Z1404,Z1404⟩,⟨Z2195,Z5819,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7186 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4654,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1604,Z5322,Z1604,Z1604⟩,⟨(R u109 Z2325 109),(R Z6368 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R (R Z7391 u16 16) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7604 u64 64) u94 94),(R u1 Z39 1)⟩,⟨Z1018,Z4870,Z1018,Z1018⟩,⟨Z1879,Z5499,Z1879,Z1879⟩,⟨Z2648,(R Z6868 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R Z244 u70 70),Z4090,(R Z7831 u64 64),(R Z244 u70 70)⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4997,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2059,Z5749,Z2059,Z2059⟩,⟨Z2830,(R (R Z7021 u64 64) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z498 78),Z4496,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 Z1423 28),Z5253,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2226 107),(R Z5847 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),(R Z7259 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z776,(R Z4726 u124 124),Z776,Z776⟩,⟨Z1625,Z5376,Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z6605,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3462,Z7420,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R Z7698 u94 94),(R u1 Z100 1)⟩,⟨(R u87 Z1072 87),Z4893,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1936 109),Z5667,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R Z6898 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4210,Z328,Z328⟩,⟨Z1293,(R Z5018 u124 124),Z1293,Z1293⟩,⟨Z2080,Z5769,Z2080,Z2080⟩,⟨(R u88 Z2870 88),(R Z7066 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z557 107),Z4550,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1475,Z5272,Z1475,Z1475⟩,⟨(R u43 Z2243 43),(R Z6044 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3235 u64 64),(R Z7305 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z820,Z4773,Z820,Z820⟩,⟨Z1748,Z5408,Z1748,Z1748⟩,⟨(R u113 Z2507 113),Z6740,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,(R (R Z7460 u64 64) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3883,(R Z7774 u94 94),Z163⟩,⟨Z1115,Z4932,Z1115,Z1115⟩,⟨(R Z1990 u110 110),(R Z5699 u124 124),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2759 u62 62),(R Z6940 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z354,Z4270,Z354,Z354⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5043,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨(R u113 Z2921 113),(R Z7140 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u92 92),Z4586,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1572,(R Z5295 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z6160,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3305 126),(R (R Z7362 u16 16) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z922,(R Z4796 u124 124),Z922,Z922⟩,⟨Z1780,Z5454,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6787,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z7484,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z7558,(R u65 Z25 65)⟩,⟨Z989,Z4855,Z989,Z989⟩,⟨Z1859,Z5480,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6849 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,Z4056,(R Z7794 u94 94),Z190⟩,⟨(R u87 Z1187 87),Z4958,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,(R Z5729 u124 124),Z2047,Z2047⟩,⟨(R Z2809 u23 23),(R (R Z7003 u70 70) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),Z5212,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2203 u110 110),Z5824,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3044 107),Z7194,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4672,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,Z5358,Z1608,Z1608⟩,⟨(R u45 Z2330 45),Z6422,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,Z7398,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7611 u64 64),(R u1 Z44 1)⟩,⟨(R u88 Z1028 88),Z4875,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1885,Z5505,Z1885,Z1885⟩,⟨Z2660,(R Z6873 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z269 u14 14),Z4104,(R Z7841 u64 64),(R Z269 u14 14)⟩,⟨(R u88 Z1239 88),Z5003,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2063,Z5755,Z2063,Z2063⟩,⟨Z2834,(R Z7025 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z512,(R Z4504 u124 124),Z512,Z512⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5258,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2230 107),(R Z5857 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3186 126),(R (R Z7264 u64 64) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z807 78),Z4736,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1661,Z5381,Z1661,Z1661⟩,⟨(R (R Z2460 u16 16) u64 64),Z6638,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3467,Z7438,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7702 u94 94),(R u65 Z118 65)⟩,⟨(R u87 Z1083 87),(R Z4898 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1955,Z5676,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z333,Z4218,Z333,Z333⟩,⟨(R Z1305 u90 90),Z5025,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,Z5774,Z2084,Z2084⟩,⟨(R u88 Z2875 88),Z7076,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u28 Z579 28),Z4558,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1509,Z5279,Z1509,Z1509⟩,⟨(R u43 Z2247 43),(R Z6072 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3239,(R Z7315 u16 16),Z3239,Z3239⟩⟩,⟨⟨Z828,Z4778,Z828,Z828⟩,⟨Z1756,Z5414,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6755 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,Z7469,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,(R Z3962 u124 124),(R Z7778 u94 94),Z173⟩,⟨(R u88 Z1125 88),Z4937,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5706 u124 124),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2769 126),(R (R Z6945 u64 64) u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4296,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5050,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2100,Z5798,Z2100,Z2100⟩,⟨Z2942,Z7146,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4604,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,(R Z5300 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2307 45),(R Z6270 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R (R Z7366 u16 16) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z933 u90 90),Z4803,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1789 43),Z5458,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6791,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3653,(R Z7492 u94 94),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7587 u64 64),(R u65 Z29 65)⟩,⟨(R u28 Z997 28),Z4860,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1866,Z5487,Z1866,Z1866⟩,⟨(R u113 Z2612 113),(R Z6853 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z4076,(R Z7802 u64 64),Z194⟩,⟨(R u87 Z1200 87),Z4962,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,(R Z5735 u124 124),Z2051,Z2051⟩,⟨(R u87 Z2817 87),(R (R Z7007 u70 70) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z463,(R Z4360 u124 124),Z463,Z463⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5216,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2213 43),(R Z5829 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3073 u64 64),(R Z7218 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,Z4696,Z750,Z750⟩,⟨(R u87 Z1612 87),Z5364,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6578 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3390,Z7407,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z7618,(R u65 Z65 65)⟩,⟨Z1042,Z4879,Z1042,Z1042⟩,⟨Z1889,Z5658,Z1889,Z1889⟩,⟨Z2673,(R Z6880 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z273 u14 14),(R Z4112 u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u88 Z1244 88),Z5008,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2067,Z5760,Z2067,Z2067⟩,⟨Z2846,(R Z7031 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1431 28),Z5263,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2235 107),Z5865,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7291 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z812,Z4743,Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5387 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u110 110),(R Z6716 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3495,(R Z7443 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7708,(R u65 Z130 65)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨Z1962,Z5682,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R (R Z6928 u16 16) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z4232,Z341,Z341⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5031,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2088,Z5779,Z2088,Z2088⟩,⟨(R u88 Z2881 88),Z7089,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z602,Z4566,Z602,Z602⟩,⟨(R Z1515 u94 94),Z5285,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6086 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,(R Z7324 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4783,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z5445,Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3990,(R Z7782 u94 94),Z177⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4943,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2018,Z5711,Z2018,Z2018⟩,⟨(R u126 Z2774 126),(R (R Z6962 u70 70) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4324,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1326 26),Z5193,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5804 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2962 26),Z7158,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4620,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z5306,Z1585,Z1585⟩,⟨(R u45 Z2311 45),(R Z6314 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3325,(R (R Z7376 u16 16) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z959 u23 23),Z4809,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z5463,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R Z7534 u94 94),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,Z7540,(R u1 Z18 1)⟩,⟨Z970,Z4842,Z970,Z970⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z4016,(R Z7787 u94 94),Z183⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4948,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2025,Z5718,Z2025,Z2025⟩,⟨Z2779,(R Z6968 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z397,Z4338,Z397,Z397⟩,⟨Z1371,Z5201,Z1371,Z1371⟩,⟨Z2176,Z5813,Z2176,Z2176⟩,⟨(R u43 Z3005 43),(R Z7173 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4640 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1601,Z5316,Z1601,Z1601⟩,⟨(R u109 Z2322 109),(R Z6348 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R Z7385 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7601 u94 94),(R u1 Z36 1)⟩,⟨Z1005,(R Z4865 u124 124),Z1005,Z1005⟩,⟨Z1875,Z5495,Z1875,Z1875⟩,⟨Z2645,Z6863,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z4083,Z7819,(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4994,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2056,(R Z5744 u124 124),Z2056,Z2056⟩,⟨(R u87 Z2823 87),(R Z7013 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z489,Z4474,Z489,Z489⟩,⟨(R u28 Z1420 28),Z5247,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2223 43),Z5842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7247 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z773,(R Z4712 u124 124),Z773,Z773⟩,⟨Z1617,Z5373,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6592 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,Z7417,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R Z7626 u64 64),Z88⟩,⟨(R Z1068 u23 23),Z4889,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),Z5664,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2679 u124 124),(R Z6893 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z318,Z4196,Z318,Z318⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨Z2077,(R Z5765 u124 124),Z2077,Z2077⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7059 u16 16) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4540,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,Z5269,Z1468,Z1468⟩,⟨(R u107 Z2240 107),(R Z5996 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3222,(R Z7301 u16 16),Z3222,Z3222⟩⟩,⟨⟨(R u78 Z817 78),(R Z4748 u124 124),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1742,Z5398,Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z6727 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3505,(R Z7457 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3880,(R Z7770 u94 94),Z160⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨Z1972,Z5694,Z1972,Z1972⟩,⟨Z2750,(R (R Z6937 u70 70) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z346 87),(R Z4244 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1315 26),(R Z5039 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2093,(R Z5787 u124 124),Z2093,Z2093⟩,⟨(R u88 Z2886 88),(R Z7127 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z614 u92 92),Z4576,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1521,Z5291,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z6134 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3294 126),(R (R Z7344 u16 16) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4793,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1776,Z5450,Z1776,Z1776⟩,⟨(R u113 Z2520 113),Z6782,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7554,(R u65 Z22 65)⟩,⟨(R u87 Z981 87),Z4849,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,Z5475,Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6837,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z187,(R Z4038 u124 124),(R Z7791 u94 94),Z187⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4955,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2043,Z5725,Z2043,Z2043⟩,⟨Z2795,(R (R Z6991 u64 64) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨(R Z1407 u92 92),Z5207,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,(R Z5820 u124 124),Z2197,Z2197⟩,⟨(R u107 Z3037 107),Z7189,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4656,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1605,(R Z5324 u124 124),Z1605,Z1605⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R (R Z7394 u16 16) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7606,(R u1 Z40 1)⟩,⟨(R u88 Z1021 88),Z4871,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1881,(R Z5500 u124 124),Z1881,Z1881⟩,⟨Z2650,Z6869,Z2650,Z2650⟩⟩,⟨⟨Z250,Z4092,Z7833,Z250⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4998,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2060,(R Z5751 u124 124),Z2060,Z2060⟩,⟨(R u87 Z2831 87),(R Z7022 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z500,Z4498,Z500,Z500⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5254,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2227 107),(R Z5851 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),(R Z7260 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4728 u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6606,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3463,(R Z7422 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7699 u94 94),(R u65 Z115 65)⟩,⟨Z1076,Z4894,Z1076,Z1076⟩,⟨Z1939,Z5668,Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R (R Z6908 u70 70) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4212,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1301 u90 90),Z5020,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2081,Z5770,Z2081,Z2081⟩,⟨Z2871,(R (R Z7067 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),Z4552,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,Z5273,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z6050 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3236 u64 64),(R (R Z7306 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z821,Z4774,Z821,Z821⟩,⟨Z1753,(R Z5409 u124 124),Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6741,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3521,Z7462,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3884,(R (R Z7775 u64 64) u94 94),Z164⟩,⟨(R Z1119 u24 24),Z4933,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5701,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2762 126),(R Z6941 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z357,Z4274,Z357,Z357⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5044 u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2097,Z5792,Z2097,Z2097⟩,⟨(R u113 Z2928 113),(R Z7141 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1573,Z5297,Z1573,Z1573⟩,⟨(R u45 Z2300 45),(R Z6168 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3306 126),(R (R Z7363 u16 16) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4798,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1781,Z5455,Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6788,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R Z7485 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7579 u94 94),(R u65 Z26 65)⟩,⟨(R u28 Z991 28),(R Z4856 u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1862,Z5481,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6850 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z4060,(R (R Z7795 u64 64) u94 94),Z191⟩,⟨(R u87 Z1188 87),Z4959,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z5731,Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R Z7004 u70 70) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),Z5213,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2204 u110 110),(R Z5825 u124 124),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3045 107),Z7196,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4680,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),Z5359,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,(R Z7402 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7612,(R u1 Z45 1)⟩,⟨Z1031,Z4876,Z1031,Z1031⟩,⟨Z1886,(R Z5507 u124 124),Z1886,Z1886⟩,⟨Z2661,Z6874,Z2661,Z2661⟩⟩,⟨⟨Z270,Z4106,(R Z7847 u64 64),Z270⟩,⟨(R u88 Z1240 88),Z5004,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2064,Z5756,Z2064,Z2064⟩,⟨Z2840,(R (R Z7026 u64 64) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z519 43),Z4510,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5259,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2232 107),Z5859,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3189 126),(R Z7282 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z808,Z4740,Z808,Z808⟩,⟨(R u88 Z1671 88),Z5382,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨Z2479,(R Z6650 u64 64),Z2479,Z2479⟩,⟨Z3488,Z7439,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R Z7703 u94 94),(R u65 Z125 65)⟩,⟨Z1093,Z4900,Z1093,Z1093⟩,⟨Z1956,(R Z5677 u124 124),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4220,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1306,(R Z5026 u124 124),Z1306,Z1306⟩,⟨Z2085,Z5775,Z2085,Z2085⟩,⟨(R u88 Z2876 88),Z7078,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z587 u16 16),Z4560,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,Z5281,Z1510,Z1510⟩,⟨(R u43 Z2248 43),(R Z6074 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3246,(R (R Z7319 u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z5416 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z6758,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3533,(R Z7473 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z174,Z3976,(R Z7779 u94 94),Z174⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨Z1996,Z5708,Z1996,Z1996⟩,⟨Z2770,(R (R Z6950 u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4300,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5051 u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2101,(R Z5799 u124 124),Z2101,Z2101⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4608,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1579,Z5302,Z1579,Z1579⟩,⟨(R u45 Z2308 45),(R Z6272 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R (R Z7368 u16 16) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z934 u90 90),Z4805,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1801 43),Z5459,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),(R Z6792 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3654,(R Z7513 u94 94),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7597 u94 94),(R u65 Z30 65)⟩,⟨(R u28 Z998 28),Z4861,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1867,Z5488,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z6854 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4078,Z7803,(R u1 Z195 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z4963 u124 124),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2052,Z5739,Z2052,Z2052⟩,⟨Z2819,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u26 Z469 26),Z4366,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5217,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2214 43),Z5831,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),(R Z7239 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z752,(R Z4698 u124 124),Z752,Z752⟩,⟨(R u87 Z1613 87),Z5367,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6580 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,Z7408,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,Z7619,(R u65 Z69 65)⟩,⟨(R Z1063 u23 23),(R Z4880 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1890,Z5659,Z1890,Z1890⟩,⟨(R Z2675 u124 124),(R Z6882 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨(R u88 Z1245 88),(R Z5009 u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2068,Z5761,Z2068,Z2068⟩,⟨Z2852,(R (R Z7033 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),Z4524,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1432 28),Z5264,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2236 107),(R Z5867 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7293 u16 16),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z813,Z4744,Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5389,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u110 110),(R (R Z6722 u70 70) u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3496,(R Z7453 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3863,(R Z7711 u64 64),Z139⟩,⟨Z1102,Z4925,Z1102,Z1102⟩,⟨Z1964,Z5683,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4234,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5032,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2089,(R Z5780 u124 124),Z2089,Z2089⟩,⟨(R u88 Z2882 88),(R Z7098 u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z604,Z4568,Z604,Z604⟩,⟨(R Z1516 u94 94),Z5286,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2252 43),(R Z6088 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3262,(R Z7326 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4788,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z5446,Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z6773 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,Z7477,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z178,Z4006,(R Z7783 u94 94),Z178⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4944,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2020,Z5712,Z2020,Z2020⟩,⟨(R u126 Z2775 126),(R Z6963 u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z386,Z4326,Z386,Z386⟩,⟨(R u26 Z1327 26),Z5197,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5806,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),Z7159,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4630,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R Z5307 u124 124),Z1588,Z1588⟩,⟨(R u45 Z2312 45),(R Z6316 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,(R Z7377 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z960,(R Z4810 u124 124),Z960,Z960⟩,⟨(R u107 Z1819 107),Z5464,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6809 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R Z7535 u94 94),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36400 ok36400)
