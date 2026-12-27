import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s29605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955561054232) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 7379481339386699038744) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697860) (lf 8855365009061525962828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192090831) (lf 8707709957593427836942) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454313395251101828) (lf 878301994572759086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123585067) (lf 819741997492781086) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632852) (lf 122606686961702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023607) (lf 8707628904894762926116) (lf 2023607) (lf 2023607))) (node (node (lf 13959831694) (lf 139651063988320) (lf 13959831694) (lf 13959831694)) (node (lf 31339772796967) (lf 819749696624312364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 6567806576947399835656) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 93462246850602) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 819734303461523472) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 927837187193028654) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 93462246801420) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1044949469739221040) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 878296495940796446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 954846689523875864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 1080980466318442580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 765693304271880212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171471) (lf 100066497347638) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 8855355976573503766558) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 974871) (lf 1099000916571226162) (lf 974871) (lf 974871)) (node (lf 140753864818904) (lf 7231925407792333471780) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1237015) (lf 8855121781696298680336) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 8855337969871575646252) (lf 3825655849) (lf 3825655849)) (node (lf 1040479) (lf 855758700152291336) (lf 1040479) (lf 1040479)) (node (lf 3457321) (lf 9445534699940041080874) (lf 3457321) (lf 3457321))) (node (node (lf 1400995) (lf 7600977371862391160848) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 100063880101942) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 134148203610124) (lf 15638241481) (lf 15638241481)) (node (lf 3342703) (lf 1062947375842525234) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11208302727) (lf 878296496611885096) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 954846690329395224) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 1004417075240370184) (lf 44535388905489) (lf 44535388905489)) (node (lf 111225344864161882050265136) (lf 801722101290909716) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 96217938911371) (lf 13087014970) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959873587) (lf 7527046293573482151976) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 801715503818178568) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792886373586534460) (lf 9445777891021384646692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 954857687324721196) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 78068546912268) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 9445795908718429044778) (lf 3424567) (lf 3424567))) (node (node (lf 100617059377319) (lf 9372026932528314974224) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 1080963974449463350) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 1044938474622779404) (lf 16846282987) (lf 16846282987)) (node (lf 3359103) (lf 9003074055346641010738) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92918464454791) (lf 900827139401121836) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 6715389548831227346974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132505178579089) (lf 1004393987374891044) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 112163273277516) (lf 5435957263) (lf 5435957263)) (node (lf 4094107685) (lf 1080956277868068904) (lf 4094107685) (lf 4094107685)) (node (lf 1007691) (lf 6272631650169745866760) (lf 1007691) (lf 1007691)) (node (lf 70927023841393) (lf 801731996895559718) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1302683) (lf 7822194185559232315408) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 9371765740242601426990) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 765702099425329164) (lf 16443580645) (lf 16443580645)) (node (lf 3490121) (lf 114354578456624) (lf 3490121) (lf 3490121))) (node (node (lf 31338833174537) (lf 756688306724732952) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 1144046255204073530) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 738668407972724750) (lf 132507057823917) (lf 132507057823917)) (node (lf 878297594512916496) (lf 8707908141265799938108) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1204357) (lf 107212584730648) (lf 1204357) (lf 1204357)) (node (lf 127554691580040) (lf 8855220865286147522584) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 9371900864724097204300) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8781587005880947834894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1138699) (lf 900827139535339566) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 819742001921966110) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 116009885696042) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 90163711967268) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 139651063988348) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 900814488306401324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 801715503818473480) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1062942977795948586) (lf 3293455) (lf 3293455))) (node (node (lf 999903581552427150) (lf 918813493921529872) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412161093) (lf 8855392014166615818286) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 1062942977795899404) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375457) (lf 1153035862406725680) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 107212987383838) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1143997876692008984) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 9372026969911710318676) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 8781415872393642328084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43433863667727) (lf 100066497658934) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365801) (lf 954849990743326750) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777863) (lf 122609505796152) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 9445534696641506197540) (lf 8523833403) (lf 8523833403))) (node (node (lf 3691241495) (lf 6346391609265000529936) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 7822338316140471222316) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826975) (lf 1098953083654176776) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 1153014971685601322) (lf 3457327) (lf 3457327))) (node (node (lf 2751766533) (lf 9371864802941729341456) (lf 2751766533) (lf 2751766533)) (node (lf 13490512007) (lf 918834385984782390) (lf 13490512007) (lf 13490512007)) (node (lf 16175145129) (lf 882803388063301644) (lf 16175145129) (lf 16175145129)) (node (lf 3482023) (lf 7674692309255023198258) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 92369915953192) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 1080947480969609240) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 122606955347980) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 9002812830075578630164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113811198828687) (lf 13087244346) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089971177395601554) (lf 8855211866882985787432) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288921) (lf 1062924286097981448) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186097745982) (lf 9445831934216913190948) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3825410057) (lf 7600815242275805528080) (lf 3825410057) (lf 3825410057)) (node (lf 34638576148511) (lf 1144008871808598060) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 1062927584632881164) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 846774590507466800) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707362447522) (lf 6420178589958019465240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262142083443769540) (lf 954875276826345530) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 1062953972912341004) (lf 15772246187) (lf 15772246187)) (node (lf 3473791) (lf 1098981670956531768) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110512261111943) (lf 927848737165393964) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994347) (lf 7600833264370896437278) (lf 34637904994347) (lf 34637904994347)) (node (lf 1080978823360118928) (lf 122606552743972) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16846315699) (lf 6567788577942053109796) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 113262784905294) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204069) (lf 783720897055146028) (lf 7852204069) (lf 7852204069)) (node (lf 1827037) (lf 7674584199774221926408) (lf 1827037) (lf 1827037)) (node (lf 17249067249) (lf 9445534697741017825318) (lf 17249067249) (lf 17249067249))) (node (node (lf 10671579275) (lf 9371720687753653223440) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833775) (lf 95663954542638) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676933) (lf 846766893925957644) (lf 15906676933) (lf 15906676933)) (node (lf 3440975) (lf 134148203675696) (lf 3440975) (lf 3440975))) (node (node (lf 26940786647049) (lf 6715389545532692463640) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 918844281589432392) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152620) (lf 7674593210272011567118) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 954852740864573456) (lf 9003083069142965534782) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1204359) (lf 954870333587488792) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 7527091320773662916632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 1080976069077368908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 738671706507608084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403045515) (lf 954870335063883822) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 86867861520414) (lf 105015105904783) (lf 105015105904783)) (node (lf 9003002017000365523092) (lf 14965735472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 1044925280483147812) (lf 17248985321) (lf 17248985321))) (node (node (lf 5704458261) (lf 6420151563962208682000) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841255) (lf 94564442914860) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369941) (lf 936823494652854280) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 6936777505910978658346) (lf 3408159) (lf 3408159))) (node (node (lf 6509813777) (lf 79173159174160) (lf 6509813777) (lf 6509813777)) (node (lf 117111478853765) (lf 95665833902126) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960348811304) (lf 3758489612) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490145) (lf 1071986461069115440) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 8855337958876459368472) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 139646433460320) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 81367618945044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96216999387275) (lf 100066497888310) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688745) (lf 1144001175227203614) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728663) (lf 134154579509304) (lf 1728663) (lf 1728663)) (node (lf 70926889558125) (lf 1044925280483213348) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893319) (lf 7379409277394614468624) (lf 10268893319) (lf 10268893319)) (node (lf 94902964506261946789871642) (lf 9371864818334892130348) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 7674701293364533772296) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 9445579735936314867754) (lf 3244337) (lf 3244337))) (node (node (lf 1026915284316102818) (lf 954842292282884112) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 8855364996966898057270) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1098976173398310924) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 7231979458684443410482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 1144006675268616232) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059301) (lf 9372026936926361485336) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858317001) (lf 140752454680588) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856721) (lf 1062930883168108564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842271574514024582) (lf 109964249792584) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825623061) (lf 783718700582027304) (lf 3825623061) (lf 3825623061)) (node (lf 14564368537) (lf 7674485120582419595272) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985967) (lf 801731996492890150) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 84122707067016) (lf 756683910557270032) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823216705567) (lf 819750793585803310) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 801722100888010764) (lf 1597603) (lf 1597603)) (node (lf 3522875) (lf 1044932977064558640) (lf 3522875) (lf 3522875))) (node (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 1144026463994478650) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 1071986461069115404) (lf 68727060930637) (lf 68727060930637)) (node (lf 734170311808974864) (lf 1153049056546455608) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 92919001325701) (lf 107213927219244) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189316623) (lf 774706005648179230) (lf 26941189316623) (lf 26941189316623)) (node (lf 1745107) (lf 122606552809508) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 8707610890496253411364) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288473609) (lf 116559172304980) (lf 3288473609) (lf 3288473609)) (node (lf 7852236821) (lf 8855220876281263800364) (lf 7852236821) (lf 7852236821)) (node (lf 1810587) (lf 6272640657369000624136) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1062940778772758566) (lf 3187075) (lf 3187075))) (node (node (lf 14765211796) (lf 783705506442493968) (lf 14765211796) (lf 14765211796)) (node (lf 1556668) (lf 7527172397661583638574) (lf 1556668) (lf 1556668)) (node (lf 15369543845) (lf 1071946878649925644) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 1044938474622779440) (lf 3391829) (lf 3391829))) (node (node (lf 57727112224777) (lf 7600833261072361553944) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 8855365006862502707272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 8781415869095107444750) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080971122617221136) (lf 8781695128555888640080) (lf 1080971122617221136) (lf 1080971122617221136))))) (node (node (node (node (lf 1335435) (lf 89620399226904) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 819738703387082776) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 1080977167783559246) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624500363) (lf 95668451377198) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746023) (lf 8855337962174994251806) (lf 131404458746023) (lf 131404458746023)) (node (lf 729111) (lf 1004407182454145074) (lf 729111) (lf 729111)) (node (lf 140753999134952) (lf 1153011673150652452) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10268876933) (lf 7526956208386795044880) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161190) (lf 7527172396562072010796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810637) (lf 7674647250169005228040) (lf 1810637) (lf 1810637)) (node (lf 3162407) (lf 8560090984400371990570) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 7822320286348798918672) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1144009971320455214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 114354578391052) (lf 15638257865) (lf 15638257865)) (node (lf 3211625) (lf 1153055653616320560) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1006706695) (lf 89620801880094) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 8855355973274968883224) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 122604673695752) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1062930883168043028) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113809185431687) (lf 109964249595962) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215841098488869093392) (lf 6420241649148895789096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1630359) (lf 639585914816921608) (lf 1630359) (lf 1630359)) (node (lf 114852675792889672658419772) (lf 8707709969688055742500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671546503) (lf 711647912404434960) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 927836089560449068) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 8707746001783609655338) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 1080943082923098128) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9371900852629469298742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 114354578456588) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 8707800049377184710706) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 878301994438541356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103365704237220) (lf 756691602709479454) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912858284177) (lf 1071979316391034894) (lf 114912858284177) (lf 114912858284177)) (node (lf 1085498367919587536) (lf 7674728321559367811092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854093) (lf 954875282128011340) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852236851) (lf 7822338313941447966760) (lf 7852236851) (lf 7852236851)) (node (lf 761931) (lf 7674512142180183867400) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 1044926379994775590) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118757524684936) (lf 774698304637599760) (lf 118757524684936) (lf 118757524684936)) (node (lf 69823216607263) (lf 7822239238048180518958) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 1062930883167813644) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 1153019369732063280) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241189) (lf 711652312329994264) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 131948912312378) (lf 7181295691) (lf 7181295691)) (node (lf 110016382146554406048989228) (lf 8707529813608332689422) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 774698303698001936) (lf 8707718990081450033212) (lf 774698303698001936) (lf 774698303698001936)))) (node (node (node (lf 110512261177481) (lf 107213927448620) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 7822203200455068467230) (lf 34637770743847) (lf 34637770743847)) (node (lf 1744981) (lf 1062965521542905892) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 765702100364902436) (lf 8523800631) (lf 8523800631))) (node (node (lf 114908697059465) (lf 131954482479200) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950966112276) (lf 7379517379178834346028) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1728715) (lf 7674593206973476683784) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 819734300911386640) (lf 1302559) (lf 1302559)) (node (lf 2097342) (lf 7600977388355065577518) (lf 2097342) (lf 2097342)) (node (lf 16040927463) (lf 846767993437601804) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 1062953972912341040) (lf 3359063) (lf 3359063))) (node (node (lf 57728185999369) (lf 774702707113295896) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 1144024264971386952) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 1071934784022118414) (lf 62129856700463) (lf 62129856700463)) (node (lf 878288798956634136) (lf 8781713156148537688168) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878297595049787416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 7527055291976643887128) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298815690) (lf 954875277631717452) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192090799) (lf 8781496933888400261134) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7379454317793297612932) (lf 95668450836526) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 7822239229252087496734) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771141) (lf 122606687027238) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783987) (lf 9002776810074652622884) (lf 17114783987) (lf 17114783987))) (node (node (lf 114358941237384) (lf 131954482577520) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638441930791) (lf 8855256905078282829868) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056347) (lf 765686707202113544) (lf 2056347) (lf 2056347)) (node (lf 3178765) (lf 846770192460939306) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 8855256889685120040976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 8855364992568851546158) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 846770192460890124) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 1062963868517138480) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 878297595452440606) (lf 1089541) (lf 1089541)) (node (lf 1053936882281627786) (lf 83569326637080) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 116556554829908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 7231889370199221420052) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 25840603766799) (lf 107214597996598) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 918821193724297246) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038938879508502) (lf 116011093688376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 7674647265562168016932) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 684626316519211024) (lf 2080579607) (lf 2080579607)) (node (lf 3825655833) (lf 900814491796176940) (lf 3825655833) (lf 3825655833)) (node (lf 778271) (lf 936823494652919816) (lf 778271) (lf 778271)) (node (lf 3162411) (lf 1062942977796014122) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 918813495263854608) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1144014369366425654) (lf 5302198343) (lf 5302198343)) (node (lf 15638241449) (lf 140746078683148) (lf 15638241449) (lf 15638241449)) (node (lf 3375473) (lf 1098976173398360114) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 8855392002071987912728) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 122605478772748) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991998988336) (lf 6936777493816350752788) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124955787) (lf 131952334995514) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 7600833269868454576168) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385289) (lf 74770548883464) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9003074047650059616292) (lf 2089087) (lf 2089087))) (node (node (lf 1677893641) (lf 6715371526736136437776) (lf 1677893641) (lf 1677893641)) (node (lf 1548461) (lf 9371900847131911159852) (lf 1548461) (lf 1548461)) (node (lf 1892547) (lf 78069083783180) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 9003083058147849257002) (lf 3473719) (lf 3473719))) (node (node (lf 96218610196615) (lf 1143993478646038544) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502109321) (lf 9372026953419035902006) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1062952873400696844) (lf 16040943819) (lf 16040943819)) (node (lf 3383707) (lf 9445795913116475555890) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499207) (lf 918828892922937388) (lf 110510650499207) (lf 110510650499207)) (node (lf 129754989961380) (lf 774706001218994206) (lf 129754989961380) (lf 129754989961380)) (node (lf 132505178546321) (lf 950352990869733412) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846332147) (lf 9003074038853966594068) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398543) (lf 1144026468625399884) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094107669) (lf 9372026945722454507560) (lf 4094107669) (lf 4094107669)) (node (lf 614427) (lf 738665108900970504) (lf 614427) (lf 614427)) (node (lf 70927023841377) (lf 7010564480006927826982) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1269907) (lf 774698307187736592) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 918829986595946542) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 90163174998028) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 127550328602672) (lf 3391821) (lf 3391821))) (node (node (lf 57728185999399) (lf 756688308603781144) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 139646433460282) (lf 15772278987) (lf 15772278987)) (node (lf 132507057627309) (lf 8707601871202370748430) (lf 132507057627309) (lf 132507057627309)) (node (lf 878301992559493136) (lf 8781713131959281877052) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 127554691563656) (lf 783709906368053272) (lf 127554691563656) (lf 127554691563656)) (node (lf 44535523139655) (lf 1080976068271931468) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735727) (lf 6272631656766815633428) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1006739467) (lf 927837191689322542) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904807) (lf 9371765731446508404766) (lf 105015105904807) (lf 105015105904807)) (node (lf 9003002018649834406084) (lf 1004417077522071594) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001717) (lf 846766893926055972) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 918828887084318764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 74770549178376) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 1098971775351783466) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140077751713934) (lf 954842291477364752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 954858786836348974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 1098971775351734284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 1062977062656868400) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 7600959361861928157208) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412365) (lf 1144030862041382996) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 9002776801278559600660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81604190059559036492267526) (lf 107214598307894) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 9371900839435329765406) (lf 26941189365777) (lf 26941189365777)) (node (lf 2023641) (lf 127558314950712) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 846766893926121508) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691175943) (lf 6420178585559972954128) (lf 3691175943) (lf 3691175943)) (node (lf 33539064487979) (lf 918828888426643500) (lf 33539064487979) (lf 33539064487979)) (node (lf 8657838169) (lf 1152996279987929096) (lf 8657838169) (lf 8657838169)) (node (lf 3522863) (lf 7010609518202224869418) (lf 3522863) (lf 3522863))) (node (node (lf 95119098552453) (lf 927820694518611984) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 8855355989767643299894) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 936846584397053964) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506545) (lf 8707709977384637136946) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13356032135) (lf 92369916264488) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 83571205996568) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 14160363532) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107217) (lf 9445534687845413175316) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6420178585566483398790) (lf 139651063988282) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133052920774802) (lf 774711503206318120) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973286937) (lf 6272532570977943535624) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 6567806593440074252326) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84628054252196339615170568) (lf 7822176171160722800656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216705591) (lf 1080958476891324460) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 738671705165299724) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 855781789896425520) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 6715326495137909162008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7969930299079227113608) (lf 112156629106746) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 1062963868517138444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506559) (lf 1153024867290284088) (lf 3506559) (lf 3506559)))) (node (node (node (lf 84122371432581) (lf 954857689941966892) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349391) (lf 7822194193255813709854) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080978823360086160) (lf 950357388916310052) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 747687701855387684) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 116561319559252) (lf 3288473613) (lf 3288473613)) (node (lf 7852204053) (lf 7600842279266732589100) (lf 7852204053) (lf 7852204053)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (node (lf 2105599) (lf 855775192826708006) (lf 2105599) (lf 2105599))) (node (node (lf 12684845205) (lf 6715398548333900709904) (lf 12684845205) (lf 12684845205)) (node (lf 140200551768223) (lf 1080959575597203502) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906676901) (lf 855774093314916364) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 140746078748720) (lf 3457359) (lf 3457359))) (node (node (lf 57727649128485) (lf 774702702684110872) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 8855355999663247949896) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 8781397854696597929998) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 954870333050617872) (lf 9445804926912800079934) (lf 954870333050617872) (lf 954870333050617872))))) (node (node (node (node (lf 1335431) (lf 107212585041944) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 7822239225953552613400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 1144026463994871884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 6936714443421567451156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476787339) (lf 95668451147822) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 1080950779504181278) (lf 131404458746027) (lf 131404458746027)) (node (lf 729171) (lf 127558314950704) (lf 729171) (lf 729171)) (node (lf 17248985305) (lf 1062939679261065252) (lf 17248985305) (lf 17248985305))) (node (node (lf 10268876947) (lf 6715299469142098378768) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 1080958476085575724) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 1044909887320358920) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 7010564482205951082538) (lf 3473695) (lf 3473695))) (node (node (lf 6509764625) (lf 1143993478645497872) (lf 6509764625) (lf 6509764625)) (node (lf 125908377247941) (lf 1144009971320225838) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960214593576) (lf 103358119936012) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3514795) (lf 1099008059235991600) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 107212987695134) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 900803496679899160) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 1144046255204171888) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 882786895388868628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113809185431691) (lf 107214598537270) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695688721) (lf 1080950780309930014) (lf 62125695688721) (lf 62125695688721)) (node (lf 2023647) (lf 1062965524495695952) (lf 2023647) (lf 2023647)) (node (lf 70926889492541) (lf 1062939679261130788) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282175639) (lf 7526983229984559317008) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665770) (lf 7822347323339725979692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 9445588724443871952904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375413) (lf 8707718980185845383210) (lf 3375413) (lf 3375413))) (node (node (lf 8412490009117514285188) (lf 8855391997673941401616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 927841587118587958) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1153019369732063244) (lf 7449976939) (lf 7449976939)) (node (lf 3219847) (lf 8781505960878864318514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 783720904101576748) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 1143997876692549656) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595533) (lf 116008006582286) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347153) (lf 1098959680723943444) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1187857) (lf 1080973874818842696) (lf 1187857) (lf 1187857)) (node (lf 7852204083) (lf 783718702461075496) (lf 7852204083) (lf 7852204083)) (node (lf 1777865) (lf 6051198663690790535176) (lf 1777865) (lf 1777865)) (node (lf 141304358887615) (lf 91263223595046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972861642219094152) (lf 9371702673355143708688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307647519) (lf 7379517380278345973806) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 81367618715660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1062947375842476080) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 7822131139562495524888) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 113256140750906) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 1099008059235991564) (lf 68727060930605) (lf 68727060930605)) (node (lf 878285499884830736) (lf 1099008059235991608) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 110511187370117) (lf 1080958479508570156) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060967) (lf 9371720695450234617886) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728707) (lf 950373881590972452) (lf 1728707) (lf 1728707)) (node (lf 134706416615636) (lf 9445480653445977653284) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5435957257) (lf 116561319788628) (lf 5435957257) (lf 5435957257)) (node (lf 7852040213) (lf 783720901484331052) (lf 7852040213) (lf 7852040213)) (node (lf 1827019) (lf 747672308155727880) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1098969576328593446) (lf 3219847) (lf 3219847))) (node (node (lf 120958896783508) (lf 8855220860888101011472) (lf 120958896783508) (lf 120958896783508)) (node (lf 17181425852) (lf 7600959373956556062766) (lf 17181425852) (lf 17181425852)) (node (lf 7449944167) (lf 1098968476816801804) (lf 7449944167) (lf 7449944167)) (node (lf 3424597) (lf 1062952873400696880) (lf 3424597) (lf 3424597))) (node (node (lf 31339370061833) (lf 7822194189957278826520) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 8855392028460266979400) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 846754799298150414) (lf 1957999) (lf 1957999)) (node (lf 107212048400400) (lf 8781713142954398154832) (lf 107212048400400) (lf 107212048400400))))) (node (node (node (node (lf 1597579) (lf 107212585271320) (lf 1597579) (lf 1597579)) (node (lf 129204361715851) (lf 9371765728147973521432) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532684431) (lf 113258019946574) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 9445471637450629873684) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 909820593553129611) (lf 107214061666350) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384938639) (lf 900806795214782494) (lf 131403384938639) (lf 131403384938639)) (node (lf 974931) (lf 1004417078058942514) (lf 974931) (lf 974931)) (node (lf 140753999134936) (lf 801730897383931940) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14295441557) (lf 7600743184681767469072) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161174) (lf 7600959372857044434988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 8707664918298619166728) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8707664936990316838954) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 900799096754339856) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 918834384642457654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257833) (lf 127550328537100) (lf 15638257833) (lf 15638257833)) (node (lf 3309929) (lf 846774590507515954) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617368583) (lf 107212987924510) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 918817895189413912) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 1004400582565707784) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 1071938082557001748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938927759) (lf 112163272884282) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124826914795126824) (lf 6715389554328785485864) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2023575) (lf 666607512983797768) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672658288700) (lf 9002857874867945439268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282224791) (lf 8855148803294062952464) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 9371873825534146887724) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 8781587002582412951560) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 8781587021274110623786) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 79173159485456) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 1080963973644025910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 129749620293644) (lf 16846266603) (lf 16846266603)) (node (lf 3441021) (lf 8781587025672157134898) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760605869320014209030) (lf 94568939208748) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062952877763674276) (lf 756691605259616286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132505178595473) (lf 950352989795991572) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 8707745989688981749780) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973577) (lf 954875284275494988) (lf 1140973577) (lf 1140973577)) (node (lf 3422855189) (lf 1080956277062631464) (lf 3422855189) (lf 3422855189)) (node (lf 1007709) (lf 8707529810309797806088) (lf 1007709) (lf 1007709)) (node (lf 9445881518900173848766) (lf 1062940778772693030) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 118757524668552) (lf 7379472327789397770256) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819292335) (lf 819750796135940142) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1098959680723648524) (lf 7852630117) (lf 7852630117)) (node (lf 3375433) (lf 103358120001584) (lf 3375433) (lf 3375433))) (node (node (lf 31339370061863) (lf 9371657641756916432920) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302214667) (lf 8322285626) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873101) (lf 8781316789903305113614) (lf 132507057873101) (lf 132507057873101)) (node (lf 774708755769425936) (lf 8781505966376422457404) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 110512261243017) (lf 1144008874291871788) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 783713203023888414) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1062972118612672548) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 6936741473815424745508) (lf 2023667) (lf 2023667))) (node (node (lf 9731948680) (lf 10939760736) (lf 9731948680) (lf 9731948680)) (node (lf 11363716799950965997588) (lf 7527091331768779194412) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 9445588740936546369574) (lf 3547567) (lf 3547567))) (node (node (lf 4228112399) (lf 7527091316375616405520) (lf 4228112399) (lf 4228112399)) (node (lf 2097340) (lf 7822338317239982850094) (lf 2097340) (lf 2097340)) (node (lf 15638257831) (lf 1062940778772611084) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 1098982770468175920) (lf 3424599) (lf 3424599))) (node (node (lf 89462576903014139050622984) (lf 9371720692151699734552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 130306960662733) (lf 1144024264971616328) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438094895) (lf 8781451897892126474254) (lf 69826438094895) (lf 69826438094895)) (node (lf 878294296514854936) (lf 9445831973799331790956) (lf 878294296514854936) (lf 878294296514854936)))))) (node (node (node (node (node (lf 1106053) (lf 878301993096364056) (lf 1106053) (lf 1106053)) (node (lf 92919873962120) (lf 7822203197156533583896) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472097464516) (lf 8855392030659290234956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 8781505941087655018510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793767399558) (lf 107214061125678) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 819742000042917918) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 122606955397162) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 9445498667844487168036) (lf 16577880247) (lf 16577880247))) (node (node (lf 13959831688) (lf 1144046259834699888) (lf 13959831688) (lf 13959831688)) (node (lf 34638307680295) (lf 819749698503360556) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956932425629850) (lf 7010528434717234380808) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 855777391849898026) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 819734305340571664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 927837189072076846) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 855777391849848844) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 1071971067906097200) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 1080947480969297944) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 1144030862041153620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 8560054943508725055508) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 918841538581725238) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664260750) (lf 954849988864278558) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777875) (lf 122608163455032) (lf 1777875) (lf 1777875)) (node (lf 8523849851) (lf 8707664933691781955620) (lf 8523849851) (lf 8523849851))) (node (node (lf 3691192343) (lf 9371630615761105649680) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 9371846803936382615596) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 1044909887320424456) (lf 1827023) (lf 1827023)) (node (lf 3195179) (lf 1071950177184972842) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 8855355968876922372112) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8855337975369133785142) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 97860293378060) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408241) (lf 1153019369732112434) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208351879) (lf 878297596123529256) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 954846692208443416) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395921) (lf 116009482878988) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991730552880) (lf 7674647256766074994708) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96217938911367) (lf 131954482479162) (lf 96217938911367) (lf 96217938911367)) (node (lf 100067571941522) (lf 7822194198753371848744) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385241) (lf 846751500762972168) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634747998) (lf 9445795905419894161444) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3825410069) (lf 756683906128085008) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1080958476085887020) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 846754799297871884) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 9445831937515448074282) (lf 3506487) (lf 3506487))) (node (node (lf 100616656707719) (lf 6198817661073102192664) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 1144014369366966326) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1153024867290284044) (lf 16040943787) (lf 16040943787)) (node (lf 3408255) (lf 9445831941913494585394) (lf 3408255) (lf 3408255)))) (node (node (node (lf 92919001325703) (lf 918841537910636588) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118984) (lf 1004396186398179364) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443662515) (lf 9445795896623801139220) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 954876383787122766) (lf 1140957193) (lf 1140957193)) (node (lf 7852236857) (lf 1144006672785571880) (lf 7852236857) (lf 7852236857)) (node (lf 1007643) (lf 6567779555349635563528) (lf 1007643) (lf 1007643)) (node (lf 70927023743073) (lf 8707664934791293583398) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1269899) (lf 8855211853688846254096) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 927837185984905262) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 801730896981164044) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 129749620293680) (lf 3359055) (lf 3359055))) (node (node (lf 57727112241161) (lf 9371702677753190219800) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 7600977402648716738632) (lf 13893197963) (lf 13893197963)) (node (lf 130307497500845) (lf 9002749776382260445198) (lf 130307497500845) (lf 130307497500845)) (node (lf 107212047859728) (lf 9003074060844199149628) (lf 107212047859728) (lf 107212047859728))))) (node (node (node (node (lf 1597573) (lf 918841536568459288) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371729699350954491928) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 112158508318796) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191861423) (lf 738671705970737172) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 2885787659) (lf 927848737299611694) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 918821190502924318) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 1153044111562899498) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 855774093315014692) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013756563) (lf 6198790635077291409424) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 927836086473277484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 846751500763267080) (lf 8389402717) (lf 8389402717)) (node (lf 3522841) (lf 1153014971685535786) (lf 3522841) (lf 3522841))) (node (node (lf 2080579601) (lf 79171280125968) (lf 2080579601) (lf 2080579601)) (node (lf 117111747322053) (lf 9371900848231422787630) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040680) (lf 1153014971685486604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440993) (lf 1071984262045827120) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 918841536971112478) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 7822320290746845429784) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 131949717749856) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 9445498659048394145812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723237347941498886) (lf 1080963977066709046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 1080950779504492574) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777815) (lf 129756532932664) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 855774093315080228) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 6715326490739862650896) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 8855355984270085161004) (lf 34638576115755) (lf 34638576115755)) (node (lf 8657838161) (lf 7674692286165279014920) (lf 8657838161) (lf 8657838161)) (node (lf 3178801) (lf 8707709972986590625834) (lf 3178801) (lf 3178801))) (node (node (lf 125905692598437) (lf 8855364976076177129488) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 918834387863830582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 1044932977064558604) (lf 15638012073) (lf 15638012073)) (node (lf 3252619) (lf 9002857882564526833714) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 107213658783784) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1143997876692320280) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 14965669900) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 846758097833099284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600770206283894702214) (lf 918844288233209928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094107699) (lf 9371720700947792756776) (lf 4094107699) (lf 4094107699)) (node (lf 14564368585) (lf 639585917098639368) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 6936741474914936373286) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84122774184073) (lf 756683908678221840) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576082975) (lf 9372026947921477763116) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990851) (lf 765693303332175884) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 882803388063301680) (lf 3440955) (lf 3440955))) (node (node (lf 8486322021408760414342) (lf 711652307900809240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 1080976068271767610) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1062977062656868364) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 1062953972912341048) (lf 3539327) (lf 3539327)))) (node (node (node (lf 92918464454789) (lf 954870334929666092) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060971) (lf 774706003769131038) (lf 61026184060971) (lf 61026184060971)) (node (lf 1080978823225868432) (lf 1004400584444756004) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566549) (lf 7674593222366639472676) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957261) (lf 1080980469741125716) (lf 5435957261) (lf 5435957261)) (node (lf 4093943829) (lf 7822203208151649861676) (lf 4093943829) (lf 4093943829)) (node (lf 1810635) (lf 8707601867903835865096) (lf 1810635) (lf 1810635)) (node (lf 17249067249) (lf 936839987327336486) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832607381) (lf 783705503892357136) (lf 14832607381) (lf 14832607381)) (node (lf 1144019320927797406) (lf 95665833590830) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16443547845) (lf 936838887815544844) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 855787287454646320) (lf 3539279) (lf 3539279))) (node (node (lf 31338833158153) (lf 7379472332187444281368) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710789) (lf 7822347338732888768584) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218401956012) (lf 6936741461720796839950) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 89619862126608) (lf 8707800059272789360708) (lf 89619862126608) (lf 89619862126608))))) (node (node (node (node (lf 1597575) (lf 1080953530968047640) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 819738701508034584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 8855392031758801862734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 7674584206371291693076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 107214061436974) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 86869740568606) (lf 131403384971407) (lf 131403384971407)) (node (lf 729159) (lf 140752454680624) (lf 729159) (lf 729159)) (node (lf 16443580633) (lf 1071946878650023972) (lf 16443580633) (lf 16443580633))) (node (node (lf 117108257235091) (lf 684626312090026000) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 94566321963052) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 1062924286098276360) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 7231925411090868355114) (lf 3490079) (lf 3490079))) (node (node (lf 158331687862288) (lf 7527172381168909221904) (lf 158331687862288) (lf 158331687862288)) (node (lf 117111747289221) (lf 1080959576402952238) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145191) (lf 104457765781516) (lf 16175145191) (lf 16175145191)) (node (lf 3228003) (lf 1153051255569743920) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221798021) (lf 1080953531370700830) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 7822338305145354944536) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1004384089891045384) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695729) (lf 936830091722620948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365063) (lf 1144014371850010678) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695672361) (lf 9372026940224896368670) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826967) (lf 1071979320820219984) (lf 1826967) (lf 1826967)) (node (lf 68727329366077) (lf 1098968476816965668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671546515) (lf 7600770206279531741200) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 927836087681400876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 8781505956480817807402) (lf 3391797) (lf 3391797))) (node (node (lf 1026913085091496068) (lf 954842294161932304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 954863183003811894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 103358120001548) (lf 7315742763) (lf 7315742763)) (node (lf 3375485) (lf 9445588747533616136242) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40134926082057) (lf 878297596391964716) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884139) (lf 6346436652957855711262) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858316945) (lf 122605076348942) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107210014928) (lf 1153002877057695764) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 109964250021960) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094058533) (lf 9371729708147047514152) (lf 4094058533) (lf 4094058533)) (node (lf 14564270233) (lf 6272559592575707807752) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 846767993437683750) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118757524684948) (lf 6420241635954756255760) (lf 118757524684948) (lf 118757524684948)) (node (lf 69823216672815) (lf 7527091332868290822190) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 882786895388639244) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1071954575231434800) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 711652310450946072) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 116554675683386) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1153051255569743884) (lf 62129722466349) (lf 62129722466349)) (node (lf 734173610343907344) (lf 1153051255569743928) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 92919001391241) (lf 1080971124496269356) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637904994319) (lf 7379481342685233922078) (lf 34637904994319) (lf 34637904994319)) (node (lf 1990867) (lf 1004417077119418404) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 765702099828031524) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 1144030866671910996) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363464596172407341076) (lf 9371729710346070769708) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 2056415) (lf 747672308692598792) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 1153012772662345766) (lf 3227907) (lf 3227907))) (node (node (lf 14765490330) (lf 783705508321542160) (lf 14765490330) (lf 14765490330)) (node (lf 17181425852) (lf 900815589428756526) (lf 17181425852) (lf 17181425852)) (node (lf 7047274535) (lf 1153011673150554124) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 1071960072789655600) (lf 3490133) (lf 3490133))) (node (node (lf 57728186064937) (lf 774702705234247704) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 1080973869248675912) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 936826793187737614) (lf 69826572574799) (lf 69826572574799)) (node (lf 1144021517400522768) (lf 9003074071839315427408) (lf 1144021517400522768) (lf 1144021517400522768))))) (node (node (node (node (lf 1335443) (lf 1144021517937393688) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 900803493190123544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 1144027563506270286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 765693303735009300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 1144009973803499566) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458745999) (lf 7822338308443889827870) (lf 131404458745999) (lf 131404458745999)) (node (lf 974919) (lf 1062972119552196658) (lf 974919) (lf 974919)) (node (lf 135256306680024) (lf 6936777502612443775012) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14295408773) (lf 7822104113566684741648) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 7822320301741961707564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 9002812823478508863496) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 8781451913285289263146) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 100062001053750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145189) (lf 129749620228108) (lf 16175145189) (lf 16175145189)) (node (lf 3178861) (lf 855781789896474674) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 9371864807339775852568) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395977) (lf 122604673761288) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926083956785) (lf 1098959680723877908) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 113810124972175) (lf 113262784528442) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914795094032) (lf 774711498777133096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002143725928598) (lf 738665108095467528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792889672121417788) (lf 8707718976887310499876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 711647914283483152) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 954857685445673004) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 9002947931467330224136) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 9003056036550084984874) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 1143993478645809168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 100063880413238) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 134148203675660) (lf 15906726091) (lf 15906726091)) (node (lf 3506557) (lf 9002947954557074407474) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605869320014209028) (lf 107213926907948) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129753983303844) (lf 9371702681051725103134) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178579145) (lf 1004410478975811604) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731804368) (lf 8707800032884510294036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175854089) (lf 112163273048140) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852154917) (lf 92367299018792) (lf 7852154917) (lf 7852154917)) (node (lf 761883) (lf 9002677715489687502856) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 1071947978161651750) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 7527046280379342618640) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1153002877057400844) (lf 7315693637) (lf 7315693637)) (node (lf 3408201) (lf 104457765847088) (lf 3408201) (lf 3408201))) (node (node (lf 26940786663433) (lf 6346436649659320827928) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 139646433230906) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 738668407435853838) (lf 130307900154029) (lf 130307900154029)) (node (lf 774698305241579536) (lf 9002866895261339729980) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 6198790635083801870468) (lf 1144021519279570988) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 8855220868584682405918) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632900) (lf 1098994318561935396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089207) (lf 7010528450110397169700) (lf 2089207) (lf 2089207))) (node (node (lf 114358941237384) (lf 13087244384) (lf 114358941237384) (lf 114358941237384)) (node (lf 1499191) (lf 7600878308063751618604) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 9445480638052814864392) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 9445831935316424818726) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 7600878292670588829712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 918829987938271278) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 93461709930508) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 936856480001851440) (lf 3490135) (lf 3490135))) (node (node (lf 92919941079177) (lf 6715398552731947221016) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 7822347340931912024140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 936826793187803150) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 774708756306296856))))) (node (node (node (node (node (lf 1138821) (lf 89620398686232) (lf 1138821) (lf 1138821)) (node (lf 127554691580068) (lf 783709904489005080) (lf 127554691580068) (lf 127554691580068)) (node (lf 1062970472298815684) (lf 954875279510765644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192058031) (lf 8707800029585975410702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7379454317793767399556) (lf 900815593925050414) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 91277957943850287122137102) (lf 8855256897381701435422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206549) (lf 950357389318963242) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783975) (lf 801730896981262372) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 139648916504700) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9371765739143089799212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 7674611221371986198536) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 882798990016774186) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552459918) (lf 9371765723749927010320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 954858784957300782) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 882798990016725004) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 1098992666072973360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 878301993499017246) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 83571205685272) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1080980467123880020) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8707628896098669903892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863553039) (lf 927848737836482614) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664227982) (lf 8855392005370522796062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827033) (lf 122608297689144) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 9002812838871671652388) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 6198817656675055681552) (lf 3691175955) (lf 3691175955)) (node (lf 3825541145) (lf 7600977387255553949740) (lf 3825541145) (lf 3825541145)) (node (lf 2089183) (lf 1062924286098341896) (lf 2089183) (lf 2089183)) (node (lf 3309867) (lf 1098971775351849002) (lf 3309867) (lf 3309867))) (node (node (lf 3020234789) (lf 918813497142902800) (lf 3020234789) (lf 3020234789)) (node (lf 15503794375) (lf 7822338321638029361206) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 846774590507466764) (lf 16175145161) (lf 16175145161)) (node (lf 3457393) (lf 7010609522600271380530) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 9371900836136794882072) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843418129) (lf 122606552645644) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279994892218925104) (lf 8707664924895688933396) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 10939760698) (lf 113810124955783) (lf 113810124955783)) (node (lf 133053122240674) (lf 774711501327269928) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288969) (lf 936823494652559368) (lf 6510288969) (lf 6510288969)) (node (lf 115457138711704186634616894) (lf 9445804912619148918820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31337759285257) (lf 7527028265980833103888) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148527) (lf 94566322274348) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 936826793187459084) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 97860293378096) (lf 3522871) (lf 3522871))) (node (node (lf 6715398561535624495238) (lf 6346391613663047041048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035209) (lf 1144024264971190330) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 936853181466918924) (lf 16846250155) (lf 16846250155)) (node (lf 3441023) (lf 1062952873400696888) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110511187370119) (lf 927836092177694764) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349415) (lf 7527046288075924013086) (lf 26941189349415) (lf 26941189349415)) (node (lf 941365585509941392) (lf 116009482977316) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 747687701318516772) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 113262784675918) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825508373) (lf 6715398563727063498796) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608356753915930) (lf 738665109437841416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889525345) (lf 8781451911086266007590) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10671579283) (lf 774698309066784784) (lf 10671579283) (lf 10671579283)) (node (lf 105015642808479) (lf 954858784151781422) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443613413) (lf 90163711868940) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 130849266139184) (lf 3408207) (lf 3408207))) (node (node (lf 31339370061861) (lf 6420241640352802766872) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772246155) (lf 7822338331533634011208) (lf 15772246155) (lf 15772246155)) (node (lf 1080994218402152652) (lf 6936723447322287325198) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 927848735286345744) (lf 9445795918614033694780) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1138823) (lf 927848735823216664) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 819738698957897752) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806735) (lf 1144026463994642508) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 6567779561946705330196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2885804043) (lf 954858789453594670) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 954849988058759198) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 122607492284464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001705) (lf 936838887815643172) (lf 17249001705) (lf 17249001705))) (node (node (lf 1220629) (lf 6346364587667236257808) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 954857684640153644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820749) (lf 855758700152225800) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 801734195918815274) (lf 3359007) (lf 3359007))) (node (node (lf 6509813785) (lf 1080943082922786832) (lf 6509813785) (lf 6509813785)) (node (lf 112713432342661) (lf 1080959575597514798) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807456308923179341512744) (lf 97859890708492) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473761) (lf 1099005860212703280) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 900803494800850968) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 1144046255204073568) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913457) (lf 801722100888240148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87420906365067) (lf 1080971125167358006) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 86869740879902) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023635) (lf 129757338239032) (lf 2023635) (lf 2023635)) (node (lf 139654823035114) (lf 936838887815708708) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10671562903) (lf 711647909854298128) (lf 10671562903) (lf 10671562903)) (node (lf 32439015923739) (lf 918828890305691692) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537232) (lf 8707709954294892953608) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211569) (lf 9002857878166480322602) (lf 3211569) (lf 3211569))) (node (node (lf 774711505958748292) (lf 927820696397660176) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 927841585239539766) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1062947375842476044) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3449251) (lf 9445579740334361378866) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 92369916493864) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 1080947481775046680) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 14965735436) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 936830091722686484) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7600842263877932630150) (lf 954873085252239432) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 783718698031890472) (lf 3825623077) (lf 3825623077)) (node (lf 1777877) (lf 7010402333927667777544) (lf 1777877) (lf 1777877)) (node (lf 141304358985975) (lf 9445498668943998795814) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 119307280490633) (lf 8855193839290336739344) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705583) (lf 1144008871808827436) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990819) (lf 81367081844748) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 936846584397054000) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707295297670) (lf 7379409281792660979736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 112158508154938) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 1099005860212703244) (lf 68726792478765) (lf 68726792478765)) (node (lf 13087014947) (lf 1098992666072973368) (lf 13087014947) (lf 13087014947)))) (node (node (node (lf 110510650499205) (lf 94568939520044) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637904994343) (lf 8855211861385427648542) (lf 34637904994343) (lf 34637904994343)) (node (lf 696403) (lf 116009483042852) (lf 696403) (lf 696403)) (node (lf 16443662549) (lf 8560036937906308562980) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398541) (lf 1080980471888609364) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236837) (lf 783720899605282860) (lf 7852236837) (lf 7852236837)) (node (lf 2056413) (lf 9445471630853560107016) (lf 2056413) (lf 2056413)) (node (lf 2105585) (lf 1044926379994841126) (lf 2105585) (lf 2105585))) (node (node (lf 12617728148) (lf 7822203192758487072784) (lf 12617728148) (lf 12617728148)) (node (lf 17248542909) (lf 1144009971319914542) (lf 17248542909) (lf 17248542909)) (node (lf 16443547813) (lf 1062939679260966924) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 936852081955274800) (lf 3375445) (lf 3375445))) (node (node (lf 57728185999397) (lf 7527046284777389129752) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 927851480844189768) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 7674611224670521081870) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 107212048171024) (lf 8707908152260916215888) (lf 107212048171024) (lf 107212048171024))))) (node (node (node (node (lf 1204363) (lf 1080971123154092056) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 8855256894083166552088) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644899552838074382) (lf 954876379022393422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773255855) (lf 8707601874500905631764) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11476885643) (lf 1080971124630487086) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1144001175226892318) (lf 105015105872015) (lf 105015105872015)) (node (lf 974937) (lf 116010422566962) (lf 974937) (lf 974937)) (node (lf 1153056760913527000) (lf 1098968476816900132) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14295408787) (lf 7379382255796850196496) (lf 14295408787) (lf 14295408787)) (node (lf 855784546461073558) (lf 1144008871808286764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810645) (lf 1152996279987863560) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 7674647268860702900266) (lf 3244321) (lf 3244321))) (node (node (lf 319523) (lf 7600959357463881646096) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 9372026949020989390894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 107756703318028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178857) (lf 1099009158747635760) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 1080971123556745246) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 918817893310365720) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 1004392885984198664) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186161) (lf 1044916484390125588) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 96216999387271) (lf 1144021519950659638) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695639569) (lf 1144001175227432990) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023623) (lf 1099008066416705644) (lf 2023623) (lf 2023623)) (node (lf 114852675792889672658419804) (lf 1153011673150717988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 7822131135164449013776) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 8855364991469339918380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9002866885365735079978) (lf 3424565) (lf 3424565))) (node (node (lf 1026915284114751620) (lf 9371900831738748370960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 8855392018564662329398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 107756703383564) (lf 7449960491) (lf 7449960491)) (node (lf 3391869) (lf 8707746006181656166450) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79790579942186610048679940) (lf 819749701120606252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884133) (lf 6420223629252828135454) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595529) (lf 1004417075643023374) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731837160) (lf 9002857866071852417044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973581) (lf 1144024269602144328) (lf 1140973581) (lf 1140973581)) (node (lf 4094058517) (lf 1144006672785031208) (lf 4094058517) (lf 4094058517)) (node (lf 1777817) (lf 666607514862911496) (lf 1777817) (lf 1777817)) (node (lf 9445881521099733975230) (lf 936839987327270950) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972861642219094152) (lf 6715389541134645952528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672799) (lf 7600878309163263246382) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 1044916484389896204) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 1098976173398310960) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 8855148807692109463576) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1144030862041055290) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1153055653616320524) (lf 68726792233005) (lf 68726792233005)) (node (lf 878288798419763216) (lf 1153055653616320568) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 110511187435657) (lf 94568939749420) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123601455) (lf 7527055295275178770462) (lf 61027123601455) (lf 61027123601455)) (node (lf 1728659) (lf 1044957720103157796) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 6567806592340562624548) (lf 8523800691) (lf 8523800691))) (node (node (lf 5436219409) (lf 131952334995552) (lf 5436219409) (lf 5436219409)) (node (lf 11363716799950966112292) (lf 819749694074175532) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1826971) (lf 7010510420318724866056) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 8707709970787567370278) (lf 3252619) (lf 3252619))) (node (node (lf 14765490324) (lf 9371729694952907980816) (lf 14765490324) (lf 14765490324)) (node (lf 17181425852) (lf 8855337970971087274030) (lf 17181425852) (lf 17181425852)) (node (lf 7449927719) (lf 91262686642188) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 1098981670956531760) (lf 3539285) (lf 3539285))) (node (node (lf 57727649128457) (lf 8855211858086892765208) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 109959485063240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 1062927584633159694) (lf 69826572574767) (lf 69826572574767)) (node (lf 734173610880778264) (lf 9445795929609149972560) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 1597587) (lf 774708756708950046) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 918817891968040984) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8191291231262545068174) (lf 1144027563506499662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 6567806583544469602324) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9887797121270128132100) (lf 1144021519413788718) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855780147877691534) (lf 918821191845249054) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 581655) (lf 1098994319501459506) (lf 581655) (lf 581655)) (node (lf 140753999036632) (lf 7010564478907416199204) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 954846693886673028) (lf 684626314640162832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 900814489917128748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778319) (lf 9445534681248343408648) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 9002812842170206535722) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 900799098633388048) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1080963973643714614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 130849266073612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309933) (lf 936846584397103154) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10134560903) (lf 774711505823563816) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 8855364980474223640600) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 950373879711924232) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991999184976) (lf 1153002877057630228) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 113811198713999) (lf 10939531322) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 7379472340983537303592) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 74770012012552) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 9002947946860493013028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6715326495144419672198) (lf 9371657637358869921808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 68723570860077) (lf 8855392013067104190508) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 9445669789237164769288) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 9003074050948594499626) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 1080943083728535568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 1144014369366736950) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 140746078748684) (lf 15906726059) (lf 15906726059)) (node (lf 3539325) (lf 8707908135768241799218) (lf 3539325) (lf 3539325)))) (node (node (node (lf 84122371432583) (lf 900814494413422636) (lf 84122371432583) (lf 84122371432583)) (node (lf 129754989961386) (lf 6420241643651337650206) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912724066449) (lf 1044957719029415956) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011597586640) (lf 9002947938064399990804) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3288473615) (lf 1080976073842098252) (lf 3288473615) (lf 3288473615)) (node (lf 7852154901) (lf 1144006672785342504) (lf 7852154901) (lf 7852154901)) (node (lf 680011) (lf 6125057697579801018376) (lf 680011) (lf 680011)) (node (lf 2105473) (lf 1153012772662280230) (lf 2105473) (lf 2105473))) (node (node (lf 3959676955) (lf 7600833256674315042832) (lf 3959676955) (lf 3959676955)) (node (lf 17114325175) (lf 819750798014988334) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 747687700647411724) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 107756703383600) (lf 3424585) (lf 3424585))) (node (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 131949717749818) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 6567779558648170446862) (lf 132507057823949) (lf 132507057823949)) (node (lf 878296495001272336) (lf 8707800054874742849596) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 7379382255801213173892) (lf 819750800632234030) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637770743823) (lf 783713204902936606) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762089264516544363790356) (lf 1099000915631702052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023655) (lf 7674611236765148987428) (lf 2023655) (lf 2023655))) (node (node (lf 114358941237384) (lf 139648916504672) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638441930803) (lf 7822239236948668891180) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056395) (lf 765686706665242632) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 801734195516145706) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 7822239221555506102288) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 801734195516096524) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 1062957271447273520) (lf 3359067) (lf 3359067))) (node (node (lf 128104447402149) (lf 783709901938868248) (lf 128104447402149) (lf 128104447402149)) (node (lf 990906280989769924) (lf 927853679867445324) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735787) (lf 1071934784022183950) (lf 140203907735787) (lf 140203907735787)) (lf 878296495538143256))))))
set_option maxRecDepth 524288 in
private def p29605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240d68227057634d40cd82df05e2346469682c504a2095c67c8d071a7203fc04683f50dee084a014ccc7035a089c01b856b0422341c68885651a6e34e431a80ff0aaa0aec69a8029011a0fd482085d8835b00dc688819d036215ac69c855d035d00de0ce80371a46121468c87031a7a0bac10a40379a4606b468c819d006e34e412b85b2806f06b468c85b11a0e089c0cd819d0b6a156c6968cc7011a06f469e82eb19b204241628cf904261c8c39286f10de61cb438d8036837b16c46838227035a3464663808d0b6a07440cd8d11033a19941638cf904261c8c378872d037a413a0d6cd2305a634f41688cd90336089c2d881b71a0e0cac6968cc7011a095c69c85b5065a34c40d581ad1a22067461f8c41204a18dc0ff8d370aae18d42ec879d0de21c8c109826504d609b46688d3b008a16048048313062a0f343398c3f1882151c37c865f0da6188c349841b09791be62a3835f0c3518de68385b5205e084c39186f10e5a413a2d8c2511a5a156c8328d188ab716c4084855a8b63067482c419b833a06640cd8d071a32348c2d882510b6734b417182e519b233c469e45b1833634640cc90511a0d085666c80310212418a108c09f035e084469e41b79a2206740db8215044e419c0d8455d848e331a10ac1b7033a08542b581b1036a095c0188d2d0ab7414c66c4215836e0aec69a819d1a72027c69e80ff035e08446838215036a008c663808d07ea40ea10ac1b7013e34f40d782111a0e03fc69c855b057634d468885651a6e18d4663808d07ea257410a42bb833a00d42b881b4835f027c69e819d035e00c43cb8cd881ff027c69e8d391a2206742d885b30b6a34ec68382111a1e06bc69a80070442331c200829507ea03fa108c19d04a234b416c82f11a323364018810920c206d204fcd39033a15bc0d881b50012008c01a8031198e34d466c8211013e16d468382511a5a0b5c3ca8d18842318dc69c409f9a7215741fa85d90f3e1be4383809f011a415468341b79a2207448268d19036e348c16682d320b612146968d3d1a0e089c12b82111a721c8c378872d057618de31b8d108b1b163438c5067998e15ac1238d38836f413468c81b7044e348c242c19d05a20b4c66c84851a7906de8268d191a2206748328d07205e07fc6918d37059a0b441698d2d19b234f4018856f036e095c6638d39011a155c31a85b5042a1c8c378879d0bb240961f483f5204a34d2832cd2320b7067416682d105a634b466c8d3d04a21216018856f036d0f362428489097a0f342bfc383008e106c2bf83aca09b06748268cd90062042482d9063836e418629c82caa0bf179c69fc5bb0b7a141231bc6350c6e34dc3488d3e842308446884cf99a0e33e4688505ba0b6341c113904d19b20424688819d0f2a0b1469e8d2305ca34b412b8cc71a7202342da82150e461c9437886f30e5a1c6c01b8cf9a05e09a41888d30806f04240ce82cb0cd21534162803103a2344401b81bd83fe34dc31a82ba806f0bf461f8c4119f206f401b803b0042334404a809120bb05b4282505ba09a3364084819d04a234b482cc7951a7a0b9469147b18e321ec43965057827a0c7a826d04d1a0e414482ac2511a5a414e1718d22a0a3067482885370a720b2c00b8222a0a306740db800700120b2c2a382228f2f0bac691458d8de21e5c2c6504da09a348c113820d03a2344417182eb1a5a34f412b8cc71a7202342da82150e461bc439687970f3a413c0ff8d370aae18d42ec83e907ea34d482383af0a61413e0e88d11205e08243488d3f0c6e0aea826cd2305d61c0c69e4211998e023411682108e070674381504b833a001c0db5049833a06da2f8c19d0be1411e1c080350ae20e6a822c381006a15c41ce5043833a15940d84407801e0882200c40709da1002820c09f0f3e1e1c383503f899a40f628b848ea077085437bc7230de21bda81cc19d035d343e0ce80350ae206ca67bc5c90132088a678c1090f2b199416547038ade19941658009036d1bde381809e8a671bdc3ca853292bb176439187b10f3917c616282c7001214e40db40ff998e334407f80d912b917b62f685370be11c3e3e1870e932f265c67b8cf1087e10a44d649979a1e33c44ce842d132d343e6878beb085e2fc2687c44708762f92682c1a319ff058c1654cf7889a110421a8c0099e326844d284331329332e6658cf119fe09bc6824ccb999633dc1348cf2999709e41338d0e84ff129c25281650132141213ac27f04ea34141358cce84eb09d41348cca84ff343c666827f19fd40de25384a5012240d604a8504a067024c2df8224a063279c0888aeca05f33e468882671a0d40b605a902a99d7077c0e98ceaa05705840c150138a4a404a814c5c70441409e7a7826b1e2d12a60b4802087a70e9c1d481ce879b0f4c25483cca04b0e04244856d073d408e0ce8571036d40862e185c10a09407e0b181650041407626a81588b271e2c2c8c7b90ee114c62c985310b21406e0b4809aa0331ee43c55017977617445de50158a4a0e941ee8451083d404e1d28422a02319a4165500f99e6342c0f18d128c431714112461f8c4214fc30f500d89ae05620adc7150f261f2a0a8c15b095a0542805c0970445402614d81cea00f0494088814aa00b12dc255807b079d400e0b08184a003152c29b8fff806206da7fec1090591) (q (ReplayFast.packedGroup 6 0x56455d811b00be3ff456281cd159619b47eb8efd06023f1255ecac720ea277455e819312812af6563907513ba13248288acd02c234ec55d86790a5241a4290851b20a61a6c25684cf09a640ac8018ac5157e2af405e83450a121aa456186c7086241aa829cac720ea2774264852920d2146c1e69051159a148425d906f20561f0405e87c315861e24565850d0a5e10dc2189052a0eb058469d8abb20d2146c41f84d7025e1a6c0aa867b02362af47fe8ac505822b2c3368fc48847116c21150738d021a6a838c5210cf21b1c1a58abca0df414456685210cea1a0455d8abd0d520d2c363506d8a520d74385803d03111c2e294835d1a761c2c0b38020a0d733c42975069958e414456686e31595419e18587418f5e1d02832c67f0cf6154a831c117004141863368ac4a0a3146c33e86eb0d3612b426b89dd158e4164828505b8c12107282cc52706ca1b5c2818184a0ab149c1b29002a0a72b242d38abea0a3063c52a504f8d5a1aac2a9504d817a107a247c4710a2a123a820c471091d122e1c6848aa077146422a83dd07fd40be2af85e8a05b0f54202479188e2122a043c7930f2102160428005010d17fe2ce85fea04f043c08d8ac508de130424050258c2218542a950218dd60dda3dbc6eb06ca0dd228dc7b7159a146c80cc6eb06f53ffe26b81548f6f1edc5654f9d8bee1b22420c32306151ede3358abd10822b1456386e30d5214443db8d3d867a1aea69dc52906ba04ec0c24d3780be34c6035901e8f6f19ac55e8841158a2b1c37184c10a2211bc35485210a361edc3de87b90f261e2c3e287750a5e120423e810f1a622954391818f1576277469ac4d70e5934c6213852902c205cc2768519158211141c4842b12822afc56180bd074a107a420c517099e11c428d883f10822b1c69889dd0e4a046c0b2816302aa12340a88131005e0082698c517031e2954696c16102e9348e09c902c9a3305a405781828e8f1d543a34d0789a6169c34f4cff8b7e0882678c78915731f0c3e047b18b4e197a392c11b02e51c8e290867906ae1b1a28dc725158a2b2c338866f099e0ce433587230a5212d429384b30a36149452a8ac7159a2b0c28686e30d4a1aec3db87b50f721f0c3e28749157a057c1a88cf1066a1b2455d82bf0bf60c6c1ad8ab88e471ec452a85230e4a2b1428b8acb0ce219bc26783390cd620fc4208abd158e1a9c0af850d19e22aec3918acd0dc60d4435d87b70f6a1ee43e187110f161f143bf86c90d8e17cc2508497093605f429784e70142103c21383d508422b0a391c6810cde133c375835f0d3e1b5c36d85790a061c8a678c50d02be1a9c41f884105820d2419a87490f861ed435d86df0dc61b9c5668ac90cfa17fc34f47b18e4a2b1428b866f0cd620fc0b08cf1097604bc09a813b13ba0b2455d8323157a2b1c16087b119fe2b341a58f9c99ff0b04565866f107e210437586db0e46181430a8ac915721b9c67cc3471f6933c63359003158e1ec61a28acb06721474286835d06ca2af455d8acd0d4e1b8c33c87b10d7533a608c8113004133661d283d099a31ee43db47258e4a2b2c55e83390cd6336426b89dd158e063c52a816119a11c965658abd0d4e144423783390cd614a42938a55158e2b3439284c10dc6277435d81110f7625742404cd995962af419c866b158e336452a8725031e277266ccac709821a9c288846f02c233444ee812f200605541b2810f159a120437187738ee61aec3d787ba99a31304353851108de044424087750f261ce43de86bb0dc62b341b2818502762aec1918cc785820be23b8c3bb0ebb1dc43dc875c98830b0419a4c3f89ae1e5a4aec7af0ee51ec6363879f8f6e1e763dc87c48f2f04bc0aa472fa0321eda2ffc67d0a4e16542a986ad0bfe1b52392c33909ae19ac55e872f159a19f4392472f8d4e1304237850d0a460d4437186bb0f6e1ef43dc87930f8a1dd436384810cf2043c55d872d82660552392cabd0d4e057c260847908de0ce428685230cd620fc29386eb0d3e158433985470d56199436b834506be0d8c55d8ab9043e04a416083350e961d243a787b90f861e4c388876f0f6a1e140be847d0d761afc2738191015214b41f689411586409c22a8ac08e4711c433890210aa51c563c987148e3704cc344831a8e331a9435d470d899e1a6a385c16903091c1e266851709191c1628a838d0919160e2e2861a890b067c2c18484883719fc20d46fb8a8e152c67f46f98a9614fc02081ca8def1e4c38545d98bb234640118ce9059e348a349c57b0d251bce2b385ee8de3025c28244078b02171420381ce8d43068c08482cb0d33151c2f44693808a073a31bc13320191766691802319d20b9c1748cd91a7a16de0d18cf0842716dc141808f042516d608482c583460b122d9c51702e916c60d186650591157629c85470bdd156e1d480208aab133425e44858096073220dc58309790f3634c84ab0d410e7e3d98704862b0a3402282210a7e073a10ac56b0bd108463d882bc837b06747ff41b78df61c320dac19d0aca06d20d8c56b035f06740da41ad87020e7a0cdc04b097903fe2bc85ae813f01140e5408d8e0a1ecc39740378ade00a60ce81b0804706740cd81b7006e06b41138029036a00240118d3d013e1e5412982571a32341c1958d2c804700dc0ce8029036a00c466c8cc70046) (ReplayFast.packedGroup 6 0x2e40598ce921a144160208206a20712dc21251018ed61f2436547718712143c3b8847ea1ff17cc36250fd824a0c8c0a550fba1121ada87cc521024a19e437a87cb0d8943de063902aa1eb164424050f389760612878c03d205543be27086b6a163144408890b0a1db1dac38950eb8bee1b22873d0e7079943a635286c4a1cf16141dc50e595721d6a871c4e10d8943861f186010839437e015807e8ebb0eec3ae847ca1bb1a0c36a50db874a107a86cc0a71c11435e1f083fea1ab159c2f447a9827a1ea2869c59308f9434628c903b02e20e3c80f50cf8a3240f284dc07909a616b484d50cd882a295436450cb88fe43262c890c78f1614ba843c50f0712421c23f50c582c205c2861c1350041430635286c6a17f1744321509189a616b484883cea17b15b41cd50bb8cd6173435f50b98bf2105285bc161216b145c0b850b38d0e1dba858c66d090142be34486d6a0af071482b50ad8b8a088a811c0352045424e1eb8410a12312dc34e508d899e0f343c890410b46416a836c69d070e16141da505b80660e6a829c3dd083d40b62fb83550d9540260e0831687f30fe428250078bea1042675c6a512811f0e340869c87930e941e447b98f5e020c3d9c02b005e12323d7c13d0f5b010c25e439387261e423d4c13700411e8628f902c8f27135c849478789a24232385c13b0e151e1609d906c8f0719e482945ff8dd217fa3c0c4c5200d0bc617890908eab115c82d44238a4a108a18ac1a10629101e0d084068717077467541bf833e40220cbc197037d0dfe1bf838a890311bc240447d88de11f2297c51d0a5d1b1e29086c682fb148c0be46c98a421b22362c5210d891b3629086cc882f147c20b44158a3e1052208c51f0821104e28f84128ea31d543a8473b8eaa1cea3bfc7930efd1bd63c986f48ec31e4c3b040038f5a000a3abc7b30ead1c863d4872089471ebc25147378f5e1cda3bdc7b90ef51d8e3dc87628e6b1ee439a477d8f861df23a4c7c30e911d4e3a987a08eb31d4c3ac47098f0e1c2237fc7870dfd139e3c184e68eff1e14273477d8efe139a3bdc78109cd128e3bd84a28deb1df425140038dea000a561c51d158542ae10f8547043a42a600b82ca8917133428a848aa14f0584841c12f03091b2e29086caa0f7135c83d470789aa420a349c4710e0d084e0cf869283330664109409f833e027a691c5291a4540ae294902aa0670684819479583461e521e9c19f07a540a60d09028a023068c8084621834218821cbc381072d0e761c0839ca017068480541b3833a06ca0e6c19f0399073e0cf81ce843b068410e41cb833e072a0e4c19f0391071e0cf81c6892311c4248448d88e212321ccc38107310e6e1c0839a883f149420f43ad87060eb2112c1a10449087e0d0821e84470684111422183420882210c52508411076292841c884b149421246dd8a4e1b7236ac5270da91b6629386d88597068c16542c983460b22163c1a3058d3ff60d18ffc831314a40c441838a52060a0c2c52903091b5e29386d68db7149c36d4cf7834233da852c02119d204b40a950a380ee0412850c02f07fd427e22f810486cf058409d8367031714a40c550038a52400a1d3c3a70979427628c8170a1370e9422c83d0a133004408f41878a52061a84bc517023a05c284ac4bb02a9424e0aa81510976013434e85850775424617582f31d55423e5648710a11b05540ac8115204d34662948d18a1170efc25e50898eea1ef2843c75d0769421605780b500411d7e3d7875ea10704bc03b8152a10310a459547c18f8614843e086c6a0ff0b047a4507d8b6e1a723cec6a90a420d2c33c86c68e971e743a5507b8d021a7a816c63f08221734816504d8a520e9422c904c88ff11bc23f507987460ee283bc67d0d35416e1d2905aa0eb0f2c25c81528eeb1e4c3ba47658f861d9267fc1a119fd414e1aa905299970154665507195721e8a837c5f51689122e238848a8e0b11c438247a78f521e9a835c4ad20d312ec34d500f8cfe165434b41f99db207e4807472b8eaa1caa830c04d07a1414e0dd830c8e531ea4394431987ba141218bc31709760c62828c11b026613440aa503f80ee407281ed01f02e1409e035805f00413e760af8acc9a6f11c481f4acd86162b2e19a873f15931ee43a54ac788de0e2423e4ac58d4a1c8a39ec7c30e791c9628b87248c2318443414ac19a6e05423bcc3a30d0f1f0c3bc84a28d071a0c3438552957f149c82a836509761b5a55dc471207929563e4876b8f521daa4eecf1304ce3d2a28dc51b158d250629083591f39146e28d8acb0a1a1bbc56486df20a22b342908ac115763bf452a818f032227744a08133201a34d403b811b157e2b14561866d0f1a25748134efd82c234ea560c51b159614348288acd0d4a1bbc56486df0a423bf452a907115821f0426987c3157e1e245614efd8a362b2c2869051159a1a943778ac90dbe14840c781910e4627744a087c10f861dbc3c48ac3157e01dc77e81509587131c224852e9583146c565850d20a22b3435286ef15921b7c29090710f821f0c3b7878920a6277426481930a5e250421b844908862b0c55f8ac1017a4052829cacb0a1a04bc0aa8efd823641848134abd8056017c80f8174907f0304010451b957a29548348ac70a3620fc0c7819113ba250426b869b09761a0433f867b02aa))) (q (q (ReplayFast.packedGroup 6 0x2f9292dc42d08662fa25f2c43708922f925f8c42b087a2fc292cc5b90bcd495e01f814d1b4d49561e28563005e0e72929c55f0ace1a5a928c4c7086214ba048c10701220082927c4c72473143429751638d52458a7eec13b06ba0622797c4370bea3c4c3628497093a14bc88484109e271f243e5876b010e104424a852e9e23046c85a4ed1898e11248c24e8b9b263a2c1268f729d97098c10f4cf383760d547754cdf82361232137c1a1033e068c7688f131d9609bc77f41f183e207ac0ef81f719bd07c678881f103b233ca788d23919c5369e015808284633cbc1188f11049235fa118c2310466369a797ce771d3a08dc6b24e7b9e5e39ec6c182351ad139ee11d8e7a9e5f370c75c82331e59234e469823704923a02469cd89046235ba194c3291e6e0cac7ee4329865a0ca479748cda49a493c46984431199493e224843d11bd493647c88d10866239a925c2c110b147ce42b82c110b5468e8d191f30326063c4974e7b849a39ea924c22d1b49491e147923a9eb33d647b582d305a20b3c7cc8e3f237a3a62922cf471eba0cb478052438eee1cec17d5237841e48da761cd731d86091c74b52419d3235d41238ec4a47f402c282523d8a5a3bb291dc5c5043d01c60388065004148e60f28e66a46f0aa473a5235a46a48dc7a982291d4948de11782351d0d48d678d8eff048239da768d23504d209e476852359e96099c7715233834e48c61908e9aa45f48bc7248ea705d6383a724c2e905ce3922917cfa31c820bcc74d522da45a35941148d8ea45b08cc1168e86a45735fc77f823f1ced48a60758db2a44f15ac01441bf8b0206fa912d225088a113c51c52259242110c48c52238b56462a910c50b0a5d487e1b29084a43b142c221852ea437031c0618020a43300c42485217806200d424652158a86152430e521380da0412908c5170f21483e2708410a41b062428084b9084920fe16386690cce1b5a09cd1f1216e400c0b08187023a04e441f520b897204e420f83e500411c16266870482ef145c08e8176a10b47c48425209a03e16ca842d085095347c40c48187027212a2903c6830db5481605880b70041480e0b2816300da0184010416f82de13c40bb52018d4e1aea308c6d70c221b628ffc4570c1219728fec0bd020147ee0b0851902e547e621b9184a3ef1aa48c251f5895a12e41e751f3939a064448a4fa986763ea28f8c167026a06128f7c2d90615463e2318104998f12048c78cc6a3db08fc1268e388f3728641608a268dff1bfc3cd51eb808a073a8f4c3d70825479e27f86d8a18704e486150078746401a8f2c0bb030d478e0d58020a3c30d8405d8188a3bf12ac2569058a3bb098c8198258a1e713c4277836521e6476e1b286d68ef3147c3bc51d98d4e174435e51d78192061a7d3c2c106920cf47d351d5815243b6876817ca3a7058c0b951d1832624f28e7c21d04460a5435686dca39b12048c782f8a39736841198f0aa3930b048e151c78bae1af28e2d18f2319470e1a3820f1e2547068e091c523863c0c1248d7ca38b08a411f823d1b05470e11882331b2547068e08e8b1ac608dc73a51c1a38235841218e7aa38308b41158d68a37f08a411f8d8aa133001484c51bd806246ee2b79048a3732934558818d137946de0038017023d46d605f8102a3671d043e3879ca3631b2c678852ea35f143c24051ad8a121202663c33b198d468652491a1155946ae1608980a35314242279184a34f19e48c2d1850a5d469650a8a85031a26028d1ca91144606344c651a1831a26e28cfc5290a4e0db28cec109023d466e23783a3228946661c4847ea113422438c5197810e14ba8cac6651ff9464e0038220a3231eec35f47cd8a3205d23a3c7470f99463e3ba8738a31b0cf4663518b874a115c1e8469380f604cc80e43918722047434951898c161b6a8c3c68122e546163e08788a30715ec0e75181800e01fa1b9c35b06e545fe0498020862b024c18a517d88922c9210ac5bf042943b68768414a2f71aa41a786c6a2f30b4419a5177870a14128bac38707fd45ce3778d06a2e3182420e516f86721aea8b6c66d1a7945ae1b186170db545a62bc904ea2cf12ec0c551658dae1b6c8ab869f0d5a1aac2bc85610aa5458e1a790eaa2c3413c36a50f5822243d28afc1c1040d070e0e18204a2bb159c2dc8552a2b70d8c36b5159838208228abc6eb20ed34f63538d3ca2ab183c59a51538b5a1a7a8a8c35f209e1b5a8a7c1e91ed5184e30989f309922cf2309c4c5098227d2307c6130c1e154a8a6c5690735452e0b480c3030545261d684bca28f1a9c3be514582522b148a1c67909461f1a3dfc3350ea31d443df514187c2101289fc131010144f625b83d0a2770e9420e513982660562877c13102a50fde2e890ef07ed44de03b8150a26b0f5c3be513388c2100a1dbc427076d44c626b9095225544be2808402a25b0e8c849512b89ae44a62d4869ea1971424260843d0712432a05cc0b90041449e2d483cca24b0f7408c85192076100c2ef839ca247146481d83dd22430e742b48402818303040628020837f01140df511f8dd219f434f511d80ea054288dc12f1a32348c67451198cfa1b5288bc07502b1445633c90c0a227168c2a9511189ae055a887c57103594436097902aa21712ec0ac51098ed61e3a883c12f02b1429609890a4a1a3) (ReplayFast.packedGroup 6 0x1dd424084c110e10ca62a4801b10560ca41118cdf06e20d141ad836106c60a44080837b0dbe1b1a415c00d0a7641240d78cdf00ea0dec1b881050dbe0d141ad836106c61b1e32983810b0e05042a4853b0bce117c3638831107a20dc41d8833104e20ac35286790a223b42194c54d003e0b2c1c0858704b221b442e88790cda0cf47d682c106520d6c42c4cdf801a152400d853b0686097c1318225035e01d4936837091bf133c90847f38fe617442eb88748fe7237c2e988648f9f146495447a18b0e153429d86728e6313048d346778ba21f1466886b68b130f5c79745878a2e337a299d0691ffd0f6633e86eb18ed0df6357850485730e042a4853b0bce14641c285e907fe109c1a181750a06057411385cd06fa15342a885430a461fcc0a08123031e06348ad87cf11f2230447e903b08be237435388e711a2132c1d190c512020d442fa86c921da1f1c3e480a90ed61e9c3d084110c86162c2c3858909be0f6415c84a30e6219dc29947f38702152429d85e70a3217a41a181750a061fcc765903b218b150c33e86eb21894a460068549003614ec00a822501a2096407d8075035d3b2e1c0854d0a76456c66f867311eb135c8ab47f38a7615242f483430bce14640ba84f702de043c2e683810a9a15442a186c722b64a7c66f88dd0ce6341446b92ad0fe6230447e88eb0cda0cf47d6928f1d951fce0c887f30fd6233e26088ce91af4a4448046c78702152429d85e70a320e142f483ff084e0d0c0b7810f0b9a15342a885432076117c3638901120a207446588d71212237466f84c70d4e23d4467c66d0d811b1e9418175255a13dc0ae816f08e60e0c46787890e1e2ae439186c70cea128495783510d9205f405080fb2562135c0a684bca563205c2fa880ea55f202494788a2a55b1aa435288c88d8f1b1c8cdc34506e1233e1c08523255a337c94788cf11fa239c46888eb1156130c8cd48cf919e23a446a88f30a124942467c50d249e42fc46752ad9036204c927880aa557089412c52a987020e142024ff19fde3e043158ff0a54f117c1ff52a5a45e394c1678e188c37186c212515ba2b61fbc0c68812a2b7063c0c887d2a18b456c36a438b8bf217d444f41f188c64a6a0f4c1f1218a0e2c73781e919f54a8e1c0838309aa0f3a950d1f520394a7e3f8819111f14a762d48208834b069473d824b11a53b2e16088aa84b73b2c12d528d8d124a3266fc4d119bd4a6e1c0838300ee13541e552959b2236ec1178d80a18b07c46898e9103ae3b6246ec8dd0dca1b9c2a986df2516242494a90f321894a561c0867d252a4a6626792978a2e123294ac83b0ce61a6c26b818f10354a4e267848ca5171b9437386250dbe4a2a948c1910fe94a3e26b847307061a04946c13309794a2e2a9800d003e242433e928b0236206c0c9818f0fe620ec1b281610db6061c93180bd24294a2e339811f09ae41da944c4d322a548c61609230a50f1a0436d4ee5864206ec77048dd8aa61b7c1bd837911ba0d8c48086e111f923761a28339003e006c00a889511fa1b84480836506be20cc4608225059222ac0e78129058223f4353815f0c4a0e141c183350e9e1c540be80a1014602a43f788e7083e11542f388dd0ba23d4c78d82671dc94a16419818d0fdd444e05983e5083d43ee3749118a17f130429746c18a2243ec24044e5888e42fa1e4c45707910cce244839c86630ccc27283308d73166c88945c18af217042a944db8d72136c3604759812617143ac52838dbe0dea940c18f0322243a93fc193125149f61ab835115ed49ee4fc9279831e2d1a93bc191031e249293ac9930692261a939c19112b1226e002800701a1226644c889b0aa549c61ce83fea4df06841118549004149b614880fa878f0f1c0414c959922091c6574c8d8af60722628cc9518a208b4646526b8aca080c01681b2987308049354c37a4da30dc63481ed187130de0f981e7186d49b66488c7103d230f2641c35b06e13206020803d054531866308c9118d207546404c61a4da31840f38c82a4db076c0e98c70a4d715ec934c04103992e162fa8b84a4cf16040e44045808a071a53ed267172d25ce292852912e629f40528b82a4cf1b8c3708b8e850300ac04040d5850203549348c9103aa07b493340d5850207446348c7103b607cc63080d5186d49a60e881d303ce07a464180d51879499e0e882811902035461c4fe98082072a7cbc041038d0356020857b0395015e06a803900ad163e01e80d08ae718bc2b9858e9e6f00ec1428f369e8701040104a57959e2b541a88a569e6f15dc0cb4cab8bba154a649c0930c4127166498a5b138a064c4934c939926063c0c8890c992727840c6894c85030a046558c9103d631c263bc4d70d3d0c2617182e71d750a061408c9303de31a2140c1e703ea31da13bc2771ef63c2c1408f9684ef09dc7f4826d1e6d09de13482771e850c1e18484a1060d4996049828d04410e6e823839b005e082a720c3c1208d1d6614a82208e031d6438042d785ae39041768e9a85af0b5c16a8e10a4c70d848f252618bf61b2292fc4bb0daa1b5c2c082990626073a70ace151c9e3abc16d8f9ea2b7152490a915b0c3106060c0837897e32fc45f584311801391617382d11d0d385670a8e4505ce3a8a70ac2cf05a2385292ed25d05ce0b44752525d9d660b6c7d04be58886)) (q (ReplayFast.packedGroup 6 0x1d4082535b810e1dd4297847d084e45d29acc5bf20154d5e28886baa143146428090a1203d4d561af8378a6a7173494a823b048e3c0285cc3a321714d4619f86bc8ea314443a843f78a260fda9a7c4610209448689083fea307082c102813123054d362308400a6971184080534987ba115420153478bae1744581512d885244b29a2c38d0b0d43be78884d10236161c0b28163072a008481390ee87970e34266855b00c60f2a998c39126624afa9a1c5e308054d0688783cea56b161c95a811b005e0542911c07b24454cfe2e6865aa67b135408d839102a64ce62c3838126714cee1d2845907a14ce680f8f10a66f0f543bd53358ebe0ed2999c49d2125156e1c1855aa38f4c14131475182221aea02dc3d700b5188628991c68bc31a9c28987508aab18842aa81650a09139e3b584e684bb14dc2f0822504b94cc63d483a885db3f241768eb4a65f1efc69e437d8a9a15241c2837c87cb0e141f28ce884270814109820a8f5f059427e8133255e4adc3d78ce88c37150c1c18549070a186a1a9cbbf06a62e4a996c03d019546261b191888d0b0c7c18b86850595463e03b918ea21f00d48874399873200cc0b7439787320e5c823802f0ac6082a995c64b0da940ce1489032a65300c497a532785623b4a992c5370a721aba991c10905954416882806904154a169428812a643071c0e480490835155604c822487530ea42aa531f99ee141298ec5bf0445070e03081c2a63706740d08258a6330d0c2f6530da61a0d441a48bbea61b2f741ab8b9c9a4f4c346935317856e3d6a98ac5bf0bcd4c4e25584ad063547fe25684ab063a4abc8ff53118cc61aba93ad27506a20d5c4bc530f86be42ba986c1450292336a09bc317063e04dc165530b85662d6a984c91f0566281a983c4a70a094c1629c85470bcd349e72881431a4d4c0e19e8a22a28f148c8a3530187ae10ac2fd8f130d954bfe2df821ea5fb064c49652fb810e4be621592208eab1bb43aa52f78e1e05f297ac56b209102e605980b8a5e71bb41bc52f18ade06ba0ebc1d705f534de69b835106b22da269bcbdd069a2e4a248c5171a6e12423aac6090ea94bbe28b8504a5db06344dd52eb8c1a02fc21052e98a4a0e942aa51ff838a008286ec43d088a245a3aac75523fe13fc1f1859f21b94416882820aa5cf0d0c0b752e586860dc2971c6850a9e150437691508ea3471c19f820f0ea14b863a48336a38f1a9c8e35105a20a01fa96fc193127d4b7633590d28ea31d4419b51c7867e471a96dc0a121b54a4622b9290a5b31aa422291848e0f446c38352d78bf63c4a96ac0bd20554b4e1b280bd030d4b460c98982a59f1a948c25113874a444a966c0410101434e21e838921a614ba965c421084a0e942364491a08e1242964c43d13394b1e335925b89a2496a962c33b2587083c19b52c186a247da7fac5f923d139767fa8e5d08f63fb295fc117023a008295ec5d50bae2f7a95dc16502e94ae6111853720914ade1c1847309794ad62c384d1217a496a852c4ad21490eae1d58464a487490c8d74f399b4211ec6a74f079e0e091c1168f389e0f3dfc11d8f06a12b12ac84a52b389de140c0b851b588b646d2958cd591a9609046a752af8346067c18e529f85960c721e8c3d10796158c0d6529b888e110c21689aa80bb1f14564833480b711bc287877a8003016c000805ca523183489d4a558d9629548f4514782be451a945c133222d49b64128827004120e641c883b0041054e098806702a5497e8388642a4b7046c55d50db88b2436a8ccc50f2331492e05b806101f53cbe3728f2ea3b3144c8ec51cf8126473a3b8c4c30ee1421e261908697e32f945f8520f886e496a816c67920590c2617583089c930b3c7244ceb8dc233aa899c51922651e061918780a17f142485f43338ada0cca8f2c04924bd435e28c90d6a163131485847558a4e1d52203c28f080d465e2fa920f0d9143b656184490f1e1e9c323455588e21552862c43107461042834c12f02b234648134fe58d523cba765c16123c932de0b0926292070d0c12f45338992131447541f18702161c2a685430a7619cc26b81f1226e447429981550b5e12ec34e48e18dde0dea46acfc705a63f923f9c7f310f223842ea89028a67135c377853286530b0491741f18702161c00683850a921534239801f003614ec1658329044e088c82484d711ea1abc2c485ef03e20d0446a8ecb20d214143f98c9d18f60b7465b506982da39ea765c16b1cf5337e03a85ae91ab0e1423986ef06f61a6c0b5816d096614120f8c8f509ae043c2a4854d0aa2150c29d88f311fa242426092ad11c207c436f928b079a1a6c48185850b4e12ec46a8159087a01343b845898a9214ec3e787730bd107c628490cb11aa4a6c0f8845912061624474477387020e1428c846107fd1aee33686ba8d8f465c3de46bb8ee61202194c10f0702161c363832910da217443c86a70cda0cf435d43298d8e152400d8329044a003429d834319be09640d78075020a194c2f383430702146481d8d2d25211b1e363882b86860dea363c10f0702161c436885d10e221e428484c10cda12044ae87bb1a7a1b8c47a887c8653043c1c0858706520ce41a1816b10da217443c92630d4e1444336882102be1aec43884c109020de43b7834506b61d2492583348d77144436f86bb0f7a) (ReplayFast.packedGroup 6 0x1b8c4da4ca3931625fc0b082c10fd61fa482a8365136a12b425d8135049226c416286eb0dae1b6c87986ab02ea0d0c4b091cf238625bc8c490251366494c2e986e71f85066e4c593f9126e0d344da833d0d4e057c4a584d7136e26c4286805d12fe04cc0cd87c521d623844d9419b8d020cf43538ac919a20cd438c82bf05ba0b4c335831b063a3aac7e58ca3194a1a740ff85650dde066a02ec2c100ba1e729fcc98b025e3bf485389b120aa25fc1a289b705821aa43ce89b50f8a0cf42868ac919a24fe419886bd041a083c2e6825f12c14b0e353833f25854fe619c92c4a7df3dac1b78f5ca58b0d0c4c589610d4e4b14107815f066224dc16093eea1d71a9487553978bf60f5c7899260a2bf07048af939704114fde02581caa1f717fc35590fa92971fac3f483d90dd623d42b0894b12fe45442a0867292974f6c49b898b11ea26d44a589b327ee26c24a5c2fd07b223d42b0898b09ae1fac3f4867d0a4e4ed42ff91890b2a4ef44a580490cca4f3c4b753f78a1a0d240af866b0dce4fd2997c6a7265d4fd635382c1067a4cba9f9c29d0cb9104e2098788a7e304c4033901ca7df3bf44bf5167a2ce1b728b0c5df0aa512363d9848c9cf7157c1e6468f8cfa1b6a0cdc57b0b5e134c347804906b60c4c0cd81ca91a7158c1ce47278bc61002024c485039a012425e4705801e001c0404683801e001c03e41999cf6234c12782391ac1023e0478199015a1c2439340918c121a0c8b04063820a04040ba816f00de018c04843cb88be0e44382838d21ae045c1e592bea7db1b8427253eb868634b28ebc36123ad4fa62c8810f23594f9e06184d519d21e5a834c6790252057c19d86a905822b320bdcab90eca17d4209817b232d059e097815920d203e40b38182a27f055489f81509cab395417382db1f49395672a82cf1c9546ae8d5898ca7cb0f8c21253e3800e4f8a880c42d22014f8e04993a6a7c30cf49d253df87ae3f92380c20b040e01040e7437f8ab20ecc000870106fd006600d8019001e48229eec7bd010e42fa9edc12f20a94f6626b93d782b2055401e802b01214d0e01681b4a067024c10e501ba23a01d40de82049f9319941634fad82be04a41a4817c9d7714641ee8453268502be28b84710a5205846918d2d196e427495f8343015e0f8480d93c10a0935a66b48263206609626b4c031036206bc12f853701260a44112423d847a35a2753c5c704450b5616a8ea71f5a0b847d142d585aa3aec1678fc885ab0b3416a8eb495172a2c0c889869f530b047d4538782a2056408c84b1096a04c49c353d58322260a9e9c7f111f2064441b51778a5205848bb53d185820c8477053cf864206ec1608ee0a79b2a5c0c88992a463069c91853cb86760b040d38e9ca79304640b744138eca2ae420953c786be1a2437584cf22c94f160dd8286a6672ae43b285fb26661b129e1c4d70d353ae694986729d6309449dd82cb002e4ae2745c03b04e2065a708ce891d62077c735424b9c220b7c75a424982c2061a11ec24b049208f411f8dc28493092c6ce82491d15092e125824d0482364a6b4ceb91ad2358c1278e8a9ad309146b44eb99d2635bc1218eb8a293106c8a4430d8cf20c329e0c5c7043d4efe33193250ce54ef623884750ce5104e20a8413093a438a9ddc009000e0944111854705954ee61d9837ea76f094c97a4e4d9c9a394c1778e10a76b19f4374912a8b931724110407382664074039878495d702f457545a182661a0495745998b42166482753b38a1a1b9c8ba43938ce2133c1c94ff5885a3fd28d6c4c123594a462609290a333130c8cc415389aa054a892c45522493b463728ed0a41305dc904520b826a482a8a2c52122891d76261875ca2a31a248a84fe58dca3f928c4c67d0dd64622881d1030db54ec60e08136a2f30cec8bc45cb87be172a9d7c6650ce543fe1d0849d21fe10929d6d255005e0e742b6869ca7274e4c52953ab8bbe197a9d4c56f0ce54e9e12f81b104b135a61238d68a74b143426086baa747007c006811ea74315940de539f8ace19ca9cec6b705ca1af29cdc6a50d794e662d4820aa72f00b48dd537f8c2e4dfa8cbc6cb093a465a9cad39314a21b9c52953938dca1b8c5275391864a1e0a247c4cf091d4e3e1ac9260a66710ac999538d80f64e32889c45922254e3626a91f502ad45de2399176a71710c459c53898a1a1af29c3d01f0a094e16202840107ba11aa995c65326554e0e2868718a70315b4202537f817e4df622a937b87ba10829a8c72f0d794a46284847ca2eb1a9c2e993508633149418c479987ba4a4223fd17508fd1d5e3ab8798a6f30acc27245718a3217941318571080944ee1ee845122754dde344835f0db545c61ee845322e14dd61d1815f23a94dce90280faa08341043e253718a0205c2880c5f52202424a0adc15b02f94c062859300a6df069c75b536d82360542885c4ab221542f62c2863ea0832b2419b41ad8ad206b2199c29104b100ce01983328ea715c41ce471f8ea61c7a246c48d217a41029b5c0312071448e22a9122a6774cec0599014a6d300c49784423817e183421153678ad2159c3c8505388aa414a9b2c42b015247a29b1c53f0bd12fb65f68449086230525f6cbf3086e2fb2938c519213a0544560850100d614f49384ac1958242729b0c35f25e54d7e2188bfca6bb)))) (q (q (q (ReplayFast.packedGroup 6 0x12a2999c9e90252271a7cec2c11f394b460c78a70a4332d140c78a6ea3f746345885081822247148584b19963210c48404b19963e10ac58c51e993f6479e0c78a72a3ab157c32485e8a34f00e41d980590dfe14c28b7c4d10f21453684a8c76832f15d40cb5147a64634140b85103805e45323abc7570a61120e0de91bb0ce63ae42419216a1c701d48064bc187462f02866c7ad0501431e3778378a09b00d490c436781760d9a7bec5190042234c8a04f3b80be01ac28c8461219e47548904d2f80ea03ea5e1c3a3086a10525e0c5fb2199104e20990be97771aa48d3476d86f644ac2d483430cfe0f348dd870083f706ec0fd472b8e561db25dbcce91ffd2ec60b0909c9757046c2688796974b0584294837d88e60df25cfd2510bf61e243b28ab916bb438c8624b03a3ce440a543c5fb0d990dd68b78374942f0f349e1858527ad260e2259184915f00b40a8461586c6135c30a48ad848e34ba3f5c66f0ce240922adc3891ef90f4628884c30d75019e0338a17065e2a1c0c78bba865f019c50b88ad115e2eec19783d10dbe2f043718bc3157e1a3c35586ad25a2400c25d84ad0492058465b9085017a425c30e85350af219cc34b43d180ce285c5dd92d107a20cbc1248067142e2eec26481610f9a02f42d98bab17622edc285842b0a5e2f043c5859121610f461978bbb02c2019c50b88ad115e0ce45cf8bc10d4e064c4c19085212e2edc08893a4865f019c50b8bbb25a20d945e18bbb23f605845dd836106ca2f0c19783d10b662edc5d58b9f0d522d741a284e7176234b40b784ed021e41348658ba489cf142c215939687a32eac5cf86a916ba0d0c98c836f17822c0c37193470c421fac1078f410f6a2e948198cf72666436c5d8432f86ca2f0c5cf86a91776058445688af065e260c05787cd213a2edc19c810f17821b8c9d2432f9776019c0c98a1680cf2eec9f58bb7228e2eac863898300ce2e940c88a87025e415461f8bc3021e47ec8654067a7d6451c86384d527aa2a1c0979055214e0d843cb8b5d173e2f0c354812f205602845d58983088a14745db850f08de22b445785b500ce030c0498bb108d2187c1eb85fb1e7647a47dd832f09cd019e089811909aa33a42ad90f700ce11a41e853eba18e4fac4c15147a18e260c8a393eb823613443cb93eb150d4f5686393d4a28f2edc8a38a87218e260c9f5c1911775451e097905517862eec8a391fb8dc62f028a3d157228e2f028abc51927d5451e853836116ba2e7c097905517861aa45dd902b218e260c5819033067e0aac10793a5021e47ec1b78f0ca18f22b445790c721de451a863cbab1776135ca01851717822edc33690c70dbe20ac8ab50c7976e13045d5850b21a62e9403b903f226e12e40878119235e0f442c88427218d50160968ffea14b42940ac515789ae13042878b0317824d1c3718bc322ae2e7c335833f0d4e1afc3de8775235e11f40878389226e2e92a01d40302ea05c478883390686043c5db8b9f17824d1c28786a70cda1afc3de8775235a2eeaa01c8ad115e1404281816302ca409c26b9386a28f22b44578519173e2eec56b8a8709ae451c280850302c605948139386a28f135c5db84c10a1211bc0ba81710672043c5e086a70cda1aec24086df0dc61dbc5e191470a4e455c33e83d5136e4ef433986630a092b5e28c8161223605c252ec34f0bf61aa43664a5994b20d341a78a5c94b329641ac8ad6877f12f41df8158a803068c0cf8316a7731b943708adc8b1b15649dc41978b1a065a9ffc515071a0ff29fec36b01921b7427f8503084a12e40c553fb8d02135c83d869b0ac24eba80ec07b20394f1615793c4a7f30ac42fc8286a1ef04c487b53d98712130c287852f21961e34087875f0f254f5e84a910b021e01343b8523f99ee16fc91f5363859e3f02962c34927e94a36099831f02b205540208280a3ab0f8467451cf8cda4fd206dc0db01ae32fa8bdc52725191eb609887aca1d708ec73a50598a6a4d8a808cccd01ca350236ad3c124761b527cdc11b02dd39361ae82c885e31b845c842ed9c9a0bc417642ef85de3a6a755c2d905a93a7675582d305d23a72755ceab05ba3e6a38dc35f0d121c6c80886d68ebb0e243ae49b798ee158447a49b589ae454a4d9c64d21f526c63b28ab92126127436249998d020c6a4c5c5d70ba22cfa4bfc5350af625be339869c92c31e7c8ec494b874647523a5c34f25861d2c8bd49378f8a2b2496144ab86ca04bc841818920b212ac9eb491d86c20dc23f5c4c7087a18840cdc72f244101ce4c5897f239e26cc48e894b136e26c437289b5067a01cc4b7834f22c61f140cd8ac9258901ce286894b136e04cc340835b06360afc03993b325ca25823f4d3d9031101ce37286a90fd61fa43da87bd0e92021c561899900e624dc0af8351066924764bf891d1dfa43ac49b46158dd61b6c8ab86d70d3e18542b0904ea39f25fc3778ca312fe473c77e8936a39f1bbc4bf868121d6247409993c318ee44ac2ca859d0ce6199418e8ca58396010431b4ca386b60de24bfcca312fe24dc09790a720aa26c41b089b712de32949fc497f994625fc4d8898b0692057c4c5894b136e1aa48e78ca500b9473e4c5833d1369328e6518937123a43ae0c789b0994725fc48e81250646262c1608ca3136e0d2c33c830b0e821f1c3ce89b1194b) (ReplayFast.packedGroup 6 0x31dc30a916906be19cc5828fc90a82151c33191190c3a11642d780751a5e1064082445988b2426c2e1851a8b3f2c5433e887710f21b7c221843708922cbc59c8b2326fe134c2cc909b15e641dc36b851b06be1c6c58244ab8b1a21dc43c86df0956064c4fc4091812227e4979836525a1024604888f48b1b0644538409188f221dc43c86df0cfa46246838b1515e62c8c3898b05068e163433985410a8e198c04891db22322ce453885f3086204a49ba458d8cfa1b7c2ce89b70d3e27e48ef92d08af3004c5a0887710f209d436f867d099e1c3434f867122d20d9453884cf0a2e21dc43c818f13f2046c7ff815102621ecc81e42b18322259a13ac013168d0606013858c80db0d7c943860522a100762cf93aa802701b4373850d0cfa007436f8013079a1a7c33584bf09a6133c8ef837b06f20ce41a2835f056206040c789eb13da27cc4f493330d4e057c0c8890f05820cd43a6874f12ba1c5423e817d071202849a589ee8303271c5318a610af229aa009c06d0dce19f400e940b0dbe190434a86090e261acc0c082750026067c00581a110e6214c40f8d070b520d9442f80831996146a13ac5610d2a1b7c8b4836514be29bc5318a610b5217fc28d866507d9060633e85270dbe005400d800d10ea215441092b7043a341c2d4836503022184041851b00aa09d2389c6df26a91ace036940b003a19040c786088d63005400f813f256d18262b0866b0dce19f436f87ff0ffa27dc2ff916921f626cc68385a90cde199497183650be6499c304851b006e38544e3464180da1b9c00e940b0dbe41dc26991df06f20d141af82b10c821ffc3fe89e713d6271c99989ed21f6057c2f9860913e210c44a54641a81601b436f801d06f20d7c373907723be0ac42d48c8d0a36063c52f881f104229844d98325037648f2158d21913ed01b633e801d0dbe21bc43889f500da1c341e68b3d0562168c2cd915116222c04307c66d0af30444858832323890ac636f806d079a00744fa940b15de146c2bc8b450562146c57786df06f20d7c5808c8d0c1d15e628d86df00da0f3400e89f528162bbc438886f21f616742ca864922a22c04933832503763bc43588ef280db00744fa867d0dbe01b44b18579009e014428d9289163d183e0dd83251da515e6389940b003a27d403689630d6621c4437867d0dbe190436b86ad0d5615e459a860f0ac21a7c8ef863c8af319f436f8409031a1874536857923be1a7a389c6b30be601b44b1801d13ea502c577867d0dbe341c3048b1f166a132c1d180a7086a10543b387690b221d7c8589079167a1614388c4cf0d3d1ace00e806d12c61b7c34789f50c830d9431ec18d14d9166633e84d30b321a7a036c87110de19f4a0586df00da14d42a08673099e1a7c2cd93c71dc901b603680370a3600744fa832728162bbc36f837906be2c040e48ee503761a5427dce6b03d73bbc0f58ed280db502c36f84fb06f20d7c38091bb000a01b40e7820889f72c44353801d13ea502c577887110de19f436f85850d2a15842d485ad22d2413c8a88b45163e0d141b29119160229b491d815f06f613ec19c804d02be04a4265832305822b3419a849d0e9a1d3c3af87410e2a0ee41838fad0c7a09ec78044fb94da1b7c437887122a213ec10291bb000a001c08280fb0832034227dcb01025217cc438886f209e2bbc29381bf23ca073c081804b084e12f44a5847522a9007636f801d10de21c433e93c318ee1584788859b209e13ec4b180752036479480644fb8dbe0074438886f0cfa4f0c63b85611e22166c82791190be626d458f84fb095629b48b4835f16022c440af86a7168a0d142c2940b15de0acc051844d1f5a1c443898ac90f4e19043598c40a293130c2404f11803a1b7c33e8c7710de21c49e1856122d20d7c26b940b1dcb146c5808b1115de1b7c38dcfc907d913ee33e86df278631dc2b084d728160074577887110de149c9da940f1a0e17fc28d93bd0c12199458883ed160204cc18e917b009645221f6c2fd03760c8416084fb1dc10076a0586e71e220fb44398853276a146c00e819f03461b7c38d91f31dca215a788d3db104206440f887de87db19f436f93c30cd626dc9ed84d707b245a41af83ed276a503c68385ff1366146c27d80370be6182433786651c2a29845318a6914ca10c42e14e159e222b9c57e8af915fe02a41d18431082a38549f48766a6cb16448d64f119e222ba45868b0903760c842188eec9e2314b42e1c2c106423e7a1f6c6df0cfa26dc9e183ed2232140c3558f110ce50fb69ed86e714de1b7c1ec867d136e45a41af806702522c4c0af8af1069a4f0c2f9857907da183c2a98b370b8616e40548fad0e261dac9b28b2d03222594296894b16421464a08c45f08050fb65898a6f02be1a9c578834d0cd6143428e85470cde187459f8191067a0b042378965066a1d343a7874912ba1dfc3da92910d7e0e1c1f6903b165945a633e868f22d21b5aa07c67d21f631da30ac67d0c29503636f8378a8171b7ca04c36306f1501e76a8df304f63c0a27dc52724ce4c8427d9118a8071ff40c7881e82c7058c015811ea7d7063c4f453d793f61b8c4fc53d58dc64b429cbcb0506962c52771d1f1058a3b8a09cc36102712b2e160815f067a2b320c4cacb060d061e0c481870976140c8ed5347839201140e38543000a)) (q (ReplayFast.packedGroup 6 0x14c21386df09ae1e04263887710f21c4c9e183cd096e19d433d9095221616142ce864d0aa60a0401e93e51672064483c8a710eb6190455c8b1514ba2bca389c6df06f2146c2c686df025e19041ae8b151ffe2bcc58285b7279d0ed62138461165e0ed436f8a1724b62d021dac45b16720e8c36f837908c22cbc43c887709ae059c538837b084e131c33587130b0a19343ae8af30bf644b43b4875f076a0e1c1c4858716811d761d183450672109c58a86a902be1d740a8804d01f241e4151875b041a4b823aec10f210e046c5a047138a3a1b7c63b907b0cea4254582810f0252046c5a0846f216646ba081c6df09ae1e04591851b0e26259c29683790eba040c01b871a8f0319fc2ca869e8207040c31b877186b63fa2081c1c9039a0a5c02f81028ebb1b7c43b887909ae4f0c1e69073201e12dc33d9095221616742a981bd187243849c5871a8e272c8c28d84d70dbe112c0298713079a41cc37c851b0e3630e42ec471390ee21e436f871318ee1d1633f867b0af11c4e28d8b2300a6112c36f85950df21c4c2ec871b194630e238dc71b1ec23bb40e98eae8e371c6c74781db1cd91c6e0ea81e71dad1c4e28d8af3055e34447b08e8f1fd2075476b46f9a4d6008a309c52b10ee21e400984fb0dbe341c2d3867f0cf60f342bc86df002613ec2d383cd036e341c25d852b08c6259c7ff93f1096612bc43b887906f606445388bab02c240ac0b68ce9277e40d2304c52b036e004c27d84d70dbe44ac25d911712ce1a047ff826d0c821632295c01309f606dc26b86df0dc61824539852b225612ec88b819112d115e632f915d0cb914ae00986e30c1229cc27d81b709ae1b7c295918720f641cc59285850c2615e421e843116622cec69a80332075184e8c38b2510f621f40c88d350c6e25a4087811b009a3cec5a18771166114ae28d80130dc614340db8b070c2619ac29686f9021e046c5a1852b09020c843bb873b231a2c5a37cc013036e1b8c3048a7310f621f428684fb09ae1b7c84a8fff02a2341c34f8131009a2c942c2819112d201ac867933916621d745a14613836e1b7c9e190950dc6146c00981b70dbe4f0c33d8b0702362d0c7fe8b170cda0c841608fa28c13004c371887b10fa13ec0db84d70dbe04bc58b8fff0c82056457a802b0f0a2c1c136851b1f2e06ec30493c30cf63ff49e84609962e16dc9e8426da256449c2d4867f237a1c020dbc013036e09b427dc4fb0dc61b9c5a644fb969e1b945a5426d802606dc9eb860909f6184c37c826d0a362c1c57a81bb064e132436f852d032625a41bc8d23068a071c58b8eed0582118c22d83071dc22c9459d87451f9201541d1876121cd1be677e91e68c27184c9eb44fb802606dc9eb8613002606dc9eb86090dc613ec2d386f91dfa4b4237cc1b70dc62bcc00993d70a362c8c02a832709922c1409287830e8a1bdc968878121fa2d0408790b689f71b8c9eb86090a360c9c26486df079a19ac01b861315e613ec5a08509022212040c7876f14e21cf477e8b050d6704949c844fb8dc62bcc28d86df08e2133c34f84b30d022c1499081bb09f5184e36f864104d918269eb8609162e479c5a786df224e19ac2d48efd0c822c1c1898323099e42045a146098dbe449c33585a909921b8c58a826d0d523bf4320837b160a4e5c1898339024a19e419182c1099e0c2c5668b410e7e137487a426da7aa479a0dbc0130dbe2d245a389f50d4a1b845a2826d14da048c0db851b224e16a4304915f16222c04986815f067a0b0433c8323159918261368a6d00262d2457783590dbe2d1c3708b45036e146c893866b0b5227d409186a50626133c59e837b0a2242c419c876f12ba2c4438787bb02be05f435f818d015217344b18b3508b6197a189c69f0d0219fc33d87010ade46ec3398517242d06de4fa832704da29b40918b4700262d2435286df036e0dec1bc8339068a0d6c5888b0102be0b0433c8acc836f27d41368a6d02462d1c0098b490dc22d1457783130c2606dc59e431384da29b40098b4915de0d644fa832703a22d1c3708b4510e221bc36f84cf0a2e182438d87130e1a1a7c01b866f0ce216542a986b30626329c3d98d20862711c40e8894b0626072c37c804b187a12f24a5c1d10ece31843d9c4710f711d9e6858cf503a6339a359caef064e07440098b491602323435947138026133c2388aef064e07445a484b30d021c4a38dc013099e11c4577832703a22d1c5a486e1168a1b7c683918709661c4e58093210d670db467946098dbe013402a804f163e258c68385a708c644f20dbc327216204443b787770e7a06dc3c1814b160201548c38b1e84db27d436f8efd0c8209b4304851a84db004c5a48efd16021b7c5a386e1168a190457783550cf20494352912706f60ce47e48b1106460b041858f470e7e1d0456487c7066209b4366464186c20de2304cb01064a07440098b490cf204942948b470d4a2bbc1aa81bb27221cfc3a08ac90b221f1c85886cd167a11c4267932116220cf4160833104da3b4a302c7350e7d17fe1aa834b15d1167e165831a8af325a42258b248957063c4f94459a2fa2d3220cd28124fe271a13ac18f13ed024688d87968027004c13a857910ee21e436f867d012229c41b291df22c902460488b4b0956259c2cf8b150cfa21dc43c84790dbe063c4fc88f5136e) (ReplayFast.packedGroup 6 0x2b3a3aeca0d15aa069c1918eb68eb705841b08365068a059c3e685b3082e1cee39d829f16dd1cee33c90c10f8a164435d89ff21622d9a35dc67921821f14668862107da280a20bc269067e0a7c3718a07170e2df456881a706461314088866d24850a7e5c68a0d0a221314088866d0646331a134cb6f0dc62da20b4c4c12309059e009816704d205a41a2836506c22bd44f383ed15d106d696a80bd241505a613481b502ce0bf40b48855210a0a7c375841721e62ba43538aef0a1a279c264801302c2425c6968aed20620ce435d429f8e7617fc57a41698a5202ec93191e1053e13f40b484ad0976012429f858104460a9239dc9e715ea2ba400983ec853f02ec931829f054e05a48564269836a146c17e82650e764d1c13481bb06423baa134c2690dd60d541a38b1684d3146c39d82fd036a09949a381bb00263bec1a38355162e004c77d8265030e40cc76782691dbd1cee28d8167068a0d943ad83210e751d6e00989eb162e04949c887410f8e4454158473b86ca1cec28d81bb04ca004c17e875b1dea1bbc9938b4c8eb7348c0e3473b868a146c0dd80130f3a1f1c3a0871385820c1a0dac51b02ce1c4c0d0819f05fa06d40dd885301760d8414f47138dd621ec3fe81250026216c3ce87c7196e1d049c88852836b067c0d1801323e63ba20b3c51b00260bf409791e102ce135c7ff86ef02b201ac7cb81b50e76446c0ce871310a51cee28d80130a7621540d98713837639cc22cc1e71dbd06d628d80131dea3dac0ef81d31fa206d475b41678562146c097903f27b63ffc26b91e105fa16d43898b4910f621f458b845902ce170a389c12f207e19e42ff86a50e7621c443a871310c11cee097903f0cf2446c352886f10e6217c389c50d1da11afe09790e28d4317d44d84613886e17d4209460186960fb633c83ec8b330d54980458d83aa3d8a295c681225113ee22f810087c70d7c34486eb0b321b5a158c417160a0f8c158927a882f0ac44fc841724f229c220bcb47056227e4009819302c2259c9318af3082e2d3c1b291f1162a0bf41a382c505821bac7da441782c2498c57982b113f2004c33c8355162a0fb63ce83ad8f8e1d04186c12505822102158c87910ee004c5a3830d12ce0eb42608509056229c409783ed160a2c5481590a720aa0d145a786790d52461421c8b3921ee030c5db43ed85620f8e77e8a7085632d1c18682b0875b0c344b38b470b1a2eac5a0430d861a2c141f683e30cd60c345828133168e0eb43c58591082e46b21d6c3ad1646004c1f1866b168e131c28490d3165e11e443c9251217e2b0c59c8427169644949384417821e3ffa1f1c30d160a0f8c1f6d05116810f8e5a383ad1646004c1f18b2f087a4f621f1c479061a2c141d6887910ee146409984d70c6e34d4340907300be01ac79d8113157a1a741b78f7d1332157c350430d968e0eb459184c7061a29c443c887700260f8c5a08509082e2cbc58a834907da23d45a786790d523b449608b4b084e3cec08243ed80262d1c1d68b2310ee21e41f18b41082e2cbc28482fd0cd63f241f6876f0f124a44928838720762ce21f6c01310ee21e458a84d7061a29c43878ab91f5a1e740508b4f1a5e1854375851b07da2bca20bc509098e10f496e93d887c743bc95a43ad80262d1c26a8077226e043c43b933d16820eb41868a7110f2442c852933b167245cc5a58437217e1e243c58591235a19ac47a817b169d0eb603b811902a10c36097887910ee0b5e88d8ffe83af2ae43b285f50876465a0dbc36b1d95045690b91ba82074c8c8ca867b278501062fd8416802714ac28d8103168e004c5a486a5036e135c36f8115278641cc33a8b01064201045368357162204a45654041836e1b7c08a93c30cf6425426b90731ffa040c580852b0a3601043208b11279e2bba08ac01302062d240db81151a6a2c047ff812f14da0d5c33c84fb02a249ac09681210a56146c5a386a50b620c8416b8f9d1621045600984fb0d1a19ac0818b4716921b845a285a7163e1674295851b00821b7c0db84d70f02043c8de837b06f2318419c8345277a182458086790642184c4b1811502b21d9c09081d7061a046c59e430d8a2245220ebc3210ede1ddc39e873b03ae0c3208ac59d277a043c346866b0b4e2c7c5a386a510e221bc26b802b029a1eb425e83ad08b604543378b3d0a22130c240876f12ba2ae43dd86cd0d7e17cc99f411588b6154c33983e30c02045405c84208c2731840698053219a1d9a304c1330b6e0c7227dc1b700261b7c63b9095021e0f34335810320f62c0433d86750a56146c5a38b490dc22d143528379068a0c8427d85670cae17cc36687c50e6a47ea295c04102062d1c0098b490dc22d140db86df224e16a410391bd226101060818b4700262d243708b45036e1b7c020912b224e16a4340867b22620de413682990cae159c27dc11b0ce5010636f8013036e135c0818b4716921b845a2878100820ed6099815919463fa2020c0410dbe004c0db84d702062d1c5a486e1168a1e0438940418dbe004c0db84d702062d1c5a486e1168a1e040204103802606dc26b86df09f614ac5a786090c261e0408183b5008331dc83d84bb039a01040ac43b582061b7c26b8781076a328c389c1cd187212de0988158876b1b7c26b878103923fa489c41038a362c8c08183b512ce))) (q (q (ReplayFast.packedGroup 6 0x8c40338b6b172e1b8c1f6911514121f145d58cd122da2e22118c25d0b6602441ae83610dce0bd45a8896b089e0c4c5ac8bab04610c4e28693dd22d90bd62d9825d0dce1434048836106ca0d1417a831317560c944b68b6f16ce113c3528730864b0d141b28361012209742d986e705ea0c4c097902b17561434353833d09ae3ffc08781190226441c9d2803d171a2244447802100ba030c2718fe516fd0c4e373850d141a27fc48886a9222a19e419e844f0f8a3b448c28cd1098234f48ec8a050cd60c4a17ac5b301220d8419285b301220d841b2834507da0bd22d9c25d02060d741b08365068a2d6c5b48b93171e1b842d98511170e2eac1f68a068b670d1412e836506c22e4c0818b8f0dc20d745ad867921821f146688b6922ea2bbc8ab8b7d091f0cf48ec441786420c2a192c19312d90c4e501848b1401097612e809106c22e444ba81931756282a12ec10306c22e541b08365173202441ae8361068a09743728b6d12ea2d7c5c586a90cf213048d442d7832601ca0dacd911ace08a46c04103820606d214fc66d235908c60c989fc82071bbc1bd810306c20d945b7809112da0ce45b686a50dc6064c4ff8c3f1756043c9d28b6682071bbc048835d06c20a7c1a1897516be0ac41608193141630fc081826d023208c4569429f86ca0d841ae8091053e30fc08786a706720b5c5b086e317564e945ac42d786ba0d941b08091053e30fc2da84d7025e056401583390dde0b5c815876d06860b048198ad520722bd491683211e1d0b5e26b812f02b21b8c3ce87c519a24e0c33583cd224e169c8788280853f1bbc1a2829f05ae24444fe8a0d0dc60d0c2da8f59058248a217bccd11a790a7e1a2829f068a0b5e16b819312d50b5e16b82f5832625da16bc6e307d90a7e286833913fa283437183430f3a279c3e286bb19a24e0c8b6866b091e28120dac36116d20d745ad86ef058206d4503812f09ae3ffc1bd8159020600ac5ad86ef0eda0d0c5688aef046340e491941b586c22da41ae8b5b06ca2e4c33c86a901220d1418687410f8e1b342f98b5b061a1cfc6688323024a050416089710dde0dec19c8343159a2e4426e81b50b5216742d38c8d010a2b44014804f0ecd06d61e690bb0cad02461ae836106ca0d140da8091053e2d6c4498b69112a2e4c33c82d70dde0c3439f8d230b2242c45c384cf24120d0c11885a90626449a16bc36506c206d45c98b6906ba2d6c14f8091068a2e3c37083ec853f06d412ec361172102461b08091140e06d6048836106ca0d140da825d0a1a0a7c4ff8a0d1006200435382c1067a1b8c88a87c515923344198916d0d7a083450285cd015e240c35d89e6853f0d941b08091036a097416b8b6f05ea1b7c3738b9725060d0c11880130b52449c14f84cf06250bd61b2836105ae09740da8b6f0646348c19e82c10d4e227c44e84c906ba1d445c684cf24120dbc7d285b51f922aea16bc1b504ba1b8c1a291150f96021c3e285910cf21a94264850d230a109c1b090b107da2d9c4428883015e47f45b192f916c90976048836114160d941b08b9906c206d412e834507da2db212ed283036a049419c83230dbe06d41ae836106ca0d145b68b99058219e4372882b06162e5400982310e7e449c39a8ac90cd63f2419882f704523d1a0dac35d06c20d945b081b50dc62d7a0dac09106ba0d844fe84c906ca2d845a886a9110221fc12e850d067a1d445ac81611a46482484b80af06862d5457381b50e5e188212ec35d06c22d7a0dac88110fe14bc97c8427036a2d5a048c12f01223ffc0f8911a81230d84441835d10fe068c09786bf09ae210c04885c302b203e48154091825e40fc1b0825d0122224c44a8b75170210a456b8b7c812304bc1b0903f04ba109c1ae8091020a01d416b843104622d5a16bc36106ba08c45a9425d825e4b52048c427025e34641b08101017a097416b889501210b5e1b088928123109c0828091029e4b9a12ec427020a01ac81f82d705ea222c5b98787089210f45c18b790bc6097420042f5884e0414035903f05ea10c421b888716ee1e1c12ec75304ba0e7217ac427085610c421b8b710e4e2dda16bc88908622232134c1610f9908c61b0816704d208c44218883033a068c918426986c20d940b3853b0036007c2a68549001a21140d9821d1c9a07c4401832504d22e949a985890bde05b492e8e5084d30d84442801f0a9a39349e54231846204bc16b423182c20d841a2816704d2105c33c8231212e2db45058ad317160cec1608323061a069c088860505e908c6134836116da09a420b867905fa0d840b0834502ce40e4118833914162b4c191830d0582069c39f8e9b1d122b2416385b5066214e42a3909d045e08b42f78d6e846340e4134816106c2059c2d9823114162b4c5c5833b034e0444709423182c216cc81c82fd06c2059c8db85b5043a0b04118441786c20d945cc426982c20d841b281670eb60d1484b82690e7609a41a287cd213a0dbc018875c84d30bf400482c5212e09a420b829f213a1b8c5038ad100620c940d382c11d351d6e691816106c20d941a2816705fa1d6c1b790390eba09a43b48a0d15aa0a7c19182c1034e145c74d85b502e11da617e81c70dc21b8c5038ad1171e0c940d38e891c2239ac0ee85a70106339a3aec75d0ed2277c190936e8ed30c8c1f68eb7034e) (ReplayFast.packedGroup 6 0x6c00a8773065620b4215850b230a1b8c41c432b8dde040c1bc432991ba47e217bc289034a1fbc4198cb711290a2613d828905ee063c33c812306a21aa447e832315950c463e7877305710bde0c788aa85130d4413d81a5001a152400d853b031e2254641835b0686088c438904904d909ee0d286c3019a15242a187d3100609ec30c86ef196e1fe41448ca3100909ee066880304f620141448cb70ff10a2606688130d520be40af881b0a1a1b8c56287c50f96021c38a92511f5a202c050828909f62032144c51f07ae124c97c427b819a0be41ad827b0bea431c40b427b819a0d9c3fc835106b60334409940d06b61aa43648feb0f8a1bbc6418cd11036205c1a193b30ffd069636180cd05f215242a18265069e17ec3118329034a204c17b852904f60284144813b0e4e1cc435d84d30dbe2044405843108250a262fd834f04ca153400f8543002a0b2440281cf0cf229743e4872905120c441608ee68623099c7aa83011ecd0a262a4801b04ca08941448f1d06023c9213dc54900360994112854d003e150c00a8fdd059220140e7831104f60b0478e427b84f609ac76e43119be237ac1338df885ef150c2a482650c46006c11280cd05f200543fc80d101520ff47028df1041e1ffc6fc82671bd60c446fd832b0686380a0d2c6c30a861524132862300360be40668015034a034417b43fd8a92006c13282250a8600540e7836d1c0a3be413d8f3485ef17ec2a4801b04ca089417b81451bfe3c941358f6685ef17ec2a4801b04ca089417b8e291bb609ac71d42f7834a4e8c2fd86c30a92153435782f7106623f40548c5908e60cf470142f7869e1aa41c0818f0c12143437188df24c219ac17b87c4834b3bf41a781a511560d3c35488b30dc6139c45291570b110ca61fe83290fad0ff6066915a86533bf406687d3069e0be43f181a58cf20eb452e4199834a0662136c5b31d1a39f41168d6a819b007c2a6826d05fa0b240f884d7070200342a4853b0b0e03341a190490ce623d4357838b10820ff4239832887fb007c2a682fd059212cc34d836f058232621c5c12f0e750336470826d07161cd400f854d05fa0b24066875305820972066c5490a8607c4136838b0e6a23d430c801f0a9a0bf416484d7220e0b0412e80cd05df0db41b8425d85aa1d741778e9c819b005400d80cd001a153429d9049035e07fc40782a308d6094c1fe88cd27a609747dd862b1f711d7616a82e51d391cd61c087a087170e042c3854d09ae14ec1c584bb12dd0e2e2a483d90a8607c413687350c320e042c3801f0a9a0bf416484d705f214ec7ff873b0eba0db435786730d3a12cc239838b10830d241a5883c8717152400d822527a60e2c79a8fb306563f6a3aecfff0a920f641c0858709ae153429d875d0d5e19cc34e84b306e211ce1c28473105f05ac82e475d83e21cec1c0858705f200342a6801f003614ec00a8673079a1b7c3ae88330fae20e441887b388720c4a3aec01503e2006c39d80cd0a920f642a1826d0e6a186417c875d101e11ac15c83fd119a4f4c7f888d70bea3e1431a8ff28ebb0dbc17e800d0a92006c2a1853b002a07340d782a304460ae4131473b8036005439d47358702161c2a6853b0dde19cc1e6426d83e2135c17c854908e60e0c00d8543002a1cd43d9826d22f64a3c340872706b61e1c06682250c46203c235875d249a10c421c84371339203e03d85ad25451d7665a8c5719160e2c141897284db0be40068549003e006c2a1801511561f8c21c826d00ce064493693db025e0d840818619203a033c1c5875c84db00342a4801f0036150c00a86ef0b524ed40c8926d187e0d841bd87010c4609b412b86568f6707c43d988ab0fc6003400f801b002a203a3c3c6ef2255124e249877a8e6b1cd445587870f651cd60f8800d003e006c00a87350f661f8c407c191214e49b23f3c6eb0d1d1ece2a6801f02661a042cf4735801a007c00d80150f0e1f8c0c8926d025e1cd23c3c54d003e150c00a81330d020d6c0e5929e8f0b135c945878500cd1826006801f0036005441c43b58dde135c3408d35076a182483947858dde135c89584bb222d1dde46e83128edb33c485f4769824a450c3ce475d88d643623adc6a90bea1b2239fc46b0bb10ff61c083850a320ff235dc4cf0d024ada302d22f254a0b4416d8eb485f3181445382f911ce1cfc9d181f11dfa1aea39fc605114e1cfc69a880e8ea7080c9a1473f8a76153417c867311ca23a4336800d02221cfc70c92e720911aee35d882e8e7f0be447288e90cda14ec2a686730222394c00f82cb1c91181617c88e5001a153400f853b0c0a203c08f8111064623a4339866d1ca5181600d801511ce07c4302882f025e1cee8538735a0560d84067473186ba0de217cc3810b0e239c17c880f0a2e063c696882e8e4f1a0439342f991ce133c17c88a70d021c9c302882e85f322f4160838111d21a9c00f854d05fa0b2419c88e70a1a00342a4801b0a760d0c2c3851711be21a41119049101e4a4c3358323021e0be491a87370b9a4642393c52902764ada35fc10f1a691aee0c887e68c0b063c0c8880f03e21f9a2e1c06f020916ce2d9823f04663c122d9cd9504523612192c5bf24c90bd62b793ae84bb3d847b782cd05c63d3c9918e348463151c982825a820709742d9850d02060d741b08365068a)) (q (ReplayFast.packedGroup 6 0xddc2ea8111184d01460498ea719ee058429490030962141428c82230a8e47c416581a12066032402781390a6e19cc12590a7017616a42d6846b132e1be41e780510cda28ec088837680a301cc5f3805114690f3e7de8e5f05a23f3a1e3c1431ca50e3e6948cdd05a234721c5d0dd123e110451743778df20524727437586ce0fcc1fa8e5886cf354c6ad82d31aa1062e1a183110126088c2df82f920663a9c3ac8cf703161bbc06480bb0a52196c32b8161200612c428285a70a32119a0c5c3430622024c11185bf0a8e14dc17c903301923a9c05d875919ee146c8f885291dfa058480182c9096212ec01485050dba1464234818b06ce03dc0768d631a9e0b6c6c7436786ce03ac747824d1f050d9e6cc8d6d0482372a0c5c94712a625244a7894d03162542197c0f101ca3662188c2f904910c16201846b071e101217cc34302060d841ae836f25fe087c819821d247614dc2a38007002e0b241399049055d09ce17c8273048209346bb8d9f050a3502139c2731db63e441428df684e708fc6bd82731ba10be60098e54855f0abc18282f9002639cc1398ec6860b399c74a82851bb90be61238d5f04e635c2157ce931ce209c46f1429b82020f1c07d429592a62534371895084fb0a54649413b86d6185c0648b0327fa1b3c8b340cf89ae441a027c0cf009e2302067c13b019e013c465827b86ca1bac1bc40cf819e04ec13e82f9009e0a6c21582af255a09ea157c5f50bf623141b3888485371b8c46442898856142c24b849d0a5e4424849427d809e22ea09dc04f027620a40c781f1101109ee28583d71e2626c43628789092e14ba0c5c50b07ae1a9479740cd8cf2033209fc5f50cf21b12067c0cf0277013c3f2813b0326202209dc04f0fca0e2c0c88828819f1dcc02780cf034a22e2067c2f9009e231421b854d0aa214ec2a4854311ba07c4404827b1196033c3b28789249e2322067c3a3019e10dc2a685510a7615242a188dd0992105486280a109c2137c87c88a31fba0c4441440cf8be617e42fa888511960d8c3f340cd8bea2d72048c515252501fe266921080fb3b146ea82331e81013e17c8091009e10e414480d3019a003400d801500fa01fc182880b02761fec029818b019e200c05382af199904ee182813b0122034c066800d002a01f403f82f9009e10e414485490036150c09f822510060a6c05381cf04f904fe18282890cfa149c09d92b7099e024406682f9009e10e48c4813e860b02440c9804e853719f42a6801f06be167a13ec01b002a033c2a48543253a11ac30e8def1bd209f4704413b819a0244144804f00fa19f4375813b095a1a7c0c985f301a6003400a807f0dd60be421c85490a9a15442a1853b1036202c14d85a908d6205c2ec88dd1f12493c06e87890eca2f0a14dc80b01a6003400a807f0a8614ec2d787fb2312193402981cb00461c6a03ec2890dd619f429380cd09a64adc03e813a827f15242a685510a8614ec40d88170eee204209dc01f002a4ddc36d8365027d01f6144867d0a4e134c95b86eb20d619ac04880d322e60e0c1c080cd002a0034944807d079e161417c804f087215242a685510a8614ec2f9861d06c61b5c35181931036205c3fd850d11ba0adc32287a519a20dd2027c2890cfa024406980cd001a15242a6801f0aa2150c29d801510261bac1bb836523b61a3c281813b05920a6c269917311f22374027915300f9013e26988ab07020e0c2a18015079e16b442681cd009e33f469983051a3d0a6e04880d3051219f417c80cd06ee0d94375868f23b6140c09d88ab1026003400d801500fe234421a80510316033c44a80a7068e333a0c5d1890e7d04ee00d801502760c7c0c5829b019d0cae77e832e85ef1304869428985f20334048828901a615242a682f70d5e0cac1f6850722ee4a121f6c0cd102602440699285067a45dc77e8517115623ac2998323058219b408891cc86ef034c942432b81a610e4371915b03261fe418991770a2e204217bc8fd019a02440c9881a851320740c989008123024414487f50dd603343e982f70fae0ca61b2837885ef063c3f742898122033417c8289103a240426489090a1a0bdc41586df0dde241421b852f0f163344194848f11c50ca68ab832885ef24242a4853b10fa16242f788e30bae153400f82cb05ee22dc77e8329831e20f217bc32305823e82144c6eb105609ec29d80cd051200342a6801f0596412417b92f30cfa149c006854d003e14ec1b2835f0d62133c08f86730497181491782d305ba092a17bc5490a7617bc33e86eb0a4e0e04006854d003e15442a1861d0fe64ddc36d83650d62133c269811f0ce623342328ff71cba237447742898dd6502213dc6eb0ee609ec90a83630b120d0c1bb427b8dd644642c4850306861f320d2c381070a1464953409185f2003400f801b002a069414482f704f60ca4048832b104649b46418379068620e437785890a1a20dc9ef882c865732dc77e888086531f8c77e87d68123003400f801b002a0244411835b24d909ee0d2828904f60bdc19487d70fc20cac1b3c6ef0c810cae0d2828904f60bdc194834b0a9215342a885430a760d9c3f84329869619e426486a905f215242a685510a8614ec1958329196e225c1b3c8dd07d90ca62a4854d0aa2150c29d883706521434304432b869619e4354800d003e) (ReplayFast.packedGroup 6 0x4dac3b948978dca48722a6c54d02860514681454d99aa052471042358a9a08d244ac21d2066025c0c14891805a49ac8dd83cc911f2c3c1a88a6a911b08b47178e3d05a638c2445c02d03fa40e2444c2471dfd221e4438e211e4e0b7c7874887910e38ac1688f1e910f0bac1698e1e910b0b4c43c48839c4e220670e82471a9921e67858d8b048e3cfa43bc22f1ba521a6434822d047638e2434cd4f045e356242ac1bd0a724c8a426c21f043a14dc8254845a5ea15422aac809277641222a8c5550aa1210e08a8790908308a411f8d8c8e373a6478682331b4508d638d8235049a43aa11acd63046a35f241ecd73045a3a0a41bc6e500cd208e4118837188d19c672a86711c3520e61208daf059e36ea41bc837048232741678cae906f32441678c8e90473254411882d98f6091c6344823859e093464e481d8d020c7a40bc07b0b5a082a16dc817103a38c416d8f46903b0b9c1678e2e902f3a247228e0c8fcb1f946ca481385a631aa408cd751d3208b474247f18b561fc2407c2e7188d20360f18e889017091c75948098a6e14e48548222900b3d747bd82d31e95200e7ac8f29045a36fa3fdc1ff20851fd601690388fe70b1c1628547002e088a3f8c1e50a091fa6120824719791f966e482411ad51f869208241047e37521dcd0ff0771191e22786468edb1db48b147d78dce4e4a3e9c6e706251f3e2608bba8f6300c49918539035d1ebe1678334826f04dc85747a594b2295a3d0c5f7205a139683884e48eef1b9c572477380d605423b8c515099e1e423b3d2710232448a39fc12f0fd2420a39dc075203608142b2820882b7107420f85f30142056c3664735858e3f2433393c28e634214397c161212d01c603881508e4f19ac157471f8206420a38dc54d1d263c241198d9c8e230b3c1698ec88e17402c98f45a58b4a401236ec6dd0e163d5c1678e968e170ba41698e868df3363c1698da08dbb3da474482dd1e8d1b6e7a78f6105a63e1a36ac6ef224e1d1434f46cf8d720f32356d3bd0d2d1aae26784bc84af15ac12b81bc83371b9c0cd46898d561ab481292068b3f23547d541378d561a2409b93770b02072c008813d0b3d1b1616a932304b91aee0cf81a10541062619082c1068e06ec0c446a38ba23eaa347c10f02a239543a986719d6e0b44754419b8886066c8ec42bba6d20aea2b0c4cf0ac219c434b464da6a214ba322c34713ba3b8a315c323231918761608cf88c371cbc35b4609895a176483545c18d561a3c1ec83cb0b8115862b185610f21181600480808bfb04cc81f45d98ac21a7a15dc2bb0ade3ae22e1c291206516ce1498251247511d62d98c630bb21d4c2d98c630b8611d423893a88bb332242d98c630bb2316c2d582d1190d12c625884a502b117662388477096212940188159023d17262b7869c8aeb15d474541ad805e06b22d9c5b3191103762af86510b5d016601c80dd00b1170e25784a50d3916ce23a82e7059e316c9918c868b5711d423b82ca8b1b129498345778aee3cdc38f85fc87630ec41f889470b5626522c4c22b1b8515ee113822f037a353211bc2370af635f411c8d928af7093c11d8f02846f367478482371ee515569a99295045a3c8a2a8d3531ec915362a6823f048e08b4740454d8a8635bc1148d888a8708bc1208d608a6708fc1238c7889f70ba49b144e7898a1b02270c5672779137e225844f17d5133623892ee8927005400d80ca88cf130c56343098a324482176c2ed088e110c4cd42ed932a113c5f442d585da119c1848e1305d2395a12ec25d1d3a0b5212eceab04b911ce9c2846c88cf0bb418482e105ca386221acf391b2d06d60da84351d1208b473c4435847e08cc78044158206429a047c283011d0dfe013837e865f0d248344057804a015a079c0f3065d104e22f85c2830f0d940c343fd8d121b521e5c67d136d0bde0d283ca84a7142c17b421584a608521fac5b923a90fce30d804e87df09549ac439381321722146c5150725027e146809f0a7e49921f6c4c126b50f5e27b87ae879f17142aa43c7800a4412157c6e3270509ce288916c840315ec1008771187107e629a85410cfe166c388867283df117437787b083d738741198d4e83cb04343ca41dd83ba076c3b341e39d66091c6b341e183c2078c0fc81f503e633ea0f1c1e119ea3b4c0fb8eee83c307840f181dd03be34920f1c1e11a1607947b141e183b6078c0f08d1283b307ac0ec8e1103b6078c74841eb84e607ac0f381ef1db109ce7358e6703ea39ba0ecc1d303b21632062c5290a0a12c40c24035976242dc1a180c5006a0744028824b055e09cc1bac5bf0de50abe1b7837484e703141bc810306c240cc91d8273055d0e2e70d8e0d1a96385c123801286ef10ac4d643758316088c188c5470a6e19ca17cd225123e29242238a3683170684003801b012612a2062c1a1018a087411183610a8e47c416540c5801e001c00b801b0e160b12028c029207214dc0038222806b0d0c67b81a10a520be48f883112066024c06480c501763a9c111804f24de14dc2a385bf03160b2c0b090030272429c25886730a0a092c28c8035005a0824028909108ce0ddc1c783cf0716349c1e3814706e90dde125846706ee0e2c693837507de0fcc1758db686ef16a437c83770cda0cbc039437785620ddc5278a450baa39721bbc2b11a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x27044df86e313711a2609486888eaf29f45ca418195c2060456d46ff86d24a1a040c081010a135c3d6457393c21b8c4f241818dc62b8a013c3b3004d01663ab8180804f009c2ac80590dfe15ca4cac99509bf111426f437786ee269256ac22720452b4e018816e95a3089c97a4acf8cda0ac24cac99508864b22566c2270bd926564d2844913292b2e9b5816e887f483c5f7843f17fd2b1e21f89a2957b2f745df834717251bee37d850494eb144c9cd48e994ea30b44748c0c94eb29d45a285d116552a7654a879d15111a6629c86988b8f171c357405b8d52016c3e288c494eb174c2eb8c0a94e300ac9a74a5988020ffc2808a00890f121c69f4a578d4a15da405c23f101529563fa90390062054251ac219037928c603a9183222d04562689023022a45ba517c355222927e64fc8a4f0bae28e24fcc5d30baa28ea4cec2cf1b1d13ce2798404914704cc3409139133a4fec451907a93170f749ff497f8f8e1d043c1452b8dde14aa12dc5e704b5029e2fd842f014e2952064c36123ae03249064949892e27e43da43ab8f524ba20f3c04f017a079c1f943a988e20ea41d584bc8ea3001c3a848e58ad649623a8c3e122410176354805c8a87091c2a146098dd623921bac4bb0c11095612a837487971bac1e5468986923e721dfc4d5077d15062a0897e87db14241f640cd8dca03321ebc6e9281d01761a5805c829f053c1eb44838ade120a036c6ed00d915de2628750850b0a142bb436b86d61792308c5fb1291076e1c1838503b517963448610838b04f40e2831c8b9714542e585e50229239e473898b05610a3e1478622941b11c49b3905e9407019c5c781bb15b5107e20f804e929717444a545dd8bba4aaa500cd3f0bd127e655c90c093bf013c902451f8a3e44d2298c4d52445000629886ff00010f262d383c893bb106c18e47c1892e1f024dbc13100be056220dc4bd08364fda4d9d0e520f126c65e390cb17a126b68448480933b1a0409993fb06350eee2c583ba8bcb179465546bd848e1af2271c43309c5265e12a92fe92e7413c88c496f886228c24b3c0bd20a5253e8658a749297110c3214021a296031c0104949814e2f0a482c443087a2fca22dc45b25d523e6043889691d71e7c8b147bf8f7e4762474c5d50561239e4c585d5184d239633e916a91c700b412c48dd982a166633c859891b74b2c23448d98bee4de246bc3d525951cfe081873e91ab0f3433d867282b7057c354835102b523469e09118919b0d6c4cc464d8a1a1a9c19e864c91971bac9aa43b58dde0ed2415c68127851d1601784048c8b01dc66f43b5a0f616a426b8781076917263778ca283a7074c0ec44e3815242e2212c6e520590ad62ed9160843315942e441db884a013a0dfc7450799007622e801c830f177410c825e819f06fc54e81db146a061c6048efd174e19e46018c070a1a1b8c15a8073214e0d1488a910d082a04bc5e486a911b623640678c3f007a0cf4674805d2296138c5fe843925ad0ad68538345025e061c6048bc90d52300c46d88d9119a1c1c96a88cb2309076e0c38c09179206fc54e8efd174e300c60386e30c0106fe3228ba7056a300c603850d030e3024371819100e617f45f384d725162b644158343113e2ca40d381db180a162c0df41db8dde076c863482b8c8a2e9c15a8c03180e14345e4818718121b8c0c880730bfa2f9c3548c8311c22dec602894119e22b0a322cbc9030e30246018c070dc60b5e1a8815f0d52234215acc03031e28d20c3cbc9030e2a7415a8a3507b21bac46d88d9079645a41af8ba70c2a2dec1a688f50cd6300c603850d02be20ac594820f1f9219cc16093f50a8e1b9c296821f180a26cc78b42b5830e2a740c78c02837f174c15a90ec830f3bf45d383650dd64f6c51a87e71792300c0c3883f04fa06fc160864516f606dc16b48d1867a017236ac5a90da9233646d88d9098e13245f387071469232e9af8be69193098c12c936726291c8e352867902520d5c39187c50f8e33443a086b70d7a4e748f748c586a21d6a2fcc8c5183e17e45cc48c58bee2e120d8c1d903c200b40d844fb9c623da416f8f46840302f422d810081a30c6406841f583ea220c12084fa83eb0b3c1698ec283b707b475b8e9903ea076c76082011ce51c463888fa51d520ba47e248839aca3a1c1238ea48e231c4475b82dd1fad1626916922a8aeb06d436e82cf05a620f2108c8691105077e0ef8271042215d222cc027234d079e1c2858883ab13b4278809a83a723140f38c3903aa3dac0e98ef483ab075422c48c59d6e3a640f981db19de30e473941ed83ce3adc74c81f319dd079e0f68d2b03ce345a0f6c1ed229d10761c18385083a013a45ec8bd118a36441228dba918b093c1218f64917b3d6c6da82471f8d1d661c18385009e116c3ac4607a61a2a14548834b1561165e30385970cb91d6620e87590c1a0e4c20f48bb81260402203c657080e081a233c50f08cd229658c8b35164e10f458d458987062294027431f863e34dc53d834f1561016e28f805a846f08dc45d88bd045a162245ec8bb1e5a090c6c448bb848a091c1178d82917309c476648b7a11e05f2453d039005a03ea452c45b083d228e100831c8d0b0d6c15f899889533d1c74d82411f410c7e69b8a908183030425441c1826640240e08685063e042484a489fa072) (q (ReplayFast.packedGroup 6 0xcf4160815f0f7d11fe2868179068614643e6816f02ba1404087811b00e6130464c86790d4a44548c287c5084e164423f4c998a1a473c9e648178b5a407440b807b221e47d24bfc32112fd324e4e98273139932461a19018991f0d0c48e461b8ba2186c90e4c8d86863e6a0abc1571511235619e819a8a83081c2a087008ccf0b1c7e486670d350b5612e85b505a912de46a869e80cb019425b4c8ba616019a4c1c679098e260a644c44b23ed2c661e681e116320762643c33d064e4c5a2cdc59b14912af655e8be506962da21a9c35306aa0d5c53d435386a62ac2395cff50e564fe263dcef11de64c149cf4c7996ea1b845ee4c6b80ce1b845df4b8389ae2e0c1e6869b0ea6442a631c321060d316e2858509019d2e264968b890c0131661a193c898af064c50c4c418aee2aaa61ec18d149530265118a4d142a4a0c16b415382360e440a947b7943228ec17c879b0a161edc52986790f3a0d2c6044c398c0230ba60fc601137a0d94375883f17f930562648601067a066c4d44c09a3ee1f1c24c9066980f0cf483f4c058a2e34b25bacb7517b1300e5568bd905ae30ba5fec2c1067a3eba5e3c90b122a0b5c4924bb7976e2f0c5e34bb792462edc52545778d4e15da1fbca9307ee2a325f9c19312752fc60c9921d1265018e28c845f00c5054e0a9901e97df16d48e982c497d7064454a4b99888a2e625f4c98f243a26222bbc33d0aed2f9e8d9830a8d131aa433c868897cb0d5455e4bd18ba21b025e4d3e30195238e47193a6978f4bb45574bc3831e47425dbc19113b12e9e88a866d26ca1f125d2c18f25f91d1e35983550e8e44524bfc12912fe2b12391c5d10e45124e24983f2915b22b4686415783222612008c5b70f2a00440ab460599a2130a008c0110c092e662278aa0972f27344e489db22c6275a35ac66b0d6a42f434e4837906e2f125cac457037d2e365c28ab70dca2aca5c5c5fb236106fe37791730b4e06fa5c4c93b0dca24fa5c2c6e70dc62ad25c1d36916320542401c8031f950eee02386aa80a7014c1dd4b818bee46c25b0d07d13b92b8e371899081830d840604a2b8c4e3e1233fcd6901f50e9e33f83a6839f449c2d487010ade41244488005039e4a724b7ca2b086e25ba515ca3f089228aa543c67906aa2a1a56cd321039211c42a0497786aa0d1c51447d796c21092350cb0d161644ec5844613885a1a822cdc6250fad150e2cd8976894b12bc252443f848e150a214c6e50c250bb621f842885c3034c17641f785c22b8a013c1f7004d200e1b78f5a883f19ec20f46ad8cf62b622e5c53f0b950ec6113880281d303a41d8457ba26e49c2252c4a50d59150e2bd85428b831bac2e04b7f86b64ec22a0c67f0a8106c60e881b0907b46fc41e41dd837207724a5c6e712952dee2fb8b6a96cb17cc050937a90830ed4377836d06f112162e38504884746d422d8423017e183403a8cf7090a0a8a064c60d01911dc61d18770902310f4533471b83a649a40f6465b848e2d922cac71b1082204215ac4610cb619742ca82b496f313040394b77847e35325bac6e70dc62f8207fc67d18ee44dc95980ff223123469398a628dff0fd411a46c78dce1b1a20dc471099e106a374c6e92476234218ac15f06290da61b486ff009d1dc6267906d0ee12dce97d87bc8d8f14349d984370d8d2d661a4815f01462d649614b71958624c218ac34d258500d618a80348dff185c37f4b59a11e3eb236cd23b0db1192e325923b0469130e3708b5888fb144c23e4281a24e0a0223ec389098619b4844847c86d30da42f24b6f8f3a019a52cc39d14b10c269578f4313c1002e84e800b0a0200141844b6d8ba6175c550400ba13a1404850800b06112dae36486cb0d4a1aa433c8ba096cf1aa419b4b65849a3a32422cc4b0466319a3b4c8450369016e0af805a81e314843b440db81e2036c80840f181e2037c0758cb88e47144c39140e581ca03ac0788cc296c71aa48204b618f3e4e6a072cd0b01ca36421d5d113075503068f880c096bb42c40394b598ba229d25abc79f04e52d560ce823496a7334413949ad8a2226b25a5c53516952d4659790651a0d2d3e1bb89b8969714fc2f7442997e22fd460584291831269630780668217042c16247578eae26925a3c91f0dca249221fcbe5087d214601681ae9097213c42886e31095107e267866f0d2d0e161c18385083d2d06007918082c74b9c0b187cc964f0d6c10f47578eae1b945934b398b52081a3abc9c30dce2c9a178c75716721b941784b3997261b9c5cc4b2f8ace39ea594c19313852c9e4de89b90dc226ea110c5350a6e08840e54b2386c61792135c26b280d2c6601692f08d2b1a3434a908b01012c5601490390a6e464a3bbc4f1225d06060c093b90eee2b7a582c519269104de1af81369607468457ac92115e706444eb47d78fae292c3708a4c95cb4a64339444da0a2228a176c44d05d901661d9805895c70b3c1738e4295c3133433946d9a7821b624cfc99f0dc6266a2b9c57313c51aae23886aa91cf239c06741978076065a56dc00f000e020a56cc66f0e1929f61a58357152515662ac819692ef07e41e648b992ee25d437189708b8b249449186e3123d0f3e14983ce8b03430c8154221801e0882135c26b1bda099c6f3426b84d622e2147c5c50b020a3a4f2c6630b8d27863d4831c934b) (ReplayFast.packedGroup 6 0x2eac18980ce82af286c5d58ba30fa62ee20a9c6e7130e25ac4bd86a50bee110c0a98913099248743c48ab923361b220a9cbab12f21f4c03940a780d2029c0ab8bbc814f01a405381532349075e336811109cd054e6488069014e054c5df86a50a4226044558a85068620c44708ba900ce31ac3038b9d0a26057c19e84c30f6a1ef43878ab903ae2dac8608baf0be6128424d817d0efe028446b4153a34a2d6c5df86a5150a0d0c470806718d625043e28cd102de2e7408d82731769029e0348c9105de029c5d2834302a6238403341538dc60d0c17c844f0722272c412882710622a04189815315050e460c882f98dc624b448987e3106225ec93a8979067a0ae626189490335029e0348c91151501a6648834300d2029c61886790572323c4708b91185a0d542fb82f914962f6c35483ad0d990be605380690572323c5c88c9118620d0c4708c2d0bee26ec8ab8c0d088e23f447d8c59221a30fc5ed85b502260b0490d861e857301a40538aaf137630f40348c91014e30c45578357025219e447e834305de20c41bd8c0d17b61b7c0af82c10f3a01743e287c70b221d04185832105ca2b7464688171846119c5fb40a786860ae44708c8f22ae029c0348c9105f24a0c55e91150f921e9c1c88371020618045ec88d917950e4660f898c85f30d0c15c88e1191e029c0348c91137a30bc5c9832305662f7419e8f5a8573029c0a0806919220d0c94191b90572180454842b9831a24e416b898c814f0d0c15c88e1191e455c0348c9105f2029c524891f0b3628dc50393090f41029e33c834311c2323c8ab80691922316420a910d175630fc9418abd022644543e28cd106a60e4405383f7067a09cc2618c2087ef230445f921b17a50e46067827317950d4e039827313190be61a182b911c2323c8ab8069192229345c9910d17562f94050839085730d0c470806919220be417782b906a62ab454f86e10c0e2a4488a833d072f18143e2435386864a0c60182d70e462f2a15cc2b9106620c44ea42b98a320d0c604883105724aa2177cc9106860bba17cc06919220d0c5588a4d120230bc17c88310c0e4a0c5ee87bf181d0be6648806911fe24044de8ab106860d4c5c980a305f20e440a9c72502a64ad21c8cc9100d230bc60785d1137a111c5c982b309ae3094336839115be205c5fc846d072e156a1c8cc0f172630bc0e8832103761cac60e852515b231ea17ccab10a322fbc1b68fa717b901a61a182f911c2323c8ab806909920fdc6488b29032619e44ba89bf0eae269c1aa85f70a16110c8d842f980d20fdc5e1406986864a0c64883f708fe455c647834311c217e4351867902c212545278a0b1032206c51d82f9144e1e6c21289770a161edc35491f70f8e0c84768849909821d044f18a33061e29142d681b90a2e0e4410492bb02e601a48314495868623840b0915718b2420c20a910d175630fc1a28c5b02261f5c24a84c111e623c461380cf2436440460b47d78fae2f7c96c8c108faf113c5c046a38cf225d449189bf0eae269c1aa85f71756142c2218b79236117e61a1847f11c2323c8ab83f71922270c5298909120e304c6198c59221a30fc2228be30b6a044c160921b0bf2187e30f84691f7511fe1fb847f19220d0c55b89d9127a23845598b8d089e2a743e58087217e323455443f78a1a11fc648834307ee1a8c37188e10fae455c64781930992180433c8989131e25b422185f706aa46c23ebc193171224ba351c3f708fe32441a192df22ae23849418193132630544e043f7868623843518c9107ee455c64787d7068620a417c8c0502d31a94371850d02d20cf43ce83130f8a033c66891d9148505a633c89ff144225dc0b4482982c2455c3718c59210610548868bab025e30fc1a2810f022644543e287c90f9616443d3808710520a7c47688ef019e008446e48298dc6113c2fb82b3217e4fb406747d78dc61434414891512322484488833d0ba21f5a414c1610dc6420c5d58c3f068a01cc0878ba687ef1a8c371847f192225741a183f705dd1d8e0a9872487ef1b8c1a18371068a44543e580870f8a3344286882915562e641fb89cd160628a44e843f799a21d8c92d85870cd60e1c69e83f695571f340b7815d0236273419e805c90531b8c649882910622e6485f8a8f154e033c514c33d098520c61a185190f9a061c95d816f263613f427b85010ae228a2414c82904e620c2514d065118525761a1892f12760cf43ce805d0f8a057466887cd23b224ca351c34311c211fc648834317d24a0c506852922ae0584351895c941b276c55a8a97089e0c4c6468aaa8d47145c39284cf141a2fbc5148a51147a0cf416086a292bb2f8420a895d187e2f8651482f90626291a4aec10f0b6a25745eb8c290566301a4aec50d098219b48d6859112ba1e2c3dd852f04e6113c5f04be9927e24944c98757175630fc353833d00e6043c9d24bc786862382461cc5909ae33a43d690a488ff063c23f8c9106864a0c0c881291246270c93a89910cf21e74160815f0f8a1f1c02e85910e820c2c17282e3235a3234039447f86862384648834325060644286817906862f1c93a847f19321a9488a87c519a232745f484c100e6496c2c38725256a19ac1c082af0d6e054c19e85d111852fa664c91150f96021c16b8be8993b0b5c4c44c999352264c4e087bf8d4e))) (q (q (ReplayFast.packedGroup 6 0x1a498d92e72792044c16c80bf042d0b6603484d7136e4c6c97381f119d24aec27593c9203e1f341b8837b0dd60db434081330bfa4a2c16c8d6902010c2635288ce85df291c51e8a5109820a7c2c9921c85c710b430985f50f4618fa170c5dd04c5085e03483711a5e085c07d42d988ca14944ee93230f62471a05fc0bf13bd0b365249163140d09f613e82cd01f604148ee93e308aa226c9d381af0a6e0892166cadb11c608942df853710a2098a13ed09f08be238c080809304fa44ec2c74217a6364e9c10b82910526076c81341a589a601e42d682090a820f4c9a04063834a018a159c3812076013a051c0a3132a266c56389b883ef07dc17182cd1c1d08c6228898a838b0b647a3415387ee458a051c4df05c101a603480a302a63bf4557893d038a3bf436f81d50461071605180691dfa054c49e8aaf038a08c60c989d8838b3bf441d834320a234d420d8c831552043c55190cb06a62a6a0abc4cf0a55054e1a188e1014601a477e834302ae071455686e102a62ac20e2c34300d2055c0518efd02a62e120abc0a300d23bf40ab823112720acc77e8aad10661a041a181c505de296c6438a90838b3bf45568a9f0686054c0e242b380d20d0c64180a300d23bf41188939155a29ec159851902ae0d0c9728a91067a200c6c981492576035c686932d1be508c60348343190608c2177c34306b650048048b7f20ae0b0c982825f04c6085c8f1428998822a5a118c28902ae028c11881930992143403486811dfa24ec4958933127e2fc422185d10d4a17dc3c5878f0b2233443d384c30d6e1ad42678b5c84630a240ab80a3032601a477e8493127624fc0348efd12561a041a187d50a3214343e6816f257624bc27b91630aee1f2c039808726622dc20abc0a300d23bf41a1815712722ab44ea81d508361bac6418a9f038b2ac453d831f1521055e03483431906028c14482ef038a01a477e823113ae276c4e889c90bee055c3d187ab1572021c8748497112d08c614480691dfa124c05181c505de2e64340834318b2135c09985a120a234d431b810f022628341a9846d0462019467492bb09d213ac25e839106122a4c1898aa6872329dc4a78a7886130acc2fb8d991f0a035c2bf8df4846301a41a1870506124c8c3d8823086a734d42d0813309ae1a0434993f119d24aec27484eb077e2d82177c1c500d20d0c6418efd0836275c227868106861fdc3fc89d70a3214343e6816f25762e5c4e684f70f961f4c04389d315864cc44e741c580d23bf41a1890b0836054c1c840a3868623840e280a3051206343ab41c5868623840e2806901461b7c144859b03ab135c22641c586862384051819100d20d0c0a98756814701a41a18c830686238417781c5137601a45c88353181a028c5fb8441185a11b41598c3d17ee30341a190510732156c61140a3838a0bbc5c8834300d2054c61889bb014623ec47e9187185a17dc1598c3d09a601a48c3834302a63bf40998d350d264fc46748bc9257607546fc8c5518a60e9c2c14353883630f2170c2e117ea11046054287984215dc5ec41d78ba2075a0e2c1c5031a01a41a18c83050d0c7e8b185f705661392143c06905de0eb40e28425088e3bf4361831f0d4a1a041a188e106a64c0c503828714910d4e352868120a234d4087835316fa2e3c5c385d10cda09cc36087c10f690d4e0af86a50146119c6108273067a0d4a233c6a5067a0a1a223c6a506862f2c5118b690a2641444708bd517b219b433b8cea884b01a477e82ef075a1b0c18f86a50d0207141a1841b2606288c503828711c22922143c0a302be458c2fb82b30f8a1f243e58ac90e521c5419a828702fa0afc0dc81210639106e34083431a6a18dc0a787cc875b01a41a18c8305de07140348efd0686054c5268bdd17260c7c19e90511a6a1a9c0af80a3184a043c1398353a6ae1ed424c92f6838b01a41a18c8305de263414489bd068625c40e288e1134626e417cd1630f8a334424741c585de0a244de8069068625c417c87c519a2263435287ef0fda0cf40e2835285f31a94675938f13723aec4d541c58a320d440af86810f8a2b2419a82bf0f9a4aec0b784f7257e047409e81c508362782177c2ef032201a477e8bc300d21a041a1892309ae414469a8637114623846418073029e1bac4df897509821f344e189a7112e1e2455c916313210bbe0c88289031e01a41a18c8300d20be41a188e105de0e4449289191242244448a86a5067a25844a04391a0a234d4039810f09820e4435293e107590fde47c87ca875b26244c7866d17a10e464e089a911aa264a17cc5a10fa10bbe1a1850d02de043c3e684f709fa146495d80691dfa23842498681118624944908911122a1a944a0833d0f964e94043807315864cc448b428980d20d0c0a9c35f2041029e8d08af5031e2fca034c343192201a40539157191e23840338153177e26045de8ba916b631ac80b8c8b088e17dc32187a31572458c5ce415380d20d0c05388e11922054c5e28985106e315c1a188e100ce323c5af85f722ae2eb445888b318b244340978c3f092a044c14480211765055e15985f71295054e1a180a700d223840338c9122ae323c0a9819306862384033844f0dce323c8ab815705de174417c89fd141e0acc2fb925f22c50be60b09083082a0d1415985f724be2dea177ca111736) (ReplayFast.packedGroup 6 0x1c643da87bd0e1e1d2428f877d0ec205f45b38b35011e0f5405090db084200e41db8b1e827b0e5484e90cf1a0a05bc09e867106de0c6a141c4cf252e1a9428b806900261f143e48ac919a21dac19a871909b60afc26c85130b9a19c459586ef071a2c145a28b1f166a10cc803427d8cd60d44352851710de004c244827d0d921f143e48cd10ed61c6426d84d90a261734595934905ee2cd458f84010746109c208427d86a2057c2f9827d0f6a1c3c3a4817d16ce0284141820d15de0d6c152427d80261c6426d85130b9a2cac9a48b35269a41ba13dc5f326f909e628692ce84b74f1428d42599a464822059cb3d016629ac587827b168609644f980b314d6004c77e860115fd09660598a6b214e0d1409780131dfa10549ed8aff16861e7416087c70f961d040438259163a407428d81bb18c50966435886d016629ac77e8aff019e01cc00982258896493c15840cfa23644740b340b38026033c5a180b315fe04a40c783570cf227cc587879d03221f1c3e580730e821c547d680a11a5e0b0420b851a816702cc255815389ae228a059c4ab09ae2c3c0678b4302f2223c009819100e61bbc89c80b30bfa4a2c59f804d16662c745f6851b098e054a067c86d10d61bac0678aff06be4c3c2e084aa819f12ac58782c105fa1bac436886b0026135c1ec88f50c2a1cd47d2868f03220c8472580730a3646f451840b390da21ac009825b163a085c06784d7167a26dc263843d0166488428d87890f1a2ae43af82591a6a1dcc7ff901f024204b40b88225017213b413c8aec84b321ac436825b163a2cf42638217019e004c21e92210f1a1d7c3c48ab909ae26dc059851b0232446c08983e514d602e413c8aed04b2232c5a182b1114633ac3778b3e84f32cf4263801308b6182407d8b0f167e2d0c026858b0d520ee212dd3f1226e444c674425995fe04a4112c26510da0ebc10b80cf15fe21ac00984d7167a26dc2638c5b087a14bc3c4873d0166146c0e3832103763bd43c186eb168502ce88e8d2f016633a210bc4550ecd03be07781ae83b70ef41e184bc838307047c08f8b0c523e320e0c1c10c6618b47c841c194563e0a0d7cff10c6218e47fc40ef8c5e18ec7f940e381de03640718db881df37f40778d42834b0d6c0e0418785523a3473a82791ccd05d682c855f0c89058e1738e96820f024c1c990290a0901be11d8f0c80d3408c4214043978e0d0c021405b83a63e5c0f6404380d2010c1b8836506c20d74081837b068a079c36f915702c24b9c691805b02ea043c904911b0a0e01bc08381a504b2061c0d784c90a5e1e2455c816316f62dbc5ef4163982630ac8658bfa820f079c02d911b1a464824087834500de0694083816302d21f143e58591010e06bc858822503af132491c41af884e47f4176416996f64454033416382c613240b480cf17ae235461441698aee26c2083c107035e29040678a13120a05a20d7c6a5035e2d4c3e282cd16f606aa0d7ca23143e432c50e406fa236348c90491b70cfe369c6b4806f0b01041e1778a4c80b714f40ce854b04b5010e034837b25ce1b7c375931b020e085c021805b1906075c12c81af0a2e05dc267811702ea232405f810101f6076c720920325e2237a12cca4b18622ef43008bda83af016c02183710526240c4728258835f058c0d7828703ae08965ea8601176906be60489d482c729345ee8bbf0c1e309202dc043042e041c0348371068a4b9c087837b0dd61b7c0d78163155e30346168a4b18622e446118bdb0a46048c02d916308de143c0af86a918361f143e5877b0b221c541ea919902fa4b6c5fb41af80d20dec375837106da1a04021931b0449058e1bd86eb0086085c08386df02c606bc143827d152215dc552427d83ae2f545c380cf067a0e5c67541d78d4a15dc0eb8bca835f288c5208b570599058e5268bdd0aee30920a9c58b13661d6a083c06926360dc41bd86eb25ce041c10b804302a6145c0bb8019099e045c0ba88c909ee06bc64180bf02c506be267817706da1a0410c81af04fa206c0c7883a82a7010c10b810706e20d141bd86eb0dbe316c0a98c83051213240c78ab715462a545598a8908862eea144cc5b1476289c5298a4f1432291422187ce82a7061c264818f156e2a8c54a8ab302a629fa0c3ca3b144e294c5278a0b148a110c3b64043842e010a083c21700d24b9c087931b06f61bac36f8043030e320c083851702ee133c08b8175017e232427b8163820203ec72088df0d1619bc15d86b12405041e0b1818f05121a9408382d91506180454742d985b2269454942d98d4a075a0b1c2ef0d4a058c0d585d10612284c51082d713a5061e10b804300d20dc4973810f26360dec37586df06da1a040c382258a2e05dc00c84cf119208640d7827d0a9208942f3890284fb145c0ba84f702ee48243d49203075204120c3c1870992063c14486a5020e09f454788d5154d09f60eb85771525041e0838a8c830f0bbc3528163030e06ae51293e11485061e2e8830914420be45024163943e041e9f080ce808701a498d837106f61bac97380630f9a0acc27b8501020e15c40d5818720ca058c0bb9209017e492c07d925700861aaa0b1c06925ce1f34083837102c6047c07d8031066506ae3e6810709ee146495d82b3263609f41b682e124061a040d580fb023e407c3d483ba842f)) (q (ReplayFast.packedGroup 6 0x2bf42f984570dde134c2d383c9227619540d68cd8819f00e4009819114c205848eb8afd08720c4c15840cd807213042848013019a2bdc0678957089e06442978a610f12058455c916315ce040c14140cf819a2bdc42c885700162be400980cf14c21c1c15880fd8aee27a2067caf70d5200e4260850908de147400980cf24fa057c07e852f25821e24250870f0efa05ec0be83d525b62bf207ec07710b2215c01c8427088610dc07e8afb21a22bf2066c00b0072130428480130cf2033458482b10d4a04744ac813f14c60d5c0c7918513d6109c851413f801603345848679007213042848013196e059c2ff8079230a427c2218b0a823b1a940668679007213042848013089e0644297827914c61e242ff81611572475c09f8b0c819b004c08e40538c02243a005c0390a12004c0058ac30f163344029833904e20ac2029c053019a00e4284801300162b0c3c48ab9057640b43ce895906e2040c0e342bb8072004c4ab8af70322458c530810306e10ade0c88a60850709248eb80a108522bf2029cefd019a00e4284801300162b0c3c482830576297c029851b034a07c41584053925200e4284801315861e3c3d3878d0ebe112431283af09820adc2c580530c8e0e1c1c485cd14ce14649c242bb801600e4284801315861e240668efd050611241d784c1057606440c792c112aa243c33a835b09ae069494642bba4e600e2141cab90072004c8b188d0838f064453140cd80721424009800b15861e2455c84490562033477e8283038e33ac152d16314c50a0e01c850900160ac4066801315861e2c6688c83067209c633682ae838f00e43e98ae8819b0ac401c85090026002c561878915721d9406681c7158a0a0a0e3c03908921f4c57b40cd802603348b1902d15ed033665b803915ce040c0668aeb0491030e81d89f08017030c01c8013001606340b08d3b038e064c09ec13d12ad07e60b08d3b0dde449c32081f9039d071e061800b031a058469d803909821424009890f13d2112c297878915721e744f5418d883200e2005c00b031a0ac406181f102c234ec6918cb700b71bbc02d8543039d016e009851b038e016c8218b1883e302e44e3400b831a0ac406188e10d4a0ebc23c803900260ce413e87ff13d60c4c9f0847d084e043c4f7800b0209033e9f580388187063436180c302f221040c680cf05621a9406183af00721304284847908de004c0f8827105fa0d5c33c9145084646141d1886705122292138c0130dde135c3c285c90f02227c38d851a819f030c01c81910186004c06789550b92255c15882d712b1033e06783b512ad033e06182fd04ca004c37784d70f02073c158897f0a35030e01c8509002609c415281611a76443420a80cf0fb61f7c4ab8679173e030c4af40cfa21a02848538361068a10541d784790d8600e400982b10402079c352866d04a6033c43384311781033e0b08d3b019e0a2457d42a5875e11e401c80131252207c410828914ce10f4129866b0dde285a144c51908c24d3c3a8805f19d2002a138c03909821424009844b0a5e1e2455c8271076a2984141c79d14c509c601c850900261304225852f0f122ae43b281611a76443420a861104e2215c42c8afd018743dc061827599d230fa138c013145e0ac20c6c03909821424009887310ea0634537832b0cf2085c4fb80cf0e7e2594589834f1911085e19582b10c1e2c4a0c6c039042e09d40098039021e432c5968875075e142423c8acf235a16440c8878b12ca49440c64217807213042848013042e2cb421e838904a614bc335878d0ebe09c4537827d0f2627da13ec18f007109c601c85090026130410b8b2d087a14bc3c48ab908de05841958c3f0cf20ac44fb8a2f024a2bc43bc91d7166d085e10b8bb114dd085e43a88730072063c0c889f7158225920c6c217166d04f630089588173004c2bb8a6280730ac409e8a6d017206345a48b1102be00e458082c106921bac33e89f5064621bc43880130aee1a9c19e80b3066a145c3a6874f0ac21d0438a83071f5a09f49f7827116462bba13ecbef17f9063605c89f500722c04009818c807302e409e8a6d119600e45a4413d9dfa0ac405c89f5027a1cbc05980130aee2c4209ec13d12c621bc438908516020d9405c89f500262d240c6c601162104f609e8b01017227d45888013031a18045a4418d8dd604f458082b1017227d4588886f10e2004c30780b3031a29b482a83650272042c30e8aee827b02e44fa8efd0c7902e65888013017229b45d58efd27b602cc5808b49023b1e743e28cd104e60ac205ccb110172043c08d80b3056221bc43880130d4e0cf428882730cda4d5c1e887b5092e2c7c55c811716020f8c5a483512181045e0af92c481732c440098d351ffe2c0408582c105620b5c5a483d90dd61a3c725408f8266207201cc2b1011e00e405989f50026295a01cc039011f0ac419e8b10807327d426785170d02048c437887100262c440c6896300722aec3c890730d3a045c08e83870dde16142b18b45011e0e3458f84cb027a2cd41ee934908aa02e41fa8420827b0e8c4628433266a1f1a047cb45023a0ac4352886f10e2004c595905b11d20b8c1d58b348073258c1a8815f05621a94267851700d21a04290886f10e2004c335866f04fa4a5c1c3828321821b2424b849d093617cc09e8b2b0a26) (ReplayFast.packedGroup 6 0x41cc356866b1a7a1ed43de8ab9010e075c023834506b61b2452f85f30bf6458c5348a6f172a0ad44088a64808f00e4020818f218e011c537844314cd02f619c82b1007201040c784c90dde0dbc023806314c629bc0cd8a6680c7000c05985170d8600e4009852902c234ec3978cb704920df405e908510ce215c431859910a5011e00180b3007201040c7804700970acc531885b015d011e01c850d0082063c26480030166004c30080451dfa1a04a008a6f05ee299456184490f161e343268cd10ebe173469e8b050cd61dc453440458566298442b80ae8083010400180b30a2e00e400987fd008a0644487806313de0bdc4f689eb098e057c1a884cf00d2011c19c805d056227a4286804b0dde27dc56184490f1219340bd85cd160a27c2025c0390a1a133c4f587fd05ee27b400990730cd634f499787bd057e021c33892510912030a023c2b10082018c4f780450f9a13dc3ff800301661ff490481770032133c4f5847100260b5c19e89e90f521a0464184bd13ce0874025804704d5018e1588045008227ac1a8806313d200e400180b30a2e11c4009833d0d02133c03482b913ee055c8c386ef0b92146c0f680d50f71018e02089eb00260b5c022c0410ffa1ffc00180b30026271c0b08d3b027227a44f5879d0f8a3344022890f0562348c057833d13de130c02d89f6808b01040b08d3b13d2004c3ff80030166145c4f5879d0f96021c3e3874105821ff409c89e706aa19e401c804513de142c222852f097e1264263806906160c3c4f683210372146c2d68206808b01040b08d3b13d2004c00180b313d61e743e28cd1007201144f6848b0cd60ac419e82ae808b01040b08d3b13d2004c4f5879d0f96021c11280388083000c059803900262eac828804103222984531879d0f8a1f2c6688087008a299c9a2822514c9011692d866b0072004c2858d3d0561010600180b320a2010442b800b12ad010600180b320a2010493e8129008a25640af801312b21e743e387410cf2000c059811b24b6145c08a8fc905820174185833903ed011633c80030166414408d8013223a146c00591f310b60c845f3400b8b0e0e040054041800602cc2c383811756207c494800ba1de4cf495a40038082002c001804513d9000e00186bf0082002c01c801305621a949f08b088083018c00184d50266055408785fd00820ac4352803900264f84939406380061a048b9804513ee018c08782b10072004c352866d018e27bc28c89eb04e61ef484e850107d9031e26085090c35018e01c801305621a949f089ea808b09f4020c0031dfa002c01c84c10a12004c53280451252018c537844f0a5e1e2c2c8804100721304284813309aa03840aa40638016000c77e918714c9011602282b080a73bf400982a4808b000c77e800b14ca17f40f840418326271a001c00b00260334001804115f2019c57b82b100a6011433a86ef0b4e31dc07e405386a20d3c5308cb715cd011600180cd00820ac457b801316ae4302020c00b00721304284846f0a3a004c33c80410812013c022887316422c4c3ce834b0f9647dc09f8a6f042e1c1c4fb404580260ac402282b10d4a19e4005803909821424009885b1612014c8c2842b1616018c8c7833914ae27aa029c3570bfe32dc5314041801600e426085090026014c297878915721e745898b0908c60102029c00b00721424237851d0026109c0298b2116262cdc3ce83a50f8a031c8fe8a6e818f1aa433c815a80a7109c005801305620104022cb570f39010601c8b09161a47f4531818f231e27aa001c0cd001600e400980cf0cf2000c5898b0912b206445318045161a03242ff8053088a2c2c35090150be6028436587c90e52047402040538072130400982790561011633c8039098214240098439008a0d545c540458072064453184150083064c4f54003819e19e4066803909821424237851d00261e741a587c70f921f2c8fb87410ed6031c21c8965027e24a40b080030082011420a8052808b002c4ad80f1121e04bc02240f18d6607e428d4045a03a146c19087828083048424f8183030a02840208102800700e428484c1019e19e4009834b23ee033406384390a3a11bc3ce87cb027e24a4005895b0fba1f643e3840b07b603c4251890f032a04840958127221a135420a8717203a1e5c13280030a3601142da936b058206a40dd8e68827f1c54094815f02fa103437a40c780721424260867900260d2c8fb84270f3a1f14354800b08de1474063896512be256c1d2813f1252056e094815f266e056a09fc00b12b6004c3ce87c70e820d2c064895500a614c428d832103761c4a063c0130f3a1f142c880390a12130400581910326031c58d8a6913e213543cb80e1821e2b3c24040c780721424260867900260d2c8fb84450326064400581ad027e038480a887310ea29bc4fb80c727cd04fe532886110be04fc4f641ad90c6219453389ef027f43dc097914b04e9038601c8509098219e4009834b23ee03840c98191084e1e743e48729035a134c09f41ada27617cc3cc8531023a146c9e28a5e827f44ec2f9879913ce1ffc3fe93c50daa146a08ec4150a62096a067c0cd001600e40098af900ce215c42c8af712ae064453080cf217e064c21c89e915fa43dc9f3910c819f1aa40058af908f2004c3c48ab9019e2b9c1a792610d92)))) (q (q (q (ReplayFast.packedGroup 6 0x35b206ac043019f000c066c6dd03ea12a44058dbd05ba359a065cea31d7e0b4c75740c984ae22bc97a40c7a4923d1a061c5750b1102f602180032632381c6a382471be902e605e80b9018610bc21c8c0a81872d3c05ed29b017a10dc21d89a2817b4a6c4d0844f17fd02e660c8377088a3002059cf071b0d01f641e91cb1d2d01de7c78dcf045a3cf2031ccf70b863a9c062405ba4b601ca029c54b00b614f402180530086000c0d08b5480b7018c02d8043000601dc0d0819d03462124160858880ef06840ce83210369016e02180030a9e152c0d0819d0a8a14f402d806300ee22c4427835b034e226491b88c680ef018c02d8043000606840ce819f00ee22a442381a703a61b8c45a836310fe48dc450407780c6016c0218003034206741ad81370b4201f44258077034e3a241938801246e201a03ec1a1033a165203bc84b0552224c371889c80c7067c0ce82070086000c2a581a10a7a16a42f4823480b706740cf805b280222a44588b390086000c0d0819d033e211c0d3818710fe1aec30588b50dc6165202dc0430006152c29e85e9280206840ce88b100b6019c2e9807c80b722a403386e71161014e37785e8808333dc9e080410439013e00681a122fd012e04981b48073489c0224021801a135c4db81511a6205c200fc2092742081200dc00d223a01d4089811926e500563ce87c515920d2c021800306760b0400a833102ba083c38f401586760172006c03900420acc2a4853b008617ac006801f00360054025403980420acc2a4853b00861d642f780388043010c006801f00360054010804ba4de00e60218003001a14ec82482348043010c02785250a920e0c00d853b002a17bc2f4851922e200e401080cb02c20df2023c23d0005011611b825f000500e602784530c1a1072010c04f07e6114c1c2401384c20664001c039008e000c025804512d2064c4fd8bab01661304284812f221a21ec43e8013187e043c089811900422b3c59d91ad08724322025c0471dfa00e400993db20aa0d941588135058a012c029819313d227ac375861d13ce006430480b30f6627c2029c04727b6012c77e9055026a0b141588365008a004c487895712b215dc05980190dd618744aa404b808a00e43fe81930fb5011e00180470096232c539404b808a000c01c8191119625a2023c0450072011c15b8956808f01140c680030072004c0238a730dd60f6439a8a630d1e0ac435382c11c964f8408d80b2808f01140018039002606444b488f512b219ac158850d022d0116158804b008a496c3359051008e002c01c850d0026216c08b8856808f0114025811b09a21e5c40f800a808b014c02d867d00a6012c02d8047138e27ac01c82b10a1a004c02286eb099e27a408b866b0d35011e0298039031e208402d804700960ac403193c70a2e016c01c818f14c601dc009850d1a7a1eec39b8821008e2984315810f0dd6133c3f3883f15761fac30e8a5e80ef004c01c850d1a7a1eec39b87b50e921cf419e818f068a0d8c1af8a5f14c20c8c160862b27ea0c1c198810f02ba099c9f7817280c7014c02d804b0cd61bac267907680b7000c8f4803880a7012c28b80030e5e3bf4029806310f62c1c02d82590e6202bc0b3866b06de0f342d6908c80c7014c77e816124c60d9490f91f304de214a02dc2b10096016c02980390a1a000c009887b13f62c5c59d80af099234f45b98b3080b70584001803904024b549698b4d097227ec58b896709920cf40cd8b3080a70584001804f25a621f2025c2b1016619b401c850d0006004c029804b162e09cc18986a70f7a109c9f080870eea043c948838700b62c9426a807720e9016e1c380030072004c1c49251166240ec59d404b9196014c15880b30cda00e4260850d0026018c025811710b6217402d8b0b04a62c2405c921d25f22c4c3aa8b0c817300e43c58591053e043c89b405b856202cc02980130072143433680630096045c42e885b0982016c213846108aa117c2978b13161a2c243c4876509c61854574405b8a320ac40598053002600e4286866d00c6012c08b885d10b6149c26b88f5079618544db857b00b64ef43398ce90232296434c83e12821012e336846f0072143428e801315ee09cc18986a702be1ed43de877d0eea0f5494883eb00962bea031d3db14c64f6c40f88210072004c35393e1021e3ffc37583cb0c2a4474098805b01fd014e15880b30cda00e4286801300c61bac46580b90ffe1ff44f489eb0626045c21389c700a6487a05cc0b30072063c19480b880c7000c00989fb0aee2c5a029d21302cd012e28c83ec808f500c01c40458006232c4fd4041899a46da00cc16123ae013c09c4003800600e40208193031e004c49481611a7604f2001c2b1007201040c780450032298c01c8041031e000c0598019103e143426480130c020cf45308c8311c2297c537819b00a6299c3e582f7010e2b0c5324019800602cc00c80410a2e1b0c00981611a76348c65b817303ce4afc42d860110ad01161588003016600e4020818f0a2e1b0c00980bd008e14a40b08d3b0e5e32dc1be80c32006018c842810b0096011430e88528187000c0598517196e348c19c82b1099e01a401c8013068a040c333805b02d21f1466882af0cd61c42023c6a50072143400180b3099e01040c780131042298c40f860114c2) (ReplayFast.packedGroup 6 0x8d42f485bd0b7647040298475028a280441792030a9903460068043000608d4029939924060dbc2d4854327321c0403c806106ba03420abc07526ba194410541459892319411f8c8481a3010c1b78b2f0b52449c2a18701094a0d7c0ab93bf0ce6151c2f784610a321d44068934a812f1a041ae80dd0dde010c97f85c3043a48ec67b821f278242ac0078007012e195c29b853f0a8e16a414d8683138a072c61b831d15c241aa09fce0b045a352a06ec3b5233e1bbc39a8043000604fc08d80dd097619ec33e836d112a030c9cf823481bb0034021811b02320ed437784d70f02073c029800322e631dc9e180330b3a4ef43398547043e08d406e86f321ae0a2404090a4827f010c1da86ef000630fc84a92b306da31dc88c86e90dfd009e00690590bd2152c2dc8972802f010c0018027028a23a400b813f1dfa03f40c7882b13f104fe0218003004e04f40c182c1019e17c400b88e9028a408c98c805306720de41a2813f041a014467b884d0b8616cc198836306c21d3c07e8087031e06444fc8587003601cc9658757017242fa09fc043000601fe0ad8550802f010c0018027027a05140679319002e01fc42a8551027e060c160815b835208bc11d86f8827f010c067807f10aa009c001836f11d20c5c9898efd111644e40ad80fc80ff009c0218003002e0dbc09e88e9028a033c03f85f11dfa03f40c789f902a2222c04740fd96da03f203fc887045e2014922832d1c5e0bac7ab4017801a0dbc0a28027019e014c021800300a215544269009002e124403f8537043641240048071027d01fe0a280cf002e124402180510aaa0dbc4269009004e000c03f813f827e27e203fc0cf0086088c00390490aca005c001802700a215541b7884d2012060c0a29023223a4e340dc40178086000c01380cf00a215541b7884d2012060c0a2902320024e8400b8223037201fc8db807b254106e6051846d0db6091c6e38db905fe36aa059c1b910f202cc23d8880837308bc11d8434828b003401380cf00a6010c0018037237a46ec003800900e205144fc418b831606a4168843f1c3906a64448d7e831721a4117823b05a2363a0a2d319019e009c02191bd237600b4811856f000e010c001819904464d4c2a6814510d1009e00680cf0086062c8de91bb000e00dc029800900e200b401393190e0606a20d6c9111226472448a41a99a4e1b7c021800306f2066c42685c306c6036c07d8b471241062e013940d0316009c02180cf263206342f8835f0dbe22444158d2702ed062e067818b004d067e0cf855083170034021936b037a14e436f805320021b3a013c043019e4c64013818b1fa9009e02180cf20464c6400180270ade46f48dd8703000e0664111819b8aa202f416881928333151c5724027819e4c640218027033615540c6c18d03323e8416f8fd28337010c98c80030aa2009c02193190006066c17581928337010c98c819b000506660c682eb05a23f02013c0cf2632010c00188550332009c0cfc0bd05a6066e7c98dd3045a3cfa05ecf531b5e08b478d4027819e010c9d0900110aa06f41b79023263233dc42682230126005c0cd82a72596236c44580b91a7202f47f68ff30db6009c7f7419b8a7214d40b6816b03361abc30c858d0a4a0864257882e8337149c30b86d108d202e4659882e802f010c06790010446024c00b803126d6408c69788df023d0666067804302da40040de9319000632bc65685510e161bac992418b83323fec8de8703031639920ccc2eb05a6399442a8fc2832b0b446d7419390d2389a0c6ce631c8e0b4c728413f8086000c0c1813f06460d9c1238e3083170b447e141879d7a1f94031c23f1ef100d6021816104923bf40c5806302da00d20c1c0670baa174c5d64177a72a166a0b4cc6b1779033e067816902ee4c64021880919ee000c0c187950b6e4ebc00b81850a2e3a9c173817b0fe1060e021800301e20ba41798183030b47b49584183808633dc2d58003264605ac0b686690a0a05ee64a8c4e81e303c41268f93047e03c20bbd319019e04240b441358d5a341485a4109808633dc2d58003101a042416587950cd23b0c1758135021b20bc4168c468213010c40487f30006043408482c3216a19cc76182eb026b04d4706417386d20ff20b4d31902cf010c11a8002819f4c640218003019e08d20adc18f13f105560ad815517b62e8437288cb17c5056e5ef806711962dd20aac6e718f2232c5ce413f8086000c4fc811111cd04f695e8bcd0ba62f3a09ccb8d031e4e52067d3190086000c09080ce81c331cc63a8504819f0384067804319ee4c64001813702da05ac41180ff06f2141433186eb0b8d04de021800305b604d492e82471aca0b446b341358086000c093ce17048e4ac2090c121024e09344ce8d90824f3d4c1678f64824308fc41c40e186de033c0218cf72632000c08e80e1024e0484411812a824305ac090412b8a0a163425785d92779049e0b6812185b608fc120925d25610386067811d0086170c1b78cf72632000c411888301c205b41c582db05a2078a070c04300064c6407f836f24821c2c28283cf0a6e151c0b5911901c219cc75c80fb0202133c1e0848c823b010c9e0811586c62792067c0432632033a07fcc670a66311207ecab30baa2a8a078cdd304823682070d2cb11b61d5c05c80bd01ae)) (q (ReplayFast.packedGroup 6 0x14c0898043000633a4019801b19ee0f9c04a8d2f114e08d42f786f30a720b2c061401b801a00f40298033002e33a40b5911b0232044c0108043003603240ab801f017e040404d86530ca209541e6401f8086032400b92ff003e03741bc401f8086000c1b786ed0f4a09b200dc00d0066005c01e805319d2046402180030036017c6978093046a007c0de405f807a046c089804300064dac11a821f0a6e151c16586730199006e01e8053006604640898043017e006c4538017231205b40b5811b0086000c02f85b7277e208c377812a80bf005c0218003019a0ed42da4033801a00f40298ce902360f84019918f051100ce01e816d0232046c021800300ee50442029045073a00cc11a8809019900f6006815100be42543b9911d0086000c0298a55219e05bc00b86ef076a431c06e93c30e6a00f412a80cf824204da04fc37106f6010c0dc92f520022954022809f1a5d013e11e804514aa013c697401f801a14e429a8075223a044c991801f26c244e48ff93251a5e01140b69036803f003488e811300ea010c00f8d2f26e647aa05bc043159500860e8804314aa008204fc093044501ae7c58f71049e366a010c0210086000c11e80d503a2010c82c806b013e076465281c8813f17b482c81750abe427c2d7406b808603542f6905900420dc40e8835b09ae26dc0e681d9205e05d42af83f50b5e152c2df81590546104c08e4021801a00841b7805303a2010c44f80d5019e000c8778519016e08d467b85c3080a504407d806b24aa0e740ec828b04410086006805303a2010c44f80d5019e000c03b802103b243bc28c823519ee027c202941101f6017c03590cf073a053409688091331008606a807700a60744021889f019e0034021800321de146411a8cf7080a50444698119004103561da80d481e303c4761412d8a6a14dc111800f0399047609680be81ab1bbc1bc800d03a21bbc5c184d7136e1e040e681d918c2014c47080430006069c06e8735007a33dc2e180fb020201ac328901f01aa03fc09b811d20b906e61b780430006470411e85bf0ca622ec111404784c6011a0c1c15d18de32c416e8c9682bb05744098c7c82bb0b3c1748c9e82871384243939e82732ddc70e407780861a6405b80170a32451c03b902f0b7e16f434883f506de000c061902325ea095c064875303060ffc82680c7110e109c1c782770362050c50389ff140a28243e98a0a80ef010c34c8017000606e428c914700ee06d42c480c302d20b3c2b390d502d616ec2de8ae1028a040e09c8c46818b135c34e4077818a010c34c80b7002e14648a381b906de040c1f480030672173481192f5244e15ac12b80c90906024401685e902e216e42de816107fe109c063888700ee0e3c13b81b10286057426d87bd010e0fb49279091145905760e88a0b13b2289c8ac819114321e6c1bf83491f6103160218017018a408c12b809102b903160218003016e0dbc0dc826d0d32005c28c9147018605a42b390d502d61bac2dd85bd15c2031425a89990c0d05760ae80430d324e7c0dc800325ea095c00482cb018f221c06381b082bb02dc37580430d324e7c00b851903720dbc0818003067201f497a92270ad6095c0648009005a17a40b882cb0b72057413b888703620e3c0a18a4d1446281c02e9159142906e605b80430d32005c2df90d50dd616fc0218519263a1abc13f869d095e12cc385415582aa36f416e8da482ab0b3c1748db0816f003408180430d32005c0018053016e43549cf84cf0b7216ec2df85cb0b2902de02180b70206000c2ca85bf205e0f3205bc10300861a6400b82150ad6095c2f485bb0b7a010c0018c510a3205547ac80b7045a375c0638d5c830342549e14139845a31a209ac80f1885040e021869902724e7c27086df165e17a42df85bd0b76009c08181350371040e2678043002e145403486df000620bc08d8489096614941ff8177020606040d3832718e1040e944846b02060de20dcc0430dbe2cbc34c8139273e133c00b851500d217a42df800302d3162416d81b5059e0b4409f413980861b7c59785e90b7a16ec0138017000641ac07c813902aa05a41258891222205dc0d880c702860e3a063c2eb05be031a0d8c88d06cd060e3fd82a082d31b7c07c8043165e17a42de85bb002e1464417816b0b1a12bc34d41558a3216ac37d41398dbe03e40218b2f0bd216fc2de85bb0d32005c28c80b681f3129c259869a816f11d4282882f1a0a221a058c0b11e4e0b3c78f40b185d20b74787403d801a010c00191c123120dbc11a8b2f036a1654029813902aa00f407d8105269e02c405b86510bde06c41e685471f924e7c2c4936d257e0b4416785730292334a01ec00d0086000c11a91c1027205541b78b2f00a603e4230934b037e0a7401e82b521421ab484e82891b4d03e600680430006014c11a85ef0a8e16e416382a3190202c407c81bf2206030c0adc00d0a8e014c9cf92bf0331055614b80fb26962d2c9344139801a010c00191c106de08d459780530b52449c9cc81c3040e01e4901829726960e6c2f781990a8e16f49cf809b257d040e021800323820dbc11a8103165e009a081c0430206135c03a873b1a5e4a2c14b82128207010c00191c1019e14641b78235165e06d42ca8177064605540ad820f02060bc409c835b02d1056e00680430006) (ReplayFast.packedGroup 6 0xcfc3e68c8302ca28240578315041e1d246c187b50d7a3c0a00fc0270dc6000c00b8a39003e019c19589d7190628241ac8a2502be178200fca39004e1b8c001801f1449089e01381771486135c00688a282ef414452786c302ee089c490800304be0d6c77e89d70a2e28941a884cf0086320c03b817884bf3bf44eb80030d4a20545048359144a057c18a874b0bc21d3c56484a1092e28e404387150f8a0bdc91c817d0d92109c5b2896e844f3bf45794039844e00e212dc2270aa90106113804082e7089c0b94107844e1572034c227020d010e11380688007010c00141cf844e073a12cc2270dd1094e11386d884a3089c325424d844e1da2124c227164d09061138698847b089c67f4239844e101a11bc227101108d611393a0844b089c42a4223844e2132110c2271121087e1139246843b089c385421b844e48fa10bc2270b850856113931c80a3089c0284213844e4daa0fcc227208507de113832483eb089c24141f1844e1bca01bc227006d07b611393c083cf089c1c941e3844e46ea0ecc22721a9075e113932883a7089c97f41cb844e4ae20e4c22724d5071e1139264837b089c91341b3844e46f20c3c2270379054e1138d0e8283089c67b412f844e4122094c2272015048e12880028053089c01440fd844e06ca057c227043902962f18002811f089c2f7403d844e088a013c02700ce232c617832b155a023c01e8a49185a010c0018bd906a202945c7835b06e2005c03b8519050e05e42678068814b02940138067119630bc1958aad06a2057c61686a5007a2924091808f0086000c18a85e10e9e2b2460587150f8a05f49c786c9014209ec60c40a5807a009c19591a0811f009c03386df007a23dc94180a5184202bc617832b155a2f641a891a117b2009c1958aad02be00f4524812300ee005c616804300062c1460c808f171e0c5405488b6814b30b436f803d149242c43b78749004e30b4021800306562ab45ec8315171e023e0138ca300cd00f6013806720a200f436f8152807b30b4013806720a23084336851117b23bf4556803d185e0d440af804300060cfc0998273265e1ed415f8749062a23345c7403d804e232c0334027985a00f40138aad014a05bc08d8c2125061444336811717b1009e013803d1239009e5c7803d250602940138aad27b62eac0478c20804f010c0018c2d004e26e45ac8bd8814b009c52491a1007a30b49418c05050d00f601389b905fa30b4021800311ee0ce400b8bd9058202945c782ab068e083c5ac8331155a1d343a080fd1492183c191830d18424fbc1838679051a1b7c5018c2f157e150c01e40fd985a2f640218003004e26e40528b8f16b22ab410782ab05820bf45d5812f1842225433680fc814b30b45ec86a705820ce401389b905fa010c0018265028229240c38415068a0d8c1b78aad00ee1cd4617812902be19e4344833506421d343a78ac90e821c543e2830f1f5a1b3406f80a5050a173c7a9418782822924006837882832f640138c2d11ee05043078c2100324682013cc2d0086000c47b801b1492061c19c801717b20b0430783230d4e308404d8aad065e057c1a4828d185e0cd4375874f004e1c545828fad183202a45c781a586c604b20c3c01b14924a0c5ec837b0dd630e20a7c0430682000a09ed2831e6104c69de84e1270103f677f8fc91e15023e5568c2f0656023c524801517b1023e0218003098a0444616866d068226b2006c00d1ffe04c40a8816f00a6005c03b851902e214043a28032801b006c021800309ae046408d805301fa00341b7835b038e019c2da808f23764ca40de9039204608642cf80650b4a00cc3e6813d08da028c7d4408f80860b540238699273d003607e81190036010c001800d06e2005c03b8519029e023c0bcc7e50cb6061a0a7c4d702f1023e00b80430a3201dc375801b02ce053c67b8637011e0694202840307824b320e3c33b06822f7a0a7d30d032249d207ec0fd0036010c26b8371002e01dc28c814f02ce05e69b581bd204608642d29384829f014c08d81192782087c67b809f0a6e101420183c1073903f63758043000600340bc836f06da135c3408637029e1f342f68a35047900360068161214e4434021836f0b861f342f68044801b2ab4375804300062acc36f83410a1a006c49d8ab50d4a003407e8aa720a24d14549806715320d2c4c140fd8d4a010c00183410cda4e94157810f0f6a34d455c806714fa4452006cab3003624ec0218003106a005c5508b9901fa17b47ef8a7508da1ef40068087217e2a9a0e1c2391e0902c60588e771d060b4c73c41bfa5063f9a01ccb150071018e0318dc88377010c0018185071505fe0bf834f22c6137449b417f91d645d204dc053013502d62308101016a006c02180030fea09b40bf81bb1b4e4272006c00d0ec5030600680c0837700340df41b9801a2d420bac00d06d5055e00686d4826f00348324071801a01c2096c00d0bc904860068578823b00341eb406d801a01b206ec00d214903560068ad68193003486140bf801a1852057c00d278d027e0069386813700340574095801a1ae202fc00d2109013e0068ce8807b00348274033801a407a010c00d0aa5007e3ce879f0c41006e0068043007a044c08c80530036007c80f87cd013e17b4021804f0005006e00d801f89ae26da00dc00d007a))) (q (q (ReplayFast.packedGroup 6 0x20f40b2c2eb036905160018107046608a40a2815d03d60bcc6d041459896040c0b6816b264634fc2c4805905ba3682081c145020608cc1148c4c82bb000c083939f0a2e000c8a3816882b706f4000912682ab031c1b382d11b61038e07181551acd051e74d8c6d001d04a64c88beb17b5048e0b380658dde01da027c04f09ae019208fd3f1009d02be3e68165015d02e621380b92026028a07ecad301f9042e0b787cd005600ca07ac1e703da1bc405740e989ae1e02073cb2f026d0396377837281b314dc0cc40d58dc609e2062c6e102fd02f60d08172813b19a42e3409b8492000a046c25b024501c610f800280d30764001405983e2000a02bc03d000500b60d186650041001602281d7238100060d9856f03c600dc56a802d011a4ef404e810b2752198c000805900ae336c61a800501b101660e88e3900e2041c31285a907d2031202bc1b3011a042c17a93a90a8e015c0ec80690335015e000810b2752151c17a808d00ae00dc0e881e3005a2b540d986250b52082402c83e9020e026c0cd8e5b1cc2039c0e384591bb1016601b85a90c4a000404681d115aa06cc05e8e5b00b2398205ec0370b521894000810b2752198c04e856f277a074456a81b3017a016462e8d55045a001471140bd8002042c9d48663013a15bc9de81b301aa317c002400182164ea42a382f5011a015c168800103b201a405e4001836600dc56a808d02160bd49d4805705a203d408f814703a218942d480e5020e026c7df8fb701ce0002072c03700ae16a431281b315aa023408582f527520b4407a811f03a20fa4074822d00d2039208fc1d11ea63d3403881070c4a16a41f480591ea103d608582f503c600b407a8d0882172b540d9929881eb02742b793bd011a078c01682f52752346c61d8cc10cc608b4680800587de001428240e99b5a01646d440e59e32016478a40d999aa08b465d40d59c4a08b46ab40c59c6e335c02c8e32813b13b40d99370813706546ac408d80d2173402b81b30ade062c0d9866515aa0232048c557032d023694c93a8811336341178dd480af015c2a8806983c6001c56a81b30ade0352002cad503c6001c002856f00d1015e56a81e3000e00142b7806900ad01c6566824101224e7a034c51902b6023a02bc11f03c600b4004800715aa00dc0d984f10a02140c0f2805707de07d4330810704820fa41ff86252656194c328846115aa06740e880e5076201c42e2809b252601cc0888d53045a388202bc4f115aa06cc94985510252151c9d440258d020312007c00f0006092c0ae875d02d605b40668d3f018601dc4cb821d007a462437785c70d5a46da007c0250006092c0ae875d00a6006c0b5816d019a030c03b8d3f042a1bbc00781b90501009606c8105038603640658ce50dba03d40f980030eba092c0ae80570c4a05b406680e30186009403483e9043608540f6808904ca027404682bc80d305b40b58ce500d2042c750406987e203a4105894680af070c06c80cb19ca1b7407a81f30006092c0ae875d02d605b406680e30186052402b8ddf00d207dc1488e69040a0c5c74f83031285015e012808b00ae1bf41cf809d07d24c6206cc1c300061d7444180d900ed070e00182cf05d207047ab41b7836e0ba41678ca0836f31fc1698c6c81c705540db404b84ba000c36e81c100ee012c0718eaf01b3194432983cc8097097400186dd0386070475a866d1ace012c6f080d90132060c638824b00ee20bc0f691890b8e041c9a580730dde1ab20e1c1b50005038e12e80030dba0704025842701c601dc08089bb0a5a1bbc75b41c1847e05520dfc5b1232a5012000c3b3000106de6b282d31ae5037608c804f0f5a03720d7c3fb07f106ae64d82cf1951064607d88da82ef3e7c75782dd1f9d05d60ba844f08962a620bac931089224ea0b0c027031e007a09dc979041e25aa08fc1b302e1045e0168219025d042e69f8569011d016e02d891481df144438c40d5833200f2068c60b023903269638072818303040648f7904563cca064c245038503067ec8f2b045e3db205dc235079902d69b88404815321e47c9823b1b4102960e080ef0c6a06ba04dcf5f1ec60164685405f9b66357416f8dd6806b026c0b0909d00a6035423082010a5246dc9a58105017600ac02f811f019211dc01a8401226649541ef86590cbe1b4c31185350afa076c1ce403582c2427402980d508c20414015805f269602ec8db80a515a208f4068803480cf39fc6b6822d1d1d00d60298161213a1184082802b00be029406a91b7269602ec11e83450169007e001806713ae007c528881502c202a41b28efd0656415400b8035095a12ec0858519144a0b048e186eb14122afc0ba81b7018204ec27f9253060902a608b806713ae007c52882690151045e0018a4f067e2892033ca4f004e143403340a9959a27e437581be80cf02a4512819100ce293c00f8a51022e19ac33686eb0cfa1c3452140a9944a293c001817712420644033801f14a21b7ca048a09062a1d3c38a8fad015228fc941801700ee2c120c8c01f119629420bbc191004d007e52780270a1a1b8c0018a25067e007c033879d0f8a334438c8ac90696205433682d70582290c4eb83310032083c504401f944a007c28c80270dc61434352822702ee097c03b81ab0626043c213877702e1097e77e89d70006) (ReplayFast.packedGroup 6 0x399200fc015127d007600a89bc80331d4c34f4009923e245400c892500120d8c00189230fa219f4375860923121b5c096891b003e13bc363856116f1006600189230682248c00180190bae246400a801d04d2242a00ec923000600642e9801f123e245401387c519a20abc56485cd0d4a005400e835102be0cdc19a820d045e03041698802804f005400e80090f3a03944894019802a007400480190f6a2ae448a879d1906244a00cc9230d4a00749c4891e8013248c0018009124a00544888915018a238400f40098012000c1b286eb04a63bf441f81ac8013000c4888019055a0aa400f890d0dda24444918259122a083c19f8009027900664858911124624541a6815f062a1d243da8923122a0cfc3538911041e006400f86ed06f60964782835f122600240c4890c8033248c48a93b3123d00560138339003a1484014802d0d5200541a8815f00ba2614286818f122600f43da87bd0e1e2ae404390c10d92128424b849b0be605f491c877d0142103c21383d5084225f200ac029002a0124489892d0a5200b40298339003a261452b807308e2145c0018019027625ac07a80c5099e0cac02186ef00123a140d38942809300a400a892d00922eac0394049804e007400a8029130a00b449686a906724e940878c3e802b00b419c801d0c021e7402e87c509ba334400a890b127a00f619c808f2401005601682c106960ce400e879d0f8a2b241988003041e33443008053002a244400c892304e601ca016c02d122a00f4024892e807b00a44bc8357007901268538345007b2644016802912f2009c19c801d222a1f1466882af0cd619b402d402d805225e433c802700a60ce400e84c9031e0c8c49780031322295c03984cf003225b43a38355128a4fbc06a82ad084e055c4c740298052264477e893d06a2000c3408bb709ae18dc1da81d5022e01dc1b7817880533bf4014807320a2468c00180270a2e133c02190511dfa007401684c9031e00f437791870a5624c4042892700aa0c9c695403d8006005c49d80770ba61b1c3268935046205d2016c0270d4a3bf4001833912160d440af802d12220314961801f0e921bbc3da872720e500b677e800306720d6c2e480a700ee4ecc2e987b51f9a3af43a487ae8053009c00e866d067203bc3de8087217e1ed455c87490d4a4e940878a571dfa000c69a891512160d440af83150d9245e448893ef0b9218c40534027867200744dd86a50006009c0398a570cda03bc48f87b50e922ae44c6879d13023bf4099893906a2057c18a83350d0a25c2013c029123e007428b80031376263430089811dfa24e41a884cf008600f44a6852b005a009c03b86ad0cde174c0b3836f019a018c084403d864e069c756836f1d6d00b63408003131a26ec2958b7f004e03144b84029803a26ec268811b0f2e263449c82d720a2260200ed2830d861d5c014899f230e038c33c85a709a601242e280030dbe002414a81a7064e007445c82a90d661d0c3a087210f8e07ec026918b01d22a1c52e86a51321007636180490b8a1b7c3ab8009052a0c9c00181a700a60ce4014899f0b4e14842e480e30cf2049400e80590cbe195c02884570c0603640f48683007a059a00ec1ef003a00b42ed8136805b134c2d3845d0d2e165c090866b083e01cc23784c502220bec39987390d0e1bdc1d090610295002600185a9224e0de4000820701020a6414586570cba002422e802c8103000c893800106f2150c0e79187012e00b40b340298d861d5c02480030dbe0ebc04080e9005216a44709127005a197c32b80010c1a0942014c6c3009217143ab829501660c9c02c85df005103a64d786e3135502063618049075e1d5c36f8081005a1b0c02485c5052a01541d78085000606f40d3832719cd00b602c85db0bbe000c2d488e1224e056c2a1820b078e00b45a090df0191020620486c30eae012400186df010202cc2d491270cae000410380d9851e059a059c3af0b8a000c14a808500aa069c0288ced0fd2338a028c003006e054c109805111be01cc08880b30325020636188e10ead00a61d785c500060a54042802900aa069c67340498dbe1b0c26b8757018e228c36f86c30eae031c00180490f0e449c2d488e10cf600049cf823902cd012636f86c30eae03a414a80490b4e4fc40e68b1880931b7c361829501c6000c024867b221642547fe8221034e0c8474d82c115c646aa024c6df052a1d5c06380e909ae000c63b869b0b3a00dc06c8119277a069c1908c710102012473581dd1d11038e4c086e313090366001803709ae054438293ad275e0364064c03d02d1031e26b811b0b0e4db484a9131005e45cc89f408f84e6032202cc059018e000c2df808f046e15ac10a814103a6041c12a80170096060c12581b7105e46242e340c780b216fc0018107011e15ac2b386c4816306cc0b740598012000c002816f0013000c08380590ad6095c000812f00120b2c0638887036202c41168f5705a23da2058c0c702aa36f202cc00300b201f407180b102860bcc09c41438006059470540b180b2038c0018107264602c202cc0030206041c02c815d02d6050a071c00301c608b40a2810700fa05cc2c493230596383400482eb049905ce00180e3045a0afc36e40e3828a000c0818107188a05cc0b6816b264634fc02c80e282e7358c001815d1a96)) (q (ReplayFast.packedGroup 6 0x16fc02980310b1a06e400684b70ca24482006c05300621ab42678020801700c40a0800d079a002c02480cc801b000400880cf02da0032008c001028200c42db8fc9046e19940f281bb017a171c570817b05ce20b409a400d800205040048031019e208c0b5812b008204541bc400b846a0092004c0130062005c9fd813320f6003400484d700a618dc0058587078a004200bc00d1f92004e00d80170026003400484d70062000c063803706224efc011811902da05ac00c814d0052015c0a08705025612cc6834029801a002401b84d7006200f40b381030ace1a5425b40198006014c00c809f00b205040b34023801a00240188013018e0c44001803702a245342d387050191005e00984d7223e014c08e864901a2000c0068009006e09640b34013801a002426b80530026000c00b8077006e056425884b5004602fc28c80f502cd008e26b800d002e00660ac84b50962442c0a880530a324db406e93bf07c2027a009c01700ee146402980131ffe02040b8803f005e00ca009c00d0a32010c00484d700a600c40a6802b0236004c25b856d270a450408f40138d2a4954279400d80624f0c1e68003001207e4009824b0cf612bc07c88f50019004e01893c30cf641ac4158ffd1ffd00360b6816b0052030a004c0310012060400481510062000c110800909ae0034895872d037e01dc067400da12a0026029803102da046408d804f00124034885837520d644ac4da839d062201a48a080168013014c027811b022605ac0b6803109ae01d403d8009225631dc34d93ad0032168c9de93af062219cc034866302ce45042398099014614140d580e0801319ec34082c90cf612cc257807b00ea00c40298009001a141404c83e701ce059a004d3a90011003633d84b300a600342d492550d1a02542dd805e801b19f401893bf0799002601893c3079a080c8854005801200c400280b7008d00260e88009008a00c4002800306e200340e481fd004609941488293005a018403c8013000600240e48005006200e4035803b00b6093c6a080911aed00ee018800300120724002803900d6040400d80d31b3a37dc76d8f91011600ec79b871d0e1202ac0b08461208e15647bf401381a6004c31280a5007201ac02e8d9d1bee3b6c7c8808b00763cdc38e8709015a10240858464805b00c41b8804500460a4c1ad829106c20994004800d03fa000c0e481d1000a22f401c805502de16d40288129005a0cec7bb405d8c4e3dd4127808680a300c4001803900d601742e980511bee367476d8f53067e035c180897880bb00c40a7805b9daa37cc0488f7280ab00c400180b1001900e602a8247048a37046bc8d450c6a00e202ac05501d6090c0288ef71fc2077c70040559a9235ec6e88dcd01be18bc0ef403981be077a011c003008a088c006c031000a011a004c031000a011c018800906e2000c022821701f5002602a80db0062000c00280230012054411a800c804722f40a480390045015600180450062085c1b84039829200e402a8243199100e6122824f197d008e4568cc4801b00340188371068a011410680030dbe08240f0802306c60a441ad836101b625144a8892712a6250c19f815f16c61e72011c003006200e2006c003006200342b281ff01f90036022803106e20a2c00180af008a00c41b8805b01f6000c00288bd00e2017405286590172008c006808880bb0114018837100b6000c14581e700e21bbc0c8405b842e000a022c031000a011202acd1502923d92028cf731fc218bc7f1400580620164001816f0f9a146427e84f70a06086c002402580020154046802480630144001816d00ba2b5400082570062089402d81cb2282021202ec0850006048c0a0805d00a205b40b58065080a033441184890086141437593be80bb01440b6816b000601cc2db93230b6a19a409181410b1a1f0a028c6ef00ee005c00180970006048c0678003046e014402e80f0812f2b540404025800215440128210811f023c17582e91c19023e0b18e3c811303cc0a4800880a301449d7407f820a163c080405183ca42d2026c04d00a10096175802480b7067c03f855100b60b4c12380a8810f189c6cf405f88e64e1402f80a3001e0b3c065405fa70a017a039c089000601cc0478073010e000a047c69101990226348800300e602240468141009316ac078805d264619a4417804905d205ea02ec05d101a0bac0938e0c811301cc0018167010f08d456a8081010b1bbc00b402590f202a401288768103146405a405d85e6061202ac18d00aa091c02e84fa80ab01541b340738c9e01da02fc46d014605da013c7e1004e02246ea82451b8a00046eb805f025e14e47588db305a636fa013c247048608b47f38f4100023fec03980312776009a039c24704863f9c0008ffb045a3d0409785391d623f0c1698fd480bf00c49dd805e80c70ba4169814680bb017417582d11ead017671e82d31c5d016e2a8819f0df208bc44281a880ab01546d882d11b79015617582df1b49009611682470049014617981ea809b08fc11482f31a99009679f804d1c4e061c29c803115aa08d42a882d31e363ff401288df233901361758f22809303fc086404389f204c201ec475108a08a41168c44805b00b417282d31e9100b60e28f5a802706740d0801280431e04010402982821212013cfc305be) (ReplayFast.packedGroup 4 0x200141bd4001800201dc0044001800e00240018001037a00c489340098006001c000803101760094003c003000e014c0188167036a00f4081800b0ace01dc02c85db00261464007858902d600241678379001a04dc683939f236e42643318319035e004401a934b14e24d3c03f80830b524fca008c08921be32f4670822d19c5002e00381b500fa0ba40618103007a059c00580530062016403b85190bb6177c007816b0b6a4c8c1bc8efd00da0d6c33483190a0a06bc1f0806700fe14b400e80ed01ee358a007c007036a05a4009807d011e0134175813e8017005400180010022000c00380310016075c007801f1e89003e00880030062006400d822d001d004601080311bae005400180170021008600a80010005007e1168f98803700c400c8e3f045a004200cc00700623ca417582e905a638b474282251e41005e12b800a802b001c01885950005004e00693ae802300c46ae82eb1b7d003e1758f6a8017001c01880271f2a01bc6d140078006002c4cb805900a600c403b85df034a004427a80310016265c03b8641042a001c9db809300b216fc04e93110dba012c0e0800f00c637941bc934b01be026c8d58015003e002493b40118016016403b85df042a001c0a0851907de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29605 : (runProg 6 (evenMask 217) (s29605,get4 s29605 0) p29605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h88 h90 h92 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4066,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z4970,Z1025,Z1025⟩,⟨(R Z1992 u70 70),Z5819,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2816,Z7141,Z2816,Z2816⟩⟩,⟨⟨Z190,Z4376,Z190,Z190⟩,⟨Z1163,(R Z5247 u93 93),Z1163,Z1163⟩,⟨Z2178,(R Z6356 u88 88),Z2178,Z2178⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7419,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4708 u112 112),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1362,(R Z5449 u112 112),Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6807,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R Z7568 u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z767,(R Z4844 u112 112),Z767,Z767⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5567 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6961 u70 70) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7673 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R Z5006 u93 93),Z1091,Z1091⟩,⟨Z2046,(R Z5853 u112 112),Z2046,Z2046⟩,⟨Z2838,(R Z7217 u92 92),Z2838,Z2838⟩⟩,⟨⟨Z300,(R Z4470 u93 93),Z300,Z300⟩,⟨(R Z1196 u88 88),Z5288,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2224 43),Z6528,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7437,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z512,Z4747,Z512,Z512⟩,⟨(R u26 Z1415 26),Z5477,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6840 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3512,Z7587,Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4876,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z5661 u93 93) u126 126),Z1784,Z1784⟩,⟨(R u124 Z2668 124),(R (R Z6980 u70 70) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3825,(R Z7693 u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4256,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z5042 u112 112),Z1108,Z1108⟩,⟨Z2062,Z6008,Z2062,Z2062⟩,⟨Z2863,(R Z7238 u92 92),Z2863,Z2863⟩⟩,⟨⟨Z340,(R (R Z4536 u93 93) u112 112),Z340,Z340⟩,⟨(R u26 Z1255 26),Z5319,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2243 43),(R Z6720 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3184,Z7482,Z3184,Z3184⟩⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨(R u26 Z1537 26),(R Z5497 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2512 113),(R (R Z6889 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z7629,Z3575,Z3575⟩⟩,⟨⟨Z967,Z4900,Z967,Z967⟩,⟨Z1876,(R Z5703 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2718 113),(R Z7004 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3880,Z7728,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z173,Z4336,Z173,Z173⟩,⟨(R Z1146 u70 70),Z5210,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2091,Z6296,Z2091,Z2091⟩,⟨(R u113 Z2921 113),Z7283,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4644 u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u26 Z1318 26),(R Z5413 u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2309 45),Z6780,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3266,(R Z7512 u92 92),Z3266,Z3266⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4807,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 Z1606 96),Z5531,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2550 113),(R Z6933 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3658,(R (R Z7646 u88 88) u92 92),Z3658,Z3658⟩⟩,⟨⟨Z997,(R Z4947 u112 112),Z997,Z997⟩,⟨(R u109 Z1925 109),(R Z5749 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7072 u92 92),Z2773,Z2773⟩,⟨Z3996,Z7787,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4975,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,Z5827,Z1996,Z1996⟩,⟨Z2821,Z7160,Z2821,Z2821⟩⟩,⟨⟨Z194,Z4388,Z194,Z194⟩,⟨Z1174,(R Z5256 u126 126),Z1174,Z1174⟩,⟨Z2201,(R Z6410 u92 92),Z2201,Z2201⟩,⟨(R u107 Z3044 107),(R (R Z7424 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4732 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5455 u93 93),Z1382,Z1382⟩,⟨(R u45 Z2330 45),(R Z6818 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3388,(R Z7574 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R Z775 u80 80),(R Z4851 u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1742,Z5573,Z1742,Z1742⟩,⟨Z2640,(R Z6967 u70 70),Z2640,Z2640⟩,⟨Z3758,(R Z7677 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4212 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R Z5011 u93 93),Z1096,Z1096⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨Z2843,Z7224,Z2843,Z2843⟩⟩,⟨⟨Z320,(R Z4494 u112 112),Z320,Z320⟩,⟨Z1202,(R Z5301 u126 126),Z1202,Z1202⟩,⟨(R u107 Z2228 107),(R Z6548 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),Z7443,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4769,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,Z5482,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6846 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3540,(R Z7596 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u26 Z897 26),Z4882,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u107 Z1819 107),(R Z5682 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2672 124),(R Z6985 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3830,Z7699,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4270 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,(R Z5047 u112 112),Z1112,Z1112⟩,⟨Z2066,(R Z6052 u70 70),Z2066,Z2066⟩,⟨Z2867,Z7246,Z2867,Z2867⟩⟩,⟨⟨Z346,(R (R Z4548 u93 93) u126 126),Z346,Z346⟩,⟨(R Z1304 u90 90),Z5323,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2249 43),(R Z6727 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3235,Z7488,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z582 16),Z4792,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,(R Z5502 u112 112),Z1584,Z1584⟩,⟨(R u113 Z2516 113),(R Z6897 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R Z7634 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z984,Z4923,Z984,Z984⟩,⟨Z1884,(R Z5726 u93 93),Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R Z7012 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3884,(R Z7739 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z177,Z4344,Z177,Z177⟩,⟨Z1150,Z5215,Z1150,Z1150⟩,⟨(R Z2099 u112 112),(R Z6304 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u113 Z2937 113),Z7400,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z366,(R Z4668 u126 126),Z366,Z366⟩,⟨(R u26 Z1322 26),(R Z5420 u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2313 109),Z6787,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3295 124),Z7521,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4812,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1616,(R (R Z5537 u93 93) u112 112),Z1616,Z1616⟩,⟨(R u113 Z2554 113),(R Z6937 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3683,(R (R Z7650 u88 88) u92 92),Z3683,Z3683⟩⟩,⟨⟨Z1001,Z4954,Z1001,Z1001⟩,⟨Z1943,(R Z5791 u112 112),Z1943,Z1943⟩,⟨(R Z2782 u126 126),Z7089,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z4026,Z7815,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z4994,Z1063,Z1063⟩,⟨Z2017,(R Z5833 u126 126),Z2017,Z2017⟩,⟨Z2828,(R Z7192 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z231 65),Z4400,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1188,(R (R Z5263 u93 93) u112 112),Z1188,Z1188⟩,⟨Z2206,(R (R Z6456 u88 88) u92 92),Z2206,Z2206⟩,⟨(R u124 Z3089 124),(R Z7429 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4737,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1397,(R (R Z5459 u93 93) u112 112),Z1397,Z1397⟩,⟨(R u45 Z2335 45),(R Z6823 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,Z7579,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4857 u93 93) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1772,(R (R Z5579 u112 112) u126 126),Z1772,Z1772⟩,⟨(R Z2653 u60 60),(R (R (R Z6972 u70 70) u88 88) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3762,(R Z7682 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,Z5025,Z1100,Z1100⟩,⟨Z2054,(R (R Z5868 u112 112) u126 126),Z2054,Z2054⟩,⟨Z2850,(R (R Z7228 u88 88) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z329,(R Z4506 u126 126),Z329,Z329⟩,⟨Z1208,(R Z5306 u112 112),Z1208,Z1208⟩,⟨(R u107 Z2234 107),(R Z6562 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3169,(R Z7448 u92 92),Z3169,Z3169⟩⟩,⟨⟨(R u107 Z547 107),Z4775,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1487,Z5487,Z1487,Z1487⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,Z7604,Z3547,Z3547⟩⟩,⟨⟨(R Z931 u90 90),(R Z4889 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,Z5689,Z1850,Z1850⟩,⟨Z2681,(R Z6990 u70 70),Z2681,Z2681⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z159,Z4310,Z159,Z159⟩,⟨Z1126,Z5053,Z1126,Z1126⟩,⟨Z2076,(R Z6100 u70 70),Z2076,Z2076⟩,⟨Z2878,(R Z7253 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z352,(R Z4604 u112 112),Z352,Z352⟩,⟨(R u26 Z1310 26),(R Z5335 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2272 107),Z6742,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3239,(R Z7501 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4797 u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1588,(R Z5521 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R Z6906 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3596,(R Z7638 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨Z1888,(R Z5731 u93 93),Z1888,Z1888⟩,⟨Z2748,(R Z7031 u70 70),Z2748,Z2748⟩,⟨Z3974,(R Z7762 u92 92),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z181,(R Z4352 u112 112),Z181,Z181⟩,⟨Z1154,(R Z5220 u126 126),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2986 124),Z7407,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4686 u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1326 26),Z5427,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 Z2317 109),Z6793,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R Z7527 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4821 u112 112),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),Z5551,(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1672 u80 80) u88 88) u92 92) 96)⟩,⟨(R u113 Z2558 113),(R Z6943 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,(R Z7655 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1005,Z4959,Z1005,Z1005⟩,⟨Z1956,Z5798,Z1956,Z1956⟩,⟨(R Z2786 u126 126),Z7104,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z4036,Z7834,Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5000 u126 126),Z1072,Z1072⟩,⟨Z2032,(R Z5843 u112 112),Z2032,Z2032⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z239 65),(R Z4414 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,Z5281,Z1192,Z1192⟩,⟨(R u43 Z2214 43),Z6504,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7433 u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u78 Z496 78),Z4743,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1408 u92 92),Z5473,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6833,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3498,Z7583,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4870,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z5586 u126 126),Z1779,Z1779⟩,⟨(R u124 Z2662 124),(R (R Z6976 u70 70) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3794,(R Z7687 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4246 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,Z5032,Z1104,Z1104⟩,⟨Z2058,(R Z5984 u88 88),Z2058,Z2058⟩,⟨Z2856,(R Z7234 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z333,(R Z4520 u93 93),Z333,Z333⟩,⟨(R Z1222 u32 32),Z5313,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2239 107),(R Z6713 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3180,Z7457,Z3180,Z3180⟩⟩,⟨⟨(R u107 Z556 107),(R Z4779 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1519,(R Z5492 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2508 113),Z6870,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,Z7614,Z3569,Z3569⟩⟩,⟨⟨Z936,(R Z4894 u112 112),Z936,Z936⟩,⟨Z1862,Z5697,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R (R Z6995 u70 70) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,Z7719,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,Z4324,Z164,Z164⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5197 u93 93),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2082,Z6160,Z2082,Z2082⟩,⟨(R Z2889 u88 88),Z7272,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z356,Z4626,Z356,Z356⟩,⟨(R u26 Z1314 26),Z5391,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2299 45),Z6758,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,(R Z7507 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4802 u93 93),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1592,Z5526,Z1592,Z1592⟩,⟨(R u49 Z2525 49),(R Z6913 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R Z7642 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z993,(R Z4935 u126 126),Z993,Z993⟩,⟨(R u45 Z1904 45),(R (R Z5743 u93 93) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2757,Z7049,Z2757,Z2757⟩,⟨Z3989,Z7772,Z3989,Z3989⟩⟩⟩,⟨⟨⟨Z186,(R Z4364 u126 126),Z186,Z186⟩,⟨Z1159,Z5229,Z1159,Z1159⟩,⟨Z2155,Z6334,Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R Z7413 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z386,(R Z4696 u112 112),Z386,Z386⟩,⟨(R u26 Z1330 26),Z5445,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 Z2322 109),Z6800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,Z7543,Z3326,Z3326⟩⟩,⟨⟨Z724,(R Z4838 u93 93),Z724,Z724⟩,⟨(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),Z5559,(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1676 u80 80) u88 88) u92 92) 96)⟩,⟨(R u113 Z2602 113),(R Z6950 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,(R Z7663 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z1009,(R Z4964 u126 126),Z1009,Z1009⟩,⟨Z1972,(R Z5810 u112 112),Z1972,Z1972⟩,⟨Z2797,(R Z7115 u88 88),Z2797,Z2797⟩,⟨Z4056,Z7843,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z4971,Z1031,Z1031⟩,⟨(R Z1993 u70 70),(R Z5823 u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2817,Z7142,Z2817,Z2817⟩⟩,⟨⟨Z191,(R Z4378 u93 93),Z191,Z191⟩,⟨Z1164,Z5252,Z1164,Z1164⟩,⟨Z2195,(R Z6364 u92 92),Z2195,Z2195⟩,⟨(R u107 Z3037 107),Z7421,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4716 u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1365,Z5450,Z1365,Z1365⟩,⟨(R u109 Z2327 109),(R Z6808 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3372,(R Z7569 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),Z4845,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5568,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6962 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3738,(R Z7674 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R Z1093 u93 93),(R (R Z5007 u93 93) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2047,(R (R Z5855 u112 112) u126 126),Z2047,Z2047⟩,⟨Z2839,Z7220,Z2839,Z2839⟩⟩,⟨⟨Z308,(R Z4472 u93 93),Z308,Z308⟩,⟨(R Z1197 u88 88),(R Z5290 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2225 43),(R Z6534 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,Z7438,Z3105,Z3105⟩⟩,⟨⟨(R u43 Z519 43),(R Z4749 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1416 26),(R Z5479 u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6842 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3517,(R Z7593 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4878 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5662 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2669 124),(R (R Z6981 u70 70) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3826,(R Z7695 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,Z5043,Z1109,Z1109⟩,⟨Z2063,(R Z6036 u70 70),Z2063,Z2063⟩,⟨Z2864,Z7239,Z2864,Z2864⟩⟩,⟨⟨Z341,(R Z4538 u93 93),Z341,Z341⟩,⟨Z1296,Z5320,Z1296,Z1296⟩,⟨(R u43 Z2244 43),(R (R Z6721 u70 70) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,Z7484,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z576 16),Z4787,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5498,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u113 Z2513 113),(R (R Z6891 u70 70) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3577,Z7630,Z3577,Z3577⟩⟩,⟨⟨Z968,(R Z4903 u126 126),Z968,Z968⟩,⟨Z1878,Z5704,Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R Z7005 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3881,Z7729,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z174,Z4338,Z174,Z174⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5211 u93 93),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2094,Z6298,Z2094,Z2094⟩,⟨(R u113 Z2924 113),Z7288,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z363,Z4648,Z363,Z363⟩,⟨(R u26 Z1319 26),Z5414,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2310 45),(R Z6781 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3267,Z7514,Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4808 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u96 Z1607 96),(R Z5534 u93 93),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2551 113),(R (R Z6934 u70 70) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,(R (R Z7647 u88 88) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z998,(R Z4950 u126 126),Z998,Z998⟩,⟨(R u109 Z1930 109),(R (R Z5752 u93 93) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2776,Z7078,Z2776,Z2776⟩,⟨Z4004,Z7791,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4977 u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1997,(R Z5828 u112 112),Z1997,Z1997⟩,⟨Z2822,Z7189,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z195 1),Z4394,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1185,Z5257,Z1185,Z1185⟩,⟨Z2202,Z6428,Z2202,Z2202⟩,⟨(R u124 Z3079 124),(R Z7425 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4734,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z5456 u93 93),Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R (R Z6819 u88 88) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,(R Z7576 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z776,(R Z4853 u93 93),Z776,Z776⟩,⟨Z1754,(R Z5575 u126 126),Z1754,Z1754⟩,⟨Z2647,(R Z6969 u70 70),Z2647,Z2647⟩,⟨Z3759,(R Z7678 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1097,Z5022,Z1097,Z1097⟩,⟨Z2051,(R Z5862 u126 126),Z2051,Z2051⟩,⟨Z2844,Z7225,Z2844,Z2844⟩⟩,⟨⟨Z321,(R Z4496 u112 112),Z321,Z321⟩,⟨Z1204,Z5302,Z1204,Z1204⟩,⟨(R u107 Z2229 107),(R Z6552 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R Z7444 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u43 Z532 43),Z4770,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1471,(R Z5483 u112 112),Z1471,Z1471⟩,⟨(R u16 Z2454 16),(R Z6847 u92 92),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3543,Z7597,Z3543,Z3543⟩⟩,⟨⟨Z921,(R Z4884 u112 112),Z921,Z921⟩,⟨(R u107 Z1828 107),Z5683,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R Z6986 u70 70),Z2673,Z2673⟩,⟨Z3831,Z7701,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4294 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R (R Z5049 u112 112) u126 126),Z1113,Z1113⟩,⟨Z2067,(R (R Z6054 u70 70) u88 88),Z2067,Z2067⟩,⟨Z2869,Z7247,Z2869,Z2869⟩⟩,⟨⟨Z347,(R Z4552 u93 93),Z347,Z347⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5325 u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2251 43),Z6735,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3236,Z7490,Z3236,Z3236⟩⟩,⟨⟨Z589,Z4793,Z589,Z589⟩,⟨Z1585,(R Z5504 u126 126),Z1585,Z1585⟩,⟨(R u113 Z2517 113),(R Z6902 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R Z7635 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z985,Z4925,Z985,Z985⟩,⟨Z1885,(R (R Z5727 u93 93) u112 112),Z1885,Z1885⟩,⟨Z2731,(R Z7023 u70 70),Z2731,Z2731⟩,⟨Z3885,(R Z7740 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z178,Z4346,Z178,Z178⟩,⟨Z1151,Z5216,Z1151,Z1151⟩,⟨(R Z2100 u112 112),Z6306,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2946,(R Z7401 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z367 16),(R Z4676 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u26 Z1323 26),Z5424,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2314 109),Z6788,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7523 u92 92),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4814,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1618,(R Z5538 u93 93),Z1618,Z1618⟩,⟨(R u113 Z2555 113),(R Z6938 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,(R (R Z7651 u88 88) u92 92),Z3684,Z3684⟩⟩,⟨⟨Z1002,(R Z4955 u93 93),Z1002,Z1002⟩,⟨Z1944,Z5792,Z1944,Z1944⟩,⟨Z2783,Z7092,Z2783,Z2783⟩,⟨Z4028,Z7816,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4104 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,Z4996,Z1065,Z1065⟩,⟨Z2020,(R Z5837 u126 126),Z2020,Z2020⟩,⟨Z2830,Z7193,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z232 65),(R Z4402 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,(R Z5264 u93 93),Z1189,Z1189⟩,⟨(R u43 Z2210 43),(R Z6476 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3090 124),(R Z7430 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4739,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,(R Z5460 u93 93),Z1403,Z1403⟩,⟨(R u45 Z2337 45),(R Z6824 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7580,Z3464,Z3464⟩⟩,⟨⟨(R u16 Z795 16),(R Z4858 u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1774,(R Z5580 u112 112),Z1774,Z1774⟩,⟨(R Z2654 u60 60),(R (R Z6973 u70 70) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3763,(R Z7683 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4236 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R Z5027 u126 126),Z1101,Z1101⟩,⟨Z2055,(R Z5871 u126 126),Z2055,Z2055⟩,⟨Z2852,(R Z7231 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z330,(R Z4508 u126 126),Z330,Z330⟩,⟨Z1211,(R Z5308 u126 126),Z1211,Z1211⟩,⟨(R u107 Z2236 107),Z6658,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3173,(R Z7449 u92 92),Z3173,Z3173⟩⟩,⟨⟨(R u107 Z548 107),Z4776,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1488,Z5488,Z1488,Z1488⟩,⟨(R u49 Z2505 49),Z6862,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3563,Z7608,Z3563,Z3563⟩⟩,⟨⟨Z932,Z4890,Z932,Z932⟩,⟨Z1853,(R Z5691 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6991 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3868,Z7709,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,Z4314,Z160,Z160⟩,⟨Z1128,(R Z5056 u126 126),Z1128,Z1128⟩,⟨Z2078,(R Z6122 u88 88),Z2078,Z2078⟩,⟨Z2880,(R Z7255 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z353,Z4608,Z353,Z353⟩,⟨(R u26 Z1311 26),(R Z5338 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6749,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3246,(R (R Z7502 u88 88) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z613 u80 80),Z4798,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1589,Z5523,Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R (R Z6907 u70 70) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7639 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z990,Z4931,Z990,Z990⟩,⟨Z1889,(R (R Z5733 u93 93) u112 112),Z1889,Z1889⟩,⟨Z2749,(R Z7032 u70 70),Z2749,Z2749⟩,⟨Z3976,(R Z7764 u92 92),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z182,Z4354,Z182,Z182⟩,⟨Z1155,Z5221,Z1155,Z1155⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6326,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7410,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4688 u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1327 26),(R Z5429 u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2319 109),(R Z6794 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z7529 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4822,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 (R (R Z1673 u88 88) u92 92) 96),Z5552,(R u96 (R (R Z1673 u88 88) u92 92) 96),(R u96 (R (R Z1673 u88 88) u92 92) 96)⟩,⟨(R u49 Z2576 49),(R Z6944 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3710,(R Z7656 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z1006,Z4960,Z1006,Z1006⟩,⟨Z1959,Z5803,Z1959,Z1959⟩,⟨Z2787,(R Z7109 u88 88),Z2787,Z2787⟩,⟨(R Z4044 u126 126),Z7837,(R Z4044 u126 126),(R Z4044 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4116 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,Z5001,Z1084,Z1084⟩,⟨Z2041,(R (R Z5845 u112 112) u126 126),Z2041,Z2041⟩,⟨Z2835,Z7201,Z2835,Z2835⟩⟩,⟨⟨(R Z244 u70 70),(R Z4416 u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1193,(R Z5283 u126 126),Z1193,Z1193⟩,⟨(R u43 Z2217 43),Z6512,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7434 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4744,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1409 u92 92),Z5474,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,Z6835,Z2382,Z2382⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z5655 u93 93),Z1780,Z1780⟩,⟨(R u124 Z2663 124),(R (R Z6977 u70 70) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3799,(R Z7688 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4248 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R Z5034 u126 126),Z1105,Z1105⟩,⟨Z2059,Z5988,Z2059,Z2059⟩,⟨Z2859,(R Z7235 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4524 u93 93),Z334,Z334⟩,⟨(R Z1223 u32 32),Z5315,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2240 107),(R Z6714 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3181,Z7459,Z3181,Z3181⟩⟩,⟨⟨(R u107 Z557 107),Z4780,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1524 26),Z5493,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2509 113),Z6871,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,Z7620,Z3570,Z3570⟩⟩,⟨⟨Z941,(R (R Z4896 u112 112) u126 126),Z941,Z941⟩,⟨Z1863,(R Z5698 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2712 113),(R (R Z6997 u70 70) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3876,Z7720,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R Z4326 u93 93),Z166,Z166⟩,⟨(R Z1143 u88 88),(R Z5203 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2085,Z6182,Z2085,Z2085⟩,⟨(R Z2890 u88 88),Z7274,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z358 16),Z4628,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1315 26),(R Z5408 u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2300 45),Z6760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3262,(R Z7508 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4804,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1603 96),(R Z5527 u112 112),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2527 49),(R Z6915 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3652,(R (R Z7643 u88 88) u92 92),Z3652,Z3652⟩⟩,⟨⟨Z994,Z4936,Z994,Z994⟩,⟨(R u45 Z1905 45),(R (R (R Z5745 u93 93) u112 112) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2763,Z7050,Z2763,Z2763⟩,⟨Z3990,Z7773,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z187,Z4366,Z187,Z187⟩,⟨Z1160,(R Z5230 u112 112),Z1160,Z1160⟩,⟨Z2175,Z6336,Z2175,Z2175⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7414,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4702 u112 112) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1333 26),Z5446,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 Z2323 109),Z6801,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7545,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z732 16),Z4841,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),Z5560,(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96),(R u96 (R (R (R Z1677 u80 80) u88 88) u92 92) 96)⟩,⟨(R u113 Z2605 113),(R Z6955 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R Z7665 u88 88),Z3719,Z3719⟩⟩,⟨⟨Z1010,Z4965,Z1010,Z1010⟩,⟨Z1983,(R Z5816 u126 126),Z1983,Z1983⟩,⟨Z2807,Z7125,Z2807,Z2807⟩,⟨Z4060,Z7851,Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4973,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1994 u70 70),Z5824,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2818,Z7149,Z2818,Z2818⟩⟩,⟨⟨Z192,(R Z4380 u93 93),Z192,Z192⟩,⟨Z1167,(R Z5253 u112 112),Z1167,Z1167⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨(R u107 Z3041 107),Z7422,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4720,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1371,(R Z5452 u126 126),Z1371,Z1371⟩,⟨(R u109 Z2328 109),Z6810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7570 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R Z4847 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5570 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z6963 u70 70),Z2628,Z2628⟩,⟨Z3739,(R Z7675 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1094 u93 93),(R Z5008 u93 93),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2048,(R Z5856 u112 112),Z2048,Z2048⟩,⟨Z2840,Z7222,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4484,Z309,Z309⟩,⟨(R Z1198 u88 88),(R Z5298 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2226 107),(R Z6536 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3108 45),Z7440,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z522 43),Z4750,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1421,Z5480,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3519,(R Z7594 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z883,Z4879,Z883,Z883⟩,⟨(R u107 Z1815 107),Z5676,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R (R Z6982 u70 70) u92 92),Z2670,Z2670⟩,⟨Z3827,(R Z7696 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4260,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,(R Z5045 u126 126),Z1110,Z1110⟩,⟨Z2064,(R Z6042 u70 70),Z2064,Z2064⟩,⟨Z2865,Z7242,Z2865,Z2865⟩⟩,⟨⟨Z343,(R Z4540 u93 93),Z343,Z343⟩,⟨(R (R Z1301 u90 90) u93 93),Z5321,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6722 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3232,Z7485,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z577 16),(R Z4788 u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1572,(R Z5499 u112 112),Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R Z6892 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z7632,Z3578,Z3578⟩⟩,⟨⟨Z970,Z4921,Z970,Z970⟩,⟨Z1879,(R Z5707 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R Z7008 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3882,Z7732,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z175,Z4340,Z175,Z175⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨(R Z2096 u112 112),Z6300,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2928 113),Z7289,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4652,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1320 26),(R Z5417 u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2311 45),Z6782,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3272,Z7518,Z3272,Z3272⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4809,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 Z1608 96),(R Z5535 u93 93),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2552 113),(R Z6935 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R (R Z7648 u88 88) u92 92),Z3680,Z3680⟩⟩,⟨⟨Z999,Z4951,Z999,Z999⟩,⟨(R u109 Z1931 109),Z5789,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2779,Z7080,Z2779,Z2779⟩,⟨(R Z4008 u93 93),Z7792,(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z4978,Z1042,Z1042⟩,⟨Z2003,(R (R Z5830 u112 112) u126 126),Z2003,Z2003⟩,⟨Z2823,(R Z7190 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z200 1),Z4396,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1186,(R Z5260 u93 93),Z1186,Z1186⟩,⟨Z2203,Z6448,Z2203,Z2203⟩,⟨(R u124 Z3080 124),(R Z7426 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4735,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,(R Z5457 u93 93),Z1385,Z1385⟩,⟨(R u45 Z2332 45),(R Z6820 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3439,(R Z7577 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4854 u93 93) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1768,Z5576,Z1768,Z1768⟩,⟨(R Z2650 u60 60),(R Z6970 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3760,(R Z7679 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,Z5023,Z1098,Z1098⟩,⟨Z2052,(R (R Z5864 u112 112) u126 126),Z2052,Z2052⟩,⟨Z2846,Z7226,Z2846,Z2846⟩⟩,⟨⟨Z323,Z4498,Z323,Z323⟩,⟨Z1205,(R Z5303 u112 112),Z1205,Z1205⟩,⟨(R u107 Z2230 107),(R Z6554 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7445 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4772,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,Z5484,Z1477,Z1477⟩,⟨(R u16 Z2455 16),Z6850,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3545,Z7601,Z3545,Z3545⟩⟩,⟨⟨Z922,Z4885,Z922,Z922⟩,⟨Z1833,(R Z5685 u126 126),Z1833,Z1833⟩,⟨(R u124 Z2674 124),(R Z6987 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3854,Z7703,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4296 u112 112),Z141,Z141⟩,⟨Z1114,(R Z5050 u112 112),Z1114,Z1114⟩,⟨Z2068,(R (R Z6056 u70 70) u88 88),Z2068,Z2068⟩,⟨Z2872,(R Z7248 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z348,Z4592,Z348,Z348⟩,⟨(R u26 Z1308 26),Z5326,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2270 107),(R Z6736 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,Z7492,Z3237,Z3237⟩⟩,⟨⟨Z593,(R Z4794 u112 112),Z593,Z593⟩,⟨Z1586,Z5505,Z1586,Z1586⟩,⟨(R u113 Z2518 113),(R Z6904 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,(R Z7636 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z986,(R Z4926 u93 93),Z986,Z986⟩,⟨Z1886,(R Z5728 u93 93),Z1886,Z1886⟩,⟨Z2734,(R Z7027 u70 70),Z2734,Z2734⟩,⟨Z3886,(R Z7744 u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z179,Z4348,Z179,Z179⟩,⟨Z1152,(R Z5217 u112 112),Z1152,Z1152⟩,⟨(R Z2101 u112 112),Z6308,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u26 Z2965 26),Z7405,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u16 Z368 16),Z4678,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1324 26),Z5425,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2315 109),Z6789,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u96 Z3299 96),(R Z7525 u92 92),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4815 u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1624 u93 93),(R (R Z5540 u93 93) u126 126),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2556 113),(R Z6940 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,(R Z7652 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z1003,Z4957,Z1003,Z1003⟩,⟨Z1949,Z5796,Z1949,Z1949⟩,⟨(R Z2784 u126 126),Z7098,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨(R Z4030 u112 112),Z7819,(R Z4030 u112 112),(R Z4030 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4106,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,(R Z4997 u112 112),Z1067,Z1067⟩,⟨Z2021,Z5839,Z2021,Z2021⟩,⟨Z2831,Z7196,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),(R Z4404 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z5266 u93 93) u126 126),Z1190,Z1190⟩,⟨(R u43 Z2212 43),(R Z6492 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3092 124),(R Z7431 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z489,(R Z4740 u93 93),Z489,Z489⟩,⟨Z1404,(R (R Z5462 u93 93) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2360 109),(R Z6825 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z7581,Z3465,Z3465⟩⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),Z4868,(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z1775,(R Z5582 u126 126),Z1775,Z1775⟩,⟨(R u124 Z2659 124),(R (R Z6974 u70 70) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3769,(R Z7684 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4238,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,Z5030,Z1102,Z1102⟩,⟨Z2056,Z5964,Z2056,Z2056⟩,⟨Z2853,(R Z7232 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z331,Z4510,Z331,Z331⟩,⟨Z1214,Z5309,Z1214,Z1214⟩,⟨(R u107 Z2237 107),Z6664,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3176,(R Z7451 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u107 Z551 107),Z4777,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1489,(R Z5489 u112 112),Z1489,Z1489⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7609,Z3564,Z3564⟩⟩,⟨⟨(R Z933 u90 90),(R Z4892 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,(R Z5693 u112 112),Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R (R Z6992 u70 70) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3873,Z7711,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z161,Z4316,Z161,Z161⟩,⟨Z1130,Z5193,Z1130,Z1130⟩,⟨Z2079,(R Z6124 u88 88),Z2079,Z2079⟩,⟨Z2887,(R Z7256 u92 92),Z2887,Z2887⟩⟩,⟨⟨Z354,(R Z4616 u126 126),Z354,Z354⟩,⟨(R u26 Z1312 26),Z5339,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2277 107),Z6751,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3258,(R Z7503 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4799,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1590,Z5524,Z1590,Z1590⟩,⟨Z2522,(R Z6910 u70 70),Z2522,Z2522⟩,⟨Z3620,(R Z7640 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z991,(R Z4932 u112 112),Z991,Z991⟩,⟨Z1890,(R (R Z5738 u93 93) u112 112),Z1890,Z1890⟩,⟨Z2750,(R Z7033 u70 70),Z2750,Z2750⟩,⟨Z3982,(R Z7765 u92 92),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z184,Z4356,Z184,Z184⟩,⟨Z1156,Z5226,Z1156,Z1156⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6328,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7411 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z372,Z4692,Z372,Z372⟩,⟨(R u26 Z1328 26),Z5430,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 Z2320 109),(R Z6796 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z7530 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4824 u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R Z5554 u112 112),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u49 Z2579 49),(R Z6945 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,(R Z7657 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z1007,(R Z4961 u112 112),Z1007,Z1007⟩,⟨Z1962,(R Z5807 u112 112),Z1962,Z1962⟩,⟨Z2795,(R Z7112 u88 88),Z2795,Z2795⟩,⟨Z4048,Z7838,Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1089 u93 93),(R Z5003 u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z2043,(R Z5846 u112 112),Z2043,Z2043⟩,⟨Z2836,(R Z7215 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),Z4418,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1194,Z5286,Z1194,Z1194⟩,⟨(R u43 Z2222 43),Z6520,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7435,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u78 Z503 78),Z4745,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1410 u92 92),Z5475,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6837,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3505,Z7585,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R (R Z5658 u93 93) u112 112),Z1781,Z1781⟩,⟨(R u124 Z2665 124),(R (R Z6978 u70 70) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3810,(R Z7689 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z5035,Z1106,Z1106⟩,⟨Z2060,(R Z5992 u92 92),Z2060,Z2060⟩,⟨Z2860,(R Z7236 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z335,(R Z4528 u93 93),Z335,Z335⟩,⟨(R Z1226 u32 32),(R Z5316 u93 93),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u107 Z2241 107),(R Z6716 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3182,Z7464,Z3182,Z3182⟩⟩,⟨⟨(R u107 Z558 107),(R Z4782 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1526 26),(R Z5494 u112 112),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u113 Z2510 113),Z6872,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z7625,Z3572,Z3572⟩⟩,⟨⟨Z957,(R Z4897 u112 112),Z957,Z957⟩,⟨Z1867,(R (R Z5700 u112 112) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R (R Z6999 u70 70) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3878,Z7721,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z167,(R Z4328 u93 93),Z167,Z167⟩,⟨(R (R Z1144 u70 70) u88 88),Z5207,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2087,Z6208,Z2087,Z2087⟩,⟨(R Z2891 u88 88),Z7279,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z359,(R Z4632 u112 112),Z359,Z359⟩,⟨(R u26 Z1316 26),(R (R Z5410 u112 112) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2301 45),Z6762,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,(R Z7509 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z618,Z4805,Z618,Z618⟩,⟨(R u96 Z1604 96),Z5528,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2528 49),(R Z6916 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3653,(R (R Z7644 u88 88) u92 92),Z3653,Z3653⟩⟩,⟨⟨Z995,Z4937,Z995,Z995⟩,⟨(R u109 Z1918 109),(R (R Z5746 u93 93) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z7070 u88 88),Z2770,Z2770⟩,⟨Z3991,Z7774,Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z188,Z4368,Z188,Z188⟩,⟨Z1161,Z5231,Z1161,Z1161⟩,⟨Z2176,Z6342,Z2176,Z2176⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7415,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4704 u112 112) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6805,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩,⟨⟨Z750,Z4842,Z750,Z750⟩,⟨Z1678,(R Z5561 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2612 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,(R Z7667 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z1018,Z4967,Z1018,Z1018⟩,⟨Z1990,Z5817,Z1990,Z1990⟩,⟨Z2810,(R Z7131 u92 92),Z2810,Z2810⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4974 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1995 u70 70),(R Z5826 u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2820,Z7159,Z2820,Z2820⟩⟩,⟨⟨Z193,Z4386,Z193,Z193⟩,⟨Z1173,Z5254,Z1173,Z1173⟩,⟨Z2200,Z6406,Z2200,Z2200⟩,⟨(R u107 Z3042 107),(R Z7423 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4730 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,⟨Z2329,Z6812,Z2329,Z2329⟩,⟨Z3378,(R Z7571 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z774 u80 80),Z4848,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1731,(R Z5572 u112 112),Z1731,Z1731⟩,⟨Z2634,(R Z6964 u70 70),Z2634,Z2634⟩,⟨Z3756,(R Z7676 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4208,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z5010 u93 93) u126 126),Z1095,Z1095⟩,⟨Z2049,(R Z5858 u126 126),Z2049,Z2049⟩,⟨Z2841,Z7223,Z2841,Z2841⟩⟩,⟨⟨Z310,Z4488,Z310,Z310⟩,⟨(R Z1199 u88 88),Z5299,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2227 107),(R Z6540 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),Z7442,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z528 43),Z4768,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u26 Z1427 26),Z5481,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6844 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3524,(R Z7595 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z894 26),(R Z4881 u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1818 107),Z5681,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2671 124),(R Z6983 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3829,Z7697,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,Z5046,Z1111,Z1111⟩,⟨Z2065,(R Z6044 u70 70),Z2065,Z2065⟩,⟨Z2866,Z7244,Z2866,Z2866⟩⟩,⟨⟨Z344,(R (R Z4546 u93 93) u126 126),Z344,Z344⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5322 u112 112),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6725 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3234,Z7487,Z3234,Z3234⟩⟩,⟨⟨Z579,Z4791,Z579,Z579⟩,⟨Z1583,(R (R Z5501 u112 112) u126 126),Z1583,Z1583⟩,⟨(R u113 Z2515 113),(R Z6895 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,(R (R Z7633 u88 88) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z983,Z4922,Z983,Z983⟩,⟨Z1882,(R Z5724 u93 93),Z1882,Z1882⟩,⟨(R u113 Z2725 113),(R Z7010 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3883,(R Z7737 u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z176,Z4342,Z176,Z176⟩,⟨Z1149,Z5214,Z1149,Z1149⟩,⟨(R Z2097 u112 112),(R Z6302 u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u113 Z2934 113),(R Z7399 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,(R Z4656 u112 112),Z365,Z365⟩,⟨(R u26 Z1321 26),Z5419,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2312 45),(R Z6783 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3278,Z7519,Z3278,Z3278⟩⟩,⟨⟨(R u109 Z657 109),(R Z4811 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1615,(R Z5536 u93 93),Z1615,Z1615⟩,⟨(R u113 Z2553 113),(R (R Z6936 u70 70) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,(R (R Z7649 u88 88) u92 92),Z3682,Z3682⟩⟩,⟨⟨Z1000,Z4952,Z1000,Z1000⟩,⟨(R u109 Z1936 109),Z5790,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2781 u126 126),Z7086,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z4024,Z7793,Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R Z4991 u93 93),Z1044,Z1044⟩,⟨Z2006,(R Z5831 u112 112),Z2006,Z2006⟩,⟨Z2827,Z7191,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z206 1),Z4398,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,(R Z5262 u93 93),Z1187,Z1187⟩,⟨Z2204,(R Z6452 u88 88),Z2204,Z2204⟩,⟨(R u124 Z3083 124),(R Z7428 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z459,Z4736,Z459,Z459⟩,⟨Z1386,(R Z5458 u93 93),Z1386,Z1386⟩,⟨(R u45 Z2334 45),(R Z6821 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7578 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z784 16),(R Z4855 u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1770,(R Z5577 u112 112),Z1770,Z1770⟩,⟨Z2651,(R (R Z6971 u70 70) u88 88),Z2651,Z2651⟩,⟨Z3761,(R Z7680 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R Z5024 u112 112),Z1099,Z1099⟩,⟨Z2053,(R Z5865 u112 112),Z2053,Z2053⟩,⟨Z2847,(R Z7227 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z328,Z4500,Z328,Z328⟩,⟨Z1207,(R (R Z5305 u112 112) u126 126),Z1207,Z1207⟩,⟨(R u107 Z2233 107),(R Z6556 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7447 u92 92),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4773 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1483,(R Z5486 u126 126),Z1483,Z1483⟩,⟨Z2456,Z6852,Z2456,Z2456⟩,⟨Z3546,Z7603,Z3546,Z3546⟩⟩,⟨⟨(R Z930 u90 90),(R Z4887 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R Z5688 u112 112),Z1837,Z1837⟩,⟨Z2677,(R Z6988 u70 70),Z2677,Z2677⟩,⟨Z3861,Z7704,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,(R Z4306 u126 126),Z158,Z158⟩,⟨Z1115,(R Z5052 u126 126),Z1115,Z1115⟩,⟨Z2069,(R (R Z6064 u70 70) u92 92),Z2069,Z2069⟩,⟨Z2877,(R Z7251 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z349,Z4600,Z349,Z349⟩,⟨(R u26 Z1309 26),(R Z5329 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6740,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3238,Z7500,Z3238,Z3238⟩⟩,⟨⟨Z606,Z4795,Z606,Z606⟩,⟨Z1587,(R Z5508 u126 126),Z1587,Z1587⟩,⟨(R u113 Z2519 113),(R (R Z6905 u70 70) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7637 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z988,Z4928,Z988,Z988⟩,⟨Z1887,(R (R Z5730 u93 93) u126 126),Z1887,Z1887⟩,⟨Z2743,(R Z7029 u70 70),Z2743,Z2743⟩,⟨(R Z3954 u112 112),(R Z7757 u92 92),(R Z3954 u112 112),(R Z3954 u112 112)⟩⟩⟩,⟨⟨⟨Z180,(R Z4350 u112 112),Z180,Z180⟩,⟨Z1153,Z5218,Z1153,Z1153⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6310 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2975 124),Z7406,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z369,Z4680,Z369,Z369⟩,⟨(R u26 Z1325 26),(R Z5426 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 Z2316 109),Z6792,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7526 u92 92),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4820,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u96 Z1655 96),(R Z5541 u93 93),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),(R Z6942 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R Z7654 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z1004,Z4958,Z1004,Z1004⟩,⟨Z1955,(R Z5797 u112 112),Z1955,Z1955⟩,⟨(R Z2785 u126 126),Z7101,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨(R Z4032 u112 112),Z7833,(R Z4032 u112 112),(R Z4032 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1071,Z4998,Z1071,Z1071⟩,⟨Z2022,(R Z5841 u126 126),Z2022,Z2022⟩,⟨Z2833,Z7198,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z237 65),Z4408,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R Z5267 u93 93),Z1191,Z1191⟩,⟨(R u43 Z2213 43),(R Z6494 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3099 124),(R Z7432 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4742,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1407 u92 92),(R Z5463 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6828 u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3471,Z7582,Z3471,Z3471⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z5583,Z1778,Z1778⟩,⟨Z2660,(R (R Z6975 u70 70) u88 88),Z2660,Z2660⟩,⟨Z3793,(R Z7685 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨Z1103,(R Z5031 u112 112),Z1103,Z1103⟩,⟨Z2057,Z5972,Z2057,Z2057⟩,⟨Z2855,(R Z7233 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z332,Z4512,Z332,Z332⟩,⟨Z1220,(R Z5312 u126 126),Z1220,Z1220⟩,⟨(R u107 Z2238 107),Z6696,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3179,(R Z7452 u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u107 Z554 107),Z4778,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z5490,Z1490,Z1490⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7610,Z3566,Z3566⟩⟩,⟨⟨(R Z934 u90 90),Z4893,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,Z5694,Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R (R Z6994 u70 70) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3874,Z7714,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z162,Z4322,Z162,Z162⟩,⟨Z1139,Z5194,Z1139,Z1139⟩,⟨Z2081,Z6148,Z2081,Z2081⟩,⟨(R Z2888 u88 88),Z7263,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z355 16),Z4620,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1313 26),(R Z5372 u93 93),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6752 u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3260,(R Z7506 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z615 u92 92),Z4801,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1591,Z5525,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z6912 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z7641 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z992,Z4933,Z992,Z992⟩,⟨(R u45 Z1892 45),(R Z5742 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,(R Z7036 u70 70),Z2754,Z2754⟩,⟨Z3984,(R Z7768 u92 92),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z185,(R Z4362 u126 126),Z185,Z185⟩,⟨Z1157,Z5227,Z1157,Z1157⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6332,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),Z7412,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4694 u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u26 Z1329 26),(R Z5443 u93 93),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u109 Z2321 109),Z6798,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,Z7535,Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4825,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u96 (R (R Z1675 u80 80) u88 88) 96),Z5555,(R u96 (R (R Z1675 u80 80) u88 88) 96),(R u96 (R (R Z1675 u80 80) u88 88) 96)⟩,⟨(R u49 Z2588 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,(R Z7658 u88 88),Z3715,Z3715⟩⟩,⟨⟨Z1008,Z4962,Z1008,Z1008⟩,⟨Z1964,(R (R Z5809 u112 112) u126 126),Z1964,Z1964⟩,⟨Z2796,(R Z7114 u88 88),Z2796,Z2796⟩,⟨Z4054,Z7839,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1090 u93 93),(R Z5004 u93 93),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z2044,(R Z5852 u126 126),Z2044,Z2044⟩,⟨Z2837,Z7216,Z2837,Z2837⟩⟩,⟨⟨(R Z272 u14 14),Z4420,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1195 u88 88),(R Z5287 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u43 Z2223 43),Z6526,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7436,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4746 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1411 u92 92),(R Z5476 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6838,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3506,Z7586,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4874 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z5659 u93 93),Z1782,Z1782⟩,⟨Z2666,(R (R Z6979 u70 70) u88 88),Z2666,Z2666⟩,⟨Z3816,(R Z7691 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨Z2061,Z6006,Z2061,Z2061⟩,⟨Z2861,(R Z7237 u88 88),Z2861,Z2861⟩⟩,⟨⟨Z336,(R (R Z4534 u93 93) u112 112),Z336,Z336⟩,⟨Z1254,Z5318,Z1254,Z1254⟩,⟨Z2242,(R (R Z6719 u70 70) u88 88),Z2242,Z2242⟩,⟨Z3183,Z7477,Z3183,Z3183⟩⟩,⟨⟨Z559,Z4783,Z559,Z559⟩,⟨Z1528,Z5495,Z1528,Z1528⟩,⟨(R u113 Z2511 113),Z6873,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,Z7628,Z3574,Z3574⟩⟩,⟨⟨Z959,(R Z4899 u126 126),Z959,Z959⟩,⟨Z1873,(R Z5701 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R (R Z7000 u70 70) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3879,Z7723,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z172,Z4334,Z172,Z172⟩,⟨(R (R Z1145 u70 70) u88 88),Z5208,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2088,Z6216,Z2088,Z2088⟩,⟨(R Z2892 u88 88),Z7281,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z361 16),Z4636,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u26 Z1317 26),(R Z5411 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2306 45),Z6779,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3264,(R Z7511 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u45 Z634 45),Z4806,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 Z1605 96),(R Z5530 u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2549 113),(R Z6932 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3654,(R (R Z7645 u88 88) u92 92),Z3654,Z3654⟩⟩,⟨⟨Z996,Z4938,Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R Z5748 u93 93) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,Z7071,Z2772,Z2772⟩,⟨Z3992,Z7783,Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z189,Z4374,Z189,Z189⟩,⟨Z1162,(R Z5233 u126 126),Z1162,Z1162⟩,⟨Z2177,Z6344,Z2177,Z2177⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7417,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4706 u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1361,Z5448,Z1361,Z1361⟩,⟨(R u109 Z2325 109),(R Z6806 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R Z7567 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z764,Z4843,Z764,Z764⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5566,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6960 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,(R Z7669 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1019,(R Z4968 u93 93),Z1019,Z1019⟩,⟨(R Z1991 u70 70),(R Z5818 u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2815,(R Z7134 u92 92),Z2815,Z2815⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29605 ok29605)
