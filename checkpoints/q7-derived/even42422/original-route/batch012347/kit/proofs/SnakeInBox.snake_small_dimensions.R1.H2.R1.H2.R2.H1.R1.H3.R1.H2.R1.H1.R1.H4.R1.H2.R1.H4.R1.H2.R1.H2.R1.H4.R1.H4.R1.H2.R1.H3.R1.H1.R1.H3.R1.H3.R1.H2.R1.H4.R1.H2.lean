import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s39266 : Store4 := (N (N (N (N (N (L 3589 217369 8175849842965516 3589) (L 8140299 12531121548340 14320006111300 8140299) (L 21723152930844 7471889933956126 21723152930844 21723152930844) (L 24422989 67223200 24422989 24422989)) (N (L 4758336132710927364 213321 34408048660 4758336132710927364) (L 60640903 13763241588752 60640903 60640903) (L 10890807817 7471891813004332 10890807817 10890807817) (L 30722597 14525357653042 30722597 30722597)) (N (L 41755279 213919 25543366718 41755279) (L 50160271 14588952203288 50160271 50160271) (L 6020685853485732878 7895892866672698 6020685853485732878 6020685853485732878) (L 66969295 7328538151626760 66969295 66969295)) (N (L 11416121877 27431573532 24739633190 11416121877) (L 32930883237 12805997094940 32930883237 32930883237) (L 6165082517612825622 15346492262414 6165082517612825622 6165082517612825622) (L 128699 8386955540200456 128699 128699))) (N (N (L 75403 208165 13078212672526 75403) (L 21650814607 13768341882422 34411173956 21650814607) (L 66944699 13766999693352 66944699 66944699) (L 114335 28362987556 114335 114335)) (N (L 71179 217429 11704633152550 71179) (L 10492234943190562 15412515328016 10492234943190562 10492234943190562) (L 31325522569 8952246791880748 31325522569 31325522569) (L 64869095 58552428 64869095 64869095)) (N (L 10884489743 13424763366416 34423783540 10884489743) (L 16380783056014 7049401782529048 16380783056014 16380783056014) (L 10891858449 14519709476872 10891858449 10891858449) (L 34420662448 5851894024521736 34420662448 34420662448)) (N (L 14588969297028 13424498599966 13493758101546 14588969297028) (L 10915271640894486 14181197181980 10915271640894486 10915271640894486) (L 111193 16385203297294 111193 111193) (L 13449173917031518 6202226456402956 13449173917031518 13449173917031518))) (N (N (L 18106885 203057 17618529978382 18106885) (L 15414813339792 14594750326842 15414813339792 15414813339792) (L 11428729413 17479207775272 11428729413 11428729413) (L 52837 28363511846 52837 52837)) (N (L 10346570253 202083 13491876431914 10346570253) (L 6051088909 7471613176998928 6051088909 6051088909) (L 61709003 8950873476077620 61709003 61709003) (L 61198025 28371376196 61198025 61198025)) (N (L 28093784719 12802241360920 6697147352768548 28093784719) (L 5514450355327091730 8952244107526168 5514450355327091730 5514450355327091730) (L 54893201 14311929716744 54893201 54893201) (L 30714421 11425715080200 30714421 30714421)) (N (L 41758343 15419376713758 12255717516336 41758343) (L 8668436978551958 15421642156060 8668436978551958 8668436978551958) (L 56988313 15971277393940 56988313 56988313) (L 131809 21511591948 131809 131809))) (N (N (L 18619911 208189 6274108103346196 18619911) (L 24338844293 15421668114516 24338844293 24338844293) (L 101959 6556685815015468 101959 101959) (L 118435 16383600024618 118435 118435)) (N (L 14038137640068 218023 13080633310258 14038137640068) (L 23801976461 14039194286104 23801976461 23801976461) (L 28105348805 8950873744513078 28105348805 28105348805) (L 25028545517612 5850244757067784 25028545517612 25028545517612)) (N (L 75283 23097001500 17618535745572 75283) (L 8527424074368146 26862440476 8527424074368146 8527424074368146) (L 29718055573 15348102357004 29718055573 29718055573) (L 66973367 17615844040712 66973367 66973367)) (N (L 24870464137 30107549736 8177091625394224 24870464137) (L 25684694683 7470927861274654 25684694683 25684694683) (L 128733 29977296946 128733 128733) (L 208141 11701129860108 208141 208141)))) (N (N (N (L 5639 215325 14312469995532 5639) (L 49102491 14044992935988 27965577296 49102491) (L 33324603 7261745772531742 33324603 33324603) (L 59095757 15347303339044 59095757 59095757)) (N (L 27015844487 211277 11704364717092 27015844487) (L 14103629349 15412515321872 14103629349 14103629349) (L 5911824443228325896 7261747651579948 5911824443228325896 5911824443228325896) (L 61196965 16383602121778 61196965 61196965)) (N (L 27824823947 215423 15969267273796 27824823947) (L 44912271 6556133374842904 44912271 44912271) (L 7825252091006094 7895894745720904 7825252091006094 7825252091006094) (L 67493585 11428943645704 67493585 67493585)) (N (L 4973805503337735172 30089954844 15965227110438 4973805503337735172) (L 32931932821 14592710305820 32931932821 32931932821) (L 126681 15347297571854 126681 126681) (L 65922747 13487299397640 65922747 65922747))) (N (N (L 99987 204071 34401754126 99987) (L 7824008820896918 14594749278262 7824008820896918 7824008820896918) (L 34275683999 17477865592872 34275683999 34275683999) (L 24202299619416 34415134756 24202299619416 24202299619416)) (N (L 37558923 212315 13079022697510 37558923) (L 49109675 7048713514014736 49109675 49109675) (L 31329718921 7893830477048884 31329718921 31329718921) (L 62770887 32807678068 62770887 62770887)) (N (L 10884489737 13770105589776 7329778860313636 10884489737) (L 12868137 7049676660438040 12868137 12868137) (L 28105874121 14522125405192 28105874121 28105874121) (L 31254067 6696318960945160 31254067 31254067)) (N (L 77335 13424767036446 7331841249937450 77335) (L 24878343831 14045636759580 24878343831 24878343831) (L 23374361 29972572180 23374361 23374361) (L 6885977045520137278 6202638773266444 6885977045520137278 6885977045520137278))) (N (N (L 51712645 202035 11428946791444 51712645) (L 22051 15419384053818 22051 22051) (L 28642218693 14593515615272 28642218693 28642218693) (L 58983 34418281510 58983 58983)) (N (L 4830535838627795972 201065 34404384810 4830535838627795972) (L 14641550861 8949631693648912 14641550861 14641550861) (L 8247326714725514 8952247865622580 8247326714725514 8247326714725514) (L 28628523 28374521936 28628523 28628523)) (N (L 23798817421 14044985595928 12116667949092 23798817421) (L 25146780339 12528165338140 25146780339 25146780339) (L 59089553 28355647496 59089553 59089553) (L 64342741 12667236406280 64342741 64342741)) (N (L 3361483273 23103035432 15967660855344 3361483273) (L 24878082200 12390725865502 24878082200 24878082200) (L 63069 16795911120916 63069 63069) (L 203659 12666432145420 203659 203659))) (N (N (L 43848327 215361 6203876797598740 43848327) (L 15692245060258 10464695169040 15692245060258 15692245060258) (L 54366919 7893691964352556 54366919 54366919) (L 124579 28368265264 124579 124579)) (N (L 14041896524420 205173 16791485081650 14041896524420) (L 23667758244 17475181230104 23667758244 23667758244) (L 29715958413 8951423500331062 29715958413 29715958413) (L 25168269071462 7327988395808776 25168269071462 25168269071462)) (N (L 13381139 24201947164 15964958674980 13381139) (L 13919765 30089957404 13919765 13919765) (L 8600134121530516 15349981412364 8600134121530516 8600134121530516) (L 25854391406680 12250348807176 25854391406680 25854391406680)) (N (L 29173826201 13424770706476 8389847126954032 29173826201) (L 13081846043802 6556683935967262 13081846043802 13081846043802) (L 114331 28369829950 114331 114331) (L 211217 6908250365648908 211217 211217)))) (N (N (N (L 71301 217375 16786373269516 71301) (L 7612941 15419382480948 7331843934292030 7612941) (L 8471211551 8950870523287582 8471211551 8471211551) (L 113357 28368259108 113357 113357)) (N (L 27017941637 210255 13078754262052 27017941637) (L 6587435529 7469963909544976 6587435529 6587435529) (L 31325523653 7262022529488940 31325523653 31325523653) (L 16798750967972 26354951748 16798750967972 16798750967972)) (N (L 54345359 26213893662 27959285840 54345359) (L 62740111 8948670694709272 62740111 62740111) (L 107089 7895895282591820 107089 107089) (L 67490481 24738074632 67490481 67490481)) (N (L 24333593235 34134096924 12668050628650 24333593235) (L 16792295924884 13768341875740 16792295924884 16792295924884) (L 108183 28368247822 108183 108183) (L 34425399516 8388192490790920 34425399516 34425399516))) (N (N (L 5509637 197931 8174200843947022 5509637) (L 21650813585 15419383005238 21650813585 21650813585) (L 83917872 14592710305832 83917872 83917872) (L 30255981217 14523743888422 30255981217 30255981217)) (N (L 44899979 213345 22322141222 44899979) (L 61699755 7893138450438160 61699755 61699755) (L 8177644761352328 7260786652640308 8177644761352328 8177644761352328) (L 8671741968485542 15971288404030 8671741968485542 8671741968485542)) (N (L 9575653213215752 26212317208 6204153822991396 9575653213215752) (L 20897309151248 7894101596861464 20897309151248 20897309151248) (L 28105872017 14523736024072 28105872017 28105872017) (L 64349875 17614233421832 64349875 64349875)) (N (L 8138247 13425303909406 8177090820087850 8138247) (L 24878337687 17481623703580 24878337687 24878337687) (L 45641 15348104454164 45641 45641) (L 9024756340350174 11428944694284 9024756340350174 9024756340350174))) (N (N (L 43330181 210231 24738080788 43330181) (L 87715 14183106911304 87715 87715) (L 28641168005 15420031537192 28641168005 28641168005) (L 118501 28368262186 118501 118501)) (N (L 23257750155 203117 13492681738288 23257750155) (L 12868109 8951418400057360 12868109 12868109) (L 10891856397 7471893155181622 10891856397 10891856397) (L 62772907 34420670056 62772907 62772907)) (N (L 28093784713 17476664491032 17616119817252 28093784713) (L 32664021683 14177439071260 32664021683 32664021683) (L 108227 15344344246284 108227 108227) (L 126583 11700592989192 126583 126583)) (N (L 19253271211016 24979722275 6909217270168624 19253271211016) (L 95803 15414394376222 95803 95803) (L 42523 29973626916 42523 42523) (L 209815 17614234470412 209815 209815))) (N (N (L 43855495 198981 12114520465428 43855495) (L 85543 6554757911556112 85543 85543) (L 54365831 7190141956287532 54365831 54365831) (L 28627557 15352406777904 28627557 28627557)) (N (L 10611334667 213369 27965603920 10611334667) (L 23667755148 6555171302161432 23667755148 23667755148) (L 15146256012428 7895068232945722 15146256012428 15146256012428) (L 122603 11014210853896 122603 122603)) (N (L 47001235 24979719708 12668049580070 47001235) (L 13912597 12804923349020 13912597 13912597) (L 61017 16385202773004 61017 61017) (L 50496327768 15967650369544 50496327768 50496327768)) (N (L 7612490269928596 14044990838828 16792295106610 7612490269928596) (L 17205014647962 6556821374921758 17205014647962 17205014647962) (L 128715 28374548560 128715 128715) (L 198933 8597100238495756 198933 198933)))) (N (N (N (L 71303 199973 11703823127566 71303) (L 10069198377858070 12806293058614 17620153180222 10069198377858070) (L 50165431 8952244912832542 50165431 50165431) (L 48671 14526159292452 48671 48671)) (N (L 13763258682500 221519 22053705764 13763258682500) (L 10421727417093156 13763241594896 10421727417093156 10421727417093156) (L 31327621829 7895478670761004 31327621829 31327621829) (L 27577895 29985173584 27577895 27577895)) (N (L 6581132813 21915252752 16798732839016 6581132813) (L 62750351 7471476811786264 62750351 62750351) (L 13040393801 8952251355283534 13040393801 13040393801) (L 34422247600 21510543368 34422247600 34422247600)) (N (L 28628560517 11840973985822 12117473255466 28628560517) (L 8470160935 15417615608860 8470160935 8470160935) (L 126663 15352397864974 126663 126663) (L 65661148 8600947992350728 65661148 65661148))) (N (N (L 9705989 207147 13081433897998 9705989) (L 21650550928 13770116599866 21650550928 21650550928) (L 101059 13768341875752 101059 101059) (L 7931769028452512 15349988228134 7931769028452512 7931769028452512)) (N (L 72205 220075 12117486886954 72205) (L 12868139 7190000759236624 12868139 12868139) (L 20748875 7472854959427636 20748875 20748875) (L 27576905 16385215880254 27576905 27576905)) (N (L 23794622093 13423423281176 11704351085604 23794622093) (L 46488209 8950594840072216 46488209 46488209) (L 30253882057 15349980363784 30253882057 30253882057) (L 125557 12666699533320 125557 125557)) (N (L 40185479 14594742986782 16378081368106 40185479) (L 6697699689188502 17482160576540 6697699689188502 6697699689188502) (L 56994505 14525349788692 56994505 56994505) (L 8989227831901374 24738076684 8989227831901374 8989227831901374))) (N (N (L 69127 198973 21513689108 69127) (L 5263726381306497570 14596229081166 5263726381306497570 5263726381306497570) (L 7473132551373956 15421642156072 7473132551373956 7473132551373956) (L 117411 14527771484202 117411 117411)) (N (L 27552717445 197999 16378899782704 27552717445) (L 28596773 12389920552984 28596773 28596773) (L 5984586550283113540 7895067696074806 5984586550283113540 5984586550283113540) (L 25028547102764 16799551514734 25028547102764 25028547102764)) (N (L 7330463521249416 10503708 24739108900 7330463521249416) (L 32662972051 23097004060 32662972051 32662972051) (L 15725791765 15346760174604 15725791765 15725791765) (L 33353271 7330462296989704 33353271 33353271)) (N (L 24870465161 27431573544 8176266991667248 24870465161) (L 15492635 6556134180149278 15492635 15492635) (L 6237280849675981850 29975199786 6237280849675981850 6237280849675981850) (L 208137 6204150601765900 208137 208137))) (N (N (L 5509489161 206149 13493752334356 5509489161) (L 5299825683971458054 11839088900112 5299825683971458054 5299825683971458054) (L 14112034373 8949360573836332 14112034373 14112034373) (L 30726757 16385212210224 30726757 30726757)) (N (L 21378702987 219513 32797442164 21378702987) (L 62743211 11840162648088 62743211 62743211) (L 14919441935 8950874281383994 14919441935 14919441935) (L 66969295 7328125834763272 66969295 66969295)) (N (L 3898878483 26862437916 17615851905062 3898878483) (L 24877819557 14591636559900 24877819557 24877819557) (L 48663 14519711049742 48663 48663) (L 33355323 6909211901459464 33355323 33355323)) (N (L 79387 15419380383788 14319200804926 79387) (L 30237 8949358694788126 30237 30237) (L 113245 58540140 113245 113245) (L 208149 14318383964172 208149 208149))))) (N (N (N (N (L 5637 218393 13075519405068 5637) (L 15482395 13424772803636 15969273565252 15482395) (L 97855 7894102402167838 97855 97855) (L 24422941 14522132745252 24422941 24422941)) (N (L 4758337232222555140 214345 17618531551252 4758337232222555140) (L 15829951136902 14038120544272 15829951136902 15829951136902) (L 14112033289 7894104281216044 14112033289 14112033289) (L 26511909 14526162962482 26511909 26511909)) (N (L 27824824975 210303 16380778830910 27824824975) (L 62750385 15413589069848 62750385 62750385) (L 6020685853485730830 8951424037201978 6020685853485730830 6020685853485730830) (L 67493609 8172963088050184 67493609 67493609)) (N (L 11422413333 27700010012 8176265649489958 11422413333) (L 32930883221 13768073439260 32930883221 32930883221) (L 111315 14522126978062 111315 111315) (L 66975475 17617723096072 66975475 66975475))) (N (N (L 83595 197927 14315163262990 83595) (L 25677872795 13770115551286 34414319696 25677872795) (L 34275686047 14041878648872 34275686047 34275686047) (L 115297 29973600292 115297 115297)) (N (L 3938827 221525 12116950016038 3938827) (L 10492233063875594 6345026066995216 10492233063875594 10492233063875594) (L 31329723081 6556824327711796 31329723081 31329723081) (L 61198023 31999225966 61198023 61198023)) (N (L 6581131785 12801165248016 5992772710976548 6581131785) (L 16380783053966 7471614250740760 16380783053966 16380783053966) (L 13040392721 29972566024 13040392721 13040392721) (L 124531 5992631513925640 124531 124531)) (N (L 14592728181394 12528165340702 24740681770 14592728181394) (L 10915272581729302 14593515615260 10915272581729302 10915272581729302) (L 25473621 16797520160782 25473621 25473621) (L 13449173917023294 12663479344140 13449173917023294 13449173917023294))) (N (N (L 37032581 208177 17623361835022 37032581) (L 30107054224 15418152481827 30107054224 30107054224) (L 5840188786643076100 13768878748712 5840188786643076100 5840188786643076100) (L 54885 16383598976038 54885 54885)) (N (L 10346576397 204131 15965777612842 10346576397) (L 14641550885 7893825645210640 14641550885 14641550885) (L 53843595 7473267276291124 53843595 53843595) (L 61197001 29981988932 61197001 61197001)) (N (L 21647137417 13425302336536 6908253586874404 21647137417) (L 5516420955310679586 21216902172 5516420955310679586 5516420955310679586) (L 59089609 15352396292104 59089609 59089609) (L 13096641922902068 8596412506852360 13096641922902068 13096641922902068)) (N (L 48053911 17480961031198 13081442810928 48053911) (L 8668436843023510 17483234322460 8668436843023510 8668436843023510) (L 15422343712920 28358793236 15422343712920 15422343712920) (L 199555 34401753100 199555 199555))) (N (N (L 18632199 209815 12666434242580 18632199) (L 30783396517 17483252431956 30783396517 30783396517) (L 20746823 7049267027929132 20746823 20746823) (L 124651 16795916888106 124651 124651)) (N (L 7189451020506244 199029 14317583900722 7189451020506244) (L 23264578189 14176633763864 23264578189 23264578189) (L 27567950477 7473267544726582 27567950477 27567950477) (L 122479 6202088480577544 122479 122479)) (N (L 6040083 23128201244 8177090014781476 6040083) (L 8527424342803602 27400359964 8527424342803602 8527424342803602) (L 32939281045 28368246796 32939281045 32939281045) (L 64868023 12668310152200 64868023 64868023)) (N (L 29173822101 30115938344 14317301833776 29173822101) (L 33738815147 7893140329486366 33738815147 33738815147) (L 113307 55406752 113307 113307) (L 203023 6274931663331340 203023 203023)))) (N (N (N (L 9735 210207 17620140072972 9735) (L 49100435 14182431890484 16383201041488 49100435) (L 16543263 7895064474849310 16543263 16543263) (L 115421 14523474927652 115421 115421)) (N (L 27017941639 212301 12116681580580 27017941639) (L 6587436553 17474107488272 6587436553 6587436553) (L 5912387942937561096 7472853885685804 5912387942937561096 5912387942937561096) (L 64342725 16385212734514 64342725 64342725)) (N (L 54337163 217471 26348673092 54337163) (L 62740135 7048714587756568 62740135 62740135) (L 8389164252632206 8951425916250184 8389164252632206 8389164252632206) (L 67493553 11703821554696 67493553 67493553)) (N (L 4974933052512019460 30107549724 8600952018882598 4974933052512019460) (L 32930876053 15417347172380 32930876053 32930876053) (L 111255 15348102881294 111255 111255) (L 65918651 17618528405512 65918651 65918651))) (N (N (L 6836920372497540 208167 5992632319232014 6836920372497540) (L 7824008820896910 15417615608867 7824008820896910 7824008820896910) (L 66944671 12531118139432 66944671 66944671) (L 24202299619408 34418280484 24202299619408 24202299619408)) (N (L 40704651 221531 13491339560998 40704651) (L 45438603 7189451003418640 45438603 45438603) (L 8177645701663940 8949361647578164 8177645701663940 8177645701663940) (L 62770855 67217080 62770855 62770855)) (N (L 9573450028423176 14182422453264 8174203796737060 9573450028423176) (L 6588486161 7190414149841944 6588486161 6588486161) (L 54894285 15346759126024 54894285 54894285) (L 32302643 7329637663262728 32302643 32302643)) (N (L 8139287 12803044296222 8176266186360874 8139287) (L 33200369331 14183076237340 33200369331 33200369331) (L 25473609 14521860114452 25473609 25473609) (L 34560929519 10189301360652 34560929519 34560929519))) (N (N (L 39131781 205107 11703824700436 39131781) (L 26147 17479754382394 26147 26147) (L 30789702341 15418152481832 30789702341 30789702341) (L 58987 14523476500522 58987 58987)) (N (L 4830535840239196682 209257 12255731147824 4830535840239196682) (L 12868133 7191375148781584 12868133 12868133) (L 105037 7049680686969910 105037 105037) (L 32300651 16383609986128 32300651 32300651)) (N (L 28093784717 14182424550424 17615851380772 28093784717) (L 24609384083 12803044293660 24609384083 24609384083) (L 7895689420968080 29966260232 7895689420968080 7895689420968080) (L 64342709 6907837511914504 64342709 64342709)) (N (L 19244814706696 26217568296 24742254640 19244814706696) (L 24878082200 12528165343262 24878082200 24878082200) (L 47643 34415126548 47643 47643) (L 205711 6696319497816076 205711 205711))) (N (N (L 52236935 219457 8174201649253396 52236935) (L 15691169481860 5569595485728784 15691169481860 15691169481860) (L 60658375 8949223134881836 60658375 60658375) (L 100003 29978878000 100003 100003)) (N (L 73231 207221 34406481970 73231) (L 12117892221068 10878088920088 12117892221068 12117892221068) (L 15146256012484 8952248134058038 15146256012484 15146256012484) (L 25166254492750 8172413332232200 25166254492750 25166254492750)) (N (L 39660179 26219669532 17623367602212 39660179) (L 30698035 34124353564 30698035 30698035) (L 8599858840176788 15350786721804 8599858840176788 8599858840176788) (L 50496858216 13081432325128 50496858216 50496858216)) (N (L 29173822089 12804923349027 17623370747952 29173822089) (L 17205419664554 7471477617092638 17205419664554 17205419664554) (L 108235 29980442686 108235 108235) (L 215313 7330462833860620 215313 215313)))) (N (N (N (L 75397 218399 34396493836 75397) (L 9998687764228108 17478949076020 8176268870715454 9998687764228108) (L 17062196791 7895476791712798 17062196791 17062196791) (L 49759 29978871844 49759 49759)) (N (L 27017945737 213327 13491071125540 27017945737) (L 14105727525 7892176377756688 14105727525 14105727525) (L 27030030985 7473128763594796 27030030985 27030030985) (L 118375 28371415108 118375 118375)) (N (L 7258857692533894 26221245475 34414346320 7258857692533894) (L 50155151 6415945641256984 50155151 50155151) (L 10892384841 8951426453121100 10892384841 10892384841) (L 61186737 13078211099656 61186737 61186737)) (N (L 28628560531 34142485532 6908254392180778 28628560531) (L 16791892478100 14043220831260 16791892478100 16791892478100) (L 114375 29978860558 114375 114375) (L 67237108 8599298724896776 67237108 67237108))) (N (N (L 9703941 199979 11701398295566 9703941) (L 30241275545 17480967322678 30241275545 30241275545) (L 99907 15417347172392 99907 99907) (L 34553049761 28368260134 34553049761 34553049761)) (N (L 44906123 215393 16377557605414 44906123) (L 8245948021818506 8948669620967440 8245948021818506 8245948021818506) (L 8177645701663880 7471892886746164 8177645701663880 8177645701663880) (L 119401 15972899016766 119401 119401)) (N (L 9575653213214728 10878087609368 12667243746340 9575653213214728) (L 46488209 8949632767390744 46488209 46488209) (L 59089615 28368244744 59089615 59089615) (L 64874163 5992768952880136 64874163 64874163)) (N (L 14433815 13770109259806 14316496527402 14433815) (L 33200369319 14183613110300 33200369319 33200369319) (L 23368217 14523739169812 23368217 23368217) (L 9024756340341950 11703822603276 9024756340341950 9024756340341950))) (N (N (L 51718789 214327 13078214245396 51718789) (L 91811 17481641819208 91811 91811) (L 30791801541 14595931543592 30791801541 30791801541) (L 120549 29978874922 120549 120549)) (N (L 27552717451 204141 14317315465264 27552717451) (L 28598829 8952243033784336 28598829 28598829) (L 14651005453 7894105623393334 14651005453 14651005453) (L 65918635 32807643244 65918635 65918635)) (N (L 28097987217 17480959458328 13081439665188 28097987217) (L 32662447763 14589757504540 32662447763 32662447763) (L 124627 28361955340 124627 124627) (L 65143 12668041715720 65143 65143)) (N (L 19253271209992 24982090792 8175854674803760 19253271209992) (L 16545331 17475986542622 16545331 16545331) (L 63051 28363538470 63051 63051) (L 222127 6203875723856908 222127 222127))) (N (N (L 52252295 200005 12668313297940 52252295) (L 10347921624810502 7469551592681488 10347921624810502 10347921624810502) (L 60657287 7260510700989484 60657287 60657287) (L 30724709 15972895346736 30724709 30724709)) (N (L 10611334663 214393 31186829416 10611334663) (L 46487207 7469964983286808 46487207 46487207) (L 15145852569740 8950599403475002 15145852569740 15145852569740) (L 66969319 5850382196022280 66969319 66969319)) (N (L 47003283 25007256604 6908253855309862 47003283) (L 30698021 13766999693340 30698021 30698021) (L 45591 16797519636492 45591 45591) (L 128635 24731768840 128635 128635)) (N (L 7612489329617032 14182429793324 17617734106162 7612489329617032) (L 8809174868251802 7190140077239326 8809174868251802 8809174868251802) (L 104091 29985161296 104091 104091) (L 202005 17615845089292 202005 202005)))) (N (N (N (L 75399 202021 12116139991054 75399) (L 10069198377858062 12806267892790 15968448335934 10069198377858062) (L 25684700831 12392604915752 25684700831 25684700831) (L 115423 14527769911332 115423 115423)) (N (L 13764332424324 203089 16377289169956 13764332424324) (L 10421726476781576 14038120550416 10421726476781576 10421726476781576) (L 28104297097 8951009841290284 28104297097 28104297097) (L 29150759 31193919592 29150759 29150759)) (N (L 10876100109 26210220048 34420637800 10876100109) (L 13080367549582 7893689279997976 13080367549582 13080367549582) (L 10892382737 8952252160589908 10892382737 10892382737) (L 32004743344 16376746007560 32004743344 32004743344)) (N (L 28635902613 13423424854046 8597104265027626 28635902613) (L 10911423350197270 17479207775260 10911423350197270 10911423350197270) (L 102039 15971275821070 102039 102039) (L 67234012 17623360262152 67234012 67234012))) (N (N (L 18094597 208171 13493750761486 18094597) (L 15414813339792 14044994508858 15414813339792 15414813339792) (L 102083 14043220831272 102083 102083) (L 9022690991124640 14526159816742 9022690991124640 9022690991124640)) (N (L 3896777221 221537 12254925841450 3896777221) (L 6588487181 7471475738044432 6588487181 6588487181) (L 28088907 7895067427639348 28088907 28088907) (L 27576873 34418293822 27576873 27576873)) (N (L 21647138441 13424765463576 8385584908751908 21647138441) (L 91699 7473126079240216 91699 91699) (L 54893257 14526151952392 54893257 54893257) (L 30729813 6907562634005512 30729813 30729813)) (N (L 48050839 15414394373662 16790399801386 48050839) (L 8668436978558118 14596199980060 8668436978558118 8668436978558118) (L 56994457 15349983509524 56994457 56994457) (L 131839 13078212148236 131839 131839))) (N (N (L 3936775 199997 16376749153300 3936775) (L 5263725831013024772 15420862808142 5263725831013024772 5263725831013024772) (L 8036082504795268 17483234322472 8036082504795268 8036082504795268) (L 120551 15971283161130 120551 120551)) (N (L 27560059533 201071 16791216646192 27560059533) (L 14641547789 12527360030744 14641547789 14641547789) (L 5984022775292528652 8950598866604086 5984022775292528652 5984022775292528652) (L 12814616116631596 34423815796 12814616116631596 12814616116631596)) (N (L 7330465535302796 42749980 16792291436580 7330465535302796) (L 6556824359486610 24172843036 6556824359486610 6556824359486610) (L 6128983214411523140 14522663326732 6128983214411523140 6128983214411523140) (L 66973427 8174887233413128 66973427 66973427)) (N (L 21649238665 27691621416 13492668106800 21649238665) (L 32273971 7048715393062942 32273971 32273971) (L 114397 28366159920 114397 114397) (L 198925 12667237454860 198925 198925))) (N (N (L 9804456457 209221 14318386061332 9804456457) (L 10351222038742022 12388846811152 10351222038742022 10351222038742022) (L 14114132551 7049679344792620 14114132551 14114132551) (L 28625477 34418286640 28625477 28625477)) (N (L 38084235 221561 67203232 38084235) (L 50160295 12389920559128 50160295 50160295) (L 14918915655 7473268081597498 14918915655 14918915655) (L 130799 8172550771186696 130799 130799)) (N (L 11415071251 26886311964 13081440189478 11415071251) (L 24877819541 15416273426460 24877819541 24877819541) (L 60999 15344344770574 60999 60999) (L 130811 7331424369671176 130811 130811)) (N (L 8141339 17477875334188 15968468258878 8141339) (L 27181 7049677465744414 27181 27181) (L 25475669 31999213678 25475669 25475669) (L 211225 15967651418124 211225 211225))))) (N (N (N (N (L 9733 220441 13487836268556 9733) (L 41760403 13768097304628 26354964548 41760403) (L 16545335 8949633572697118 16545335 16545335) (L 24418845 15346766466084 24418845 24418845)) (N (L 4758337233296296964 216393 17620142170132 4758337233296296964) (L 6587436581 14175560022032 6587436581 6587436581) (L 14114132489 8949635451745324 14114132489 14114132489) (L 64344805 15971285258290 64344805 64344805)) (N (L 54338191 211867 16793095694398 54338191) (L 62743183 17475181236248 62743183 62743183) (L 6020685853350202382 8952248670928954 6020685853350202382 6020685853350202382) (L 62771921 17612085929992 62771921 62771921)) (N (L 11416119813 28496930844 17618536269862 11416119813) (L 24877812373 14042952394780 24877812373 24877812373) (L 114393 15346760698894 114393 114393) (L 66975467 7331836686534664 66975467 66975467))) (N (N (L 99979 200999 21512116238 99979) (L 25677872783 14044993460278 34420611176 25677872783) (L 50163359 14591636559912 50163359 50163359) (L 12391577405141072 16383598451748 12391577405141072 12391577405141072)) (N (L 11278859 210263 12254388970534 11278859) (L 5372024290913567754 6415394811697168 5372024290913567754 5372024290913567754) (L 29180138121 7049405540625460 29180138121 29180138121) (L 61197991 32002371694 61197991 61197991)) (N (L 10876099081 12801167619088 6203878945082404 10876099081) (L 16380781481102 7893826718952472 16380781481102 16380781481102) (L 13040390673 14521856968712 13040390673 13040390673) (L 32303731 6203737748031496 32303731 32303731)) (N (L 14592727393412 12528863702046 13079545936938 14592727393412) (L 25684176563 15418152481820 25684176563 25684176563) (L 23374409 34418269198 23374409 23374409) (L 13449173914926142 7328126371634188 13449173914926142 13449173914926142))) (N (N (L 39129733 197939 34397018126 39129733) (L 18979 15418170064954 18979 18979) (L 5840189336398889988 14043757704232 5840189336398889988 5840189336398889988) (L 58981 16385209588774 58981 58981)) (N (L 4829408839209325572 207203 22859012138 4829408839209325572) (L 11818509 7471888054907920 11818509 11818509) (L 61710027 7895892061366324 61710027 61710027) (L 31333140680 34415151172 31333140680 31333140680)) (N (L 23794621065 13764315334168 7330466055086116 23794621065) (L 5516420955041973266 11840967949340 5516420955041973266 5516420955041973266) (L 30253879953 15971274248200 30253879953 30253879953) (L 64349909 17614501858312 64349909 64349909)) (N (L 48049799 23097004067 13493759674416 48049799) (L 24878344857 17484844941340 24878344857 24878344857) (L 47699 29969405972 47699 47699) (L 199939 5992632050796556 199939 199939))) (N (N (L 37556871 211265 8596276678510612 37556871) (L 30783392389 17484854656096 30783392389 30783392389) (L 19172871 7260373262034988 19172871 19172871) (L 120515 34415137834 120515 120515)) (N (L 14041896524426 200053 15966851354674 14041896524426) (L 23801973389 14588952197144 23801973389 23801973389) (L 28105345677 7895480012938294 28105345677 28105345677) (L 17074804303 12663209859080 17074804303 17074804303)) (N (L 7088659 23103035420 14315691221028 7088659) (L 92725 27669319708 92725 92725) (L 8600134121530564 29978859532 8600134121530564 8600134121530564) (L 17487962426550 7330599735944200 17487962426550 17487962426550)) (N (L 24872563337 34142485544 17620149510192 24872563337) (L 25145726619 8948671500015646 25145726619 25145726619) (L 114379 48316511 114379 114379) (L 206095 12668042764300 206095 206095)))) (N (N (N (L 4650039322884967428 213279 15961737449484 4650039322884967428) (L 49100427 15417347172387 34420650088 49100427) (L 33324599 7473126884546590 33324599 33324599) (L 58043085 15348108648484 58043085 58043085)) (N (L 20573393541 215373 12254120535076 20573393541) (L 14105727527 6062589015505936 14105727527 14105727527) (L 5912387943877872648 7895066353897516 5912387943877872648 5912387943877872648) (L 64342693 28369842238 64342693 64342693)) (N (L 41754247 219519 34411200580 41754247) (L 50157199 7470927055968280 50157199 50157199) (L 8389164252630158 8952250549977160 8389164252630158 8389164252630158) (L 62759601 12116138418184 62759601 62759601)) (N (L 4974933053048890372 30089971228 17623368126502 4974933053048890372) (L 12668723873940 17478939338780 12668723873940 12668723873940) (L 108231 14523737596942 108231 108231) (L 67499765 8177086256685064 67499765 67499765))) (N (N (L 68101 214313 11289081432078 68101) (L 7824008820894862 15417633194038 7824008820894862 7824008820894862) (L 17480431529118 12805997094952 17480431529118 17480431529118) (L 24202299617360 14522670142502 24202299617360 24202299617360)) (N (L 44898955 207763 14315973287974 44898955) (L 61692587 7259819748120592 61692587 61692587) (L 7614145052117128 7049680418534452 7614145052117128 7614145052117128) (L 64868007 67223224 64868007 64868007)) (N (L 9575649051678728 15419373043728 11429473176612 9575649051678728) (L 12868113 7260782894543896 12868113 12868113) (L 28105874065 14522662278152 28105874065 28105874065) (L 64875251 8174062599686152 64875251 64875251)) (N (L 14430743 12803741611038 13491862800426 14430743) (L 25684176551 14595394670620 25684176551 25684176551) (L 49753 14522128550932 49753 49753) (L 34560929471 17612086978572 34560929471 34560929471))) (N (N (L 43326085 207155 12116141563924 43326085) (L 84643 17480968371258 84643 84643) (L 27567426181 17479744648232 27567426181 27567426181) (L 58947 15348110221354 58947 58947)) (N (L 4830535840238408708 199021 24742281264 4830535840238408708) (L 6588484109 7472850127589392 6588484109 6588484109) (L 10354461197 7190418176373814 10354461197 10354461197) (L 29152811 34418303056 29152811 29152811)) (N (L 28097979021 15415080173592 12668317492260 28097979021) (L 32662973107 13765120637980 32662973107 32662973107) (L 43603 34418266120 43603 43603) (L 64334517 7330049980126216 64334517 64334517)) (N (L 19253271211028 24441802787 16379977718832 19253271211028) (L 48589976 12803044298782 48589976 48589976) (L 42571 34418272276 42571 42571) (L 206083 7329638200133644 206083 206083))) (N (N (L 39657095 220481 17615041877012 39657095) (L 15692243223684 6062176698642448 15692243223684 15692243223684) (L 52792967 6556823253969964 52792967 52792967) (L 8530729332999330 15349990849584 8530729332999330 8530729332999330)) (N (L 4165213707 203659 25549684798 4165213707) (L 23667758220 6062590089247768 23667758220 23667758220) (L 7754883078391948 7191380785926202 7754883078391948 7754883078391948) (L 25168269071438 9639008671752 25168269071438 25168269071438)) (N (L 40708755 24470383644 16377276061732 40708755) (L 15717393957 12392604915740 15717393957 15717393957) (L 8600133718083732 15972885909516 8600133718083732 8600133718083732) (L 50496858200 13493749188616 50496858200 50496858200)) (N (L 6484940155332744 12804925715500 16791205107760 6484940155332744) (L 17205419664538 7893690085304350 17205419664538 17205419664538) (L 128723 28371402820 128723 128723) (L 216337 8174887770284044 216337 216337)))) (N (N (N (L 83589 220447 11291506264078 83589) (L 81439 17480966798388 17618542561342 81439) (L 17062196767 7895889108576286 17062196767 17062196767) (L 48719 14525353983012 48719 48719)) (N (L 10464723799172 215375 14315704852516 10464723799172) (L 14103628297 11839088906256 14103628297 14103628297) (L 28104298121 7895341231806508 28104298121 28104298121) (L 29151847 29982027844 29151847 29151847)) (N (L 74257 27700010019 31180511336 74257) (L 62750375 6556683130660888 62750375 62750375) (L 13040393805 8952251086848076 13040393805 13040393805) (L 67478193 14315161690120 67478193 67478193)) (N (L 28635900563 26213896222 7330466860392490 28635900563) (L 16792295917716 14180660309020 16792295917716 16792295917716) (L 126687 14525348215822 126687 126687) (L 34425399516 17620139024392 34425399516 34425399516))) (N (N (L 18092549 203051 12668043288590 18092549) (L 30241275537 13768878748707 30241275537 30241275537) (L 35395 17478939338792 35395 35395) (L 34553045665 29978872870 34553045665 34553045665)) (N (L 53302923 217441 16789874468902 53302923) (L 88621 6415944567515152 88621 88621) (L 8177645701662856 7894105354957876 8177645701662856 8177645701662856) (L 27577929 29980416062 27577929 27577929)) (N (L 19499129481 10878095997976 7330053738222628 19499129481) (L 90797 7472851201331224 90797 90797) (L 30253883025 29978857480 30253883025 30253883025) (L 65922739 6203875186985992 65922739 65922739)) (N (L 40185491 14044987168798 17620147937322 40185491) (L 25683650215 14595931543580 25683650215 25683650215) (L 45593 28368250900 45593 45593) (L 9024756338244798 12116139466764 9024756338244798 9024756338244798))) (N (N (L 51726981 219447 14315164835860 51726981) (L 84517 14183643782220 84517 84517) (L 28642216581 15420836846632 28642216581 28642216581) (L 124645 14525355555882 124645 124645)) (N (L 27560057483 207213 15966582919216 27560057483) (L 14642600461 20411594776 14642600461 14642600461) (L 12502469133 8949636793922614 12502469133 12502469133) (L 61707947 67217004 61707947 61707947)) (N (L 6203464102779016 21918923804 14318390255652 6203464102779016) (L 25146779283 15414394371100 25146779283 25146779283) (L 108179 29972568076 108179 108179) (L 61031 6697143594672136 61031 61031)) (N (L 21649239689 26221245480 13080351243312 21649239689) (L 16545323 6345027946043422 16545323 16545323) (L 38427 29974151206 38427 38427) (L 200969 8174200575511564 200969 200969))) (N (N (L 6977933276680327 202053 8597238751192084 6977933276680327) (L 10351222039006754 10877012555792 10351222039006754 10351222039006754) (L 8106588688450694 7471616935095340 8106588688450694 8106588688450694) (L 27576901 28366133296 27576901 27576901)) (N (L 9501844199707654 215971 48316524 9501844199707654) (L 50160299 7892177451498520 50160299 50160299) (L 15146256009356 7473130642643002 15146256009356 15146256009356) (L 62770895 6202225919532040 62770895 62770895)) (N (L 7400970914441363 24982090780 7330466323521574 7400970914441363) (L 30698005 14041878648860 30698005 30698005) (L 42567 34396481036 42567 42567) (L 33355379 16379967233032 33355379 33355379)) (N (L 7612490269928584 14594746656812 15966837723186 7612490269928584) (L 30261 7471615056047134 30261 30261) (L 128667 31197053032 128667 128667) (L 205077 13081433373708 205077 205077)))) (N (N (N (L 83591 204069 12253578945550 83591) (L 10069198377856014 13425310200886 8389849006002238 10069198377856014) (L 34275686071 12530044393512 34275686071 34275686071) (L 114383 15971281588260 114383 114383)) (N (L 13764334260870 212309 16789606033444 13764334260870) (L 87595 14175560028176 87595 87595) (L 31329718981 7895890987624492 31329718981 31329718981) (L 27037223 31197065320 27037223 27037223)) (N (L 6581132809 13423421184016 67190892 6581132809) (L 16380783056038 8949220450527256 16380783056038 16380783056038) (L 13040393745 15343269451784 13040393745 13040393745) (L 34422235312 16789062871048 34422235312 34422235312)) (N (L 28635900549 12390725862942 17615852953642 28635900549) (L 10915272581735462 13768878748700 10915272581735462 10915272581735462) (L 126615 15972886433806 126615 126615) (L 130687 34395445256 130687 130687))) (N (N (L 9710085 198961 14318384488462 9710085) (L 30107057304 14182433463354 30107057304 30107057304) (L 104131 14592978742312 104131 104131) (L 9022690991120544 15971282112550 9022690991120544 9022690991120544)) (N (L 6047408653 197987 24740708394 6047408653) (L 14642600491 7893688206256144 14642600491 14642600491) (L 20747787 8950598598168628 20747787 20747787) (L 27562537 14527778299972 27562537 27562537)) (N (L 23794622089 12802238989848 17615046071332 23794622089) (L 7933291059 7895888303269912 7933291059 7933291059) (L 28105347729 14311926571016 28105347729 28105347729) (L 30729781 7329775102217224 30729781 30729781)) (N (L 41758355 15415081746462 34404358186 41758355) (L 8668436978558102 15420836846620 8668436978558102 8668436978558102) (L 59093705 14526155098132 59093705 59093705) (L 67501793 14315162738700 67501793 67501793))) (N (N (L 10228231 203069 16789066016788 10228231) (L 5263726380768838660 17482447125582 5263726380768838660 5263726380768838660) (L 8036632260609156 17484844941352 8036632260609156 8036632260609156) (L 124647 28364560426 124647 124647)) (N (L 27560057477 205711 34405957680 27560057477) (L 28596749 12802238986264 28596749 28596749) (L 5984586550283113484 7473130105772086 5984586550283113484 5984586550283113484) (L 25028547090476 5005819820644360 25028547090476 25028547090476)) (N (L 7330465535302792 17584156 13078740630564 7330465535302792) (L 8527424343074466 24441802780 8527424343074466 8527424343074466) (L 6128138514200037396 15347297047564 6128138514200037396 6128138514200037396) (L 64874167 12112909852680 64874167 64874167)) (N (L 24872563349 27700010024 8387373225773104 24872563349) (L 8471209515 7189452882466846 8471209515 8471209515) (L 113363 29976772656 113363 113363) (L 203021 6696731814679564 203021 203021))) (N (N (L 9808650761 206151 15967653515284 9808650761) (L 48057991 12526286288912 48057991 48057991) (L 14112034313 7190416834196524 14112034313 14112034313) (L 28625445 28368266290 28625445 28625445)) (N (L 38084231 199555 14319194513470 38084231) (L 46485135 12527360036888 46485135 46485135) (L 6020685853485732934 7895480549809210 6020685853485732934 6020685853485732934) (L 122575 17611280620552 122575 122575)) (N (L 11416119827 26894700572 14318390779942 11416119827) (L 32931932851 17477865592860 32931932851 32931932851) (L 36375 29972569102 36375 36375) (L 128755 8175849306094600 128755 128755)) (N (L 15481371 17480964701228 25549658174 15481371) (L 27165 7190414955148318 27165 27165) (L 25475661 32002359406 25475661 25475661) (L 213273 24732817420 213273 213273))))) (N (N (N (N (L 34309 212253 17618529454092 34309) (L 41760395 13770115026996 34411212868 41760395) (L 16545311 7191377027829790 16545311 16545311) (L 59095765 14522669618212 59095765 59095765)) (N (L 20573393543 221513 11429486808100 20573393543) (L 5513169417 14587878455312 5513169417 5513169417) (L 5912387943877872708 7191378906877996 5912387943877872708 5912387943877872708) (L 61196997 28366657586 61196997 61196997)) (N (L 41754251 213375 34409627710 41754251) (L 50157223 6415395885439000 50157223 50157223) (L 8389164252632262 7473132521691208 8389164252632262 8389164252632262) (L 62771889 11291504691208 62771889 62771889)) (N (L 11422415381 28505319452 8177090283216934 11422415381) (L 32931932837 14180391872540 32931932837 32931932837) (L 111303 14522663851022 111303 111303) (L 66975419 8176261622958088 66975419 66975419))) (N (N (L 83603 202023 16789064443918 83603) (L 7821947101064334 14182432414774 34422185068 7821947101064334) (L 66944695 15416273426472 66944695 66944695) (L 12391577405141072 16385209064484 12391577405141072 12391577405141072)) (N (L 11279883 214359 24739659814 11279883) (L 10492234942923786 6556132301101072 10492234942923786 10492234942923786) (L 31327621769 7471618008837172 31327621769 31327621769) (L 64872167 32804532340 64872167 64872167)) (N (L 10884489741 13425300239376 12666706873380 10884489741) (L 90673 8949357889481752 90673 90673) (L 11827525788405776 15346490689544 11827525788405776 11827525788405776) (L 30729779 12666431096840 30729779 30729779)) (N (L 14592728181380 12528168758302 17617732009002 14592728181380) (L 24878343847 17479744648220 24878343847 24878343847) (L 45653 28361959444 45653 45653) (L 13449173378055230 17611281669132 13449173378055230 13449173378055230))) (N (N (L 43324037 199987 11291507836948 43324037) (L 20003 15418152486458 20003 20003) (L 5840189336935760900 14181197181992 5840189336935760900 5840189336935760900) (L 54887 16795915839526 54887 54887)) (N (L 4830534739116168196 209251 16790411339818 4830534739116168196) (L 28596779 7894100523119632 28596779 28596779) (L 54367883 8951423231895604 54367883 54367883) (L 29153899 34418296900 29153899 29153899)) (N (L 28089588361 13764315350552 8174890991509540 28089588361) (L 5516420955310408722 12390725860380 5516420955310408722 5516420955310408722) (L 54891153 15972884860936 54891153 54891153) (L 64349877 6204150064894984 64349877 64349877)) (N (L 78361 23128201256 14318393401392 78361) (L 48590004 11840967954462 48590004 48590004) (L 47691 16383594257428 47691 47691) (L 201987 6203738284902412 201987 201987))) (N (N (L 39654023 213313 17614236567572 39654023) (L 12392634598532 17484863044704 12392634598532 12392634598532) (L 5876288089845695494 7471479496140844 5876288089845695494 5876288089845695494) (L 124611 15348380230704 124611 124611)) (N (L 14041895736452 202101 16379168218162 14041895736452) (L 12117892221068 15413589063704 12117892221068 12117892221068) (L 29717011085 7895892329801782 29717011085 29717011085) (L 17074802255 6694669693491208 17074802255 17074802255)) (N (L 13380115 26217568284 17620146364452 13380115) (L 13919781 28476198940 13919781 13919781) (L 7755433910044820 14525347691532 7755433910044820 7755433910044820) (L 31255145 8175024672367624 31255145 31255145)) (N (L 29167530633 13424502269996 15966569287728 29167530633) (L 33737762475 6415946446563358 33737762475 33737762475) (L 128735 58552480 128735 128735) (L 208143 6697144131543052 208143 208143)))) (N (N (N (L 69253 215327 17623361310732 69253) (L 12803069781130 15417347180084 67203180 12803069781130) (L 33324575 7895339352758302 33324575 33324575) (L 113365 14523743364132 113365 113365)) (N (L 27015844485 216397 24739135524 27015844485) (L 14103629321 6555170228419600 14103629321 14103629321) (L 28104298181 8950597524426796 28104298181 28104298181) (L 60132005 29980454974 60132005 60132005)) (N (L 54337159 221567 15970877886544 54337159) (L 62750379 7893139524179992 62750379 62750379) (L 8389164117101710 7473270497516620 8389164117101710 8389164117101710) (L 67490513 12253577372680 67490513 67490513)) (N (L 4974933053049678340 30115938332 34403309606 4974933053049678340) (L 16792295924900 12806265531420 16792295924900 16792295924900) (L 126675 15348371317774 126675 126675) (L 67496669 14311933124616 67496669 67496669))) (N (N (L 3412485 216361 17614234994702 3412485) (L 7824008685366414 15417615615542 7824008685366414 7824008685366414) (L 32305 13768073439272 32305 32305) (L 34553051809 15348109172774 34553051809 34553051809)) (N (L 53287563 211297 15965240741926 53287563) (L 49108619 7470925982226448 49108619 49108619) (L 8177095005538440 7190417907938356 8177095005538440 8177095005538440) (L 60657319 15352410447934 60657319 60657319)) (N (L 9575653213215756 21917349912 17614509198372 9575653213215756) (L 12866065 7471889128649752 12866065 12866065) (L 54894281 15348101308424 54894281 54894281) (L 65923827 11288276125704 65923827 65923827)) (N (L 8138259 12803046667294 17618537318442 8138259) (L 33201943223 15420031537180 33201943223 33201943223) (L 25473561 14522665423892 25473561 25473561) (L 34560925375 11291505739788 34560925375 34560925375))) (N (N (L 51714693 208179 12253580518420 51714693) (L 85667 14045667956808 85667 85667) (L 30791799493 14595394670632 30791799493 30791799493) (L 6381115388755739682 14523744937002 6381115388755739682 6381115388755739682)) (N (L 4830535840239196676 200045 13080364874800 4830535840239196676) (L 14642600485 7895887229528080 14642600485 14642600485) (L 14651005509 7260786921075766 14651005509 14651005509) (L 65920747 31197026408 65920747 65920747)) (N (L 23798817417 15419375140888 8597240898675748 23798817417) (L 25146254995 14039999593500 25146254995 25146254995) (L 109267 15343538936844 109267 109267) (L 16868812368052 8174474916549640 16868812368052 16868812368052)) (N (L 9857674860046344 24445217832 34408063024 9857674860046344) (L 48588952 14177439076382 48588952 48588952) (L 63059 28363014180 63059 63059) (L 207763 11288812996620 207763 207763))) (N (N (L 43851399 222127 7330463907602452 43851399) (L 8034429470852228 6414020422152208 8034429470852228 8034429470852228) (L 60661447 7049404466883628 60661447 60661447) (L 117349 14527773057072 117349 117349)) (N (L 10611335695 211321 26354991172 10611335695) (L 23264315532 6414433812757528 23264315532 23264315532) (L 14321218848908 7472855764734010 14321218848908 14321218848908) (L 66969323 17611012184072 66969323 66969323)) (N (L 47000211 26220194844 34402785316 47000211) (L 15717393941 12530044393500 15717393941 15717393941) (L 45639 28356696076 45639 45639) (L 50496852056 14318382915592 50496852056 50496852056)) (N (L 7610840062175368 13770112929836 34405931056 7610840062175368) (L 17205419660442 8949221255833630 17205419660442 17205419660442) (L 108187 29982015556 108187 108187) (L 220433 12113446723596 220433 220433)))) (N (N (N (L 99973 198949 11428945218574 99973) (L 10069194215795726 12806265531427 8177093504442430 10069194215795726) (L 17062194719 8951420279105566 17062194719 17062194719) (L 65119 15349987703844 65119 65119)) (N (L 7047339141565572 216399 15964972306468 7047339141565572) (L 14105727497 12801165250576 14105727497 14105727497) (L 31325523593 8950872402335788 31325523593 31325523593) (L 27577927 28374560848 27577927 27577927)) (N (L 2285640201 34142485539 16386415975528 2285640201) (L 62738063 7049264343574552 62738063 62738063) (L 10892384785 7895895551027278 10892384785 10892384785) (L 34422247632 15964429144072 34422247632 34422247632)) (N (L 24333593221 11840967951902 8174891796815914 24333593221) (L 93751 14592978742300 93751 93751) (L 114327 15349981936654 114327 114327) (L 67237084 15961200578568 67237084 67237084))) (N (N (L 5511685 204075 7330463102296078 5511685) (L 30241272465 13768878753338 30241272465 30241272465) (L 36419 12806265531432 36419 36419) (L 9022690991124688 14525354507302 9022690991124688 9022690991124688)) (N (L 7118946179815563 218465 34403336230 7118946179815563) (L 6588487205 6556682056919056 6588487205 6588487205) (L 104011 8949636525487156 104011 104011) (L 27577897 16383605267518 27577897 27577897)) (N (L 21647138445 13421544225816 8174478674646052 21647138445) (L 90769 7895063669542936 90769 90769) (L 54894225 14525346642952 54894225 54894225) (L 8813030826419378 6274243931687944 8813030826419378 8813030826419378)) (N (L 41759383 14182426123294 15965763981354 41759383) (L 24608853655 15420568410140 24608853655 24608853655) (L 59093717 29978863636 59093717 59093717) (L 9024755801373886 12253578421260 9024755801373886 9024755801373886))) (N (N (L 6907426824589445 220471 15964432289812 6907426824589445) (L 5262036981152760836 17482178690124 5262036981152760836 5262036981152760836) (L 8036632798268098 17482429013032 8036632798268098 8036632798268098) (L 117443 14526160865322 117443 117443)) (N (L 23257750149 209261 23664318512 23257750149) (L 11815437 11840162641944 11815437 11815437) (L 14649952781 7472855227863094 14649952781 14649952781) (L 17211874710698 67223148 17211874710698 17211874710698)) (N (L 7329364009621640 26213891100 15967657709604 7329364009621640) (L 32664022707 17475986537500 32664022707 32664022707) (L 109141 15346491738124 109141 109141) (L 60983 6908249828777992 60983 60983)) (N (L 24872563351 26894700584 7331842055243824 24872563351) (L 15492651 6415396690745374 15492651 15492651) (L 63003 28364587050 63003 63003) (L 206089 17614502906892 206089 206089))) (N (N (L 70153 204101 17616115622932 70153) (L 10351220159693830 19337852944 10351220159693830 10351220159693830) (L 102985 7893829403307052 102985 102985) (L 27576869 29976746032 27576869 27576869)) (N (L 9505142734590982 217465 31992135790 9505142734590982) (L 46487183 8947708622027800 46487183 46487183) (L 106063 7895343110854714 106063 106063) (L 122599 12663478295560 122599 122599)) (N (L 76309 26221245468 8174891259944998 76309) (L 15717386773 14179318126620 15717386773 15717386773) (L 48711 34418268172 48711 48711) (L 33355371 34408042504 33355371 33355371)) (N (L 7612490269927560 15416291016748 13494567077950 7612490269927560) (L 30253 7893827524258846 30253 30253) (L 8811378329097370 55394412 8811378329097370 8811378329097370) (L 206101 13493750237196 206101 206101)))) (N (N (N (L 99975 207141 24738077710 99975) (L 21650814615 13768341875747 17620154753092 21650814615) (L 50165407 12804923349032 50165407 50165407) (L 130783 15972892200996 130783 130783)) (N (L 13764334260868 214357 34402811940 13764334260868) (L 10488934528992266 14587878461456 10488934528992266 10488934528992266) (L 29178038921 8951422158153772 29178038921 29178038921) (L 62771943 55406700 62771943 62771943)) (N (L 10876100105 13424494929936 34422210670 10876100105) (L 16378902432910 6556820569615384 16378902432910 16378902432910) (L 13040392777 15343537888264 13040392777 13040392777) (L 17624190787760 34401751048 17624190787760 17624190787760)) (N (L 12389946041476 12390729803806 17616121390122 12389946041476) (L 10915272581735446 14043757704220 10915272581735446 10915272581735446) (L 8670640303869078 16383592684558 8670640303869078 8670640303869078) (L 17077952063 11014211902476 17077952063 17077952063))) (N (N (L 18098693 201009 15967651942414 18098693) (L 30107057296 14593536337978 30107057296 30107057296) (L 100933 15417615608872 100933 100933) (L 9022690990071968 15972892725286 9022690990071968 9022690990071968)) (N (L 10342375949 200035 13079559568426 10342375949) (L 11818533 6556819495873552 11818533 11818533) (L 54368971 7473129837336628 54368971 54368971) (L 12673603213496360 15971289976900 12673603213496360 12673603213496360)) (N (L 23798817423 12803740038168 12668049055780 23798817423) (L 15450533427 8951419473799192 15450533427 15450533427) (L 59089613 14527762571272 59089613 59089613) (L 30722645 8174200038640648 30722645 30722645)) (N (L 48049811 15414394390046 17624979793962 48049811) (L 8668024526163094 17482429013020 8668024526163094 8668024526163094) (L 59093657 14527765717012 59093657 59093657) (L 67501793 15964430192652 67501793 67501793))) (N (N (L 10231303 205117 34401757204 10231303) (L 5263726381305709572 15421659725908 5263726381305709572 5263726381305709572) (L 8036632797480068 6415948325611564 8036632797480068 8036632797480068) (L 118467 29975173162 118467 118467)) (N (L 11839114384516 209263 24742805554 11839114384516) (L 23801976485 13764315330584 23801976485 23801976485) (L 5984586549879670796 7895342573983798 5984586549879670796 5984586549879670796) (L 12814616116631596 11013942417416 12814616116631596 12814616116631596)) (N (L 7330465535301768 51138588 13491057494052 7330465535301768) (L 8527149196461202 24979722268 8527149196461202 8527149196461202) (L 6128983214411523092 14523468636172 6128983214411523092 6128983214411523092) (L 66973415 8385993467518984 66973415 66973415)) (N (L 29167530645 28505319464 17618538891312 29167530645) (L 25684698795 7259821627168798 25684698795 25684698795) (L 113355 28366684210 113355 113355) (L 206093 8174475453420556 206093 206093))) (N (N (L 9808654857 211273 16792287242260 9808654857) (L 60649127 12801165244432 60649127 60649127) (L 14114132549 7260785578898476 14114132549 14114132549) (L 30722629 29978879026 30722629 30722629)) (N (L 27821153927 201607 15968461967422 27821153927) (L 62743207 12802238992408 62743207 62743207) (L 6020121941324106766 8951011720338490 6020121941324106766 6020121941324106766) (L 66969319 5850794512885768 66969319 66969319)) (N (L 7121154581 27423184924 15967658233894 7121154581) (L 24340417173 12531118139420 24340417173 24340417173) (L 60951 14521858541582 60951 60951) (L 128747 13074982534152 128747 128747)) (N (L 8140307 12531118139427 34409639998 8140307) (L 23069 7260783699850270 23069 23069) (L 25475613 67190867 25475613 25475613) (L 214297 34408044556 214297 214297))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (packedGroup 6 0x3e791d5471d5727c99f1e33ca5f2780955646691c63a18aae2ac9f0a21c8d1e22f899697765fb42491da41a65ef3a1899697b65f73638d2a36c8c9e46691fa45e65f37b7870a3cde5ba1e74f273c98bc23cd65ef2ab8ab222f9f0997ac87222f65e70398b3d978cc2227865df55c9f267c78cf237065db43a8f924688dc1975c86a2238e8643ba5bf46e91d196ac62a7bd65a326581c155ce5aa96f85c655ca5a21549dd27c7955694b9f0a27789ae657557396aa5be1719dd27c78d1a55590e27ac849a1e8a5a294b84da7c289de00989ae9539eca1e99ef61869df20ac823255c65bf346849a96f65ab346849a96aa5bf96884d196acd1a438849a176809a136a5a31c39edd555d55615aa5aa968849a96f9e9a1eba5da7b255571b290e27ac849a133809a7c7a5d65556537126a535976dede1e886ca1ea9ef61d286ba1ad8e620b79f261ba9e01974c63277c4fa33e891ad973d1fa41165ab1249e9a1b2a5be126856a96a84cd96fe5ce555a5d27c965a31b290e27ac849a968856a96f84cd975c5aa77465a39739f26555a5d27a69f1e33ca4864668f86418a5a194bc49a02a8d1e13655577c786ca4389eb2126a54a13484ce7c28d120269f1a77489de26b955694b862e38d65d31b2849a1b586ea7b29e0202882de1368caa15486c1973df1e1b2849a34684d21368026016809a02a80a27749f0a780a5ce3649e9a1b49eca154a54d973df1e33d89ae21a8d1a36d91a23e490ea2238aae1b4a5127b265cb3e4904d971cc9e3e8918d970c5a67c765bf02685a277465bb0ee9e2996dcd9215065a315aa5a196cd04647e907996bc8e601565ab0269dd243885a27ac65a71268d1a39884de00986bd968c5423649f1d94cc14a15d853d438e5324389edd967d04a47f9065966d08a47e91c5965c2ce1a04f973e59095963c49a96350b395e90b1964c49a135658f02684d5962c87202a8d1e22d658721c80aa34788b93fbc48e13a4f9f3e78fed960cf8695fd04613a657b47e906195ddf1a3889f2995cd04a957d1fe423655312684cd27acb161e049df27a8bbe277653312685ca16f9f1e7749e9a954a5327c28d1e95784d995ac98627865631128471957e5327c28d1e7c785ca77485be7a6a552364856a1b2a55e780a5627b287027c98cf2780806e108814a364856a69fa56a36f819a95bd1aa3efd15a3ef656b21c899622d88be2dca5673078ad1958c06e108887205284921eb82ce15290623e18fb63f8819a0c689962ab88bd957c70a7b765331729dd216f9e9a0529f1e364849215a8cf626ba5329579eca1eb854a4188f864668dbd957c07621a86fe1c09e027c984222ac819a223a55b3eea55747690e994cc5ca77480767c789ae33d886a16f9e9a954814a364849215a849a1368caa3469f2636f919a4688f863e4906243a854a22387a21eb8ab27b2a53278065530528d92124856a126802601680aa13080a27c29e0221a8cf626b84220668fb63ee8f863e4906243a854a22387a21eb8ab27b29f26953ce621b050e3126a54a7c2a552016809a0289dd278090e213486ca1bc870e7b29f2612582ce3938ab2108831a9538fe1438c0a2780809a774805a009886a1268caa3378d1234684ca7c69f1e7c989ae2ac888e43890ea3e18f92411917a3eea5567a6814a1648422066655717c85ee1799f2277c9e7a3638d2a02f848e32784f6393872e1af9ec9954e54a7c2849a13384d61b2870a1bc870e3379e027b29f260b38ab21258e4e3a191c6953cf86422868a1eb87a67a685ea7bd654b12680aa34784d5951d1a2950d1da40d653f33e807a12f653b36a816a15965373468e621b0802613765330b786c194bde7a146984594acf924608c9d949d06247e9199555ddd21939df20ac823255565233038b6e31c651f12480be13b651b4829015945cb0240791ea453651339887023a7650f79586e2780650b02e8d3213b650705a8bed940cea63b7a4ff21891e647a90d193ecc363198c623d88be228364f747ba4f3470910993bcc362de8a8a31c5e5b146850a79664eb30ea4a9939c15a17081bd6b4c93a2488b3d6b3dace6b48b3d3c5cf163c48cd9938e47e117a4df1038055936cd3213c496b25a8b0e25764d72e083e5934cb820fa64cf458a4cb4809139931cc062ae8426404d13e47a9011930cbfe1098c4e92fd00e480916192ec97226d4af32bf8af23d164b730e88d225f8a5228464b33c0a4af15487dd92ac8d228664a73c38f69928cf023cc649f25f89d5926cc3e3b08f0e3dc86221f7649730c8b6a0d5843a0e8a493405920a3fd648f30c84063bc8436922cf461f5d02645c92190fbc3ee2c583d91f4c7d62fa87d1921cd9236c648334a8d9a375647f0de840a117647b91e974a1fb96f591ec7f21ff990591dcc320fda46991cc412114467b19e873d91bcb6a3b6646b205a461919cc262d18bf631464630d98431312cb5e312415f055815e2fb645f12487aa150645b0b786bd915c48a12d645302581c1) (packedGroup 6 0x97584a60b19e563e4805a020807a7c29e0221c86f69168caa39a8f323088c1e22f4f9342e8f920b19e5642ea5d67c98d021e5848a12f903647691a255c9f29917e57a40b5863917986214f65d712986fa39886bd43cd15a43c4f9312982c679586ca1b98f921af657f973902d455c2c67958cee12284be12d915695f50bb98390ba7c765a3235896542ec2de0b1a50e78080260108cde1e88796795848a33ea53e40d91da46890ba200842278a9dd20a4a4e60709e9a265a5d595fc51279e58630539f221829df1337c7960b19e5661884a633786ba3989f261ad82de78086ee983848a340807a12f903a46e8fea0b982c29848792108838e774a5a20c54cdf1d39e7a1d587521cba60e61884a60b19e5669f9a869859f26398a54e0b79e02943807a337a57e5559f1995fc2c6795848a33b8d32144a57e12f55571e78e9e3079555985c796985a575986d85a1fc96b5985c2c6795874e79e872e9838d3214491d295fd02e47ea57d960c2de025833d95fc2c6795848a95f55572dd95562b34cdf0b19e561228cde34284be7c6902e34c851296044eb0b19e561229a7e6a188ba6b49f1a34c851213a6613983986212982c6795848a1ae86b639882c20b79f267808d0201e86ee12f903a46e8fea0c4838e1e4660f0b1a60a79558630b19e56618a60b16c9f1d981c5ee7c89df234da60302f84f597fc7aa150853e323801213d65a3014802601082c6795848a340807a12f903647691a269f9a862ab8ab27c2a5fe7a69f1e78a8d920a4a5a236f65ff170a5aa94e8ca636988be97cc9d22fb65d73648dbd974cd4233665ab170856555cc2c67958d0255c58631e586ca1bd9e021be9f260b19e561228d0201e84be40d91da4689f2a55cce1697b508b23680551e5c4a60b19e561229a7e6a19eb2422850a1499e7a7c6874e352850600c803603887961ad86c61b286f61be8caa3318e667809f26975807a34084be40f8d8a45688ee6b490f27c2888b21a8ab222247977ac82c6795908a1429e7a1d384a61499f1a352850603880e600d848a69f9a861e586be1b286f61be9e027c9807a340859612f902e47e90626189f1d472c48a15b814e14f906a476903612f479732a8e661a88b3e1e58b82362508b7ac908a4729eb2422860e6a051cb7a682c6795856e472902e47e906255c814e77c862e1899f227bda45f366a45d69ec42297055730b19e56165848a1519a7a36687aa96a9f21422deb242291fa40b91cb0b19e5612285964749f261be9f1e33e84b212da50e01680820b791ca7c251d31228d021b984b1422de7a7ac82c6795848a418957247486ca1bd86fa7809f2601e859612b903647691a297c9e9a97487aa4229ef5438df2234d8d9a438508b0b19e563409eb2165848a7c78d92422a5ed97cc2c6795848a7ac859601e84ae40d91da4688d0297b861e6a065ef7c79f22977cd8e36c65c30518232062557341890460b19e56122872e55c84e63238d3600480be7c89df2977854697065df0b19e5615ba5c31889e99474de7a7ac84a60b19e5647486b616582c679587a2122a5c2974d062411854214f8c8e00484ed618c7a20b19e56122a5b697051d34189eb212982c6795848a010802601482de780807a618a5d21ae8caa3318e463989f2634086ee12e903640e91da46e91a2474a5d60b19e561bb8d027c7a5ee36f65d70b19e5615a856e1599e99974c2c679585961e882c6795848a150a5c37a687be6a0c85e7bd58630b19e564119e7a1228c8e13b80be6189df169ec48a15b853d618df1e3648d8e7a686227c855730b19e56122872e1d39e7a14284e9555dad22cf8d4636251cf2dc8b3d472cac60d251c70398505455c6ca12782c6795a50e1b386e67b29f261d38e6291650eb106841601550e3124904641884ee0048545422c546053a5d1402d20a4774fa73669f213e2cf8a0064f933989f253e1c17e1984e4b12384ea13b873202f9ef61869df126ad1ca47f9191266c86a33f8ab222344cf2dc8ad10b1c2c6438a5c27ac42c755c9f261338026016809a02a80a27749f0a0b19e010b2d1fa42242c72ac8cfe1089ede55590e27ac849a6a09a7a0b1880221787a27bd82ca47582ce7b286f21d286b50b2c49a3918e4e7b286f21d286bd0b1cab233f886a42e8f923f990ea473831a0c7888a2238e860b182ca2d989aa2668e4a2ec91560e88c9b3e99009133d5727c99f1e33ca5f27809ede555849a69f84ce3258c9a3939eca1bca52e1369f0a3448ab201f9f1a36c91a23e490ea2228d7a6188c1e2b644cf55c9f267c78cf297c9e027b795561268f867b286f294b84ce7c28ab201fa5d63a189ae4739dd23e485c6468a4867a64f8755c9f267c78cf297c9e0255584960b391c63e1908a1a287ae1e99e9a7bda5de3448d1e7c69f0a21aa5f61879f21977d55697c9e020b384964718f86422868a1eb9e9a55c9f267c78cf212684d61719dd2108806e4758aae2ac9f0a21c88be3088f322f889e1475ce860c68f9f)) (q (packedGroup 6 0x20fa471998c83e418660f9839015997cf0a3c18cd9996caa63c18e6d995cc2628f8c4d994cc3e3c388463dc664f0818a11992ca9e3068ad1991ca9e2b466432248ac998fc366795663b2a78ac998dd17245b66330b786b598be4920e6662b0d59e5504fcc3e2158df63db413b04e801e04f66272b98c51988c84e3d9661f37d8f61985c6921f466131a487d9379cdde3798cd9981cc2e981660f482915d69fcc2e69f660b0e18451981cc52457920a69fd0164819a7d980c7f260f41f310381f21135a872d48a9a6a150af43790ad97fd16e45c90d597bd15e96ed20a48165773c0a5233088f2d943c7fa60d64fb30b8eb22068f45936d15e9195f2b30b8eb220b8f457c9c5623365f2320d838691c5f1f13f87857c2cb5e3145ecb212877979ee4ce2af5e5730c880e1018431780d13a440d202440513f47a913d77ccc06774ca9a2d18abe933a4656a1cabe0e69a8344e92023fe5a7f10c8afe3d1557334f8f61471c3760f8502745c902546bc80610c5183480900d455ceda438d16e45c91f142fd016425d20a432508f0dd8ec21de5067205a1d9418c36e91c504f30da52112dc08212d504730688922b350372da83a13e9cd5e3568b3d3cdcf0e391cec23d94c8f1278d5e47147cf02581cd1eeccfa36d47971568cd91b6d1f245c9005074c15a06f400b0029eb20749a8112ecb36256405b0b2902d003cd0e6b48d89002c1d27bd805a7b287a60169eca0039f2639382c67958d021b6848a1ee9e9a1e59e7a17e84ba77c814e153906a4769036424868a00284be1619f1d1e5c7ba7a6805a7b2800e7c98e4e0b19e561b681d27bd848a1cc868642591ba414906e1f39df21829f223668d361e547cf05380be55c854d1eec05a7b2800e7c98e4e0b19e561b681d27bd848a17b85e617c9df279e9f221cc80be34d868695c84f5003c2c679587ba42f800d1eec1d27bd805a7b282c6795848a32384ba79e87323919f2217c860a7a69df21ee80be13d904a47f90661f34e470169eca0749ef61e982c6795848a12e9e7a323805a7b281d27bd87323669e9a17b9df202f84f641291fe4238c961b3868512ec5e617f8fa67a6400f0749ef60169eca0b19e56122800e12e872e1cc9e7a7b785e617e9e9a77c87ba053854e41a91da7c7903616190e112ec4ba7c885fe79e8d323839f1912ecc920749ef60169eca0b19e561228d3679e85e617e9e9a77c87ba053854e41a91da424868e1a182ce1b29e023cd9edd003c1d27bd805a7b282c6795848a7c7800e46390c6415907612e9e9a17b85e677c9e7a02f873213d44bb12287ba161a5b5003df2a0038e227c6400f0b19e561229ede12e800e020807a3279f0a7808e4634587122b18e9d392c27206f44bb0749ef60169eca0b19e5612286ce392857e7a685ee1799df279e80be1cc8512936a57e12e4e4b0169eca0b19e561b381d27bd87a612284be40b91fa41190621509a867a69e7a17b87329809df11e5c4f6004854d074c2c679587967a6857e07447971e582c679585ea1839eb21429e79074c7960b19e561228e4a476906a0749eb21429e7a18a862669f4e4b0169eca0b19e5612290364139182392915617d86021819e7a77c9f2202f8d9a34d9ede13d872e46b9f264389f1d46bc48a1b68e4e77484bd438c2c6795848a438515739287960b19e561229eb21429e7a18a86267c89df2618907643191ae97b50e31e386ca1c4a53e7804e4b0b190be79547970169eca0b19e561228e4a79e85f6183862a1899eb27a69f2277c856e618906a47690361e54e4b3929e9a0169eca0b19e561b3857e3929e9a0b19e56455955640b9df247e86324385dd30038c9d392c05a7b282c679585ea1879eb27c88d36392904647e902e165805a7b282c679587971b39155016c05a7b741d31818fa60b19e5612286021e541cb07280220745a8717987ce7a647971e59df122fc4a622f5a7f7c89df2618cd9a1e551570b19e561229155555c0be122955613b8c8232384b29178795555c48a411904a47e91fe40b906612c8c861e5515712c90bf33e9f1d3e4cb0e2c4a4f9337d1ba42f48bf0b787069534797053854513acc0e2b4405b016874e79e874a7bd8cde1ab87561d486921cb87960b19e5613aa60a3e49e9a0b19e5612288be40b91fa41185f298148bf0b19e56780807a943848a69f9a8622f4f930b19e56780807a943848a69f9a8615f8f9247e902e22fc4be4558d027c688be7c94f93411906297f47cf0b19e5615f848a61844eb016874e79e874a7bd8cde1aa87561d486921cb879612982c6795848a7c78cfa16c955640b903647e91da41190624688f9297f9dd27a687ce13a9f0a26b85f27c8a45b3638dbd13ac72e21ca45a15784e9916cac62b08f3155ccc8e13d44eb0b19e5612280a601580b213a84f63438d327c655570b19e560168cde1aa869255580723e49dd1555c2c679585b21e5915695d50bb21a89ae2234f93025a5ba0cf48bf3429555016c2c67959f1e16c90ba) (packedGroup 6 0x4e393960dd8b7e1de8fa63ae856213e8cda0158e960cb8721612d84e3058ea630b88ca1e295f22daa6920d5984a9d18b6e943d20a9438ff60e6677b39c8f299ddc33a0ca80559dccc420e18412117676f3078f319dac17e109676739c8f259d8c97e2fb675f1fc96b1613d6b2613a6019d6c72a1d387259d5e74e11f67532d6a4663a09155613cf025ac984e0f688ca4e393961fe98361a487da105841a104847e11ea74f0dd878a1dc877a2c4a72613e83e60cb8055613c8ca613884e614584f201984e3098ea69d2983e3bc8f46481920a457a6d65ac674b20c88c99d1d01648184322eb8f459d0c39a1b68ed91ddc6921f485e61dcc7722ce87759cfe6c23b4648b92284319ccc3769afcb760f8668f2f08bc61f6650f0bb83020bf984a60d8a9e3a68ad17c8cc427c8552b20e8f350f6e50e57c83da30d96b254aa68e5e3a6926128b6e9b450bf10c90be21866930d583f630c8b6a30183020e69a863fd8e724829016795843260f881e99c8f7a614668f0f68c365aca68e232650f0f68c3654a8b7e9b443db5ac952a232984e3098b5a9b5915e459920a47a90163ff83da57ca50e5e383560e69e560bb83020bf983e61298361a48a9e3a687269528ad9943e69223243db5ac984e54a88ca0dda6be94383da1fe9836232938e1fc983e9cc86920238719943c8ca1e2a50d9cecdf630f8ec23bd8f719afcc269b59162480913a2ff8b5a9af67331a487221c68e9613566bf0bb87f260f87fa3c098360cd984a2a68abe611ce723cc58432dda64954acc165ac984e3098b5a9b5916647a8ffe9cc98425ac984e309a6d6458920240388ca0dda6be5e383f654a96b22fc88ca3089846072817e7e184261fc87fa3c782ee60f98361a4878a1c858435ac984e309a6d645991ea3ff8b5a610a73357ca7320e683023079849982cbc62eda6099ccc3520d5a6be5e358435ac984e23283762fc93963088c1e611984a9cc82ee0c398361e283e20fb8b82046984222ca737220a1dd9ccca9a2328376309a6d6458920244e8b5a2ae87fa2209836610878a9cbc12693466bf2f18bb69af88c99cae4ca4786727046810e01567233a08ed9402d00a1cf671f48290a179eca9a2fda4663a09e799c6c152015500b40290a19c5e5ba4776713231914b482914a2c0670f3ad8ebe336670b97f88617cacbae7ca67032dd8ad19bece723b666f730d8a862de8c6d994c6ce84750db43790d9748d21644bd1c244b5bcb05f89b960ec0f60e853933a6938b3078f29232dbca60ea652748952a232984e3198b7a2df984204e95f21e680f67bb48cb5aca6f65e3938a4e48c46232848661483d23dda701748dbca994983a5aca6f65e38b423ab846211a95f21e6984e0d68c269b5a682457916e45982ee0bf8302482917247a9836612914a47c8ffe2dc8ede3b690366108e7223e89062c0a6fa748665360e96b23aba6525e38c3291d901648291de457a6d66138c361fc983e3c08c163e08f2a31b8e722a18eda2d898419c1c2ee39c8721994d83a6f296b2994984e119879a3e0a7039808c423c0883e8ff881a614a6ff37d8f69994d83a5ac93924e288ca6148f7699466fb9528729994d6b24e4938a60e88ca6148c421fc983e2118df69295bcb5ac983a6f2978e994a6f72d0836630ca476405920a3fd915e9b5984e2df8b6e57c984a9bcc3020e6665399496b19b9ceae19e665330ca476405920a457a6526148c3e9b9a6d72d68bfe31466534e29392232984e959cc369b55bcb5ac983a9598b42994984e2de8b7e2db984257c984a0d68a9a30183020e68ffa480913a2ae983a57c835a0e6900645c91f23fd920a4528eae1e69bca2c088f23b766ef3098eae3bc88263d1a5ee314665360e938a4e488ca614a65298066eb2a48c79959d6b29ba9852310a5669b9e6e261366539b98b3a37da651959e60260e8eae2d68c262ff8c5245b917247c8eda39c916647a8ffe9ba985231088469b990620d48b2257c839a0c082ee95998499bacc4260e881a1fc983e104a6ea20f84519bac36e1e6883e87648cb1fc881a30b8eae2d68bfe314915e45b920a45c90a2448920643591f293e8f4e2188eda3b78ba63ba8eee34a87fa3398c9e463917e43191fe4159086427919246d8d7e0b4866213b8dd629288ca02f89fd0b4c73a1d182d21a266e7310884691c66e33dea6df3058c759b6c3362b466d7305a6d33e08c759b3cf1620c87da1f786ae7c966cb05780559b1ca6e28666c32bd89199afc84a11466bb3048a7e31b66b73bf8f219accd1213466af482920693e66ab2ff9f099a9c202121662743290d64829172405916e98984319a8cbc69a7cbea3cc44eb2a784e99a6df0a0d5917610c902b43790299a5c8321de6693310a68f0e1a60220da4719a2d01e1cfa68747a90a59a0cbfe2d79f0a0e6a67f459a67b47a8ffd69fd20a69f66773bca63e1f59f2999ccc163c08f2999bc6761f6666b43290d64829172405916e10c8b9631450974259205999cc42))) (q (q (packedGroup 6 0x405a47645b917247c92062d68f029e298f254ac8429d04ecf30ca6d645b917247c9162480913a457920a4058b5a2ff8bb62f18c1e3b3952a9e0a79730ca6d645b917247c9162480913a457920a4818b5a2ff951a3a9881e3d38ede1fe984a3718d6635e98c61938a8e38f551b635951a64f4ecf307a47663a8a9a9e58d6635e98de0498a8e25aa77a21f8ece2ad67979d98ee19e2cc323a9881e3d38ede3718d6635e866e38f8a8e63758e32b48c329b5916647a8ffe45b917247c90d6458920244e915e48290160f68b5a2ff9c0287d98e21e6952a20ca20e207885e588a1ba0d5866e55980f20e858e32b483da91d8f029e2a52287d9c020729f86638878a9a4881e54aa793559817e64b58e3552817e638678b2b48f029e2a78f30797b59e2e1f670083da9e28ede3598d7a9e381262a39e3e25a852a952a13d9e3d8de645878a54698c59e2c3f630c8ea22bf8ea610c88063d998f264f878a54698d5918cc3220ba4619e1cc3e54a678320ca77d9dee7663b666d3201a741794d8463b644d702884d55edcf023cb55db0fb83de0dd878d546ca9a0c38e822af54db2e081260af82ba05481ce0278096256910f2cd83dd2b4cad23e08ad25368c1630d83da5ee95da11c951a4438c79576cad25368c165ee95da0f68b6a3058c363c0a6f62a497b631b80fe2db97c22a68c060c083963fe920244ea77a2af57bf30da6e95eecc360f68b7e31d8c6e11b951a443c65e288a6f62998a7e5ed97be5ee80fa9b6817e4438266585d0de3f7555399e8fd5448d20a44854db1048c163c0a66220fa6d211a9e529df879e5368f8258583d9536e77e1e78c163e0a6f653683da04e955203f9eed9dfcf029845e533e09e521e683da30596179bd813a5859eed794d54a5368c1630d83da3e09e529bd956604e955220680fe7c166d33058c3691c8b169b4561703c80fa585675f02181bd0e9c83698443970e98ae60e5674b3e0a6f5998cc36119a6619d0cc3e79466f329d89dd3f6ca3a2ff8c2625ca6f23f48fda48291c2448916a27f8ade31366ff2a68b4e0c38e823018abd990ca9e99066f305f8a2e09750472a790459b6cd7a2d880fa2318a3624662a702781bd794cf769bf57ab8a983ca79455633088f212b4cad230f95625f197aa11ea6da3cdc83a3dd8f359b6d7aa926c79a3dda1f55eae49a5eb883a1fe97aa943c692423649b3098b5a9b5a48b3ab916e45c91f23b6a0d339c98cb3dd8f25612cc2661258531439ea5227c89e2b255633c0884610487de2118c3e3c098525588b3a3dd8f65614c4122118c3e61444cf2a78c1e3a684cd614c36e11786223dda4a560fc8360e195631048c4291c95479a9845d4cccb529bc50632a78c1e9b64ad33c083da2b499425f2841220f87da1f790621a4932f1fe98d5418cb5a309a6d6457920a428916e45c91f219d883e45d90de3f7916647a8ffe1048c424fd93fa63c8eae3b7983e15796220db906211784620758612086822217b956664d865e5518a3a1a78262097805614784220cba0d12b4cf021e883da30b8ea69228ad24cb93325f18b5a9b5915e45b920a45c90a248190d647c8eda3b78e723398d6e5eb87fa5ea86929a38f3135bcd6e3a9881a93e87fa2188eea3bb98512b4c3da3a98c2e3c084121f687de1298676926a7727c886aa1a4a6a605884622b495461fe98d1551c65e0758b5a9b5916e45d917243791f23f78ede1fe861208885ee94398c92b4d56248e95462d6a6d6086a75245b805655791720cc8a9e3078b7647ca6fa2b466931fe88621979545926c41231083da3a98c2e926881a63b8b5a9b5916e459917645c91ea43791f23ff8fde3b78d6635e98de9a4879a583a7429d284860808a8e1178b160d48b360e880ee259674b310a19a17b84559d0cc42197852e5529036080835211766931048c420db90621178462075861208885ee55298e6197a50f28e8262097851e108a2e20eea0d1926c3da3a98c2e926879a94398ee5878b6a0d6873e428a60348290ca4778ff62188ede14b83a1943cb5a9b5916e45c90d647c88623b7852e14685267b5a2f68a980d2141808e32884d5926c4123108ea630b836e418845e118a49a55898ee1978862432920a428873a1cf8ae694085ee147a3860f29ea9926cb5a9b5915e45b920a45c90a243591f22188ede197851a1ce9549922c83220183da3a98c2e1e8883e4cb93325f197ae2d6a6d6457916e4829172428920643591f23d187fa2188eda3b7a3ff3ba8eee3398d6e614c51a463cc9e0b4918e431909d613ca5e93a584b9c2a6d560fc35a1d0851e0e856b33088f31423c78a42348cb2a7a6d90f6d6b298088ca0f69852613983730d883a3de8f355e3c83a104a49a9dc55f320a939730ba4894e3cb6a9d043db0f6a75e60f43db5ac87fa0f69835319e72a3b643db23286923a98c2e61383da3058f029d287da104978e207984a4e395f22da83568ffa746319a50d4e3c8ca1a487723c087da10684162f787d26138c36) (packedGroup 6 0x9ff9919552c3da9f88c4258498f664180fe3058c6e9ba8a7e04e954e072a7da63e50a79d183a13f4cad23f490a63dd954a405955a91e50173098f763bda6d6457920a40587f230f97b291da622636554b2b48fd2a0390a543fc36e11881260f750a70f6954a3e090a691e83da3098b5a9b5915e45b920a45c901647c87f264297b22078ea60fd87fa918984a3b798c2636865e359852e149878a55381262a3896a9529e4d429cf8291e8c262d6a6d645b917243591f243f88621fc87fa4f593da64298c23a9881a5838ede3b698da6408d761e28e76429954e6398e1238aa39a97da395639d3da4f597ba63f8a3a8e38e16905a5f690457bb37ea4a9429c66e429554b552955b305a6f5552e47a3098b5a9b5916e45c91f21fc990a3a9a77943fc64e197954a429c4620498a8e08082b93f4cad29f9a7f23dd8c3e2b483da9f78c169b88c6e9e8846e2998a7e5ee83f630c8a2235e8b62a048ea23b0a6d242990fe91a90164828fd2552c7f255350ff639a80255250a7197954e556954a231a63e0d99016407920a47a90fe429891aa05c5161d166d33bda6d1a04cf763bda7e99f7c3da2b4a7de91e592b2899929a03cef6215a741a02ce8e3a58de59fcc3da2b4a7de9f98ad20f6a7f23e0a8079ff99059fcc3da2b487f29fc68030778fd59fcd90a641a7f235e8b6230d8c1631b881e9408a92197954d9ffd94235e8b623a98ef2204a7fb3b791de9fdd20a30b92063d166df30da6dd9fcd9065eca7ef3e0a7a19f7e7e23bd8f769f98c262d5a7ea3a8a6d635ea7dd9eccc3e37da7b19facc3e98767e39f8a7e71fc98f59f8c7f29f8509347690919f8cb56309990a9b58d7a3a9a7df4388edd9f6c17e77767d73bc8c2e2098eb23d167d32ff8ef20fe882a981e6069f3cae62b893959f2c4620db8c4219b82020ae844e043811a102a4dd9bacc3611aa6e99f1cec230f8dc62138f713f5c0fa3f566233b0a6219f0cc3e37c8f622cc820a9b167bf2d68ef220aa605993cc422348a6299367bb3ab8edd9edcb765834e47310885239167b32158f699ebcc422f1885611464ab310a4a99eac1b201564ab088a4a99e9ca9a2ae67a33108c162df846631d679f9d98ed19e4cd6638c678b30d8c7631ba76b2a484719d5cc060c09a8563bc0fa7b04ad32b48f8263b50bf30c90bd9d3cc3221890ca434920a47a901647984329d1cafe3b767030f29eb53f5e6da098910647a8fd53f4c0fa43f8fd29b6826605f992163bcad230597b54fbc8c624650633dea6f53cdcc0a9da4ecf126871d135c71e13587212b4cad23c083da3b393ee9b48c3e0fd87fa63490623cd98ed418ceae41853ef0f68ad20fd8ece4fc93ee10a99423a9881e1fe98d241898ee980961e1a488329df8416106a701980c81e3a98c320d58b6a980a7459c0c78a9d5a1d9418cc3291a8366405901e48291ea43291de3fd90a6218874614685163b78ed640d8b422d38e72587906264e669b39c900d3e6c01a4568f99943c83a943552b3c095299a4cbfe0fda4d330ca6995eac69220ca77e105841a9d3560f3a690614fdc3560e6532f142a199403ca9e307a7013b3cece2b48c329b5916e45c91f2457920a40583da2d683f610a8f76403847a11f93f60dd97aa4cb878a1a491ae3b78eda3598d7a39c991e1c781262a3960d46bcc3246b57ab30ca6d645b917247c915e48292060f68b5a2ff83f63a9881e9818f4e3b78eda1fe984a3ba8d6635e8d7639c852e14997aa1e286921c8871e0eda54a7b19eda125886a97d9ee55ead8c620c81262a397aa583e54a25a53f730ca6d6457920a405a47645b917247c92062d683f663c8ea62078f4e3b784366128dc635e81d614b98de0498a8e002a4ea27c98e5403cf762b48c329b5915e482901691d916647a8ffe0f68b5a0fd8f0240393f620c960e1a4a68e93496220d583a210b80ee03c80fe0759566647938b19b9389934cc329b5916e45c91f22d698d73a99e51583c79e876881e58898d60d5951b0bf83994fdcc3258398f20d58ea6207a745403cf762b48c329b5916e45c91f2458920240383da2d68bfe0fd8f029e28376546a6921e29bce6f1a79e4fe93f69e88d7a6478b8293483e2049811604882ee0c88426015a79210689862fb67a36118ee19e7c81e9e6c83287666930f6932e30ca6d645b917247c90d62d68ea62078ede1fe984a9a48d7a14b98c620c8126789551b0f68f769e28bc6307a78230ca6d645b917247c90d6458920244e915e48292062d68bfe5468ea62078f4e3b787fa612a6923718d6635e98c6193a7972a38e359e2cc329b5915e482901691d916e45c91f22d683f663c8ea62078ede10d984a35e81d6193865e637954a638c1264e2ca8e0ae4ecf2b48c329b5916e45c91f2457920a40583da2d683f610a8f02638847a11f8ece9e2a7969e193899e5c37630c8f021e286923ca8e723b691af3a88afe46b87794e2cc329b5916e45c91f22d6a7964e28e723b68ea64cb678b30ca6d6457920a)) (q (packedGroup 6 0xa00cbfe31483f6457a51a10b67ff97b8c51450e4ca4588c51447d11e45067f39e9a4ca9f9d162313490f3008882243a7a59f8c37a01567df2f98a1d9f6cb5e31667bf05b80559dece9a2b667731a582e99d2cd1622d672b9ca8ab59d0c97e28366ef25c89fd9b8cbaa27f50fb0de82e93e6cf9a43e48cf23390f99a7cf7a9a766d723e91499b1cd0e22d66bb2dca6459ace67a45e8b6a9d193319aac0aa34784dd9a7cec29a0cef63d9667f946a66b4578c59996cef63d8664325c89f9989c6921dc65b798ea6460ce88b596ac0a622d6597080a3993eac97e2844f8b0068fb90bdc0620bd81063e28fa994fc08a0248acd94cc0d62cf650b3038c6d938c37e015560f30a960d3f5ca363f564c7309a681930cc2699a648f309a625796cc429385dd32a6a4c54f5cc2693052032e093d547fc4069ef51fb2fd9dd147acb5a9bb51e720aa48d476cc3a9b144b734184b5470cc269b551bf338a5dd46ec4a296a50bb33d90b946cc516796519f125a595465c51e9424493124a531462c49296d5187122a53d10dcc3210d44e712384e5316cc26316468f125868d1a1c4961a1468b12586891a0c4961a044ef12384ed13dc48e13d4547124854514fc49214f454b1248549150c492150454f124854d221c86a221488f21a888d12cc48a12c44bf12284bd27fcc2a27f4abf2a68abd2adca9a2ad4c573098c553d1cc2e3d1442f30c842d10ecc3210e4f4b30b8f493d0cc2e3d04f5330b8f51282cc2a2824a0730a8a0527ecc2a27e4a0330a8a0112bc48a12b401b47680193f9d1da3f94f8f47f8f8d3e2d1fe3e250e747f90e542dd1fe42d503347f903145fd1fe467511f470911d417d1c24174b0347a8b01416d1ea416517b47a91e52ecd2022ec51174809115431d0c646f515b431919543dd0c643d48cf45688cd3f2d15a3f24faf4568fad3fad1ba3fa514f47e914d454d1fa46c4c9f4618c9d453d17a32750fb4628c9d3e3d17e3274bb34548bb12c0d14e2c048cf43e88cd006cf8e00666333a995f33bc840657c44f312384f1988c36610ccc3210c4c4f3098c4d987c0421b0660b2dc8c1a9904f4f30b8f4d969ceae91b646b30ca469227cc1e22753db30f93d963ecf8263e50ff2e090fd5eeca5e5ee654f3bda74194ec4a698c653730fa6e1266c07e26658631249861944cd1a94464ab129a54d929c70294d647f1c0a5a591ccc3e92944df12684dd136c49a13648af21c88ad22ec87222e4e6f2a98e6d0bacaaa0ba44d312684d1141c49e1414c7b30d8c7931dcc3631d4c7330d8c7131bcc3631b4adb2a78ad92b3ca9e2b34ad72a78ad5264c87a26448b321c88b122dc87222d4a1330e8a1131fcc3631f48eb21d88e9159c4a21594a1730e8a15283cc3a2834a1b30e8a19287cc3a2874f7330f8f713d8cc3e3d84f6b30f8f691b0c4a61b046c712986c51afc4a61af46b712986b51aec4a61ae445b3108459113cc421136417310a471114cc42114445731084553d9cc3e3d94f6f30f8f6d8e6c8369dc5f0b3ada659780c4a294e5907310a47d63fc36a0f758f70248129639c386212845f310845d584c8d62cf560f10b8baa27f4a632348a622594c4b2d78c260e8a67e312557325f89e1556c4fe358554b0218129551c2a204e53ef0d68745227ca9e3a4889d4f6cebe55c520b3a48e8a379491735e891545ccd42362516f30e88d22cf41f331081f1442cd66255510330da6b9401c8c692e89124409115243de022434fff3099f0a45b916645c91ea47c8ffe4294acb309a6a9245ca9e03f8b6a4828afe2bd83a24009006470917244291f22458ee221f8e722b250a72da80fe35e90a5314cc2631453d72a381260f78b36259520b2a78b6a35e92063b78afa47b91f247091724429006245839621f82ee2b352072da80fe35e83a21b68edd44ec4667c851071e283369cc50df30c835610c50a328c93ed425c49a9ac501742588613f7c2ee9914fd335e8edd35dcefe3be8cd92b4d1ea441495f99f8395095cad20f682562c28b122578ef63dda61d2aecf763bda521257cb422c38d762de8b822dc87f2642961264199023a98bfe2a68302919916245b9166480917247a913a47c8ffe2ae8ede0e5887e35980ee03c895e2a3954d35dcd761fca7e22d0990a58498f66418ea603f8d7a2db8ede64091f20c09172401839535dcb7e9f8960d095cad20f68fd25528d6e91e8256a039015095cd6e095a47935bcc169d242573098c461fc93d64f6990a58498fe2d6a6d63a98c42457916e4599176482917247a90de428920643591f23ff8fde3b78eda35d8e7235b98da0e1884a551955a121954e116865e03c81d60e58422095555b31082029a7845d551c84a0e18c422f19546982554b0f68fd22b4954a5568f76405a39a64699065f1961e2d980fe0d583a29249e55556e7e2639a7e263f955a8e6cc169e258ff642961298097b1552e80e55258fb305a6e9552cad20f6a7e255298e73e0960fa019919552cad23f487f2552555b) (packedGroup 6 0x8015fbb16385ba7ee6b6fadb8596169a2b9adbe28216ca3a9adaccee12f84b201e80721499f518d3c7ae8d36b675859175a7acb46a7a426705f8265ad8cd1a1346a3ba8e8edd892c51e8926b5f14283d9ad6c15e93781bdad5d3ce4b5817a48f6b530258349ad3cc0e2db8c75ad2cb5a3144f233078e923c86b472fe8c4d995cbfa9956b43027ab39acfc23a8146b3b05481c1acdce729826b3305681c1a09e82635f6b2f0288ad9acac0a202a8acdac9ce72ab66a1b58eaa0b0d98eae2d6882ea86a9b7a6d8c518f2e3ca0a59fe53f7d17a99e8fdd411cb72982904639c82eea826b2312384961d06b1fa9391612e6d02244b901e30c81de2318b022e689fdac6ce0291c6b172da83993f7cb6a9698fde0e66a0b3abaa09ac4e63a99180a60cf6b0f2f08bc61f7671715485d11f5c82e1f5a4613d0ceda9c58f41263c98e0156b0b2868a162cd8be61176b072dc9045ac0cd663b764df025809e2b34457ab4845a11583829376aff07d81fa0156afb2d78c511aeccaa1ae6af735f915a41067e72208bf692e91169f96af386587ae85c6aef2f889d5abac4121156ae72c58b362586ae329e8969ab7c9d62f89561a64e9929886adb96990e22b241ff23881fe2846a8795f84eda83ea0e1b4aa85a83e09e1b8a119a81e7d6a83aa05ab5c6221176ad3102837a11451432fd9141ab3ceb21cf695fa578885ab2ca8e0af50fb10290f9ab1c5521766ac30d6a4c5aafc0860706abb28a89722806a8ba4b901d9b9e6e6aa2a63daadc5521f46ab33c087d9aabcbe23da67e30e0a7e1aaac0f60e5662f0c08b520fda62daa9cb4e2d89669aa8ceae3a99735aa7c2021164a8b2de8a8a259671330aa711aa6cdf638c6a970fd90ddaa4cb6a03da82daa3c88288666e70d9a6e5aa2d02642a6a871b3a08d9b9c8229b9604f08ea04d98bc36698ba621aa0e5423ee6a7f2a38969a9eea7a165857e16b9fb1a9eea7a7e3858a8986a7b15c85a27e26a77028aa7334684dda98cb5aa986a6f0d5a62e4376a6b2e48c51a99cf4e97b8c4da98cb4e2da9679a97cc022af6a5b3518d422cf6a572fd8abda94cd1a3a76a4f44589b9a88cd0a3c961d3a88a1d1a7be9ee3136a231b5aa21a89c35a0e661d3a89a1d1a92ce823008c65a91c8829e96a433a98eae6746a3f3b6aa3b4388c4da8dcea63ab964da8ccea63ab99d5a8bcb6a45ea67a3b78afe0e66a2b053853da89c6ce84e6a231b9a119a87ca6631e6a1b2e58b924e56a1715485cda84c5521f86a0f42b921da82c35a4e36a07209a6e5a80df3e778824680d69ff05f9ffda7ecf663da8eb6379a9f73a58f25a1ccd6e3058a7ea1ca521a7cc17e220a00da7be7f645769eb983a999a79c0f20e5434f30889d50d1c34e00983454f5ca4605f93d5a78c30293169df2a082b1a76cc163bd8f2da75c02204b69d30bfa4c5a73c09a06f69cb0588055a71c22228769c323196eea6fca6637e8e3da6ecbbe31b69b7a14915da6cc73e9c78ff5a6bc0d255269ab21e8beda69cdf691c69a3438a465a67c0fa098699b2fd8c4da65cdf22836993983a4651f5c7d63d3698f946a63da62cb3a117698713e8055a60cd3e3428cd9a5fe4662088406457a51a988697b42aa686409a9774849f29a5cc4129df696f02684dda5acea63b64c4b03c8c49a59cf0e1f668cf077a8ce2806963077842da2cc406a2c695f43d9041084c40e084844d918c3f6918695b0fd8431a55c8ea2cf6953077a829447cc0292e911e2ad694f44c902a10d694b2ec8ee63cb68dba36842da51cb5aa4f694340a91f592fe4be314693f47ca93b98d8c51a4dc1de811693305481bda4bd17a3b6692b3c38f71a49c8d228369232e989b9a47cb122ce83dda46c09e22c69172ce83e1a44cbe6278690f34588b9a42c1de10d6643231a641a41cbf62d18a3e220a7f1450d1422af6903117a8ff083821a01568fb35ea7b9a3dca5625fa805a3ce8963cc649f295a49d9cfc0fa35ea73da3bcdfa47668eb1ab8e6da39cb0e2cd83e5a38c35210b68df347a5e945ad12e45a68db2be89fda35ca2a99068d30698055a33cbaa10b68cb2cc8a1da31cef63dda845a30c35a4cc68bf2148451a2eca76275a8b72f88f31319cc662af68b320a90dda2bc09e22d68ab27e9d223d068a705481c5a28e4ca2af689f2128451a26cb6639c8ada21fa83ba0e8911a25cbe227968933b088523dc688f04ba88b00d833da21cf0e3d9688344b9021a1fcd762fb687b0e6a8772bf8ed9a1ccbe227889d602788b98a9c1528a9686f02581bda1ada820e5686726089d5a18ceba1a68e6da17cba63d0685b2eb8f45a15c55e1f76853946a5ba7cadf2a918684f3dea84b3bda8473b0884e3d9650b2dba509464d17e4646843a0b86da9ee683f104845d9dcc0420cf560f0dfa77144ad01e44a960da0ecafa0e868373bca8333a98f453f7ce723f7682f0d683a1a0ac8c627f68273e39191a08c09222c64e30e2a4e1a07c20a285681b08282b9a01cdfa28564cf9338ab5)))) (q (q (q (packedGroup 6 0x3cc5b332ca8b2e3109b326d09c8a1fc9686757870a1bf8779722db327339c8a1fc9d5f30d8c3e2c296d25b591fe2fe8bf65b196ce3a6a649722cc427225d1709da726155816d733c4b205c9b422ca8b2e1c286fe1df860e17d85d9722c7f25a15b4b2fd91fd6d0db321fc8c3e31096865b5a6765ae5b336b684b230f8c3631098965e6989a6cc885a61b9bd65af847a2ffa9b61088b466dd83366245b336b696be30e988e310979a30d989612c81722f38b2a2cb8bb69a483f657f878a9ed98922d1a67e54b86661768f321c0877a183877d6b6cc3e3109d8630f8c4220388125e95ad72ca8c3e2cb8c4221686261df51d302ea59d208c85a17d877d1eed07e19844e7053854512cebe2208864e178abe294788221ee84b21b2856a01984ae40ba5ce40c907eb0f815a13944f302e84f1139c66230e8bce3108bb608a823a09491d20898622184861a02c9c8a75c84e61cc9d167529a971be8f31474db426cc8e126d244b3208864eaf884b21744fef30e8c42054abed12cc7ba208a51e15a86ca12c903241f856ab14885e15a86ca30f8c4215484b240b9a96474a5ce186885a1879b421cb9ccd1eec822947856a1b28c3a3109ad66b6ac5a05687bab148fee089861a032885e69c4fef1b2a51e2089ad66b6856ab1687bab1485523fb885e6a54fef3fba57e12c5a9730f8c3631091d2183885a71a9baa1e28481474cc363109bd669c9d5e7474fef371864e30f8c421388d363fb86461cb885912cc48a12d84ae12c91d201e8cee6a55d5f0f284811eec6ca6b6856a1ee866208e82526cc885e1869d5d1eec6ca15a806612b90423e89ada1ee88eeabd86ca01984ae4108fa27679daf33ea5dd767dd9e3879dad1eec56a30d8c42b17899606d847e6fc8d8e1ee6c5f30e8c36b148a95b15cd9a1516bef09aabedb14c22a1986af733b8d2aabd84b1b05cd2a35f5da709486616b9c22a0705adb122856a420a5427695ad7208864eaf885e168ec4ae68e84b16a8c7be2165a3b3409ae633b9ada3419ad6019807a68eac526a8482319a8821b03ec0e18085f66c26c0f6cb9ce317e9c71208ebe220885d16acdab273c862a18c9c5e5559b156accd9a61885466c58012189a59e71748232089cda947856a1b29cee33e84b240ba5ce186860e1879b167179cf202fa59d5e5c0d201548232f48bce201a4ae94786cab169796170ac5640ba5ce20885e617b9ab26a79ccf02f84e55e5ec5a947856a1b29ac273b8cfa12c902e97397967179cce208c72eb058c3e310882620897a5733cfee1398d3602f9cf21889b155e5c56a1b29cee33e84b240b9152185861273c9b16b178c3a5e59cceb03988e54b89f26ee82967385ccf1e99cce1d39cd55e5cd8e3108506b058d26374882620a9795b17cbce2ed803613eac161e99cce1b18e623cc6c1730f8c425e6ac166266c5baf8866a1746c57122856a769c4b612b84b2019807a33b8d026a5ccfa6a59d9d761d79a6e2c81e6265a976a59b8a7699d86b14cac6aeb6c4b02f84ed947ebe22f48bce6abac4a704a51e713ac3e7068666181860a1f79c2e6c087aab03952db0fc64e174651f947ac3e19a9c19b0fcdc630e8c42193864218e8152037ac3e089651f15a9c1217485f69478d367026c4f1e283e9967cd3613b651f17d86061809c0a7139b02947a59e6186c4baf89aae30f8c3631085c270685522179ba270b9c26216ac471e28479b10c0be34c84edb0fc26e6e86c1720b986daf9c3f62ff8425af8ebe2b05abe630d8c4211e83ca6b26c3b1c5ac370f98479b0ccbce2edac19b0acc563168b8eb0a6c2f1e88859b0acade27f6c273a991e5b08c6fe0f96c1f2d68c59a66cb46a666c1b1c08f31b05ebe2affabe5b04e7d25b26c0f30e8c425e6ac0b077988db01cc36310847daf9ebe22f38c363108bb611eabdaaf96c032179d75af9cbce2cb8bb62c2abe60f96bff30d8c42afec28611f6bf713babf335f915a4156bef0328225afacc363108479af9c7163cc6be36f3abdf2f38bb6af6c70e3cc6bd701c84ad31ddd3a7358526709473b2df8c751cdc73a2bf8735af4c52614a9ea5af3c71e2b18719063c076221a55a0636bcb9518db5af1c93696265b302f8d32198a5b213b60e7af1a0e61b8a299af1c6d21b3a0c599fc1de28ea67e10d6bc32318a3227f6bbf088a399aeece621af6b3b021826aace4deb37a88de2836bb7306897e295abb322989d5a1fcc22a1f6baf2508d0e02488b9404cabe4048f35aeac12648083de3618b3697a8959ae9cb5631665f7338a5f5ae8ca6e19c8e35ae7cb7604683320f76b9b0248d0e25088b5ae5c5c602681cd3d0cea63d06b938ab9ee2143a2fdae3cc1e308a5e9ae2c3c20cf67e700a804606f624b3458f2579aca3e9f95e4379a8526146852e7905e6b892852a1449e69892e24a7926b87346870e3a76b830228135adfc35aa786b7b1ca82de1b16b77add858a16ba271adddfc215f9f9dadcc01e00d83418d2d43250ea70d7eedfba8d2858a) (packedGroup 6 0x6ddc59a1609b161869c9915bda9e6b09aae15b861a6ae5aef16b85a270653af16683d9208daee2089bde07593ae12c8bd22f38c363108bb611e878a0ee93be6a587d94efcb262ca8b2e2c2a51e6b39b7610893be16e9d694efcc3e31096e25a296fa99d96dd4ebc4b230e8bd22f38b2630f8c362cb8c422edac0611e878a0f283ba9ed885a19b82b23878a822a38f321c386fa3a582ea1f888ae128860e15780ae03a98aa01583da4eb93ba4f193be4eca5fa6b65aef2089bdeb009cf6b29ac626a69aee12c8bca2ed8b0ab0182a6766acaa715870a1c3a54a6e69db69919d8e27684222ac89a25da6cab16b83da14385f67246ca730d8c4211e9d766bb84b22f48bce310878a0eea51e6e687da10886f2b0f85ae7156c6330d8c420f2829e1206c03208ac026bb84b22ed8b0a16883dab299c561c2870e9529b9a9919db6b189d8db29c50a14885267249a9a768aca31d6ac6d208c8227566c9f3428d89b25cdc638d5e6b10190dd6b6cb6279a5a6b344ac99208dbde2089a6a0759ad9b0ecc362cb8c422c2ac356b6dacab25ac0612cac3ab27ac062ca8c3e30d8b2e3108b0a6d087021c5877e216847ab249ad9b0eec0612c8c362cb8c422c2ac9e18a8e360a8ac3a6d06c9f3878d120acac9b023a591b25ec0612ca5fab2282a2b25ac9e1a4ac9a18aac6e38d6c9f12c8c3e310885a1daac9bb1c83d9b25c4b297eac8a30d8c421c683b611e6c932f38bd218787e1b22dcd60f6482369a8bd22f3ac8a208ac8f17a87e197ec5ae97e6c8bb01829e30d8c4211e8bce2cb8bb62c283e61c18f31208cb2a30f8b2e310882169adaca69a9d3bafb9d1d69aec06756ac8a0a7ac8e38884b269a9d3a14a83d9b23c29e6d09c2630d8b2e3108b0ab0e6c8b0a78c362cb8c422c285ae6d0ac3a97ec5ba7115bdf6f7866e97e6c8716b9ba1b0fd68a20596ddaf8c4b230f8c421e283da095ab6b56b968a98096f997edc020759bde0ad9bce6aa9bba16886ca2f38bb63848e1e6fc8f326fe9bea1c3871246f9ba2951ab696f7daaa6f79bfaaf89bba168ac3d6f7daaa6f785ba6fc5bdf6aa84b2b0fa5fa9529bde7006c631088ab25bc5bdf6f79aaa2f28b262ed8b0a3888e2a6fa89566fc89e66f988fe26b990d97ec4b26e8a5fa6ec83da1799baa1449c023889be9b0fc4b26ee8232b0cc25653c65fb6e880721b2986241aa54212f8cfa6fc6527340ac6112cc66a12c5ccf1568556b209cce1415d9f355850569ec06e69e5d5f6e8850a1499baab1b9be9735dcd6709852269a5d53253813171ace8e336579f949a48512cd79e6f39b421c3979e71aac3275784b230f8c42754878a2169bd5754c79a73fdcfe1d69bd573fdbaa1429ba171adbba5e7ec327578c3e310979e71a9cfe7365c6b5e7ac3275784b22f38b2a30f8c4271a849eafa878a0f2885ab0f9a7235285221419c2e00f80de13186f21c38e6e336855a378864174ac3ba11e5d1776784bd71ad79eb0c9d5e30f8c4271a9cff2169c8b1e2abe971ac4b271c851669c83caafa579f5e7abe96dbc276b01579f1b2856a12c9d5eb0c9c6a7568e067228bd273f83b65838b2a2cb9d1e6dba5fab1c877e12687025e79d52aeb9d2a2ac9d163fb9d73171863d745daca75c9d16108930d97ec72e97e5cff75684b2757ac321b2856a71a9c8a30e8b2a2cb8b0a0f9ac060c8ac86b22849e745ac8e1de9ad6183862a7529b267299cfe1eb947a27c8e1e74c6c8f1da9d1db22cb2a2cbac721bf877db21cb262cb84fa07e80e9722cc3e310885a7475c6b7358c3e3109c8a0ed9d1e216872e71aa5fb189860e18a876a7529b6e6c99ca673f82ce61887ae97e868171adc6a1469d39b0ccbd22f385521f8ac329c56c8332f85020156c7f3528505b1ec0d2032863db1dc6fa6d05d5f2f48bce201a4ae2018c36310a51eafb878a11e9d5da61c556a615d172f48bca30d8b2e3108b0a11e847e74583e60cb805615581f6068816d745cbd22f282867456c737359c6a1429c25b1bcd4ab1ac0d21416c673648545b18c07212f6c5f6ea9ba21439a45b16e4869499861b14c70e7066c130c8960d722ec127229a8db0fda7214b9d65b04c52e74e66139209c5e697850e7066483920850a1459a4d920da561489c09739c9f29205c8b14b9a696cccbd22f3a6116b6ce360a883e562bc06e1089c8962ad8aa62b9c0a1499c7d62bc51a1429c3d62adc1a7398512717588fa8296855e7cbb62c286fe1c0a645555cc3a30f8c3631098aa5e7988eb0498ad12ccbd22f384b2201a4ae6b644b36cc856a1b284b2199ac066f59ba218085ea17d9afa6ec95566ea44b36cc84b205c85e1afbc85e7356be33859c01abdec066f56a8340c87b9947cc42947a5df207881a20497e1947cc3e310a51e66a880e5fc651f30f8c4220288166025d9faa08189761cbd22f38c3e310aa122165d7330d8b2e3108b0a11e847e04383e5757dbba2179bd5733c03e3365c8b3ef81896ccdb322f48bce6d08702a845b432f38bb6)) (q (packedGroup 6 0xaf05b2f876885e8665b1f8d985728f15b172db8c0e98e5b132fa8f2d69cca8e6aa51b37909a7246ca2561489e7d6c2c87221d8b822585b0320a9afb3d19af72bf84316bbc02e01281be0739ae32a0834d6b5c4aa16cab751f0c7c22fb5acf30f8aa221d9a573b09a556b2cf022fb5ac320aa9096aeca560d35ab36ac8a2a28f94a16acd4aa28c949d0d3c87221e834d6abcbfa28a8972ac7a9996aac87221d81262e089596a7c87221e8c222795a9b2e0aba96a3ca8e04a5a737909eb68a3850e8bb5a570dd8b3d693e9ea10c5a4752b94a622094c546ec15a46e5a3f371a79168ec55217487021f457b33038acd465cd3e3678cd93f8cb922eba4d131dcbaa981456f007803207144b312c859615b44b312c9c1915bc5b273b44b31699c450b2cdee3788cd909fc56e6f38c36310847e12c827e0a182963f8856e74c826e6c982ca75289f24659cd64ef8c75465cc3a0f687fe5b242cb15b8fe274e9d5a0b2827e12cac9238187be31d9b420f68702709857e16c9cbd2c2cdae3364587123919515bc56e09f8c3631097b22c2856e0b2827e12c9a3a0a28086691a4e66e89baa7009bb23889bf26fa858614483d968ecb0a09f84b268f9a39691cbd22f386f25555a3f6ea9a46b17851e4ef9be968ec2ca15b864e12c83da1ff9a39016c05a1a25a3b30f8c425b5968620788626f590ca20ca51a96e9f2a5ae5557b2387d9430d0c23889c92715850e6a650c34309c0a70f851e69350c34309a561449a8d430c50e14a9c7d2f2c28aa6b4b2b034812915bc56e2c2c2cab1d85832f48bce1f6860e1f8456f09f84b215b8086026a61216083d915bc56eaf7858368f85a61659c4515bc4b20f682ca1e8827e1b28bd22f38bca2ed8582095abde62a8e1e2008f3243086fa3a68fa21f88b0a056a482aeb856d2c2d8aa7068e0673c9dae73b458312c83da7249cf614285161469c566a69a6a76842cb30f8c3631085822168b0a1e2847a0b24493128856633280550b2cbce2ed8f323108c3e160885a2c2abe20b2870e12442cb3108c3e160885a2c28bce2ed8f321c382caaf84b0b2c29bce68e8c4230f8582216827e2ca8b2e1df9ad618a9b26752ac060a5955627c9d312c2dbceb018c426f3827e30d8b2e2c282866d08706b0d5a3b6f3827e12c8fe231d93beaff9cd531dcc76026a5923469b413f8da7209f458312c8b2a2cb9a3a74e85823f8a51e1e085e6729858e750458374e858209f5a730a4ac0568eda3a6a79bd6afa83ca69cabde70b852214a9cda7598e2275d5a9f12c8bce2ed8fe26a79bf23cc85b21c39ba16a7e51e1e2885e12c8fe209f8c3631084820a49a3f2f38bb673b8f3216cac5168ec4b20f687fe1fb96bd5ecc29211f53bf344a58d208c81e2039665160eaf60a49bd515bc9d607344936e89bf21679bb90b2c5ea6e89bf21619bb109fc8220b29b265ec827e12485820b2882215babee1689cd915bcbd22f3856e6db93beb0e57b30b29ac909fc27e12445830b285826f353af917abd5160c5820b2882209f9b266dbac3a7478bd22f393ae4efc6fe68e9ad54ebdb6e12cac8909fec060b2882209f45830b28822124abee09fac05124c2ca6f3427f09f9b250b2c8220b284921609b2e6c09a9e6be9c8a16b84b23108256b0f4fe330f8c424ef458312482ca12c8c3e31085821e28fe26cc93ae4efd3be5f2880e64253bf20788125ec53af12485821e28c36310847ab219aa93f8cb262ca8c362cb8c422c29bd66b39c2e6e6848269c827e3f893ae7364fe3148850e7389cd9160c4920b284b22f48bce31085821f787da18486f63f89aaa6e89b526f585ae4ef4fe31bd84b2310ac0609f8fe22179ac26d89aee4efc422b0f4fe32c98b2a2cb8b0a6b39c2e71c9cda6bbab5d160c4920b286ca2c98b2a2cb8b0a9479bd66b39c2e6e6ac0601c85ae69c822a09f9cda148aa8212b44930b284b22f48bce1bc870a1f693be20882ca2f38bd21bc87da1248b2a2cb878617e8581124cc363109b2e6beac4694742cb20886ca30f8c3631084921bc870a1c39a3e6a79afa6c79af66d1847a01b84220b38e4e0e3878a0c4885a3f887a20b2868968fc4921bc8bd22f38c3e3108602160885a68ec61a1f8458330d8c421e2847a6aa9bba168abe1124c82212485821809b01160c822124880612c9a3a6a79afab189a3e16083da143ac0d160c58217a9b1168ec82218084931b28c3e310856e1249aaa6a79ac26ab9b76704885a68e861a18c87a240b9aba6b8a57a697cd9a150449315b849201c9b0a6ee9b166e69a5e6ac850e1899c5d6acc6ca12b902e973a57a1869ab27265b0b12c9bde6c283d96cece4e1a25b0b14985221429b3a68faca26c25bdf2019bde1489c1273f9d5e6915c136e686269205bdf12c83d9124cc3e3109ba26c09c1a6dd885a186863218987a27049c4e702849241aa5ca6e69a4e92091d16e6cc3631083ca09d84816ddc4b230d8c421d6878a0f6848209da48115bc56e6dd9b0270685761869c11) (packedGroup 6 0xae6d9320caab5b63ecda4076d8b93781c102bc8a294fa4deaca80ad37ccf9237c8a662ef8bc22838b323d86643289a641b61cde63b86d672d6881e3a983569478fe2457ad664e56d8394b89ddb5fcd7a3b56ae32248126ab86d7b06d82bdb5dcb7e31c6d6b3ab8366b5a6d7333689821588dadb5ac73e42aa636409ad69b5be97247791f2946a636b5ae46ab59cb963146a3f2d6aa3db58d17a3b568772b9a875b57ce023b86d5b3ab88160d987463b788627068439b55c84292b6d5386e9e3e148a13db53c2ee0f76d4b049866679082bdb51c552ac36a8b91d8eaeaa26d433ab8816b366d3f19788619bbca2a9bb6cd7231acd5b4ec882b4e6d33207ad31b44c972b446d3b2d38c022ad6d371fb83d9b4ccea696c8ae693f6d2f1979895b4ac36696c56133b19611b49da369ed9991b35c1de25cacd5071c5c6071483b3b0883aa4a6d2319c9601b47c66e5805c6b3a59c69b46cf82299a509b45e5ca3ee694f077a94ea54692f3a9898e57c92122b9a92db35c43aa20ad1193fe4fe3b64dab2018816b35964d264cdaa2646d1328b89fda54ca4225ca9511d4c7522cf69a73df8842a6944eb2db84e9b43c4c6174508b21d9089b42cf823cb6d07b36a975b40c8fa2c06cff2dba4deb136cfba139995b3de1f6a138791b3ccf823c96cef43488613b8cec22138f711b6cee21b69035b17cb6a3a9881eb176a1f37e8e353e4cf7e37c8a66a878f9231b6ceb3b0884e3db5cdb25c9cd9b36d17a99ea6866eca5a6ac590361cf874639382ceb366ce720788166756ce33eb8105b2dc80eb2d6cdf682a6026256cdb1a2a5721616cd71a4aab5957d04a9578689402c8164026cd33a4a645402ceae0d5900a1ba86d6a6cab15402ceae0d5a5a6402938d934e51a96ea4d19e1cf769e16ccf3a48f31b32ceae2da90ca434acc79c7917a99e873e96986de0e66cc33bd8f763cb6cbf19985e1b2ec80e2079a09b2dc8166696cb3026aae9b2bc6e28ad6cab3e98505b29ccbe3338eca7ca6ca32d38c65b24c3761e0500b1b49009ab2c7821dc8eba1b05603049aac9539d60203e94e5b23e5ba3d368df02aa8ddb22c882597588703d988522be24a22b6c873a98ef220aa7f9b20c70ab1dc0a21366c63a5e882e1cf6c5f3b691de946a5baa1690ddadeeb7a1c76c530b786c1b13cb6e13aa74a5ec6c4723691cdb0fc5968b76c3b12684a21736c3796ea831b03cb122c5877d9b1c9329b16c070b787d9acfde3eacfa1b9b00cb122c587794e3c3564e36bff07789fdafbc0ca04a6beb3ab8ea66206be334685ca9636bdf1da86c5af0cb4e2d89a11aeadcf29c96b9703b82b9233ce7e2336b1f28aab45071c15a0716af737b8d61abacd1a1366977407a975aa9ceae45ea686969873e39c86761c86a831548641a10cea6a106a7729b8dfaa076a4b1548639722cd7a30088827226a4737e8a19087c21e01569eb2d68bfa3a0a4cda6bc4c217849eb2c489e9a61c646a6186418dae36a163a445a1ecb5a314916645ea67aa1e69733ab8ed9933ca3e220a4ce31369231f4874e18e691715684fe336690b291ab45a2fc4fa03a68bb2feaaf9a1ccd1a3cc68430d595f1a0bc81620399a9977e5de70b9809a06c81e96c8ae6940639f8e7a199989c3563a9a626947e51a96ea51d9cac40620390bd9a0cb92a4866272da91de3fd8eda1baab1597ec83292c65b33a9881e21890be4328bae9fd651f207a4d3a0c8bae43764932049016263639f8e38c6a8e75e6b203835679aa49240d6483946a5ba10d8baea0c634b20ca6258bbcb6a3b7628787687aa85e62573dea681819e29215fa331816e05a15fa0657cac8762a88b3d76dddb628a975579fcc3e2a78c1e3bd815d790c1a206b805563fcb760c998fd76dca2628f9779722cb4e7225daf8f78e1e8f35da317f85f63dc5d9b68d898e6805d8f07e84fa73b5d77903a41e26b9ffd75ac5ea1798781759c69e7505d5f37d8f7638e5d5b7f88ab27d45d4b3298cb63625d430da82e974ee28616ca3b574ccb12a455d1f6f7850573fc37203a5cf719b8a6ea065cf3129849e1df510f2c3910d73bc8da03a5c2f2039c2d738cb4e9c85b276c99b222cf5cdb2a68c022ec5cbf4c2930e0155ca74b792da0155c9b39f8e761a28f963275c930ddac4d3b5ced62b88ee1722e72a3b853531ca871a39886c54d2d34a4d4805571fc37204583dd71cc83eaba5c5f2da8306a925c57204880a5cd5c4f0e1884a116514b30ba5ba4528b9ea0c5c4729a8c722c38b162848be61135c3f300aa4570bc80a20497f1430d0c29845c273b0a349706c51a96c5c132ffa9b5546c35a5465c0b3e0a871700cb6aa105beb308a8b9243cb4a2435bdf127ac816eccb6a9ee5b9b2daa82d6ddc15aae55b6f023a5516d8cb6aaa95b530e1a8bd12dc836a5c448b12284b542ec07642e57b32db97b16d1c716a9d489f2dc889d263cef2204a831238ca1a28588e226351cf2a791cd27eca3223189f96d0c4123108f023088bed6ccc972))) (q (q (packedGroup 6 0x61cce9a13a5623095961e66da60261c561f1a4ad914a7d76298096c14a6c8424a2e5362c4a255402cb6a0d5841a305a4ee402928a4a683f61fcaa6e67982ee0c0ac5e6778e7213a529b5cea6325d8528b1068f7aa13ada5402c80e205881eb3e99e5208c30a3e6441b208841a40296361fe95cd414ce8aa3a500b10688224a283562daaa36402ac5e947a62639c8ff65c593f64cc82ee8899989402d9921fe9789106c822588841a57383f64a6929e3c0952a5a0ac963a9900a592836691aadbaa5eac621ff902a193874619d961e48784e21548f4e1f88dc6105863e07e90ea79084c2173500b1a48832aad87fe587441b4a2882258887a20d58b6aa8dac96402841a675973294783f63fdaa6e4cc82ee13399cd106c35620ca77e0fc841a42f500b402ad7aa5d83f65e2441b0d586ca1e8872e1a488329df841a1f4a1c20fc901ea9ba67a46783a23e580ee414938a1888612881a152b37c5164746c97201881eb39978a1a4aab61ff9941a8dd52a588649b1ff93f1588c82258856271fa87f25c5562358896621fc95cd588c8a2b37835698c87f25e248a3a31a499208d62220888a254aaa365898832a2e5627589a7821fe95b5a8dc81e574aa1b1fe9639589ea1a58968bb1e7a1d9588c822228928aa2e916645e915e9468b5a54a962296ea51a19b8a8e36a841aa8d8ede359964eb258f4d588e476a8295d1106c66e2a3869220ca77e1f4aab60fc841610684a210d81d64e282b6044811e6bb805536ac81e36a95d21ff96216abc1726ab4823228928a208adf21fc87ea56c6df358a87fa56e67832d68816b5b86d6b5a4823a2e915e459917696e917a436a7827638afe2088b5a2188edeb7c87f226395d1b7ccd6619396663d38dc69e567839e0a8b9b78cef659c68bb2d691c29198c525728bfa3a6a60a5706783457a51a9e087f298fa8c656d6783457a51a56ea476a31963d763e5ba9469e56599881ea0c8bae10c56733b0884e3b8878217f9b2d4e3c1120e2c38a76348a34a2a782b788b5ab5996721e888a2abea8ba4708c5ab508bf22e597722888b72b5ea60aac188925cd8e720bb938e4fd8ff6326a51a47d8ed6359896a255a53e2cd879e0cf82de46b48a32d6ad660d5916699e93f6228adf2a74a9e26636df35c683065e148a32d688a259c6b97883885e86e48a3459a67a4fd82ee3078b722b388a2ac183560e880ee45d90da457a51a2a3866eb66ab960ae82be20183f2054a4b20736def3809775b79c4a612887d19e0d28a59cade62d6ad66b7bad422a3866e9e06d43470a4665e167832d6ad661b287a24579166946a67ab50ab960fc83f69e09735b7bc3563a684ce98282ee4fda4c699e9772459a8b9b79cf769e1ada559cc35659cade61fa9e6a1fb87f2795a72a03b96da946864e9ce915ea2e9709b79d672b598356b79996ea74974db79d672b78cf761e7a1f5b5ee46a402901db57d9a2b5799f59dbce8ab61500b402ad419ceca7ab5e66bb1ff9901889cc1e9ae5c9b3a6a76d59ced660d58a8e726967279a87ee1fc9e569ca80ee5bea51a193915e0afa8ba06d977159ced662d6974e0fd91c24579166946a67a59c5c9b0d58f763bda7c2889a52272687f2795a51a4e4915ea2ea4665da5c9bb7b9a135d08a2a5cf567319bab9559bc69220caab6590c7fe095562f59487f256f528bb799a124a2966e5d783560fd93320c08ff6a9ba51e201a54e686528f1fc975d4a2e466459a67a4a2962e56f93f60c197054a2e466457a51a2fda73ab7887a29ce928e4a286ca919916645e915e96ea51a56f83f691d96421a4a78659c8ea6207a8323d38eda3b784323bb8d2a0d79c9a20ca1c1b78d65298f91fe590a8c659c673b919916699e915e9468356b599332795973a685d52a5d85a136849a1659b99761fa900a98999e266ca7866865a179ce966a65cad661fa900a68599de9e199ad9ced62e307ade158bd1c21fc915e946a4769ceadf21fe962db7cd1c2457a51a91d8356b59a9d265ea7866526def9b4a6919ced652665ad669a499e6201a739b7acc1e3a6a4a1558cf763bd9561ae5c356ae56de72d68b6a59b5a13b79966a684ad666858f7687d879a5d6a7861fc99ddb79ce9ab79966e628a6026329a19b79cc1e3a6a4a2b7887f2594ad669a4a6d26796de356fad66b309761a3bc20aa3b6ddf1d38645b72c986b7249132318a262446ddb19080df0378505b75c78e87d68e3075a8e1b74c0960d0513344c902a10b4fab2968fa9b73ce722b56bab1e283760fb9d32aea6dcb29e88922766dc70328055a3ecb62a3e6dc3a9aa831759c4167596dbf272a919b6ec8160d990bda15e85601549ab3a189aa35f6db70439e420ad65732a089dd1a2c68a95c84edb51c842b516db35ce8d7a5af6d430d5ad41ae5c42e0e881d6ae56daf3fd9035b6accee12f6a2f0bbaa2db69c79a87d6da31a488329a351c71e291c5b67c842aad4c8b1a28c8a12f5ac31019ac11b6c0fe35e86d9b66c43ab65c862075864e) (packedGroup 6 0xd98816a82a4c2b5096d6218915e4598652946a71e45ead591bdd7365cb881e58ba465029c41a25d867e9e180a61bd9202049878e9cb83ee0da834a02580a24a352033c0889e50391c2457a51a91d87fa61546f79e191c2457a51a0fd86f69cb83521ff843209588061999b2d419cea22cf46f7470915e94690661bdad9e590506721083f62e08126a479c7e0f7a92a0d48dfe10b850607587fe09586661548635029c41a19f89769e190664808b5a2e08126636a72e0fb8b360da834a02980a2ab9895a8478d662888c5a459917a3b58ede1b98eae5bf58db19f841a25da78641992021e358c70d9881610e58a30d282dab01562797fa465480cf022e081262a38f7687d96260cba91e44392023d8895a383809e58056273dda5222a398da6a65067106897619fa7863c0a7b6227940e210962641996b9589c41a19fa7869ed878d02bcb820cc80ad503c1261e39e229cb83ee2ce8332136a11e14385228539da2866528f1ff825645bc666a85497719f841a25d975e4a399b245b9a1a20787fa65d940b1e2a7994a3c3f60d98eae205a476b6e87fa407997645ea6869ed8746af08ede14698a145be50e1fe997525dc67e1068d3a25d8d3a106916e043811a19f940e4a3940a19f841a45b811a0438d3a503928e470915e94683f60dd872e1e8878a1a491ae510c6ca470916645e91624608b5a86f8eda3b787fe3938e7233982561a187221c7909e0bb84c687a8fa2af988ba37089ae877528f4be92f65d697625b090ea919881e97f928d503e7b6510940b58987fa612940e502985e19490ea97e98c5589c81e1fe9979510cb5a4be92f65d896c243a881e4a3943f43290d64c4e5ba98dadc14a3c862194883292c96e545bc67e1068d3a45b897725da7b64a383f62ff91c2457a51a96ea47666d99ae3a9881e9818f4e9208eee3ba91c2457a51a91d943e51091c2459917a2d68eda3b78e7e34a87fe94a98de97d906a1549862862528f5c8aa0a5d8516f34e867e45b931258987fa58991c245d90da459917a2d6997a6178ea6207928d589d75a5c197624c6cea69d4531345b8d3a19f8c1e2d68f024c491c21fe916665e917a63553132d68f025d896c23a9881e4c48c522e4a832484917a79453133a9916645d917a436928f3b7886214b8832789516f106837619f9c921e286922c4a69534ed52a19f497725da7826b3970525dd7221fe9949233c4a6127878519fc41a4a3916e79e96261fc880e101812630c93124c697320d98eae98fa6e6b6e901a4079716193a47a45ea6869eda73a1cf87465e0976e1ed867e2a68b4e3008bb22c0a97225d897234e80c6233562779e8b820499c925895e7b2e081265d29e7a5d283f6669acb60d98eae91dadba1fe901e65a917a9a1a7b61d19a022d38ede146989579edc921fe996945bc41a4a3916e79e87f298c8b5a049a82e2fd8bfa983a7b69f1682f31491fe457a98e5cd66332e0812672487f298c8bf62fea7c71fa971a5c4970aacda92d98cd1fe889c7ea5c65e7b79ea2264708126457a51a91d99aa207a4820759389889d74ea82971d79ecb5a049a2261fe974e3a9881e9d4974679e8b922fea8325cf9212ab8917aac05e7b2078b5a314962f457917692090da2a3ad9545bc41a45b962e79e87ea2d6a6322fd8bfe2fe97125bf970aacdad6d98ccc52457a51a98f87f25bf5e7b049a7b679ea60f10187f2983a63298fadba1fba51a193915e9cea4665bc663320384065cb8bf692388621fb864e9ce96dd983d726a5f976979ecb5a2e081262fe8c52457a51a79583529cb83de636c712632562f1068b820499c9258b516f106916e636a7821fe971d636c41a45b812679ea7b6983a82e457917694690da9f18a7a98c98da0d9ad99a0bd1c29199745636d71e612864e9ce87fe63667c75cf9ace6666633205971e66687fe63686669ce660f106812698c916e79ea7b62d68bfa314915e946a60e458a4ca0bba0d2a976633a47a811983d74691d99a179ed9465c09acf91da60e470516f2d68b8204983760f782ee88987fa45b9e7a5d1516f4b98b826b38ec20dd8ef630f81262a78c1e63fab9e473ac4645b88c20159e7e98cadca5cf66335d08bfa314915e448a7c6a3562270498b820dd83de0bb9c925c091c245887fe46098c2af98172b486153207a82d757d0d62e5a9394a3d28e65cd9721fc87ea5c1597365687fa5ce562fa3196233ddadd54a3c41a588a7b658b928e1fc97626d2975958bd62e9ed99e251b946a677973a6798b5a2fda4660fd8ea6704a60645791666658eea96e917a1e287fe3d38ede5efe5f687a562f203881e679562319b8df6a049d5e28896224a399e1588cea23dd8b5a316916645e900b9e48edd13acc163e097bd106c41a13a900a4a7cf024a6cc16b42500b305a4ee58b44eb1068c1693b83562da900a4a6929eb17a51e9898e723fd97064fd93320bb84ea65c529f65e87fa5d8529b3deacf5402c41a305a4ee40287a24a6929e0fdad7a1ff9621)) (q (packedGroup 6 0x36a91c23769462a8c945a67599523b785523aaa7b663891e21768b922e999ce790911605c81b604381fa66f82ba2208a2226d4ddb3768ea63b791de96ea4823d381d6371920320caa81376d61e6644dab4579166946917a9d1843110bc4ea0258b6235e8d260fd86da2018ddab3991c236a866e4579166946917a3b78afe10b81d621782ba86aa1bab1b8e061914ddb20789763c084ea34986da0258d7a19f8daa3768c22480866e217a19a1e2928d480d1c2459917a6118ed536acd260258d7a21787fe095867236a4ddb20786da0258d7a376866e480885e86a520319b84ea68a885e8698a2686b9a322679cf6ae6a1a1376c81e34986da025867e21787fa1ff825619ca19a869878a28f998125dc4ea0258b6235e8d2622886da10a8dda216a152883a1fe3818e1e1fca206880a1fa25d99a5376c4ea34986da0258d7a19f8b6223b8dda3a9881ea06ac8645f8ede193a47a47787fa96ea48265a81d69ed878a766a1f68798e1e0ad81b6a46a73667b4ddb34983f61b6809635e867e2d88dda2a092029d3864e19487f21fe825665b81b61e282b6176861a87652032a084ea34983f61b6809635e8b62b2e91c219b915e459a51a45e8ede2bf842e07582b606d9641376c4ea02587f21fe99f2682996e376878a87d8e1e8794ddb1fc87fa28f996e1e2a1e136ae1aa34ece1e86e4d27025867e1b684ea34e8daa58b8b6208a8d265e2aa325889731349cd7a2d88d2645f878e9ed92025cd4dab34e86da025842a216a15213a8d7a2d8a20e87f8e06387a206880a1fa4f089773638d7a2d8917e4e2865228c8a3e376897636e4d3b1b6809634e84ea35e8b6236a93da5e28ea6a068ede193865247796f696e88321548f4e8768dc6a4853db36a8d7a2d88d2645f938a19386525be855220ca9228838e0687f4dab13a881e5e2881e35e885e19ba1aa86e8e1e381a1a628c8a3e5df977225fa81d34ec4ea1b6809635e867e2d88d3a36a93c35e2ac865d24dab35e8b6236a938b9d39d5e21851b7a4e90d536acb6235e917e36aa2265d3517f3a98eaa3b78b92a4f4eab3a9a7f936ac65235e8b621b2878a87da1e63878e06878a1ee87a8a3228f8d8e36e919a46991523378ddab21880134ec6da319c80e207974d228e476a50a7b91b6c09635e88ee3bd8f7688d93daa888d8919fc4ea1b6867e2288c66581960a9f4aa0a57f95fa1fe966e57d4c671b6867e22880962d88d7a31996823a9881e1fc9622a06966259286520958832587a8b9319c09635e86da19f83f62288b62470915e459a51a45e8ede2bf9d8e10c880619b8daa1e79b2d1b6c09619f83f62e788a231986da62e4b9f0d58b6230c8ea6947881e4e591de3fd90de2e78ede40dad0240746db02588a219f8c661fc83560fd8b6298080fe1b69a0a0e8879e3fda51ab258431319c7f20d58bfeb59a9e2a748ffe62d986ab7a989919fc8a2025867e34e879e31995aa5738d271e8a1f623b8d7a8798e1e3888e06878a19a87ba1ea28c8a3e1948d8e36e919a469a57a4548cde1508dda375a17a2078d268768d8ab2787be2008d128744c6702588a219f8d3a31995f61fa95fd319cb6235e8c6534ed5aa2d88d7a31995ce35e95d2a82a81a56d865258795ad319d5d2b2195b919fc8a219f80951b6e1f60d58b6235ea60248186da8798eaa3888e06866a1ee87a86523638cf23748db225dd17e46d467f19f96d2b5996d519fe60203f9e6a5d3978a2d883561b68e723ff8bf2928441b1fc98950e2ec8a595409713a8095029c8326cb4097106867e25d80a634e81265368c660fd838a1bd928e3a9881e025878e5039e220d9adbaa5ea815025c1262e095da20c8096b47528f1fe9991025cf0202598a10e2c3f6049889e30780ae136838ab39878e1bda72e788a11e0d4852242f438b2278c1e02b84da04998fe69c838a20c938a19b81f6015849e12894ca4a393c1319c1262e094da57682ee5e297163a9881e63697822d38e827388c664778b92b0d58db30780ae04998fe4c59a72652878e9cb8372636594b4c5838a636c05607d9389536d8e20498b82724a7b669c94daa8cace653294be4f0945a2d39621536c1262a3938a19b98da0af81f607ea7aa53658e30c89d65636c1264e281fa19b8a8e0afa73ab5281ae0c89a99588c366a5da97a96c917a1d1851a9ee56039e19621503c7fa65446f71fe9865029c97619f841a02986f6470915e458a51a46083f62e081264e2866e58081d605c842eaf98352b5346f72d681261bd940e58b98daa82943e5bf886219387f65b7a73a5c98bfa314915e92081d663858db5c6a7825cd562f205881e5cd540f1bd8b8204983760f782ee503962e20798d950fcb5a50f58db3a98b5a20c9e264e2866e075a19e92091de4578ede919852e5b3562f2d6ad425c697864588bf63a0a8a1503c37669c86f6049889e63fab9e136838a20c938a19b81f6015849e12893224ad928f46c863a2078e0688346f70498b82724a7b608a86f6480cb5a) (packedGroup 4 0x1e883f623b93ca1fe986a9ed878a1a498e246b9442008832eaea48a32b3a74a99147bb3c088ee3dda786580a7b6948987a22baa8e61d441b13a868e10b841a025842e1a391c2457a51a91d9176436916645e8bfe0fd8b6208a87f24e893a661ba8c66268ea61b6c81e9818ede2188eee3ba8d7235a87fe3e387b91a3c42e13a868e1b696d25aeaa0a54a96d51b6c42e1b684ea5b446db1a3809610b86daae9915e94696be98f96b91b6c42e0258a321b68ef63dda7c25b246db025842e349468f025842e25d88a21b684ea5b4943e3a987a21cb8b6245f8dda35c8d6a218aba6193915e946a5ba9208f4ea0c81d63718bae3bb8eea10c835e4ae92b29718832427a1da191868e1d3a1c1376ca222d8917e50f8a323598862193aa1e5b2497710b809625d84ea5b48d26ae98dab457a5ba5b5898e5af4d2728884ea1b68d263598b6228f96d63a9943e218864e5b18c2238d8dc63d3921245e8eda39c8f322f889e25af81b6b4d4d272d88d26625ac8662e4d272d8917e5b5497719f842e3dda1f61e296be1fa96b51b6c806203881620786da228a54e62048a39e196d51b6e54e626442f0258b6235e8d2622883f61b6867e13a897610ba74e19386521fe8256))))) (packedGroup 3 0x1bdde4217646db39c868f308a4a119fceda13ad1de4c491f110bccde469441b2039b89025c6da1068f0213a868e10b80962d8867e61f83663ab881691d87fe407825645ea686a5c873e39c86769288bc6a84467f1b6841a13a868e10b867e9e198ba1bd881e50246db1a391c2457a51a91d9176436916645e8bfe10683f610b867e0258b6208a87ba25dabea4e7939a1b6988125dc68e1068976470915e96e8ea6207a4823d3984a0758dc619387fe480825525dc67e0dd809610b868e10691c2457a51a91d87ba))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27952979976),(3,4439755827360402070),(6,7154040715702963204),(22,10316862840661522),(37,42017311),(41,12875286274208),(43,15146926027397),(55,30917873295),(78,26883465353),(79,34426711199),(87,8811378329066123),(99,923708835992394799626),(113,7189385120389764),(114,27425579149),(116,11842739051140),(124,11016496292491),(127,14321487258247),(132,14246448278667),(135,3735817411836580996),(149,45111325),(153,4902736442195976712),(159,114357),(177,14315832778760),(178,16662251275426),(180,750980142718555402892495906),(186,12252775786643),(189,105399300703017951442242114054),(209,28501422229),(211,54631107),(226,1959036363857531794456),(229,37587527688),(233,8808968173731482),(246,45111336),(251,12665898739848),(262,17479728123935),(267,187197),(268,19662099985430),(269,19662099985422),(270,19662099983374),(275,11016497343630),(276,13078217176214),(277,3501489495608204420),(278,13078217174158),(279,13078081645710),(290,20075359784997),(292,3356741605425482884),(299,10277415978813956),(300,29976774701),(301,25146780319),(302,7614145051569800),(303,10280715588487684),(307,28641159828),(308,30648916133),(309,4403547941873735842),(310,30648912516),(311,15692245060228),(313,20492642702863),(314,25924313854014),(315,20217226874374),(316,10351222039006729),(317,20217230544390),(321,30917873286),(335,20486200251914),(336,20492646373419),(337,20492642702858),(338,10492234943190538),(339,20492646372874),(345,16105367230090),(347,14041896524423),(352,29979665575),(353,39487557129),(414,5588619562386745878),(415,4476539748266046),(416,10770410850248210),(417,10774259678341171),(418,539291609663109712323590),(419,64068283),(429,12806297577106),(430,15761772472499),(431,16654588274322),(432,16655125145234),(433,16655125669522),(438,53835381),(445,1792510807887959368326),(461,21311373730854),(462,17622442786969),(468,2272956331817464852147),(476,13081444705446),(477,6697905983154865),(485,4367592538999445154),(496,2309849960702910756523),(499,14041897835146),(500,25550480554),(501,4476538931920413),(520,72387552951062352637466172199942),(526,34288006839),(545,11406618723912196),(546,5840788570236004868),(547,11406619798702596),(551,60140233),(552,3970782161138690180),(555,17620693782725),(556,14595962014340),(557,15695473642116),(558,15696547383940),(559,32932193941),(562,8600134121515673),(563,16930540701334),(568,2198916836179791387780),(570,15833181032070),(579,1876493624525753364),(580,5911824375046506504),(581,7755433874051609),(599,47385421832),(602,15970888681608),(611,100204091),(612,14183645927050),(614,22280833894933),(618,553570238015482623977512),(631,27971127436),(634,14937676148390),(638,11759152459977801),(639,11757088458443790),(640,11759150178276366),(641,11759150178274318),(642,11759150042745870),(643,16383207118022),(644,14321487285390),(645,16383207117966),(646,16383207115918),(647,16383071587470),(664,8177645567419016),(674,8178263236616840),(685,11970670340647492),(686,130765),(687,11970670340647444),(690,47270083097),(691,15147331848340),(692,215881),(693,16796599290004),(694,16797136160916),(700,26267917777943),(704,7588219999861902358),(706,1182827972285276199933090),(714,11496591528580),(742,1356409126571194286091281),(743,8737179579417),(748,7516303143849202714),(754,12185801661065),(786,1750639120719555601),(787,24202299093072),(788,47270115416),(789,47270115408),(790,47270113360),(793,17479728119324),(795,17622442815696),(796,15491466895520),(797,2292127782256016415),(798,17622442811552),(799,17622441762976),(802,1447738415061084537103364),(803,52260007),(806,221977),(807,7173748923172946978),(823,204605),(846,16039735803952),(859,115401),(861,17279518606498),(874,24292115370012),(889,8988677133927586),(890,31058927306),(892,34426700495),(913,17626477194911),(914,6239472839890052),(923,17212950832818),(938,8743775416382),(947,16792295924899),(949,98625640),(952,34291178679),(965,8847113526539938),(968,34425391829),(969,131316),(973,9997656972077073),(976,8743778573400),(977,26267917806654),(978,26267917802558),(979,26267916753982),(980,13449173917031486),(984,17626477227246),(985,17626477227198),(986,17626477223102),(987,17626476174526),(988,17557085609150),(993,5479089716703803917),(994,4848197706489269252),(996,34284615887),(997,204595),(998,276136600307031751799606276),(999,191253),(1000,208749),(1001,8142874722520726),(1002,14252498297486),(1003,207625),(1007,207629),(1010,207631),(1012,25854384050729),(1013,2784588370027022),(1014,1750181518664540686),(1015,7591817206361240086),(1016,8465531026969),(1017,203541),(1018,204565),(1019,29968112265),(1023,6678156431897),(1025,435270817099997948942344),(1026,13246948081462360),(1027,32805040788),(1028,548644650503305244977169),(1029,100432944),(1033,219935),(1034,221983),(1036,201509),(1037,37587528712),(1041,14664815898137),(1043,30254932128),(1044,8813030684325559),(1046,215849),(1047,217897),(1048,34284615881),(1049,7825802248399991),(1058,7085755747341444),(1059,8985096192615577),(1060,203571),(1061,31320004773),(1064,5912388563428479496),(1065,25876123374105),(1067,222007),(1068,162603),(1069,201533),(1070,22279762250253),(1071,4267058148374),(1072,15346766516265),(1073,208751),(1078,222017),(1079,19662099985433),(1080,193377),(1081,201541),(1082,6838640511356036),(1084,207685),(1085,208709),(1086,23932512403),(1087,13833995626641),(1088,34418831565),(1089,14661857919129),(1090,7614145052117097),(1091,13696690890888),(1093,213837),(1095,1071499419523797518348),(1096,211791),(1098,7568867561991580686),(1099,217935),(1100,23025192283150),(1102,15487029034649),(1103,215893),(1104,7984501533204),(1106,7444423120399137814),(1107,7011619336587609122),(1108,199535),(1109,47409850456),(1110,208745),(1114,181071),(1115,12873804882572),(1116,33212975304),(1118,215929),(1119,8741357662270),(1120,213789),(1121,10281334063778325),(1122,20493049026603),(1123,100675684401465108038711510515600418),(1124,187241),(1125,4530145099213014178),(1127,10770410850248213),(1131,2641205502858533551642),(1132,8174891275718697),(1133,43109365848),(1134,16105368540813),(1135,25028816327212),(1136,92324381),(1137,7612424370860692),(1138,923383871759411584516),(1139,8670639898856598),(1140,20218434833929),(1141,553570147306865314505732),(1142,16383070511758),(1145,8743226719758),(1146,8740416812599),(1150,15594727956),(1151,8740416812575),(1152,8386755707361934),(1153,8118706909718),(1154,8988883288425634),(1186,34284600480),(1187,8952247865622557),(1190,128225),(1191,115387),(1222,17071122997),(1227,6486040577855013),(1228,19252869607958),(1234,1681505132091699915806),(1236,3357164578509236370),(1251,27025810055),(1252,34425383605),(1253,2292129221326943254),(1259,10523706583435789),(1263,31317904013),(1269,1750498175462418449),(1275,10915272581729305),(1277,19253272785428),(1295,43117232702),(1337,3824410415465771017),(1350,9857678894709273),(1354,130747),(1361,14389256466569),(1362,10464724849286),(1364,144145),(1365,17205014651546),(1366,8671741968485559),(1368,66971853),(1372,15146256538252),(1398,7612215392020616),(1404,8743226719766),(1411,12599998097555),(1412,4169151857939541654),(1413,221969),(1415,25146780333),(1417,84197973),(1419,17479191248412),(1424,88093),(1435,25146780189),(1436,8989219495952534),(1452,65661133),(1507,34274635423),(1509,3500680253165605508),(1511,20561779513387),(1514,3501385388420313745),(1516,30254925972),(1517,67221691),(1518,54366879),(1519,1699986777203186096162),(1549,34284598967),(1550,9857681303284753),(1551,15418309557912),(1552,16796194517652),(1554,13035397149),(1555,31998186126),(1556,3320851127534374437),(1560,20493313791503),(1564,30254918292),(1569,3609427986209841673),(1571,5567871197138972),(1578,8178122433841193),(1579,14252697175726602),(1585,38400704014),(1586,130804),(1589,25872135421528),(1592,25146241683),(1593,24603604110),(1595,4617887823574356497),(1597,13558175830662),(1598,59063953),(1601,25543124622),(1610,2069716331871365534252),(1628,26892396616),(1668,3718156499722466332),(1669,13769027129372),(1678,8633253008597165),(1679,34405932649),(1681,4583130353959238725),(1683,1750392832935080982),(1685,4601497422166322841),(1687,20493317462059),(1690,31317904009),(1692,27028959889),(1694,9432784885259789),(1695,14539889437064730),(1696,174873),(1697,4087720769235988),(1699,7367366818466948),(1701,17209445673651),(1703,53839500),(1704,8949980405257886),(1706,14320680120977),(1707,4968431209455181),(1708,7262026318266961),(1710,54368963),(1712,10071468409634321),(1714,7826077127374490),(1715,13033553437),(1716,4439755275991616150),(1717,22853736997),(1718,3418735871562252),(1720,53839505),(1721,14037734197265),(1723,51206285),(1725,19669758524954),(1726,6891571704803900954),(1728,6891571704803114522),(1730,15969947562632),(1732,67221659),(1733,32808217284),(1735,7330466867748909),(1737,4439155488895605774),(1739,25549693088),(1740,11758256690336270),(1742,10774465836246546),(1744,14458657797791),(1745,32928516757),(1746,8740414977567),(1748,17548070436506),(1752,28506665049),(1755,24204364425),(1757,27425327757),(1766,37595394568),(1772,50493156889),(1778,3064108313744954112529),(1783,15896651830404),(1786,32802968260),(1792,13973074440),(1794,30660733133),(1796,4475092870118941),(1798,3697732239499279),(1801,4602378270831834166),(1803,17479216168507),(1807,11968745252885012),(1809,4060994472941265550),(1811,24603868814),(1813,17479191262748),(1815,8120326973977),(1818,8636282440346274),(1820,25140739726),(1826,7982888030761),(1830,65645237),(1833,3283766948358286364),(1839,3824198903642761244),(1843,1144918902398055615112324),(1845,7858783024910377),(1846,7516303142908893722),(1848,50496842293),(1849,12885122160547343),(1851,7083486392946823),(1852,16929735394966),(1855,6977933679333511),(1861,472717057570163450450948),(1863,6415051504815236),(1864,196431),(1866,15418035354773),(1868,16998448837268),(1870,6908253586874413),(1872,12252776573075),(1874,61723336),(1876,8212340430670980),(1878,2253678528049456635916),(1882,8668024525903510),(1884,4293631205537291405),(1885,17618541025357),(1889,15350126699693),(1895,32125832838),(1896,17557085577895),(1897,10701621980844041),(1899,14386021322800),(1901,4042487003710003740),(1908,1588262417285523468),(1916,7984500718100),(1920,27295045803),(1936,3500891359399975558),(1941,38401752598),(1942,1792762621681473227908),(1946,7926985224),(1951,34281429643),(1970,8668024526159510),(1986,34289608370),(1991,8671255282410646),(1992,25146769567),(1993,4367592539003115170),(1994,16934844335766),(2030,13079554325549),(2067,4401152509595623945),(2070,5992632336538126),(2073,6204153838723117),(2100,130677),(2105,12668317542453),(2132,17479759330847),(2164,16791486152757),(2194,67226309),(2197,34290123454),(2209,13081441288251),(2217,13560860188301),(2235,50496851993),(2258,12875286276774),(2259,9020278788617779),(2266,17620147937325),(2278,25146769038),(2279,15486624505904),(2290,4617889551233343500),(2303,51548876799852334041239065045596656162),(2309,13081841319574),(2324,14038809516682),(2325,10280714513697284),(2326,12814753958238252),(2327,153381),(2328,19670830431773),(2329,92324437),(2330,38400704026),(2331,50496858137),(2332,17626474052795),(2333,38400704029),(2334,30113618016),(2335,16860746438821),(2336,28398205812238),(2337,25028545501227),(2338,47445749815),(2339,11300861594058266),(2340,33322544),(2341,4264774867976),(2342,15419380383773),(2343,29582269124),(2344,64075963),(2345,16861283309733),(2346,16861283575442),(2347,17205419661978),(2348,25550477978),(2349,27836912270),(2350,5984022775561750540),(2351,38277527640),(2352,11300861057187350),(2353,6669688122388),(2354,213845),(2355,2093089445217868361),(2356,28398205812249),(2357,7084723748284552),(2358,108053077),(2359,15147331820165),(2360,6838365632402564),(2361,12186336434820),(2362,16383207117454),(2363,15491462938769),(2364,217929),(2365,193353),(2366,51304526903),(2367,8124490611760),(2368,8741355289648),(2369,4511425704489727115),(2370,34418830032),(2371,17548613347993),(2372,32939009701),(2373,5174290599591316502),(2374,211743),(2376,67237069),(2377,10281883819592205),(2378,7155734524663464994),(2379,51734693),(2380,4439367835568378503),(2381,34284613792),(2382,12806297577109),(2383,15147331818117),(2384,203557),(2385,187173),(2386,51730597),(2387,130750),(2388,24204364420),(2389,203589),(2390,166669),(2391,10387231584839186),(2392,13147069030543),(2393,59093152),(2394,15146255980683),(2395,187149),(2396,27566088844),(2397,67214011),(2398,199467),(2399,151333),(2400,12393570708109),(2401,28506688165),(2402,27432946341),(2403,30646815373),(2404,30646815364),(2405,25146769041),(2406,191283),(2407,20218434833926),(2408,8178677569393288),(2409,50496302617),(2410,15695473642133),(2411,4168341099096118404),(2412,17058250262),(2413,2254617815286635663541),(2414,211839),(2415,204661),(2416,4829585862192536068),(2417,7335878509758284834),(2418,203559),(2419,199463),(2420,4458087161577702562),(2421,16861149882002),(2422,22348485924908),(2423,8949636802313758),(2424,27971130508),(2425,4439367835572841607),(2426,15696548432516),(2427,196449),(2428,2309849608515594040461),(2429,2057554399915956258),(2430,25146776218),(2431,181057),(2432,17056415257),(2433,2292127782252592666),(2434,32805067465),(2436,7858231926919209),(2437,13081847360170),(2438,25011709992),(2439,16655125145227),(2440,19662106279450),(2441,17059560985),(2442,38401752601),(2443,2994939625224729),(2445,220001),(2446,16797136956100),(2447,38401764895),(2448,22967089928777),(2449,16797136956052),(2450,16796599294612),(2451,14252096437905),(2452,12666437397043),(2453,24202298038857),(2454,34426711278),(2455,8989294401258658),(2456,30248091289),(2457,25140739734),(2458,55323177040),(2459,17205419652147),(2460,34423816891),(2461,17061146143),(2462,215833),(2463,1750498317331870737),(2464,11689678545656332),(2465,215863),(2466,10106032023692310),(2467,29712021170),(2468,6674118883865),(2470,28628559989),(2471,34284600503),(2472,125083),(2473,15414813601935),(2474,26488166565),(2475,55465276471),(2476,28944880646681),(2477,34423822044),(2478,7471891813004317),(2479,7506937153662100),(2480,5912916810046411272),(2481,16039743163012),(2482,605513308098220364005706884),(2483,4151347050742367386),(2484,130623),(2485,1951427610150745147714569),(2486,22550610727441),(2487,34418831520),(2488,11757088457373198),(2490,17622442786449),(2491,11758256690334734),(2492,27567425676),(2493,34418833609),(2494,50530151512),(2495,45656336925),(2496,2143161179808448143368),(2497,12668723849749),(2498,92568624),(2499,8989020060222626),(2500,7444104398663094806),(2501,25144941220),(2502,3500503231391665284),(2503,211767),(2504,25854384056885),(2505,3500503712831706249),(2506,7931444758),(2508,7506940242506388),(2511,3473900696013738627601),(2512,16383207119558),(2514,16863704746628),(2516,15863163445),(2517,7982875423254),(2518,8597586791188628),(2519,11839114384521),(2520,4511425704499190426),(2521,131189),(2522,15489976056984),(2523,2356472104893180112546),(2524,12389946037892),(2525,3843905110712587398),(2526,15146924731028),(2527,13081847360154),(2528,13033564703),(2529,66942647),(2530,9022690721610904),(2531,67218107),(2532,34422218857),(2533,16386426757265),(2535,25872913977432),(2536,34418802329),(2537,11969020535539732),(2538,1894291770786889143430),(2539,17553170710166),(2540,34426713247),(2541,55929497),(2542,50493173815),(2543,489323741118994167041690756),(2544,17626477207185),(2546,7331702757995153),(2547,4476810993090074),(2548,8740408147485),(2549,51304494647),(2550,47270109209),(2551,16383070516878),(2552,6836922120737924),(2553,23128252557),(2554,34426713334),(2555,59063961),(2556,1750639676395390996),(2557,28398221585470),(2559,51430864984),(2560,3418935574932494),(2561,27971654798),(2562,8988883283438242),(2563,130719),(2564,130806),(2566,17072939039),(2568,14595962014345),(2569,539329351590577237938210),(2570,11757088458445326),(2572,51304526910),(2573,51304496187),(2574,3030313161403139109384),(2575,13081841052814),(2576,17061133849),(2577,34426713271),(2578,67239607),(2579,66962103),(2580,55465242143),(2581,1182384384218908775222404),(2582,26267916729371),(2583,26267916753995),(2584,17212682104501),(2585,16178659564228),(2586,45774809096),(2587,11839786261130),(2588,33614575781),(2589,98625559),(2590,7984502551060),(2591,1088251226483723187340442),(2592,171807),(2593,17626476149947),(2594,12389946035844),(2595,3609223354269110916),(2596,17557083483807),(2597,17278170400908),(2598,794379633266530567841919496),(2599,12597180839062),(2601,7189451021032068),(2602,1173570164624520418374),(2603,15695473642125),(2604,19670831480345),(2605,64075979),(2607,6979101507784839),(2608,19252876425753),(2609,130743),(2610,17005708940430),(2611,3085762254072306215953),(2612,1894291770786889141380),(2613,11759152459979334),(2614,3085761198471752987662),(2615,28507736741),(2616,19674074725914),(2617,13699912116360),(2619,54365329),(2620,16797134063756),(2621,54368910),(2622,50485030441),(2623,6836922119429764),(2624,1792762621682012202116),(2625,6677217972756),(2626,24202298038801),(2627,16864778488452),(2628,15146255988364),(2629,2236170154146131693218),(2630,14595962014349),(2633,16383207118025),(2634,17556546616507),(2636,11839114910340),(2637,3752634158430305809),(2641,98878044),(2642,3850765572420728820762),(2643,1425851703751357457),(2644,11757019470249489),(2645,1163827537165161588665478),(2646,19662099986966),(2647,10315903189158404),(2648,10068163423644689),(2649,17549017048218),(2650,50499217496),(2651,15692245060237),(2652,50496319543),(2653,56404766239),(2654,41775033887),(2655,6677213244959),(2656,4422058708291650722),(2657,576366584977766487712930948),(2658,16999253881998),(2660,3418733584072218),(2661,17551438222534),(2662,47270111824),(2663,4902736167321215502),(2664,98878037),(2665,66962107),(2666,8811378329093786),(2667,12461893032069),(2668,9894925791159318),(2669,4475093415652895),(2670,17622441763019),(2671,17623383645872),(2672,1211069701371123170301980),(2673,16383071587487),(2674,3500820990655270020),(2675,11841933744778),(2676,6672910397974),(2677,7047339142091398),(2678,67239649),(2679,7224910404982920),(2680,6677205365270),(2681,19246962976785),(2682,6677217972789),(2683,1173570163732780195902),(2684,2364718995206282951185),(2685,67226293),(2686,4620675239267363490),(2687,9019862449142289),(2688,3176173414194881038),(2689,8735306836502),(2690,17071107615),(2691,12254120585269),(2694,8949220450515480),(2695,31193145008),(2696,67228389),(2697,19253279076884),(2698,20486200251919),(2699,56544776217),(2700,17484859633248),(2702,4158915775344720),(2703,8124492986448),(2704,17483249020500),(2705,27971652750),(2706,8386962402663078),(2707,7515810423589082124),(2708,16868808157349),(2709,11970671011736084),(2710,8213862748890262),(2712,30120423513),(2713,1173497824663765557310),(2714,47276933720),(2715,3100489518952980),(2716,16860476164740),(2717,54367377),(2718,12117487982637),(2719,15969947820680),(2721,20148507397638),(2722,7983284895261),(2724,19251265810961),(2725,19662099986969),(2726,34426704048),(2727,13078217174161),(2728,34139074076),(2729,3886360655391771865622),(2730,19251257944081),(2731,17626474059454),(2732,25550480538),(2733,25550480557),(2734,11759152459979278),(2735,14038137640073),(2736,6673178833428),(2737,25144941196),(2738,1755797851649502424210),(2739,10915891057026070),(2740,25543392915),(2741,8422144622802070),(2742,7984492853785),(2743,9023996389595844),(2746,32930613892),(2747,17278171192004),(2748,6274935718704688),(2749,16936190446758),(2750,47270115353),(2751,6836920374337156),(2753,28642218644),(2754,8388202041261710),(2755,29712021162),(2756,4403268670215762066),(2757,37587528724),(2758,17626465926331),(2759,24202298039885),(2760,21318889915926),(2761,16849305352729),(2762,15147331832453),(2763,8600133714397829),(2764,14041762306692),(2766,27417975433),(2767,9019315394777105),(2768,14045251968653),(2769,24202298040397),(2770,92324444),(2771,34418829984),(2772,14592727393421),(2773,6873345186359309),(2774,1182643180091755000307853),(2775,11826338221605),(2776,32930617509),(2777,181009),(2778,4581719811497677340),(2779,13080365923373),(2780,28494080647),(2781,11704359508013),(2782,4404040660925639332),(2783,6677212183065),(2784,13764335571590),(2785,16868808159909),(2786,6521498379031172),(2787,30659676804),(2788,4185825808144715817),(2789,34409636000),(2790,31326309001),(2792,16386428328593),(2793,47270109257),(2795,31328406153),(2796,8072368136231626),(2797,30791802573),(2798,16860746704530),(2799,27832184479),(2800,15421669425241),(2801,14389802781321),(2802,10316525698324524),(2803,7507833735439524),(2804,6486037373407781),(2805,10277415978813965),(2806,17209445673637),(2807,8527768477060754),(2808,32929827469),(2809,9999031630833676),(2811,10464725373572),(2812,10386619027722280),(2813,1895107531070524934),(2814,15414813334153),(2815,6019629290723229201),(2816,14937676148402),(2818,3717514377268306447),(2819,14936870577318),(2820,12599998100115),(2821,12674015933009960),(2822,17209444624037),(2823,92324432),(2824,1995569389980696784008),(2825,17061133838),(2826,12407864320630286),(2827,17480430468155),(2828,23123220496),(2829,55465276478),(2830,23667754636),(2831,17614226088493),(2832,20217629527567),(2834,20217226874383),(2835,7931148401453188),(2836,16655125145237),(2837,20493313791498),(2838,3912969158153743),(2839,17076076057),(2840,4476531548634646),(2841,20493045356042),(2842,30917873289),(2843,31320526473),(2844,7858783025449001),(2845,30648912533),(2846,16378902418055),(2847,31320526470),(2848,30650223253),(2849,8741355288095),(2851,28398220532798),(2852,8668436978551961),(2854,30646815369),(2855,32944540872),(2856,8124491672084),(2857,8952115276639382),(2858,4006810749037784198),(2859,8597653215537685),(2860,32930613901),(2862,8952248663047711),(2863,23262732940),(2864,130780),(2865,1991927670738858523505174),(2866,11298451443954198),(2867,33614575829),(2868,15766344805012),(2869,1425851703751355409),(2870,3885167511964174266902),(2871,20218437193225),(2872,7298367422059514884),(2873,8952248126176799),(2874,34426707127),(2875,110132272),(2876,125153),(2879,4060994891174455437),(2881,600830020161981533401622),(2883,15761099807402),(2884,11757019469455886),(2885,151309),(2886,59091663),(2889,4583549051772905524),(2890,17060093983),(2891,7894094070702609),(2892,17076084767),(2894,23380213668425),(2895,42965946897),(2897,34283550381),(2900,9019315936366633),(2901,17557070109338),(2902,1778566871143103192907280),(2903,2356470940905338598454),(2904,110422120),(2905,17071095321),(2906,3418939742512159),(2907,7984501517855),(2908,1182827972285276602594978),(2909,15491464773785),(2911,50496311849),(2912,14321213065868),(2913,4602484373706075810),(2914,3970782161124006538),(2915,2649235659025634308630),(2919,34274632877),(2920,29711232693),(2922,10281059185871364),(2923,55304268808),(2924,13768887399452),(2925,257961424124437893324021767305),(2926,7394573850),(2927,14596633102989),(2929,3500503231390880388),(2931,14872046807157),(2932,14588969297037),(2934,4295532332011574439),(2935,4294124613665644686),(2936,17548210684054),(2937,49903267),(2938,55932597),(2939,8988467313810460)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s39266,get4 s39266 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s39266 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x3cb8f267028be29836ad7543929e1fc958994fe53e2286a8f303a53eb1366a706a81ba01546f71a586f559ac386566c4529a9845d325e11e16ca1e9016cc86325805a12f4b0b2a88aa62f58bda2c2553f82886ea87c54e7539953e03f80f256654e75399669139cd921396a8326789022214c7f2df8c7d293c9f22935bd72c587629515bd36f59bd22cf4c8b41aa5424248c8985fc7a61eba17da97cd921526a57352a54732385060388b3d8a7c5b246160eb95184bd832c942a6560c300c802204c46cf83086e21b986ce83a60c383086d21baa29d830e0c21b5a0c9a8ec2367da6a3786ea05208c9f85a85c03200881297e2eb7616e858e7e2488f3968e661c9431b2238319a84c76600369ab07b8fca41c454700885569644013415907613b8012151699fad0ab3a2564a070e18a06a66cbea11769973438d89a1acb7a31b583b2d99839422cb82422805604589598bcc40a1135a9b088848671358bba1a9c3d29aca6a62e4f9f3acac610c5c2ce2ac8e4e0c58f9e3a1488f6a6888d8a8c2ce0c460ef14385228bc60cf83ba0ce1b4a2a183bc6e21b3a0eda2bcd16a2b698f0b6841da55cbf62fe8bfe5da5f371459f35a50cb5aa8e693f2d6a801a4eca46060a92f711a887ad9825da0be82e84764732118412a21a4722ceaad5a49c08ea48cd12136691f3bd8f7639168eb1c5ac75439ccea161904b22190e64125f9f0f281297e3df9e7e368db03e8a420b148cb2dd88c9a33ce9a3c963e31088319369cda615962b78f886ce8ad68cbb07a8bb97b898d280d12296e8a01a28c06e1088189a1ec70eaba685f89fa2ae146a24da15c4225ba5f9f16585b216b9fdd7e3df9e16985ba7e35f9f8a485a27e7682f866852687967433e9a9553cacef63058f7a3ca60ff3ac8745748c66a0b28e31711cbfa2baca4631549f72ba89f62ec4a073b08f71280ca062808af6a1758bb0819c4611a8bbe2f18a1244ccb3611348f737e88f53d4d15e96e898e4598ea60d6881ab364bab28e98ba457a74244c4a0b10e84362be8afe2ea8bae2829d223d4518b1639189621c0f262160c783f86e6831666b0c0aa6d79ac356a745d6720384062d69e6a4379d66946825299a681f2ff8c51a05c40620384359fec81e92067cf1018ef29f38c5962ed12294698b99f1c65ea6751333158c5a2e3913197fc81e977ca3a2b7e5fe4578add854e1529775c4711a9c459f0cb46a955c7f1059c7d9e6cb5aaf05c3f2d29c3d733c49e733501330190119e0ca9ead6673f2d8a73d2e6ca362e6500728990059d8e8ca3db674f2608dad6c0c40696ea51a3bc9b019a5c3669a55a4f2bf9a4d9d1c81620799d12b7c1de28ea72e3168b962e38ade10da882aff51332b991319d0cb963155133077913228058a30778a3a9cb8c56201915e3dca51a4488dc66285a7f2079a7d9ceca3a97f6737292aba59cbca3a315a5fe457672b38789dd9b9c8d625566e3210a9296bde51a96e8f4a3d38bae6bd589f20790ca435a4c296ea636a9a8af154fd53e03d989d81bc55219985d97d2df4a091a06d9b2cff699ea51a459a6c998cc66e98c66cbabe8b964374fe32d7835620b8eb2a6d8fe22e593959a5ceb24e56633abf82b1983cd1627565ff448a51a077a51f10e84362bea6e192fc35610e623797f8c5913acb5a13a62272cd8781878cef63b8a80a3cc61db0788dce3e65f1bb1f8645794cd8679441c702681c50ffe7820ff5f0b2c5878579ec65221850874218661794cd823365da32058861766cf323a38cda3a58f31763caa2a6a5d670d5a729757ec8e4575cf729d89d5724caa63a75c7f1aa9d4134bc4fa8d24b8b048a4d526ac11693548f70828a5a25f8a151a2ce82a5c43ff2d6ad6e205ad6a393836693088623ab8c320ff8c529198c5a2e58b8a91a901e45ea6862c08ede1d188f63398d2e14689a90ffc8162188eae0d9915e459a51a9c7917a98fa46a10ead5a1d18ede0ff80be1948d321a24ac727789e22b1a8b56e2c356ac55a9b3fa90ed68cc66e0ac5a1b3b98f3166dc65a19783d966bca7638d597b30ea76165dca3a07788ab448a51a2eb8ba6a36421f22a8acd085c216087594b2cc80e9636c4fe19158a362898d963fce0267158db28ea8cd42dd0b641258bb077a8ce628cafa281588313185e1246c0fa2464a5325f8a52a49587b25f8a56a655877295a74161ac66eaa65847234a8ed58dcd8225a56231aa82e9438ce82a6690e2b5f560b7c6a2c6143a30d581c84e7688781580cbfe92fabe557dcef63b855b713e9cfd243cd7a23182ee24354db2c883729b254431388dc618f540f307acc1502c8de2cf520b3bd8f763c8920a7c28de54f6d0eaa1553cb20c9f1d4f0cef63dd9562a028f614e7ce9a5584abf0c08abd4e6ce72928538b05781cd4c4c2ee13352b339ca969469e6462b68b72962509f2fd83063a0a8793e3cf763bda7c10e7c2ee0e74ddb84f850a85b4d7339ca97135ac2de0288349349c26a17349771fe96351eec7fa1fc9969) (packedGroup 6 0xfd98de2c48b4263a83022e7a9aa89598f1b41c38eb5b8f829daad5ab4196fa98b993db41ceae2058366b41598366090d1b41e62699dad05b65c0f62d9a4b60e86d5b3e08c16b56a7895edd2065ed653756baa9253c57b7305a5363e097b6216a152883653794dad5b2c4a811481d206a1382565be590b1fc9909b1deafe18f52070959205b0cc222a3d52073e09206b1d94f2b0c84b65b899b69246c33b65ac3235b9206b1d94f25b980f61e7ad59481d68ab65835635b96e63a99205b65ec3209595adb64cf824406d7b1888a0d62ec0f662e6c33095ac31a18ce8ea186d6b1fa96e1b0cec32b5a99b60f6a81a35b8d7a5b96d6b095a7ee5a26c33b5aac32b1dad6f0959689b5aec8ab0c6d5b0e3813a7bb6d4f2f989d5b52e66e1cf6d432b2ad371b28f519b5c35a3ab9bb29b59b99b48ceae1cf4df33df8df119ec35a19e6d1f207acf5b42c3362b566c335ea6c23f46d030cb9d31936d01a93656073b09605481d2060f66cfb0db8462999697b0d9a97a83f6cc70d68b5e316915eb319165b3ded3e0f668270db820211365672dfa565925c22271c4ba3207a6692e6ce7e39da8252c0cb9a2c08ba2a58528b2e88b013e4cc163e496ee35b96e653c95ae03da80e56b94f211c968a4a281de201a4959d0c8069a765e7979a741b13c05200b833eb13649f308a49db3bcbc236b62fb8e3a2fa142a2a9b35dea679c850a7935f277c98641994e65286f688f022a88d914c1529144ddf3778dadb32e2fe149a2e1b2dc8824016cab84385268576ae7148a10d62ec30662e666b0fd8b5299a551b2d7951964dc04a014841e763592f32e8d89647eb623c94c7f11b8c7d559d566647992eb35993591ce472ab969ab0fdaa6d9daeb4e9daa50964acb622e6591b6468a3264a591b6468a2a64366c7272a6c5153c14e27ca9aa1534fcf2cf8766b2a41ef34d89f207b8dd64318fcd040c0b601a8cf6240aa8208f81010c5ccf60c56caf1e886c5afccb7698e618f147a14d825c51e8256183021828aa4c50ef16390ed825cd322418cf6afc858543bec8e15aa11286388eeb2ba18285e9f6602685a685c90ee954870a82550ef01f90ed222c07e2226cafb23a11296fc56a952618fb23a11215aa18e86193be7d9618fb23a11215aa18e028a5521c2a179863ecae785ac8e844856a952a182241806ab2da0967d990ef952a18233d809aaf8a55286386ca2ac888a43ba5be3a18e4e85e86f285d6cafb2bacb7169a171b2bec8e844856a0239f660a2a0c206f6c3703383b204a6bf71448d3202fabf56cec2ce6ce4e4b0548e497d9ec367d9858e7e06c97844858e84c6c8f16c857e8626c635da81825436c3716e858a8625a2b15a81c9670cab201f91d70b38e4e1b791d5660ceaeb18acd9608d772b0d98221fe9982b239a2a470915e946a4766706c8f3058f821fc97b667c59c367087fe1fc992e58799f1b22c46e0256c7711aac05b18c35ab326c47a3f9e59b0dd7721ff87f264ba98a67c651f0d68fdd406c81e6bd4af3483901a3bc8af27955127449901a9476b2f2dc8139a24c0aaacb5b536d48beaa246c070809c4daffc48611f836ea0f662f205a62d096c0f628d8259afae7e22cf67038e4a70286a6bc328ea8c9aeacb5a3a98ba62e3a9eda18cefaa186aaf154a06e09b864105ecbfe05ea89b196ab419e9c3029e9682b11e80959d8c81e9a45df3b0d915d757dd5e2b253970d583f620793952afcc062af5603aaba761404c3022d4901104bc08604b80320704fc728da8290e5e89a0bb8395006cb462ff9df2580a7a601d814633fa1da0068fc607b6b9f0db883ea0f6b772df8c1631c6b671f487de105abb9ad6c552ab96b43a218c559ebc36e119a7ad9a0cdae71a4c7726ea68231d6b370d5a5b1ac0c20271c64b799eaced294ca5218ca4b5226cbe62f18a7a22681b227668f3308a8f1a3acd1aa3a6afb129849e1dc6ae71048f0e21187dd582eae6894851e5826ae712a852a58263533a98f4d7a6e3522419e99ab8cd7a3a9a941ab5cc1a22489d5a16c8560888f722f88bea2878b3611767ffa3f861aab4495f2578c519f3c3f6b6e6257201a25595fc15607047e712984a21f964f72a986c18a6e4f69b64fb37da822e786410343d8fb2040418f241818d695cc3e6955d1716d8cfa74560c712784a218f54db0da94d9568cea673842730a48272113559f103844d562c0261b1558383186eab2b55771b9a299557c6d68ad55231198c7d0ebc3d20eb8b3d13cc06613ca57e915550fab5950e56791c29f395765689582543915e946a5baa14a7d693e95225628ee620f955d55dcef69f39582a16aad65678b5a314915e94683fe5488856543955f1fc87fa1ff958a55da7fe557698b104a48d9f3d50e1fc87fe1fea7ce562685bab5959e2ff950d9ffc55258795821f7a47610495219f3d576587955d9ebe7ae1ce648f20fa4b1627cb5a9ff898d2b8d0ca627a48e96e8ae2a165b039f39b02457660fa628f71702ca7e3e08c16)) (q (packedGroup 6 0x148c7e2b34c0b3598ea92bacaea0068c0a4a594aa1fc8b5a00b8cce0148cd60128cbe32b803e7298eae202922a4c394a2498910a41193023dda5ee2fe8a2a44954a369c92be48d8a3a88dad3d48ac02e014804a00f9ca62028c462ab922a69c92be48d9626b4f52972e08b7a2dc94aa48ac02e014804a00f87f24989cbe7298bf648a8eae47a91f291ba0d24c94c0b52894aa4a58b721fc8c4600b8052012803e4989cbe2fd8c0a62792aea4793254a5cc461fc92624428ec2a21847a4ab9d660259235442cb5a21c88764c99296204917e2a39109528caa221d8b8269c9a5652894ab1fc8d6e4c754a31fc929748dabc24c95003118836e4004c7f31fa639400c856aa74e4721c802e01497b26c58c7f3a6833d2bac01a2ba92961fc8c7e48d8e464c9898e4848ad29b692bd391d1ae30d87a23df8c163bd94aa64d8e4649894a24004c7f1e88c7e30d9ab131fca924c9898e486902663e8f824ab8c7ea2c92616acd8fa3058ef664d54a321c9b163a6ac4d2bacaea4a5c7f24be4aeb1fc8aea528801a2d5ab1e457a5ba946802e014804a00f898e4c99ad64a592ae203a6226aca84a7295ad72d5ab1e457a5ba263a80e4c95ab396e898e3dd9325528d4a21fc9301528c7f20068aea28c87a2a32932630f8c223bd94a16a7ca8206d89dd60ecaa221d8b7669555772dd8c1e2b354bb118ac0552dcb7e11ba6dd52cca9211a904d281cc4611e48532148a0552acc3e3058ef63dea7a264d54a3a03993551ecb46933544f85fa1c14f9dad67e253bb55da2b54dbd42248fa5de4d0530714186494a5c4060fe92ad495daee6a7500300b8052012803e7299cbe48d93024be835a2d4983a03d8882400a4f22444c0b98aa51a4578c0948ae636302c7f2919931d2bac7f24c7401b4c18aea006936e48a94ba4958f0e30593b9006c42a48a94ba4958c363058ef664d801a4a58b6a48a94ba495983651393062058c0aa6a522b495801a4a593e63fd922a4db9b8a302930548ad256305941648a94794f9d256305a5ba4f9936e505898e51e54173c093b94f9e51a00692960d5881ea569305495d25652e801a4a594b62d793062b2a762459936e99e87f251e8f024ee841230794b20c0aa26513883659a525752d801a4a593e64c192560d6944e214966a1048ae94f9d4b64db801a4a583564c19257006929621ca9e2a74a4c652c94160bb8c1e9de522b1fc930546bca7e0d3401b46b94b200694b648a846e49593062df887200b804a3e08d6e44094a252a81c2a7c51af4c1a7b646b522b006a56652d51af1fe9415006d3060068aeb1fc9479006d3064709162932915e9468c4648a88663c08aea4ee936e0fda46a51383761fe94169ed8692943878a52c91ae52e881e9fe9a7e406a95a3ba8eee0d8835e4f9a7c20068e721a39ab14f9d1c2457a51a0fda46a5138692459917a2d682ee9be87214eecc421049d8d2bad306470916645e9162932915e9468b5a3118bb63088c1e52a94b22baa6fe50593e64db84b65138eae3b793ba35e94a22e0a9c27ca53e70fda46a1ff944e58793e5a70ccce32f84b654a8ec9a68cb76b42694bb23ac95a21cc420e19f296acc42a08a802e01281c252a817e52d8a4611f9f7a4ee865e7da8e2a7e14aeb52d8bfe0db83764db944e0fd9ab249588162ba5ab3513899652d9aaa6ac915e946a4696accc5652d5aab2889aaa6ac4c0b21c82ee0c097b252c4aeb0d49306a56a51a457a8863028aea52d68871fc929e51e66bf2f68bce2cf50a32d590a1621d88659966b7a218c4d6c4cbc66c465ef307a6b698e887233665c7307a63994dc29607264173058c6d895d0c641d41ef36381ed840c5beb265aeb08c9dbd66dde161eb9e1d643c3369af57b73bca83297bab49135cece135512739caa3d427c48e34da5c51aec6ba1364fdf44989ee5bd96fa3f7990e5b697b656b99b642796f166dca9e3a98c221fa96e23c09f22104a4165b7997a201acc641196ee28c96e5643d6fa3f78c22643a4a25b8898e486a636308a8ca91996f23cca60a2fa96e61138a3208196ed643cea639c8e9a5bc97b656ba9a291b57b72a092c64b3a7c93f7c3865b7836e56b8fde0d4aa065ed4fdf0d48b16308881a3d4ab4a9198b925bca8323f79211449d126b0196dd637c44e2f9a64d449c9ee5bd96fa44997b7ac096e1449d6ea2fe8b5a3ab8ef2209a9ee28a8a3e5bb98465b949ef27b98fa3e4c2563e089ee4498f9253c55670d6ad95481c81a0d6983a4528ff53e4e7a256b8eae2da835a35b8f925b996fa03da5362069c023fdad964528d66193a9c1449d20689550237bba88e84049efb5b97b648198de08a84728958f822df91022df8c1631b99b635b8a6627ba7ce5bb49ef2058a22077912608a81ca30c89ee5b9990e0fd8c0a05f89726baa94927bc1de631902a487902244b89ee205836608a88c627f8ba693eacc2559625709596dd637d7b6637825656b846e53c58df0e39206b5b8c16b4196de35b8f829e2a76a) (packedGroup 6 0x5c94526b69445317d61e0784aeb6b8925658792412b7cb5a4c9a81e457a51a91d94661ff961e4fe49b721989b650a87fa4c949b720784eaa828ea62d68f0200b8052012803e6358bf23078c52457901a37189b61fea75272f49b710a936e4b59406025866e20c87feaab8255219d4ce4c7886691d94621fe9422587a499219d31e2078ea6946902a432921e1fe8f4e5088dc62199ae2496ad3e4f148674c7802e0128cbe00f87fe4fc866a154961eab18506070863e09b8095208d52a078434f1ff93d1078c34e099842a2ba801a2b780960788c36b228c5e4a192ee64d8ee64298ea64e541e3025922610a88665248b5a28192ee0fd91c24579166946917a332949a2079a7e9fe8c7e40689b66b89a7210c8d963ba81e60788dce520947651c835e39f8822a414ccb4bb91c2457a51a91d943a459917a21c8cca2a8887632f8cae30f9c26695983a0eb8b820ef948251c93aa3628d7a901a0fa2ac8ed52b7caea0d38266006924e3e0949228e8ade2ea881e2058dc652695f650e50a73de94990d3caea429949209992ee0d39126b228a224a1a50a520a66a98b8806207943a9a79499449caea429949209991260d3c2662ba90a6524842a006804a00f8226493834e11c81de2df9102493802e01281c252a9f4d449c42a00b8052b2292862a4a76a520834244950a72ba826610a801a429809628192ee470915e946a47650e8bfe69c947228c94722a8887632f8cae4ea8d8aab88d7a526a41a0f49a55429c266311842a11f834f099842a2ba801a012803e089924e077a051099d13a4298aea0d392864bb82665248e46520830200b80520d0887284191ae35b9ab144ecaea0d382663e094910d3c26644e92220d3513b0d384125ec50a70d38c420db90a6450922e2df913ab29522f099834e42992234c7a98a9265143a03834d429c34e0998aea9fb94912b5c33e2b6468b0c09141099c34e2d68aea006887221d868a0999286429922203b922e314916648f8e7249c94822dc89622b58d66a8b52731a28aea4a1801a429923e39c8b5a48b8c52459a67a4bb9332a30835250e8c4621292539a8959948fcb5a2ba922e314916645e8c4221da97291ba87650e8ea20e191ce520a7564bb522f2ff92ed488d2ee2d688722ff91c225791660bb830245ea67a52090362dcadcea1d50a74a1947228caba6459917a99e90a64ea42670d3868a2ba92ee470916645e836e2d68c420998eda3b58ea27ca8b8251c8d7a4ea42671a28aea488949a4bb91c2459917a2d682663b78eaea479439099ce7247091765858265488d2ee4709176585916645e8b5a3a98c7e39c8ede099d3aa359887221d8d7a51c9bea2e09b0a2559a7251d80ee288924e197826531fd2ee4708b5a4598a9745ea96926dcea621c8b76307a6fa98e468b1a28c1e505468b1a2941526cc1d631f468b21e8aa26d0868a2fc952a00689b226d93021ffa98a4f849b73a98b162d6801a00b8052012803e28aab1e45791222a592228e681d66cc89b649c9cbd26de39a07588367c88412311966a2e0846226d817a49452231048c4600b8052012803e729883e92ca666117959a4f48462075817a4904a970068a2a21e8aa26d08b162c484123118c4221d881a20fa66656683ae1188b822a5a3f126dc41292393dd26cc87a2a89b422d6886648b94c652b932625c8a2aac7915e45891664489116932917a99ea6fe50a84b65198eaea5ca8c23b78e764a98b8269194a626d89b2990818697d468b54a8b5a310801a488868a53194aeac79162459a4ca99e93269bf942a12daca6519836ea3092a51a2d22254a801a3a98bf22d68c4200b8052012803e48f930272fab1e459917a49caca64b7836e1a28f52498527312da7524b5523f104923e20fa4b249bc7fe4fa523f47091629328c429bf923e50484b6b29944a0db8f524a4523f4709162932a6fe459a67a1048a2a49b88368e684b6075a4b2965ab564f3a89a48f526f1048c42b2983520db933220fa4b21ff9271488c87a2a89b41455c78a8d24c7f196a93911dcb3a566434f0d393862ba952a4d8434f0068aea4d89aca0d38476014802e00f804a4d293823ab8b5a488886620692ae47087fa612915e13a917e4d0864e96e87fe3b6a7b6a0c8f4e4cd8e724dc8eea1a3a5f64da9aaeab144776b293822ba936211d92ae4709162932a4a2307ada24dca6fe4d044774aba7864e18ea639c8b5a45591c10d3daca006938211d8a2228a834e4da447711d926e3dd93863a99382b07916645ea2ee91b9222219802e01492ae11e932a4d98c7e4dc83420c08e7682a8e1282da0b21ffa5f54cad26e459917a99e90a64ca447749b802e01492ae6b5936631f93720d08302842a0be2a384756b5d26e4e092ae2ff8ffe4ca5acb2ba929e4d85ab351c888251d57b330d887a2a88c166b244370fd8435589d0ee86b54ab4bb817e51d54a3049a4d54a5c66a480522baff9c71449c302842510b0d5a9e1411c1b681b4c7f2dc8c1e21c802e))) (q (q (packedGroup 6 0x12a8a9eb129b0e17588ba23b862d175ccb24e585d5182c10a72d8d32144860ab129b0d182c06602486093ebc0660249ca203493d204a462f33b851234c8d7d181c31215a807a0429cb633b86ee12f903e43c903a3fa80662ac899a22288ee2658a9e181950d042c3420429b5d181c13a830838e0c7817eaaf9ab50d0c0660228341042c10a0199ca21819cb225393d204e46070c484aa18185d1182dca24f4abed181c31215a80662a7abae72b808234186e212f90423e89cae15a9cba267a45a3839cc1042c10a6eb84aa0c480660a785cd042d3aa019410723b8139019cbd62c68bba2c19a5a041810a72c86066c3823e18280663439cba2759cae256899e2409595019c10669680661439c5a352849e18b9c963838b09019c60a0429cb269686066c3823e02d8b1a2f58a1243980661c4953a550903e28cace1182c31218b86667254607696862e72585fa716850e0198609042c10618b8e267254107696831212a9cb64be9cb6696806614a8712410915a33b8106b059cc1041dcb6041822a696806614a871240f8fae18b9c964398bde2c893ba6c380b60429bae0e38482181845d4eec62e7259cb6696806614a860b1c4902e9738609041da5a019862e725852a1c4903e3eb902e973831212a81064bed2fa177410704180b61829b0d18bda5a019831215a85221c4903241f862e7699cb118bda5a193862e4f093b918bda5a18b93bb72d8e1e732462f14880661c4903e3eb93ba6c39042456902e9738ceeb059cc218b858671653c30c484aa4be85d5439d0e64f09a594f2cc6a73253c372593c272c825201985221c4903241f831215a8661439d0e669653c34f09cc9439c06672e8cfa4f29cb614a8712410915a4399cc94f2cbba2c18e223898c6d1c4c31215aa45612b8d0233b86ca731871272d460b18285fa73091d271653c331a9bad4dcc6660c452fb2a793c1439d0e64f243130c48e7249bcbda2ee8f312f2caa22aa849e03480562f78bd62f2812a09e816d496d26e6eb50e734c8d2a71685fe73047c724190e50c4d3720c447132a98a9e1f1431372e9cc64f39ca24f787126d7807a496903a3fa89ee1939ca21b29cc61c486fa7278bda2f787e24be9b5e0b393e21b282560c453e30e39bae0a484854bedb5e0b39ab610892fa5b887a627ba47a9c2a4654f7caa62a78e9e3429cb60f69ca214a879e69693d30f29bad4f3dc9616593ce72d85260f653cf16593cead79c594f3c59672883da1489a5ab1b875a2179ca94f2cd7e38a890a72c53c70218b1a2c1813604a828e25553c323b89062429caeb6f9cb14eec0b608e81054ecc62e73053ab0a19bad0d0c3426eb53970218aa22aa8152b7143432a78aaa0ed83414e1d372710858e703537316c857e72e4a4f08f8a4d07bc23607b4a4f2678a4d4dbd36e4dc85a615c9fc14dcc5a24dbd36e16e858e7ec536f7f7858a8cc536b2699d814d9d366803a43e269a4414d9d36691189a2809536726789ae80552737fc9ffa2679fed44dd55e4ee47c73428e9d13ccd3613c47c31f187c107bc0be07b4a4f49c8902955913629341ef05181ed4d2ceba97453430b783414cddd5a7f4532b104a965464cce234a91be4648d7d2b8c81e2b853032ce9bd52bbc07274549f72bb89f54bec06e8f850e701a90e54b7c80e6c0517f2d6917d4b5d2564f0448b02084891a2cb461a24f0b2daaa25281c42a2814cff33f99c1377cf0a37752932d4a7a549dcb6eaa3527333daa8149bc29e7e7457b2fe9479139c57a13952631b79b392afcb522af525b1b8a29d222ccfe22250533c49051264c08ea1e416b05a8991495daba0064dcb372a1d9490cc22766523f831a98548ec35aaa94ac73078ac548bcb6aa9b514b3a991493e7c3663e752273119db5488c1b6b2f51af3089cf5450cb5e4fd50533ae905144ecec64f25127303acfd42ecc1eb3350a7291a92d40ac4fe1e04dbf36490f246a8dbd3b5ccea26ba5da42e448b341a95e1224dcf028870a9544ccb33ea45531fc516b35421f306821d31ecc7a31fa28a146a2c531fc512142a3c131ee30e8ba85268944c5f3179e728b8852e8bf4c5f31785161469ee1317dea6147a3912bacc5e2baa85d317ecca8934aeb14285128e44adf134a552329802215949b723b88e9219cf76a7e4823380a8590d3ce020db8856088a85a1178b329f741e306d8a826a78e36aeb82b105dcc0605d830a109401b078929e00642673058c7a9058b7e11c401b0788f02099801a21e8aa220888662d689b609f8ade3a9881eb59834e0fc8b962eb83f62fba72ea7b926248d8c226aa434f0068266078882221989b62b7881e2d6a67e317834e48d87fe48e434f078801a099882221989b62b7aa0a2078b5a99f8aea317834e1a4842a025847a1e2a7b669c9aaaa558c5a458a4ca31f949eab893b131fcc7e332926e4c34ccb70fa706b4e4c7f4be87fe4f7434f0d392dd317c1e2099801a2b7aa0a2078b5a99f8aeab598c5e4909276512a06e9ed9a72) (packedGroup 6 0x2f819a6df81722ee8576052853a1938bd61769b862788d922699b965ba8e066e08ce236d919a95e87f2a97419b108819907ac9a24da419b15d81722ee853a19385da2f589e25ba80162f69a9674f89a674b40170059b6602f885e740857605281eaa288fb695e9d0e139819907ac232066c6326c6410b0d0902d02fc44a02f801615d814a0669d126d99c62b15806e108906a41ca5ca3efacdea28a5c26989bbe08a9b1a032810a73e419b11280be15d814a14e864e1b28a9e1bc870213d84c207a9d467199d4e01b8422b15906a41ca5ca3efacdea28819a699824e265831ea379d2513dc44a1c086f207a9d462a7857610896f201b814ab1590723ef819a265a8de7538ab2749444b02f8576052853a19384f66d59c4a714885eb159c2a41c863e3efa8a26e7822a093844a182847d13dc64e05c853a02f86ca005853e17385762a784f61be81ea175850a14985227239c7a6948422aeb96f22ac9c75175c5760f6453f15d814a7449c62707ac5614293ad13dc57601c84f640b84ae1429c6513dc576052a57ab159d4502fc01615d814a21781ea01b842202f9d127409cfa6efac5641c8fbea28a5c20919b1a69883ca13d40bf108806e21784e215d853a19381721b2853e75b80be7519bf61da87a21bc86fa1739c4a76c96de340873647290aa6cf902611298c65a2453f108806e2178576052853a19386ca2a7ac5641a90729508fbea28a5c2066824e091865e265abd614f86f21c0a8de6999d4e749808e0c7453f70a86266bf41eb005857605286ca6d99b8e6daac561bc86fa41a9b566e4a54294940bf2a98aaa744abde75b40171eb8bde2f6853a19d87e202f9b6a07a87ae2f78bda14e86761f880be0059b5a21785d507ac7ae2f78bda14e86761f880be1a09af208c857605280166d6853e41d8fa241c8fca6e38d9a2179b726e5875a1a180b207a854e10a9b7e2168f3a18b8e1e6e046872179b721d68576b1f9b8246f9b851a0c7ae2f78bda14e86761f880be0059b5a21786266dc40bf10896be15d814a14f907219798ad005cbda2f7853a19d87e21eb8576052853e41c8fbe0058422a28865e5af40171b285761eb814a14f906a424a5ca0058732138853a1939b7202f9b8eb379a426d383ca18f84f711286ed02fc6ca1eb8576052853e41a909297280161cb80be08a824608c9a426bc9b4e0f2a561005c6821a1801632484f502fc7ae14f90723f28bda2f7853a19d87e218c9af202f81ea10a885a3d79b951bbc27611c462f366ac5634a90764318dd1182cc6a70d46071469c39152d06a4249261016c05a3228549175c62a6dc431f2ac8076019814a10885d643d888a23b8606a288fba3ed8fe695e831eb15838e76595466fd460708aac7a04c45d70528fc23fc9076970831eb159bf66cf81870e38185122c22a08c81320329af10d0e57ab19410b0239f9d019dca2042806670383132f68bbaaf6418709dabed042caaa2a98bda2f7810a1f886be1f7874a728410b2a98aaa1b09c9e0199c0e2a7810a1b5848a728410b0c49ab60429a5a0199c0e0268186725a92272d852e0d0431305c8aa62aa86c272781860199c0e0c49ca217585da37345d70619c9616881726d7842217696d9122eb86731434372d80ee0199c0e2c68b0694b9cae258890661741870199c0e2f78bda2a98aaa72881861bc86c21af874a1f7418772880667038bda2eeabda0199c0e0619c9e0c48bda2f787e272e85ca6ad8bd62eea52e72b89e626b995e2ee8bd694b89e61fc97090c4c06670386d21b59b5ea3a9cc5061c0667038186ad8870e728418773181860199c0e3739ca1061c0667039b5e728a54a72b818672d93be4259ab61bc9c9e1088cfd061db5e0199c0e728a54a72b8ab20429a5a0188b1a2c18d6624189620c4838e0619ab6026a55272e86ca1bc831672741872a799162f58bba05c81862799a0d061c1865d643132c68b060428d662589a5a72b89062f58a9e2ee94e66eb82920a99ab672c89da2689a0d09ee8ea49b410b7288066703808ea1e926d019c0660d09b5d019dbae09e9b0e01e810a72d83120199c5a1448d3202faa861c44067019829e72883ca04e810a2c68b062f280922558bde2c885f611793ca120431372880660f2827a6c3807a0429cb60c484aa72585ce14980860a1871240ba5ceb108b2a716427b04280660c49ca212a80ca1759bae0f2827a4f185cd09edca201983ca72b84aa0c4827a032810a72d856a04e93c623b9ab617e9c5a144848a26b9cb9175dca2019860673180ca01e8a9e024a90e23b925a0429cb633b9c96149871241085d64569c5ab0593b109ec27a3494607019860618282766eb460b181831215a807a0429cb633b86ee12f903e43c8066182862e72b888a23f9cb20a89bad18bc0660c48bde2f58aa22aa80921759c5a12780d2790a7bd182d372181c31215a807a0429cb633b86ee12f902e973860672b8fae1829c59175c10a72d8d3214480660249042456902e9738312)) (q (packedGroup 6 0x3cb53af0568565223cf021a88e8e2238e6d4ead32a71a537312892594dad25a38c532b38e8d3e39052fb64699326488a3e644454f366854d284c87628480194aec4eaa5a525b37e801a0b24c2b30a9cd948bd22e1468516775522f770852e7ea51cb472a06214b9de5472c51a1459df546addc67e9851e7f651872f88dea35d50f7010802607350e72a39031421ccd23ae80561ac8e6d376cdda86e4a1329b8a1141fc15a124430f0c382fe5974457a3f8455324cb76324504343ba18940fc97e37a4c933078c912b6cc1e2b6503b0dd83e62c487790b9c2e61075033a968d8940bcfa6a968ae93fcc04200981bd3edcfb67f34feb98785653f2cd1aa5b4fc3193825208e9f493ede0061679f953ebe22a88588fe8884f671c3ab6137fcdfe3afa6e1304cc12b5d4f5f10487dd394cf8a3948f5e22f8f65394ce523e2e1be99486d21b5a0a2a3aa1f13d9e11e1b8a0a13d7e1f21b9a11d394cdd254fa4aa00986ed374c0a2b148caa1364d27513a17e1eaa175340cc1e92849ab0dc89a9298c6a239b47438e485228ab458749885861d049db2e08a610abcbe62f181b2296820627680920ab4c93acaa551322e392217a3f52f2c15e1f34aef09596d92a8cc1eb3449333a091f9221c386212a9011cccb662b4a67aa0e471321193291bbc702aba468733d8076221468318c82c6811823a869463318c82420949de118cde1a08fa03518be1a678a82467de460b3dc8e163d946071a98e6d175cc1a65e45772f88bc2aec4547007a88914fc1b627844f7008a77112fd1360ee86cd12bc02604c449745791c1122c4661ce43430db846611441eb0bf922d066c386080845d064c06247541872aaa4f5052ccfa83a8db5042ccfaaf2918502dc78a0f94017005864e05c85e202d40bf24da821005c5a22ee8bda0058f321c39d3d005cbba2f6abda02f810a0058bba1938bda2a78f3239c87026da9d4674d9cfa10884965b392ba38d929a97d8a225b48e522fdaa3d042c18605c831e005814a04281ea10883422a796ce26b8882764894e5b0414b69a856a02381722ee8bd60c789e600580be5b184226e39b866de9b4e33d814a01d91a246aa5563ef888623b848a54d819209d81466bc418705c8bba2f5831e27980160619a4269d9a9210889ae5b1418705c831e06181ea066834375e8e1e762419b05c831e07a89ae7648e1e76a418716881722ee8bd60c789e600580be5b184226e39b860619b7a33d8149061c2463e8908502dc01616883d9005c5a202d8516142864e05c8bd62a78bba0059b560669a4a710abae2799c3226b85e2a15401716880b6146851602f801601984a205c8aa22aa83126da9d4674f9a6674d806e108808e69a831e7498cf605291aa1558fbe015a5c20329b2102dc5a20d080b605c8bd62a78bba061a8de961831e2789c7a24d852e694418702d9c820d09b5a01b80be72181721b28bd62ee9c762798cf626b814a46891aa9558fe63ef899a72384221c0a5c206796ea7189b0609184c28a89a520619ba50d0c0b66d6806e02f9c861b28a9e701859a149852271e9a52aeb9c7634184be4108fa2720814b36389ae36d40b702d814a02f801601986ca16883423288d4a10884ae01b8bda2c7853e1838f721518b221848bde183845e2a98aaa1499b36758a5c213d8fba733a54202484be3419d7d14fc53e708875a151c85e70a453f1499d361d6885e75844af12b85261489a8912bda4a14b9c390d0c0b61688bde05c814a02f8016019864e2f68b1e2c886121838f72117834214180d212b85e210884f75b796fa20b968912bdc2a1489a6d0d0cb2200580661848bde183845e02f8b1e2f68f7205c80b6052864e17883421c6869216884225b896fa5a2882a746434305c864e178878a1688422ada40b7005806605284a202d926e1c38d1a1519a662a88aaa023979502dcbda2ee852e3cc8422168806e05c87021c39cfa74d84960b386120c79b22749814602da5c221a8f890c7cbd62a78bbaa37a58624c89e1052c6ca00580660528bda2eeabda6da414b2a7831e6d5859a14985226e09a42184abae6bc9b7a051823234184be40f8fbe042819102fc016019814a02f9b560d0850a14f4343052831e02f9b5616684f66bc86ca12b903241f834114fc6166d644f7005862201940bf005806618880bd066c50a18140bf005806610880be066814a00580661b2814608c86167018aee720419b1859b0502fc14a0c785a200580661288da202f850a1b284ae40c907e0d0885e06640bf1689afe9708fba97280be70e844b146ac4102fcbda2ee80be3cc434308c8661066c61e6ca414b0058066187801601984a2368819a1888616052885e71b414b168885e6ca9d62052851ab45ac41066caa62a88d3e3448cd9052db7269e9b29042db8626b9b7902fcaa62a8a98101ccaea0f64017066801602f807204286f23849c51042ce12755407301c819a02f8e1276a407301c857605286ca33e810a12f431f01c806e6d5419b) (packedGroup 6 0x68058a754aa8c65f598a660e46f713e86161bd581b1fc981a68054530fd9451629d1e651498a31fc9801514ceae0d687fa91a8816514585fa6287fe3e4581ba62981960ec7f2597581b1ff9939226c38606682024e3889a79657d71fc99a159bc7fe27b555f2628dad51ec52e9ee54773ae87794c3d55e92852d7acc85d10c3e952a209ac104bc30e7d6812e78251e70fd83fa60050a705f90a50a4c2a60a4a015281c2ee9314747295a49e892918505ec1ea05e966e28187463b0930a4b59475281d786204898e48790da281950eb4f96cd281d1e65a9947a28151e75e18ea620491e6075930e543a5dea3d97754c3ca061d197861fa97121e28ea647981d64b783764c2930e19b88f65dd8a325d68126528938ea77832e0c8a8d1281d786204874631195ca2d78a065a9838630884ea3a9a8ca1fb8eda28896f239c8f322f88bea97881b6121a89d51dc7ea5c447471d1a80e5cb94765a947475cb874657297863bca4fa486a636409a63e5a9947a543ac1e28eac325dd547b4c2930e1c1474751e96a61d1a80e5e147470d68b5e2028ef293e8eb254d921299ea6860e8874614596cd59bc7f205e54af156a74d52aead2a3f8459513c1d67964ed32ff989e59f417b05e81ea513974652a972e0dda7865e1930a4c38c223b4971259b881e52b566f2d684ea51c54ab5f5950e51d96a60db883e104845e088977628eac1e459917a52a8b5a59b5477a8294755f5c22ab3e83fe5a957c31189f2151cd39aa5a417b05e81ea5f099a2a31944e05e81ea5f099a2520947e2ff9a065f598021c1950e51c87fe640866a6069892197aae28e38a76677581b1e287fa65954732928a3a51c99dd5f5cbfe0fd881e98191c2457901a9fe8dc6075a8f667d9976543866e078a6b95f0d7c268191c2457a51a91da80e60057c33ac881a3088b5a47084ea3b6915e39ca5ba686a4f951cd7ba67d47072a0a7c905ed44e1c194725e584b65e5abbeb3e950e8e681d65ec817a28e87fa66157b3a6282555e5d5f6587979551cc70651c57971ff97c151cd47207a576b06ea9ad51ccc2254aa4a239c9472565e98a59054735fa982e490c81a13a8b5aa5c470707a870610a8c46490847e590883219aaab69c5868e6cb86aeae1524341196413b4cf0220c869244e87d215892411c1c1ea5138bfe3b494726b3953e638884210a8c46411ad9e1a3950e11f87069759d3256554736b394713b4e7466b399d2470aa4213a915e406a48237181d62d68c22a3da4a26718e729ce8ed25438d6619b96772a08e35287ca1e00655973c398a263fa929551ed0e336544f311944e551974660f959559bc6daa5a55975728c4611e96a6b5980965e1950e20e8dc62eaaded551d44e07a954656587fa659872e58691c2459917a520947e2d78c46308884a59a8bea8788c2258cd8d6681561b470915e9468c4611e98029d883560fd8096681950e3bda962b5755975138c4660f944e59b9546513a786565a76257dc7fa5f5559760b9e6a663555f94485d1551d44e5979447511961e1ff9619550c1a69ea54c796ea71e0d68eb2529e4fa206873e3b9a66d519c9ca178544f07a944e51994c652955372068b5e46d54c751994c666895362ae99d154dcaca459917a54d553f1ff98e954dcc229288e723a9a46d531caca30894c6b4d9a063bdab263cc54e7a62993d474ceea145a55e47454c7308ab26928546731195ca591965e2ffaa62314916645e86daa5c544f07a944e51994a7529974552bd6a61fda98a5bc54a75cb94a652ad52a5e154a73088eb2206a4a239c949f13aa46d51ecfe251dcaba5e154675138aca459a67a51c951a519996551cc7fa65354672b2916699e915e946951a91d97d61ffa98a633544f57294471fe9631405cb5e93e90160d69212486a67a98d83a20948c5946dd0162188b9246d41eb5da87f267a81ea60687fea62992507ac1ea5da49db04989d907ad44668881ea6898bfe2b8a7d267a881e51399ba1fe997e58798a679e9925513d44668881eaa829a2507ac1eaa3199b907ad44e54383fe6888eae2058366b2296765da83f6aa581ea514c7f2b63544f5139a2220583663ab8b5a9309da23dd8df6b30864e38c8e3a2fc8d66288a941513c8160d9976aa568eae37c8d6e687992a6834a070e38a06759809654354474a799ea1fc9769405d01693e51335119131512c09aa48544737e820629b8a1661391da2ef8be2237ac9e3cc513344c8a6e511829ea87544729b94460a4aa1d511c20629b9a31508ca3eae9541320f9411505c9a649c541337eab09257cb5e257513337e820629b8a164768be644c540743dab514fecbc61f853f32dd83c294f538b2dd8a9e93793894face5a3b253e332a992d4f7cc22362a996342aadd4f4c01e00c81cd4f3cb0e2c48d614f2cf021f84a1321e8a114f1d25a18e4a0f21d887a28380194f0d3c24f18572169a2714f1e292163a2614f0c59616ca0654eed3ba7f285a67fe53bb16e85a28e553b30568da6)))) (q (q (q (packedGroup 6 0x9c791f693ea35283f8ede3bb8d2a14688f22e653f72d383024fd58c7a398959599c30252cda862bfaca1122d93a59942ff0bfa7b64a794b2122ac8a51154b352c848a20783f61fe929e0bfa7b644087f2303995e3e0a6f6b46995aa539961122c7fa4a782fe9ed8c0e1fc848952cc2fe9ed87fa4a787f2503996d122d7d23e08489449c36e21294a9440cb6eb64502335d9c99391c35a660433b1fc99590bfd98e44994b2391833a0bf929e511433b2db8c0e3e091029bd83390bfd98e2db8c0e3e094b2440a6f613d929e1e798c6a7f87f265799da0bf80f640858c7a7f98cd449d29e2db8c0e3e0998e52c91029bd91266319445449cb6e3038f82440a6f644998c73a6a63a892a5b5449d29e2db8c0e3e0998e52c91029bd84f64495277a239275449c7927ff817e1fc98c513dcb6e303a4de07084f6449482f20ba979674cd3637548e328388e165fcf129f25413069997d293c222504406b01a8a4d634c26ea4c53032c893013c4c8766344dd31bf8dd11a1c9ae1a14a633c48a61066c84a06652933019291087cb7608759c7027a6c5670c35ab364dcb2daa6d531dcbfa31d41e70798dc94f6ede64f648673bd8865536cb2e5364ed73dda9d933bc5aa3b541e319c81e12bccceeafd482b20a8af166ec4a29ff4fb3a808fb208e9ae926fe5f626f593baaa99e53c5d25a63699390b2cf160b2ad7102dc37602d57af1ff97ad61cc3669a2a4753adceb69fa560b5828009208cec2208433b3038b6e3a6987296d833a0ca8cb23c88bea22159a30c99c7d663cf829da59870cc837621294aa0db83320c983bab1184faab2597b29d997aab5597f2a0a569502cc3a3b1940945aca2a45aa8d565ec986ac1889229d832642258d332b8cce6344f6b2158df60808f6965dc87621e8a1d1f9cf021f959673bd8c1e2a8a76e991594f35d929964fc552520593b4969f2564cc276abf83320f9453f2a0853d539c552539421f0cc821d64bc84e3b8aafa379592b1fc9591620ca66088a9baa0142f3a7482f11f9c41220f87e554de7b659e47e71f9a901474ca2a45aaab92b2ce2262042f32b2916699e915e96ea71e2d78eb2206835a54daac283fa4fa757873e0e882f247459272a39995648c462a09516b45a8c55646c0aa25a463712784a218d591319a884a0e19916644845eb04a90208884c25da816a174591321283861e29916b049911645c84aa188bc61108f3219186423a5a915644cbeea408f1e598590339ca6a163fc1faabf9e42130916d63ac81a20797ed635c81a20499a5634d25a21ea9c600658cf1fc9655631c7fa65758031fc980162de98a63458af1fc996d629c55213085d1620ce067c647d73ac87d5617c1b6a3c583b1fc980960bc7f266a567b1fc9679606cee69ab58031fe9945597c7f2599506359790615e5c36e5e557d7602a47666a5797212877a1e0869613eac45598c32e598567f1fe97d959ec7fa65b566b1fc9a09598c4c21ca50635a095ee418964d597d65e675910a5fc565f98b9832adf97f1114c3861145647206a4b6a305633104883e92b562b088ab9d586d9f270f99e557dcc2a48355e7212966955bceb230ba4620d9a515559c41220f9599423e8623bd8ec273c8ee2581988237946f73bd83761e28ec273c884e3b8960642386f61e05553020814954fcab226f551ba02a681539eddaa9254df9329c3d4cccc064cc9a824a454d764186bd3dbcef63dc4f6b3db8f6a2cea999531e14686a851e78654a7174944a1765483174acb2176547f1fc87fa5f44de7380801a37954471fc87fa55b50630fd90614f7cbde11352071fc87fa58a51e7537a4765354fab0818fa9418c816a64500b1fc98053e4c7f25984a7f1fc963d0d0cf0eb5597c5096c7f2578417b1228bc60d0413f71aa4a104bc17a04bad5a3dfa84aa698df2215a7b204f8bc22fa8b122ce90629ba845e440950e07581ea05f983a1fc99f6668825a677412f05e8a7e04b8f921fc9a064a781793e4c17a35b929e1fc98024798b9e677412f05e812e29fc7f24a7965d04bc17a63e985e04b84971fc9a0504bc17a63e950e35b9b623e087f251f948267780f640297d61ff8f9229f849607a8346659817e04b500b03d8ea6206920670095662318d66193a9be67d4ed338d8c6a38c449719a884a0e18c36a18929a6c4a9f62f684521258d7529fc66a35b8a7e4ca93de3904c4b19a9009125dd224ca8c62a96425baa49552096417b125817a60691c2457a71e96e8c4a59f8ed23a9965e20f8412566966a0d494a65914c4b05e849660691c24578c4a20f841259a944653187fe5395447a62953d312c17a125981a470916699e8c4a5f587f25468f526814c4b05e849660691c2459917aa98884a59a8bc62fa87f258c4497a03817b629817a12595e660a95f65faad4260b44979d18c4a91d9452946849659e4c4b591a692673417b11e98a61fc872e5869796025950e511835662b817a2ff8a46312ad6662d58af68da60262c561b597961a) (packedGroup 6 0xa5a88063598d7a39c866a656a6a25ee845e65881d628e90a6280995e365cdc666b4d3726e878aa5a964226ace7226a9662a3f4b8b4929246463957d125e5f67b941f3098825a1ff817e07c897612d884a1e2aafa26e94ba0db87f291e958e524989626a849619781d6088a8fe67e8fd62e299e129fd50e19798b125dc17e25d87b907cc7fe3a9836e05f8a7e11881f2b3e9922080840a1fc87ba91ea6a2524948a9ed866639ca72668098960aa8c0606daca267b82ee72290fe6784c9f3baa5f529fc17e5ec98d61fc87ba56399a69ed9a026258b4e05f948e5218ea6197ad3e3cda4fe43299ee39ca5ba5ac8ee6a0c49bb0c8869643e42631ff8261125c78a212836e0cb83225e59126a3fac462cc83b656d426309689baa0397b212594ba64a97b2125884a470917658591662b4836e327878aabe82561fc949a626865e26a822208699fe098832e29f49ab0db884a1e2aafaa188c42713845e2f78bea9a89b123a5925a6444263526836e28ea6da67989aa93580ee048944e0984c9f5ec9679125e80e5ec91c2459917a2d6990a125992a648a6a239ca97260b449747091629329536125a6fe62b982e470916645e8b5a0db87f2a5c949a5258e7232782ee0cb832234da9020fc8bea4f596b26084d3747087f245d90da201ad3e6264c9f470916645e8b5aa5c8e721fc91764368bfe0db989a197ad3ea3e8806679866a5ee99fe28ea6a211781d6ad08fda108982229da0dd26ee80e26e4a9752b9c6929fc322b114a4f05f87b926ec9ba05f966926ec9baad6825526ec17ea62994125dc17e1fe98b50c5c07e0c543630728c1a9e042d329b8a4d096c7fe0958976096817e0d88bfe470989e45d90da0b4847a578809620789ba53842d30b489760d8825a2ff989e49f928605f866a5798bc62fa8a7eb019206a188f326458e964964a7f0b4817e25d83620968bfe62795e62f983f22f1884a19a83864709162457912249f928612194e26a69c4e52a965a0758a3a2808a7e3cf89f6b44965606e89e602a85e129fd1c245d90da0968bfe62789bbb4f95fd0b4c362470916645e9162445915e96ea71e25d825a2ff989e49e92822d68ea615a963e206a4faa5c984a45f87fa8d48ba63b98eee3ba8e721938d663398dc697d8d2a4538c9e5ac8e3641e8f966338a220b489ba1468f850d8c36225dc25a15a817ea62847a25d8b5a470915e459a5ba45e8a9629f8096499926a577881a93ea7ba8d48eea97d879a87a4a9725d91c2459917a2d685520968ea620cab0e4e68ed929fc976470915e9468b5a05fa98a11e825a4798a7e197879a19aa19929fd5d670495f925dc17ea62825a57a8f0229f961e25d4a7f05f964a25d80c60bfdc9a04b425b09682fe5978362470915e946a476a318a7d0d8c17e3e442ff54a825a0bf91c2457a51a91d964e587aa190bfc17e54a9681096c2fe096a80e59742ffa62952a57b417f59b82fe0d8817eb22812e2a58b4e3a98f822a4867238e8e423718d6640691de9e74a974a782fe0d8817eb22812e2a583020d587f24fd835e4cc8ffa39c966e21fa4ca3ca985e35b96192a5d66e2a5836205fac8a3058f822a4acc24a686723c992a64a88efe4ea4a974a782fe0d8817eb22812e1fe8a961fca62e99a98ae9d099452a5c42ab56963923cce72aa2417f0bf88f2543836205f881e2d38f824a68f263b98e72a0c8a964844abf197817523cd29e1fc836205f881e10a84ee4a68ee6a0c921a48790264368436b4fac09031ca9a20783f61f58f9e9a5a7ce3658e5603144ef3e08a66099417f3b5817e4a7992905fc4eea13929e0d8842a0bf87f26818f8235b9c0a2d38f2609999e66088e722888a6605f888244799fd13bced64a784ee2d3982e0d8aa8a39cacf113bc2fe12543fb1fc97d10e2cea6a30835a3fd93329c7886aac888f10d8d29e13b8b7e0d8838a0bf8f8235bad929058a666288abe5fd980e0fe98112afc38a4a784ee2dfad923e094b69058a660bf98a22d88c061fc951e5fe97fe05f888240180fa5e644ef4a787f20e28f820bf812e2af95e10e2e7ee0e243fb0fe8ef257d898d0e2c38a1fc8f820bf812e2af8d6e4a796510e2c7f23e098fa0bf812e13b838a2afe7660d7438b35b8f820bf812e2d3929e53896560e2817e2908abe299965a9d9911d2afe43ea46a01513bc2fe70243631fc83623e08a929058b12a04836263e929e602448b1fc951d0d8ced60d8929e3e0a7a260e43634a782fe04b8f8235b8f267028e72608992a59783024048abe0fe914632684890d7cc0659941db3aba4fd05dc81e0fda5b2b4ca81a218835e0d88e7639f90ca433a5ba6bda482460a83234a81da05d8eee3e640c71f5882e34da97645e8ea62d38eda3b7956e39f851a21b80c6427905613b54b32a18955452edb60ae4f3705f881a3018b4e3a9a4fe940886239d90ca433a5ba460911693ea3522eb8ba697d953e3cd48f30c08c0652c87f22d38ea62069646a30835a6708ff6326914a4cc9212)) (q (packedGroup 6 0x1a38e8e49641db19a80c6154961e15a825a63880b2470916645e91624459182457a5ba9c78bfe2d681f205fa7b654aaac69c58172076830a0d084260fc8bae4f2a8321bc86fe0ce97f10d0d61e19aaac605ca71654a855215a8b5a0bb8342a5c833a39c86731bc854f9a893c90d0cb5a4d393465f997f25faa8328d4917ea5a8e762ac8ba626f433b19aa716131849aab1809a154a97239ca4a21c88bbe19d86a2a9d8736496801a138ac750c2c09a1e8847e95f81c24f281521bc86ee80fa1ea85ea1f233c979ea8a41db308868e51c8e72a5c97f1031c7f207687fa0c280c602c985a1ff98c24709176436915e19aa8c665b881e406917eb4f8dc63598d7a511a7960ce41db076830b03188325908552079866a52042fb39c81e79a8a4b1031c0b2470915e94680c6079a47660041e703181db07c947d031c7a202c91c245d90da459917a457a5ba9c78b5a07c878e0318ea61fe87fe07683f6704881e69f901a61593fe50098beb4f8eea218956a3b7864e025852e97daac60a19ee5076cea65f397924cf933aa5a8ede206a4fa8ff8861031c0b2470915e94680c691d87fa54a9955031c1f21fe952a5f740b31ff825609681da9ed87f20d080b23a9817e079948a521948e6259a0230180c62af99a656386720dd878aa1880960be8e72598a6a23c9ac120c28e0649684c617486162ba430b1fc817e5229492abf878a0dd867268081e248f99ee0c2854e0ed87764e38a8e1eede4298c47772d388f267894de478454f68094a267888b226aa0f10c2ce721e283760bb84222ac94a21ca872222c876a75c9fed0becb4e3a9aca2a5a82ee47894a293299e226a8ab5079c7fe09581da587834202c8776025825a07698e21ff82569ed881e0fd8ea605f8552199904615394625169456517987e67399be2d385d281b98a6a378172068829642299b235e9c8a2208ede39c8e7639f9dd2477a4a20be830a406a4822ef81e6a9d99c9153c666154817e03187d620b94c252f854d1ddc7fe095825a076a7b602c8342587877605f9586515945e61f8abe673477705f80c629fa7cd153d8fe51041db02c834205f81761fe87fe1ee825619c81da098ca4e2f1a5f9076c17e65480c62938c1e662417705f87fa1ee957a619941e506865e05dad326628e7234040b305f81f24e0937a09697a202c82621e281da5ea9009076c17e549847e19787f2866980620c877502cc17e07c97a20d0825a63a97ee09887f21ff98065f1a7b660a81da601904660798e24e0937a63f86669ed982a1548f029c5a06e629a8de0689e4202c891e4de93829c9822a1538a2229b8a8e0a59826605890e0fb454f4e0937a4229816a3e8882477a34281da40296e854e8d446db81aa38a8e59ea686681020a5a38d076cb4e05f937e4dd95261978f3607686da607491f1bc870e9a887e1213c17e59f46f793e8c9e8d44343096817e0d087f21fe87fe2e28c4a3658ec22138f6e0958e02006891e56386f61ee491f213a50e154ad9e55eab0e1998096247930d365c7fe1fc817e0958d9654a958e30fc66630f8f7637da812a7d8e3a2c48b3a2c790e661a4d971ff817e09587fa1ee9952b678eae205867661c4c4b2e287fe1fe87f20d0825a05f94ca53395a66829992b4999423c08b4e5ea8552675aa32b39a47661c901e19d917a3ca87e12e2c1f205f98321fc952a601491f3bd8ee2380801a3b0837621388ce30f8a9e2dd996669583260cc83ba0ed9932581878213ea5e6015889e79f992e0ac8e8a2474a4f64fa4a1247c91e97149ab21f88826a799ed23cd9e23f498950d0c1f2096817e08a847e0d088f226a87f291e9a0a9ed8ef66808b4e29399a60dd878a59c4a4f3aba476407917a37d8f7631249ab0d081f205f900923cca4e0d0c1f205f822a11f825a26a98e20d083761e28692943883234b877a5338f02b4093d90d0c25a26a86ca0d087fe54a8f0205f99d6a8cace6b49994261c8b4e15486761f888f29a8434326a8f0207c817e4de938260c8dfe1ff97c60d0ad461548be6280d51a92849ab05f952a4a3426305f967e07cc25a09881f239586ca28095964709176436916645e915e96ea71e2ff989e2d689aa2e28d9655f4b8b3a9881a93ea9723b788628d48eee3ba8e723398d2a9a8992254b851a2e249ab3958a0256591c2459917a2ff989e2d6884a52e878a26eaafa49387fea5a89aa5534f2b640a971395cb5a5658a02470916645e9446365d92234dd2b29a84a03395a7b61ff9596470916645e8b5a0db82563ca8a02212878aabe8f1234d4a034709176436916645e915e2ff989e2d68ea661bad3e1978edea5a88063598d7a39c866a665a6a25ee845e66781d628e90a62808d966664f2b4709176436916645e9162445915e96e8bfe6278b5a3a9881a93ea9723b7a352b4f8ba63b98eee3ba8e7234a93a24e998925aca5f62e6988a2929bc9395c7fe1fe95962ff989e0db98c298691c245d90da459917a4578bfe6278b5a3a9ad3e1978ede) (packedGroup 5 0x94781e62c592525f541f33ab80b20e3817e07c9a0a1fe881a0e2996a670812e484a4fa096cee672641f302c94520e3817e3c0a98a60c87fa0e282fe5f641db3bd80b20e38f763c99392031ce720d7812d02cc7fe09580b21098c3e03140b31fc81f205f847e10980c609680b20dd878ab7840b310c80b2470915e946a47610981da0319176436986e50c943a55fad3e201886510cc1f2076951e5e6842602c91c245d90da9b4ad3d109d642031856a02c84262d687f20fd825a9ed81da4709176436916645e9162445915e19a8432106989a4e893a6624886269f901aa5a917e39f8ee63bb8eea3718e723598d2a5aca52a97d8e3662290822888f8631d443309680c607c80b2470915e45d90da0768426946a4761fc866a10c878a15a83f605f84362079a7e406917eb4f88623ba8dc63598d7a14b8e361b680962a382a251a946e12546db11f924a49197bd10dc25a03181f202c91c2457917643681da109a51a91d8b5a1fc866a10c878a0dda7b6459917a458918205f9496526843602586f6a00a95a07588061dd817206d8286af9885e0bb86da528a9191dde86219a85e217684c615693726368cd91bdd49a525878a2bfa8763b78e7235ea6a259899e6b04877510dc47e10d959110ce15261b99aab4f901a45f957e3718d6635e992638d442707680b22ff81f20d087fe09580c607680b2470916645e8bfe2d681f2096817e19a84261e284323a9989ea5a8ede4d6936239c8d7a9a896625fdac121bd87774e38a8e04987b91bdc47e5478437197a19910cc1da07c9839109c0b21ff81da4709176436916645e915e96e8b5a07c825a854885ab4f88621fc951e5f8935e4d5980aa3ea7ba51e86f65fd81267bf43435e9989e5e6433b37f8f021548a010c2e6a239c8309076c25a031833a1e2837607688061a4877a3a880b2470916645e8b5a3b68e729a3a4a10cec33a07680b2470915e946834291d881e54a87fe63c43430ce81da0d0881a54a81f21ff97c90cec1da20180c619a83390d0c1f25eb41db07696410c2e972a5a97f1076c0c6154825a63880b24709162460915e94681f205f866a07683f610c84360d481d69edaac69c58172026849a131abe60bb830a025904628481a20a58286a379e42422833a0d0863e73f8dee378925a2cc9c6a29843436f7862a3628e350ceda3a079430b19aa716ab1809a154856a11f833aa1e868e0c2433b19aa716131849aab1809a15483ee0f88b828308132070ac7a))) (q (q (packedGroup 4 0x96c1761fe91c2459917a03181da02c8b6a5f783faa5a88320be417705f80b20e380c611e87fa5f69992025817507cce929db40c707680b20e3817e5798bea07ca6a272680c507cc17e07680b20e395e62da81f2470916645e8d3605f81da02c838e60fa91e59e41f315a8975076c7f207c825a54a87fa07699450bcc0b20e38e723a6868a04b425b07c80b23ab835a09691c2a7491669b499c1096c0b251481f205f825aa039805096cef605f8552210a98aac387deb7993822f9833a21341f302c8b6a0e3817e07c82f22ff91c24579162459a5ba932917a0bf99aa50b94363a9ad66a5aa2ee5f88e721fe99469a8825a04ba9e20c092920d4895e241838a566425b02c91c2459917a2daa96a39c915e96e838e05f8c1e0c2959a201825aa0c430b02c8b160d48a0699142ff470916645e9162932915e96e8bfe02c8b6a0e3817ea6282feb7a812ea78910a0c0835e418a6b24a48afe4d1934e0c2895e241a4b20e2c8066129d5ea0c852e34a8eee2e642ff02c87fa5f3a76265542f302c8b6a0e3817e67599a6a6297ee63a83f69898ba22e7a9aa654812e4c499b107cc0b20e3817e3ab835a07c91c2ab6a9d2a7882f2457916639c812e94699c23078806) (packedGroup 3 0x1fc82fa0768ef63b88e02371817609682f25ac961e2ff80c602c838e5fe97fe726916a04b8afaa7842fb1fc8176076961e09691c2459a67a45e91629328bfe03180b20e3935a4d8980a3a9a2ee35983423ff97f60be812e0c09292257a9e621f80eea9f84890bec17609682f2076827e2a78c1e0c2889e2dc9612408425b076a8c602c825a05d81da587817e0e380c611eacba02c83560fd817e02587f242fad2e563425b05d81da587817e031900905dc176a3181d905dc1761fe81da02c8b6a0e3825a9d88356442a692a0098ae50a942604b880607590523c0866a42e8f15)) (q (packedGroup 1 0x11e817609691c20bc916699e961e0bea7621fc8356442a692450809640d812e20182ee307830a1338ada99188722c488ce878988656442fb) (packedGroup 0 0x2cc0b259040c702789d502cc0b20e3817e07680c6)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(4,7317582353594601511),(5,14524141822477),(6,105667),(22,274377791637752134505476),(25,55399466),(26,3912966614556169),(28,4185826496421120044),(44,29),(45,7612424369023112),(47,14596634151561),(49,7754883078363781),(64,3840672102620681),(65,20438913609),(66,1967304210646059541),(75,28494047261),(79,4223476801171450530),(82,1967304210646059524),(90,27702433451),(94,17622434922137),(97,28368791731),(99,496772189428932916024329),(100,2111208842106776073),(102,24603604113),(113,14041767813261),(120,8388476646269582),(121,32799028909),(122,28507678796),(123,3912966606691853),(124,4602484577851240098),(133,7296518382493316),(135,28642194053),(152,12875151270061),(153,17622439640208),(156,6238580965450381),(158,55397013),(164,9019384249229324),(171,3736204304238584453),(178,4367592540481353378),(180,27832172177),(185,12805889144458),(195,2290613477312314897),(196,28368530085),(197,2111524470803673109),(198,473012783063645893698564),(199,16040009747084),(211,34279866009),(216,4511425430014730381),(229,1551522721221557243621896),(231,9861875204631560),(235,4439367421650092697),(255,13033553424),(274,20217631886863),(276,13081304448666),(277,3501489495608206468),(285,8705958611858584),(299,13763663172230),(303,8597240910524981),(309,8600679573972140),(313,20493046666767),(314,50633425470),(315,30253333648),(316,1025597638926957038089),(317,2079102966554844799117),(335,15145852557969),(337,24199113351),(338,20562842248725),(339,32798237866),(349,17279380463821),(350,7984500742729),(353,384502664246287285276001184265),(373,8810758510844570),(385,8813030826404499),(386,17557085584561),(395,3753198353402339345),(396,6203463698522641),(397,25547589262),(412,8597862209639589),(414,5588619562386745881),(416,3753198699685679121),(417,22279759104525),(430,6556824359488132),(435,16791486146613),(443,32930351748),(449,7226149641728657),(452,34274632863),(460,14818128023269896),(464,4185826495331062281),(465,9024475680310434),(496,4006951489216804523),(497,7225763712521),(505,6838640107398276),(520,34279878303),(522,55867897375),(523,17060088863),(532,17555458440846),(545,3501243204868056196),(546,22280832846357),(547,16723979094164),(550,1894419000505125125777),(554,14539608926469646),(562,16797136153241),(568,4294759441364491396),(573,54368913),(582,3027142627265470812689),(588,13041429012),(599,6678143838216),(612,32931924617),(620,9839924501009),(621,15833180736585),(622,12599999410835),(630,15970754441873),(635,59070508),(637,7516304312079519258),(642,5156593958729039374),(643,62496963),(647,16382399448718),(659,15143430873261),(660,27836912319),(666,30253334161),(677,1182855642399805139147426),(680,30792592020),(689,14665219648140),(690,9058420814060678),(693,2254473452429122806916),(694,32805062804),(695,12806027040421),(696,22076023158815),(698,8175442374248489),(699,24204306476),(700,7225218976271),(704,1018473647945519507741355025),(706,8389716693832866),(746,7572182285841),(754,2309849960703174191757),(770,16028715757630),(772,15489853374617),(778,14680278366460442),(791,8175442374234153),(798,4186670920545378345),(799,1700276840812974985767),(802,15968468295784),(804,14661452909209),(805,24739135533),(818,10281332988987908),(827,3842323395142157),(831,8049453185045),(832,64072379),(841,13080635981883),(843,12875286276743),(845,50506563160),(858,14592735267477),(860,50530136119),(873,17273598334602),(879,11442424793552939),(882,3816035923155428339225),(883,24875453077),(884,25011505813),(886,9019316205862953),(887,34287228074),(889,17556010027170),(892,66962127),(895,66965179),(913,22067288763929),(914,12186470390404),(916,12806566002741),(941,34426713331),(948,16386433048737),(949,130785),(962,37595394580),(964,51201183),(965,1144919119170073717195918),(980,24275035383833),(983,17205419660447),(985,32931928229),(986,34426666641),(987,34290130110),(994,24742805557),(995,66952849),(999,17060095007),(1002,14252498304657),(1003,8177094324443209),(1004,6203463699599377),(1005,3428939455090153996),(1008,7328126363509257),(1009,11757019067589134),(1010,16860476164749),(1011,2051487104609277521030),(1015,4581719949902632988),(1016,8740407098905),(1018,4367730388392302763),(1020,23124058253),(1024,34267280017),(1029,2292127778224222737),(1030,55465270303),(1034,8671255282675350),(1035,1092918144646534040464425),(1036,4205392174315573398),(1038,3429222240861104264),(1039,31058927309),(1040,22858979882),(1042,10386271933336068),(1044,32670840503),(1055,3356741605426269316),(1057,2310247085608601717892),(1059,4600158144385330316),(1064,11547633910583816),(1069,162599),(1070,65653461),(1080,3418736004721193),(1083,22859012653),(1085,27425580685),(1088,59091661),(1100,54345361),(1101,16792295131189),(1102,15899345904790),(1106,503830906493042760398480014),(1109,12875151527065),(1119,17072964158),(1121,8846973406643362),(1122,40025486379),(1124,3912969836582952),(1129,8600133716494996),(1130,2142998696932736520716),(1131,27567690436),(1133,4475092871966256),(1138,4185190836398739982),(1140,3876959087794702),(1141,2111208842106776068),(1154,8988467476915362),(1160,27560069265),(1161,7261737586039324),(1162,7894381188948110),(1163,4185190698959786508),(1166,7590548155062054425),(1167,1125715986284700167117956),(1168,17076109879),(1173,105155),(1174,32543459490),(1176,21043878585877),(1179,125139),(1180,7331843144718860),(1181,2079102966554844799113),(1186,7588219999858734614),(1189,16380382239374),(1198,8742968275006),(1205,3681141655940962948),(1207,8740413666847),(1214,4042487292436193836),(1216,15835324567191),(1217,4295532332009987206),(1226,34420400304),(1229,2254039801739206746124),(1232,14592593963652),(1234,4457805617201508002),(1241,17620154783821),(1242,9023860566483106),(1243,23666956333),(1244,32543459499),(1249,28364589101),(1250,2309849960909332624013),(1253,14521590422153),(1255,34281462453),(1259,16105367230093),(1260,9022342549296781),(1262,24742271021),(1264,23666968621),(1265,4367519556498443426),(1266,25145463962),(1267,16386434642598),(1268,27425577607),(1270,4510438477393366148),(1271,14521326185614),(1272,63820488),(1273,22860077101),(1274,17487963212982),(1276,3970675989006332553),(1278,17209580414122),(1281,7473129860442765),(1282,8142461599575702),(1283,130773),(1284,29581714059),(1285,3753903690104480333),(1288,47270107721),(1298,31320001165),(1305,7367647746415268),(1309,8562883862291606),(1310,13235378614194697),(1312,16860477217450),(1319,4476539748252697),(1321,16035843496618),(1324,8178265250696388),(1325,34418799249),(1326,24603603601),(1329,4185544332631105577),(1333,4366182001142480526),(1334,2309813013807095421572),(1337,4295532332684239021),(1347,28491950096),(1352,17622439640729),(1360,3699788614818142854),(1361,1144975108060965418390690),(1364,1967304212929861669),(1367,17211874713258),(1369,15418303262870),(1373,28639834772),(1376,16792291452981),(1378,16655125669509),(1383,11016496290955),(1384,50499201589),(1389,6979101910438023),(1401,15417766392984),(1408,9024754719489166),(1410,4186670233074835497),(1416,6592073953781907),(1417,12117486886957),(1418,27832172185),(1420,33603541663),(1421,15902169204872),(1432,8597655512232581),(1437,16386427805841),(1498,14111832365701),(1509,1163494810061608396337796),(1517,8740416814139),(1520,12875145753233),(1542,55497784887),(1544,34144844876),(1553,54366865),(1565,31998188230),(1566,34279889606),(1568,17622441762463),(1575,17071126587),(1582,2995972839059985),(1585,1996002440403147368584),(1588,11841396611716),(1591,3736063566748918414),(1600,79477),(1603,7506939974070934),(1606,8177094996856965),(1607,34407012517),(1608,21381067409),(1613,8811378325157022),(1618,8701967509033095),(1619,15836140373154),(1629,62490254),(1630,3844293517493482116),(1631,14315436192401),(1633,1007656752155638403773077),(1640,14662395310739),(1645,6274522053375496),(1646,6837540732345988),(1649,31327619725),(1652,25166254480423),(1674,27418237485),(1683,2147132158630182426),(1703,27566103185),(1732,131227),(1748,17555458441375),(1780,4439155489703537726),(1794,59091149),(1807,23376050819604),(1809,47270107665),(1828,16866929125044),(1843,2236169731246202365060),(1864,4620216610044074658),(1916,47412212798),(1940,8530729728574626),(1950,42965948969),(1958,1921998196476869644842),(1986,8670293209736358),(1997,4619858152572342823),(2002,1921636923615767436297),(2009,22859028525),(2019,23665383469),(2085,7504533933577),(2096,26881365641),(2098,31333124745),(2099,17616119867445),(2107,9019316173556233),(2111,10915891057019926),(2112,15691842144905),(2132,17479759379519),(2144,12186470390409),(2147,6485353399865865),(2185,8669056259419814),(2197,188203),(2214,25917865087505),(2216,4973807084423358980),(2236,11016496293518),(2238,3753480931387678761),(2260,51304520766),(2309,34418831568),(2324,14038809517709),(2332,34426680991),(2341,27832172703),(2343,54368964),(2351,19662099984910),(2358,8742162967071),(2381,14389796225677),(2385,4439649723683007655),(2393,59064473),(2415,51726893),(2417,32805857988),(2423,6676408712721),(2431,8740413390353),(2435,4602484093718705294),(2473,3699789372880132742),(2477,896327513966534466572),(2479,17281662946454),(2480,6784960371680891400),(2482,19323208351257),(2489,8178677569393348),(2496,8174889515114504),(2506,17692232091788),(2509,47270105617),(2511,6784962295826240017),(2515,17211874712234),(2522,17622440950936),(2534,30120448089),(2539,17626470629017),(2545,9575656574951950),(2558,55465229838),(2565,38401752590),(2570,15414409110047),(2571,8175442373722153),(2584,63794869),(2586,17622442811593),(2590,32931924612),(2596,16797136145029),(2600,9432438199556618),(2603,16863704746637),(2606,92601915),(2610,17071120443),(2611,67218101),(2614,3752809667569668625),(2618,64309909),(2620,32802965644),(2631,66940575),(2633,31320001161),(2639,6669957606414),(2640,8122882373712),(2642,22860087341),(2645,28507685469),(2658,49109663),(2659,12803069782666),(2661,31333126341),(2663,1996002546301737705101),(2664,16796192172697),(2692,1102436772675853792136854),(2693,20438914697),(2701,9019315394779153),(2702,3176173268814012943),(2709,4439755276799274151),(2744,4475093413564969),(2745,2996171391300291593),(2752,25140739729),(2763,14940754747529),(2765,17058250265),(2777,4512232880379357354),(2781,30253596825),(2791,25140474510),(2794,8740413675070),(2810,595841864647958121852769412),(2812,16797136160921),(2817,24603868817),(2829,12733407892100),(2833,1792762621681474276484),(2840,3826240002807052301),(2858,4185192351448453670),(2859,16654587995195),(2861,850138490570293909512),(2869,3320853204712837640),(2875,16386834666666),(2877,22013334280209),(2878,25140474513),(2887,11270835875626513),(2888,21311373730838),(2898,1466242882024596745776662),(2899,15146256009371),(2906,12804922038300),(2910,7332601490134671)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x3308cba3289259000c5e25208bd20dd8ec613f87864428cc20568cbe0158b2632e8ca2186925a56d81162c98cc232f805656d93f20f289966e89bf26fe9baa0009bb912bcec60dd84ae481c4fe1df44af13f92063b18cc232f8cba32d83762dda7b61e0923e79494a61ef88be12b83e60a1a73148fcec60bf8b26abd522f4968d61481cc1e9ed912a17842ff02b8a9e2dd83765848ec62cf88e63e9aa5a3308cbe9ed8c1e0bf85e2174815a01599a20c988a206d813246c91e798680b21fa96bd0bfe7b6307912907cc1f208c82427fc41f381e824e7d140af02b8c1e2ddab2a937866a17840af30780ae087a7b607c8f823dd91e602c87f648141f33078b76acaa4de00881f227ba78e0bf8f2d07cc02a00b821e0cc900e07c8c1e02b8b76aca80269eda78e92a922d07ccef607c522f83380b248151e709583da5bd96ea5be91e65b952075ad97165c6970a5c191e72fe91e328faae1476ec0e02d51d3163a05546ad1aa16c85ae7e051ab7d785ba84c5043589857241051a3468859616ca1ad468e116169a131463c5ba8f751837da85967d7516b866852e78841d37e381d24f0503740d89612b5e8922b5515b17c85ee65d514f306abf1440d10270251472f68bcea968d75450c0b2541512b2dda52eacaaaeaafc51273b992992e4cea62d6a9422e48ea9447d13694e9581442c3260ba50ff1ca82de1c750e72feaa3d257c30625750cf2fe97b542fcde63dc46bb2d88ea91adc6b61ae50a78d3a3e541eca3a5d94c7731d907a783852e84b4fe33f896d1427c70a4694b03824851a82b42fb4278b0283b82f9422d08a5b4509f2c09e621429e892c0dec283ba295077c1de2c0509300d86bd3f8d6d656a96863f896b9422d6d662396b9421c51a784507b31d85261489e2d12bc8be92a84ae0f9479717885da131879512bc03612b506313184c24968cda36f855a4f185da13ea7191bdccae1bd483720dade5370cdc226e836e2128fda3e6ac462cc811656d50572a3997d2a5cebe3bda5225ac8f562a54ecf1298ecd412d2d6178504708198dd175ca9e17550370a8895540ac79a1c8502396285e1405c69a51d4e7f2918e7d161d09297285853e4d47a6e6474723d8f91107c156107425b49582591b7c74694843172069015062c6de0c5405f0178189407c0b2319501319aaac5402c66a9c54c7f1938c7d401c0b258b438b09a8389324e7b63244f172cb93013c4ccd63c4463718d8f153fec3366614fdb1e2979536fd97648f47474958745226c84a22645931648dbd3f5cbfa4744fd333390853f3d22e46a47073c48705394c6ca39444f314384f131fc4e231f4f9b088801aa3f4f973598d613e4cc22a3d8a56927a2a655c4f872d18b5e5724dc32e08dc12b8c81e2b84f4302c97313cdc0b25ab45b702c974d16ac5aa16d4b9702c96a92b8d0ca2b8a51a96e8b962e49af93cac2225424eef838a3b62aca3d93bacab28684ec3128a9ca7964e7f2fe81829ad4e7710aa829395c85638082225804dff380ace9210c842ac64dc31e283760cb81220f940f303c83f603e95bd2ebe39a5354b4b2d28bad36ec1827774d9719798ed03cc38e03c83f530ccc320d98eae945a63d2c0c8c62d88c320d98eae2c0912916dc5b68a04d8b0c89d4135fc0b24bf4d3302c96a534ac0b25a54d0702c94fd332c0b253a4c9f02c9699321c0b25404c77786a1aa14aa115312cd66b584457ab4845530fcdfe21094e5301ceae4fb4bff02c881e20696912ebcc02b2d4ba3786a1a2241a1a92e7c2420939db92e6c24a7d04b8b788a18e8794b2b54c984e54e4abf23b8d8910cc76210c432b0ca84cd2adc0b24c5441f3fc841d29fc08e13640d703589550dec37a8bc4a6300ca9d51adc0261ad4a1f2c883e51dde87a02a870ea3a8775284e25673941bf007803206f4a0736e8c863704a032ce994926fc286aaf49ab05685c6a73499b033a53125dc56a06f494b2f1ad4d24ae556266491f94b8e9aa37490f2f0a89523ccbc6a4448cf2f8a5e121fc36e117487b271a5f1219c47ea5246f7333887a37986f5213cefaa889195063c9062bc4147051822e06347ff57480f65d843ab0f383aa2cf47fb1bc8e6d1fcc0320088135167c49a16747d7310abe91eee7e2117419f0238b29065e4e21df400706580060674777ae195761e7442703480860a384251bdc87628746db23b88b51a2cd06020850e02e8902412a59d167cd1a49643fbb1e83f9000c50a1678cfa916919a468a5ce950a59e0008cc9125c3c2ae0448b0f2848510dd6ea28a96ed10cc7662cf4427b0d813224a894a3f343fb021828e754401334c8d7e456801101dc07616a89ae1a1a55a067418f33889ae06343f753b95aa03d96c1062c14608b81890e2c086afb435f715974e206971d0d0ea760828dfa4768bbe2c3a7890ced69e5a688825a9430b5dc88825d8430315aa4a23cc8da64f042ff36993e50bec51689742f33b19029096c21e65e41db199826105fce723d041778a6ad7d) (packedGroup 6 0x13aa8365ed917ea5a95ae4848bf6339835a99ea6860e8873e064839902ec06202e95ae0f6968a15d96fa1fa91fe5b68bf69ed8b2515dc0ae3e38aba10d43db52e80ad02ec0622888c4602b838e39d968a2d680ae4b392c6a4796fa13aa8365eda49245fa96a4858bf22e38bfa2fd864e3598e7244b96ea2c996769828f3237196e615d89fa46196ed018cc4602b83da5be85d60e38b5e316915e458916645da71e45ea67a4368e765a288621c496e2018a91e5b740639c78b5e30980ae08a92ca4b0835a3c28eae6eca5a63019b9a3e4873e33980ba01887b61ec91d62a68bf63728bb25b982f625ba64e25e96ed1c4d78e1c496de19d835ab4845d70f696fa56b85d65a280ae08a83fe20345d740080ad0f6c0ae3ce83da175968a1f9834e56b47e72d78c5a457916645da71e96ea67a43687e63d28f4e3bc8eb25b884b65b747e702b86ca1b796de965a8365b846df2d7835a83fa7d621883a220090b6b3745d731180ae39d83da4b796e202b92ce4b1a7b62c98bf62d1a9b65ea96dd0f6cea65b68b5a316916645ea8caa5aa7525b88e723408b250d3c4623f740af27b96f60f685d60d396de11f80ae2c98bf6208abbe5be989e5b8434f27b834e11f85d50d3c5d627b96f602b8b262fd834e5be91ea5b883da58a84850d3c9ee17583da0d38485175c5d61b796fa0f687e639596891f9c6de5be85d60f687e621096e11f9c5d653c89ee5bd9bfe1f996de1b796fa2d683da98f8c3294688c2457987aa4296e91f9c6de5be85d637f83d91b7c9ee5bd94f21b7968a2078ae2b3d46df17589ee5bd83da4b187e65b79f225b8989e2fe86de5ba47e717589ee5bd8b5a0f694f20889c725b8a7d6209921a98da90a883a7365ba8a525b945d727b96f653c85d65ba8a462d6ab4645d90da3dd96faa3296e21f9ad1e5a247e792583d9175c7460f6c9ee5bb94f25bd8a3a175968a1f996fab07915e9c7912296e83da93e8eb29f5881a2e98ee65b8841220f922a07589fe2bead490f6d4f25bd96ee28eac1e457a5ba1f996fa0f6898e5b843db5bb87e65be94f25bd85d65a296de28eac1e45d9616459917a8e681d620596e69f183d9205c3865599f224b392c637096da3a99ce202b8b25203e8c65b747e753c96ee5bd85d6a039689175cbaa97fa5de37196fa205880e5b7883a5b84363121845902bc0ae9ed848502bc0b25bd94f20d896ea711916645e96da12185d6b5a92c6668a39a02b8f99175c36e5b68b5a4b396dea5c8e72324900e0c983ba0cc87e6447436302c96da5bd8486b5a821e4b183625b7a39a6688f990d8c4122dd8b5a53c8c422a78f026d085d60d8896e5bb8a3a316915e459912245ea97239c900e453a60a0ee83b627096e67fc9ede08b8fc532fd0ca435912298dac292c9c0b25bc4aef15c85a68de4ac7249893e2cf48a30d686ea1b5a9b2a8944f313ca2de163a27913cc57e16ca37912fc4be87444af02c976d095c0b25d941cb02c92d1039c0e610c417702c92b5000c1ca05d88d632e8cbe32d8cc279480023b18ca20958e1a55642574968e2d072ccba00081762358cbe32d8cc27948ec6385955905dcd52072a7b6307912a12b8b762a783765028cba32d84f2b1486c2403804239c8ff215993e60f682565b996ee05d94f113cccc232e8ca2000925a13f8ec632f80ae3078f0266888324f688e63588e223cb41cb0dd8ec67c78ac600084ae35485ea2128cc232e8ca249683763b188a21d6a7b6307912a02b872e2dd8aee3cba6be2398132072910211fa13e88fa16e88e9e3ea528cfa13c4aef3308cba328925a2dd8f823888d622c98aee3c683612bbe7b6307912a11fa1d2a528aed2b1c00212b8d5218085ea2128cc232e8ca249688a21d6a7b6307912a2dd8a9e0dd940a3b180ae4f989ee0f68fea38a8e2235888e604c960a4be8ac611f910d3facec63308cbe02b83762dd8c1e3cb9b122f8a6be442816e96b4d5319a800130de3121439f2d228cec60dd920512bc66e00042ff069815f261a5e101cc0b25a140033b18cba32d83762dda7b62a78002324815e13f87821df82fea9680724f087be3fa42ff13fac7212c83d9057c4fe0008c922dd8a9e0dd940a3308cbe32e8cb6307815e2f38c3612c8f2e09583da43098aa0f28e1e79496e65bd96ee28c9be5057c0023248ec602b83762dd8c1e2a79612a968b3e35488e60579f8e0f691b204c96764fc415f02b80022a78b760dd9612a968ec62cf88e60bf8d520578f1a38c415f02b80022a78b760ddaa5a3b18b3e2398d523308cbe307815e4e280560c98ace2728e350bfcc923288c1e403abf20c983c296a91b20f68cc232f9f8e55081d1000cec63308cbe32e8ca20dd8b769ed8c1e2a78002928900eafc8f320c9ac522f3a6be5848fa6239a5aa1dfa6a6b2085e1000cec63308cba32880ae9ed8c1e0bf8b2612b877617880021d3923e48b8fee30d8c422dd8cc232f8cba32d80ae9ed8c1e7948a4e22f88a257681b611f523f000874e1d28646)) (q (packedGroup 6 0x453da9e018514b15a991d392c56a392514715aac9944fc56a860512f15aa6a9425c56a425511f15aab61369c56a3694bb32ec8061446d222018511315aaa71443d16e018510b480806143aeab60184dbf36f80612c9cb2601850b715a9a69418c56a4ef500376180613fedcce0184fefae880613fac56a6db4fdf15a9b451f3c56a1f34fdb15a9e013f1c56a9294fb715aa47d130c4c201845c71718061172c5ca01841bb06e806116fc5be01845c31708061156c55a0184f9315aa479155c55601841ab06a8061134c56a1344b4b15aa59119ac66a01841cf15a81cd159c56a15945e31788061131c4c601845cf1738061068c1a201841af06b80612a6cbe23cb41b706d80611e5c796018439328988823008a9a2d2a4ba444911a9c4913e0e49c3d3e3e98a0184f7b587806116ac81aab344933ed85aa1244f4f56780553d2c3220154f130c0815a1354f0f0a2a75d3c2cc163cc4eef16885a68064ee37da85a67e047c7777a00e7eb87c68074ec37e185ba88e48273b088268f34ec315c85a68db4e5739585a2169a00a8088ab27d54e573bb85ba4cd4e1b8e5858e8c84e031dc89ea1bf91c502ecda2228401b00680b937fc01a45147970068795085c01a0854df3006a6a5372c01a5514dc300690612a5c01a2a54d770068ec1115c01a115484f006884d065c01a06547d700687d51eec01a1ee46370068635354c01a4524d03006994d33ec01a3fe42cb00682c9336c01ab114cd70068fd904fc01a04f489b0068899333c01a5ea48870068885330c01aa404caf0069349316c01a71a4c3b006a7e130cc01a66e4c2700694d92ecc01a7484bab0069e512e9c01ab614b8f00692092c9c01a7904aef006a4e1294c01a4654a0f006a87d27ec01a43a49ef0068d75276c01a9c949c3006a77525ec01a9c3496f006a65d22fc01a79648a30068cd9015c01a015487715ca34521cc5b27b9850e8c04847211a2d215fa36d211c5b2163a26d166c59a16c85ba7e6484334383d920dc83616585b28f348378b485a68a34827163a32d205e3ce16e9fd9203c58e8c9480b16385a68ca455315480611f9c5b216e9f911edc0b25a747b35ae83fe5a147133e9877d1bde37e8368ab28d746df1b79fa216ea2dd1b7c5b216ba025166e2ca16ba01112fc6120aa44938ae8fb6166a3a90d2d0fa3e6433f02c92e5072cb5a20792b9013c34a12481ca02c833e013802a011803a4c892e64aa8f02a829ca6006804e00a803a20c93d9124c0b212884a60d284be4b941cb0d280b207292e612987f6b6780610d2c7ea072433f2ad8046013803a00a80b20cf9ca6072849260d86dd0cfc02a013834a0cf849a12981ca839872e1e4434b1248f7a02c84923bd81ca0d284664aa8712a3192da1bdadb91c4c4a212983f210187e24b946f719385d112fc4124f2434bad38349124c6662ad85d202c849207292aa12fa62649744bf02c92aa072864e12684a6b4c8e7212f449307280b2013802a011803a1249ca620d86df1fa92e5124c72e126804e00a84a612484660cf879283944930d2904e38aab4d0d2c49a013802a129834a12486cd199c0b24c845d312684a213544df128849ab0eaa7a01844d717493c201844933348cb23a743db2f0aaed074c01a128a9c9014d702a5f9711012e552026857500fc8beb148e6a3cc402fade84d6562a591006c876006a8ee00b804a0f6805232b803e19986de124adea45684de07446df199802e0129256070801a0f6ad1a3078c3a404866a37e8f12178997664d847e18686de3c6ab951b7c3da307887200b80522b6abf20cf870a6cb466700b804a49581c2199866a15d466700b804a49581c232ba5920e643db02c83da3c4866600b8052012803e4c99cbe4ab931e1b79236025a4da3718a0e0a099751b7e46645d90da20786dd0f6c01a29983d91b7ed3e4af46671998cce3358cae379802e0148cd63e69975199c66602c931e3bd952a4ab92ee101801a3358e021bd8a0e3b881d6288ac1e457a51aa05a46a50e466737c8019177c66601845db7ae89068ed45d723f9ef9161c5b28a545774db85da01844372bba33a163a3dd0f6cdfa28341d307480610e6c5de4f980610e5c832985434fa5caa2616183a10c1cb5e03d8a4a9cd916645e8ad299e8396a5a41933a9a72102ec8320bca6cd02bcb462fd8c5245d90da459a67a457a5ba9c7881a3acaa263d383061b7406302c80ae02e80625a289ee39d406302b806206496de20296e2201820220696fa1048f0e37da60d064c0ae96580ae01896e220496fa0808df621440bb02e96fa01880ae206881e20496de5a297c25b840bb9b4806301889ee5bd40630188c4602b80ba5b881925be834e5a28e763c084ea2d680ae45fa96a3598e725ac96ea10d8a3e27696e50d3c0ae0d3a5965be8ea613a95ae91b8e722d696de228868e3d496ea2feab49064c0ba5b881925a28846953419302b822a0ffa7865b740bb01880ba5b780ae08a83fe5a28eae2d685765be834e) (packedGroup 6 0x5c2ac1e33096b245d821e585a512097817217848238e689b248842afa329295081c84a02c88225c682060ab9715081cf8205e82050abc0b25ee970644c94f69cd915e96eabbe2639295084c89298291ae2278e8a26088a1081cf82299a50a0bd41ff084804e02ca73650894f65c28206296897e113837a07f82ae01542ff32982fd21bc78a47641df28d81dd20ac04e27b40bb12880b9173ea7a17347333b3804d129c4a639888a118dcef63dd93920138b8e3c88e6237940131468011100e6d20d741db3de81d90e4c83218d433b08a80f204e9ec219a9a2a36e42f70bd80c2299822a3e0826629982224be42f70bd8d6e0308f8202c91024a7833a0e495c256f95ba28b8c022d8888222b898e48392121fb91162b4866a92e8912091a3bd0e4c0c22d48d6e3e080b244088ae0e4975235f973e2d98ef220487ea1fb97263aa970aa188d66a7d8bb10e4c0c23a98b523e080b271783924bd97065cea9f63bc88121fb8d023aa866a37ba7910e4c22a22080f604e9f150cec0b207a975a4ce95ca5d18ea62da89722318ef220487eea2a8eaa19a9a3d0bdcd6e03080b244097565dd9766571888229080f662e87324db970e48496a22638b665d084b65ca40c3030833a0bd43433448e2d0cecf822a4a50a52d80b244098fa35b88ae1ed8c9e0cea43e28983425a842f70308f8202c91025418cca3a9a7a25348b6a35b8c860bd950e22b9c5e22094f69038f8235b8c8644080b2541888220a8b1621b8a66318950a999839253f81721fb840121bd102541a43e289950a3ca92f920ad1025418882620950a0e4817210085ba91044033c9866a1c385e10bdcd6e3218c1602c94d22db891653b40c30bd80c210a80b23e08a9294294b657291025708d6e22b95be220a43e289834257142f7030842a02c94d24a794fe3bc840620a87ea53d910202c95069ed84ee5438c2a54240c33e0ac5ea108e72030a67234140c33a9881e93491de8bb8d660d58ff6ac5936e03bab361938f8210a838e9daa60230b80b22a48e3e371a352484921a409928a92f90de230886e03088fa1008a8a4bc82f65d6537727b8f2d2d9c0f62d9835a0e88ff660692994dbc356207a4d2b6b53631b78669178df8e178535f19a87954d6ea5a96853572f093f94becdfa4be534f02789754d2c0b25d5534715c858e73a412f04b974503cc22a02c80f14cfe5be2774e4739188614ced77628d97594cdc0ea015533307891194c9dee61639e914c8d32289985b28d1532315f858e8ac52c31878e350e5c79a0e5879d08dc23670585a6710423716585b273a41f307c9fca81a82368e34fc303281d130fcc3e3f09f3e093a0353f0c242a8e463318ca1a6811823a78a422f08b82c63f092c14c7c99e554528b0d58b6a4a290dd4b0d2c277a5313869a1ae267a1a14c0cdfa4c08a663e092f92e7c22e00292c22e79de92e6d3128f1422f08b8b9921ceb924c78872147a24d4c7c87279353174c585a616c9e494c5deba1659e5d4c4c5b28a251834c485a2460531346085ae845530f7849e1a1429e0d4c0c5ee37e8a663e08e394bfe0121699fd54beca1a2858b0ea6e52ef27e87e13f0cb9e3f082c534fcb127c24a1f2c18a1d2e7cfc22e740bb34f80b91ecc0b21ec96d1481c7f61fb92952f2cbca307920540ccd0a40c52db92aa0e54b5c8ee04d52d30ed84854b3c8fe7b752cb07a950e2918a2e68b52c30908236771422f08f822d2e6df4a0948b991d0c7424b0852a89f449702284960f09a8d4b1cd3e35286394b0c52e1d04c3f8699f7a08ca04520ec83a30f406b84da12680a9e0e01aa1294afcc9294452bb02c94d14acc0b25cd52af02c971d4a9c32601552a302c95d14a5c0b25c0480302c880108bcfc27d2822e7f5529336885654a3c0b25d25283726a585453c812206914e5d2527f104883eaac514f8e68f412b1cc3a11342ff32d898228341e32a0928206d88ce08085de0ac927e453849a3108c220bfa5e230e8bd6260a52e7268f32078a5863168d4e2b152834a08a82080927e4a1cc2296f8b4a0f6a8714a0cc222a0a5be27783daaf88f3149fc09a02382b149ecd1238d526b1c286f243e5267155816d497c9ee3cc467f3a98b5a19f4f0f1fd922115ac56a3c34f6715a8f6541fc56a4eb402f15a802d012c56a0124df315a907d018cdf20184dcb372806114fc53e018504b4128061495d4660184dc337080612a5ca9601850234088061494c56aa29474715a8745493c56a9d74c3f30f8061492c56a9f941bf15a81bd15bc56a15b524715aa58d107c56a1074c9315a8c9148fc56aa1b41db0768061098c26201841e70798061293ca4e0185013404806148dd2960184d533548061423d08e018522f5988061488d63201852175298061482d482018520715a940543dc56a43d520315a93d1402d00a01851eb5da8061465c56a4ec4bcb15a8bc93f2c56a3f24ff315a8ff1461c56a6344adf15a8add45beac60184dcf15a8dcd078c1e2018515b15aa535))) (q (q (packedGroup 6 0x211844a14a8512293444b11284921478821112e25a8b4851e797431f0c785ba1639fb50c7e3461629ff90c4e27e614a2e1067cda213541870328055006c19e2f68bbab068aaa2a9819e1af81860c4849a2f78b2249b8d1a006419f0678a7109ed0b2200419f09e8bd62ee8a9e004a58611289e60c48bde2f6819e49b8d1a84080661f89d266b189ae6da9cfa108831d067c44a0c49ac61128bd62ee8a9e004a58627986860c48a1e74985be019831226b819e02c96c603f9a65287cbba2878bd62a7801296189e674989ae02c95c11a1c31216e9ac5112c44a1a14a730c49d3d1a1c686019831274f858e1724687172809a12685e605691ba17b8ca645188ad112cbde2f695550c4c31238f431f1eb973d004c44a2c780122a7a8de347849a2f6831e9488e0635f444b1a18cea00480aa2a7a8de1268bd62aa8b1a2c18a722598b1e318a5e24e585c6018806603486ee73e844a7344a731a18a9e004a8de29c8a7a24d8cea2c88dba1c5a4d61219bc536eca9e0048d1e7244ceb2a78aa6ae14c632a7a8de2f58bba17289e10c7c5c60c74b1f96f80111a1c0122a7a8de2f696b1004ce3e004871649b45931649ade1699abd164c5a22c7401349b8d1a164924616480121a19abe2c7c5ba73a46871a18b062c68ecd1a1d26e3469146164c01238f926e1c3859201985be734459338f926e004870e164abe2734459323b9ac67499d3e067ccf626b85921a1401338f926e1c387021b288ee1268aaa1938dba31880663ca93463c880121268bda2f58aa62ea859e36b401319393466da849a4e5819e1129d067429d0e7188cea3648011112cb1a2c78b222c19b261ebaa2a41aa5ca74d844a719419f1269396067838e73e8b1a2c78b222c187ae7499b2601faa2a41a8fe602ca2a13cacc621938575318ce3e005926e1c38c6136ece3e005926e1c38dba318cc626b14dbb49b8b062c6895a2588d1a1268db9318cc626dd4f230448b253b3c95a389896138fcaa62a7aa5249b4de7155805536ece0a35fcd822c24c6329d8bd62ee89d530bc0b25724a5b29689aa43b9bed30ac5eeae74c032a290fe0b791360144b8f2e3975229295052e3ca4628f95012e2c74eb1a46cf1c986ce0144b674b680512d4cec68898d612a6c5023584a8b1ca95820144a6b0448b862664a5b6fb85b26e745af8ae85ae8014a4f7a0858e79949b31bfac51244e20216e9f7523ec99a04a402f1598ca6331802d231cb8a41888c387a85ba7dc48af2c88b1a2aa9335226cb0e2c580e91f9e05a16c87e5220c88216385b289a48838d9857e8b24823791858e79747e7474a0591f7c0a22d246ab1aa9fbe16ea36d1aac58e162a01913dda2a13a44ef8dc857e8b644eb1f99ffa16ba2b1124c58e891404b01284d50ced18e7f9406b01aa1310c5ce26178430f19a8a4d0abcbbe2a6425b20cab0e293421f20691b5081ea6a93e41ff88e85b284f40f705a84d5014c0b205e80f65a3a8c65bf81fe5c5940e54a805107fced605e4183177910905ec0b25c680f65a3804e05e929606097164b791fe2fe8bf65c29712b59ac2656c81d6096970628ca8f65c3418302c80f65a391020308d6e5c2822a5c184ee0c3970d05ec0b205e929e5c5417b02c971a02c80f6060915e919971205e95b25a3804e3c090baa82ab4a5bf8bfa41480020b29709060c0b203d968e2b8881ea14a7fa40696fe0758dc648d9e7a5ad417b02c80f65a3838e05ead665c5417b03d8f829da82f503dc0b203d96fe07f8f825c5a80e5c6881a05e818256c8b5e3c08f5213a8c52a5c8bfa08141830ab817b02c818205e95b1060c0b2a03971a03d96fe4a5a7d6486a63607f8f825c581822d78c524818bfa4cc970905ec0b2a03971a03d96fe4a5a7d6486a636060992205e8bea5c3921a98d921245e80b207f8f825c580f65bf8b5aa5cab1e081ce725ac970907fc0b208781fe91c971907fc0b207f9716087a5765c28bfa2d680f65bf820656c8f5231442af1049922060421f02c81fe5c58b5a03d96fe4a5821e5c6a7d6484917a9d9a971087cf6a06042070609b1264841ff63e818302c94f60819716087970a07f80f65bf8aba308971a060881a5c0883e49fa4a23c0922aad9abba3ed85ee3fc8491087c1fe19680b203d96fe7119176436a80e5c6881a218420702c94f607f80b2440970a19692069988f8235b833907fc0b2a03971a3e3929602c80f65bf81825c58d6e3e097069e88b6656c418302c80f65bfa7d6486a6363bc804e0c59c469cda46656c970a5c1825a5c4417b0db80b21188a6a411971607f970503dc0b203da8c65c640f721280b2081971635b91023e080c25c1970a05e822a56c82f649d84f603d9f067778182217866a7b0420702c8386311821e08195665c0420702c82065c3821e0ab94f6013a8ca28a8a325c2889a5c142af311822a28e84867c882ad087c0b2081970e52e94f628e82ae8e681d6104884a02c82065c38a3a0e1804e3c0aab23e387de20886aa19685ee) (packedGroup 6 0x278b1e0f68f5d031c23e38a806a07f8102007866e19a848a006837613284d212785f613e886663988be2f18be603144d319a866e00781fe00684ca08f8e1601a8102192884a21944cb1e285fa180815244f89ea48f80b5103e0e61c6805108fc06a230418f397841e20a406b07f838e007866e19a85f217b85e605684ca01a8e22389934e08f40eb73b80ea351a99501ac01e056866a19b897602784ca17985ee06381fe007815a19a866e25d809e68a84ca17985ee17c810238a8c22296ab9e11f840e01a44cb132801d107c0023a7420f3c08da507fc10219b866a083841e12081fd132c15a15a8669122c66a19b9a2a007441f006820e007866e19a841e2faa52268a441f04095e5083c102007866e19a8e1638a8e22107820d103c40e16c8fad107c0ee121a94a17ba4e6027896a01a80f202c852a53b420f040801e19b866a06f8486552820d103c5b2812a1622bca229083de0e16c9e31040c95e00740d72c48b0e556401f19b866a4d88e1638a839a16685ea17b85ae04084f61af836eae7845eac2840e23c8566329801e21480b2035914e2049a11040cf824d840d75df951628b977100cc78a1c7402f023813a04a8a862de80d5006c10232a8ca219b866a00b84d23888f823dd878e1e68eca09f8e969a8801a34880321af810200b84d21e68ca232a8f763b2878e09f8e969a8801a3888d2200c8f8219b866a68a868e107403319b866a00c887e17b820e4d3839900cc36e328866e19a85ea180839a4e1844e68a81be0eb874622588e9006c1023288caa32c802e134878e3a5a6a21e6a7b609f8f763b28f823888e2a3858ca619b866a193a5be00684ca37386f22c19d4200c836e3308f9a20188e2113848a0eb896a23a81be4cf80b221890d245eaaa29e68edeb6ca4926089762545a8da5b54033006a5be216a15213a85ee15991ba2388032153896a162454f122891113ac85a1538a4e15b92524c144d3a7d878d040c66a0078e2a134801e38a81024d8401f0078f7615f401f15f8f8213a85ee17a810229e866a00b878e007ab9e21fa6a21c385ae0d7c0b20d7401f15f802e1e3827e38884ea17b85ea17c84a20408a7a19b866a1afa5be00691462d2870e1bc896a00780229a886fa2c1a1521598cb63318eca162c8ea0eb891115fc10219a86de19a84d30408f26134870e29c44eb0408a7a19a839a96f84d24518b4a27780a215f870ea6884ea4d981ea1bd860a17f8e0e16287c5182c66a040839a96f84ea1a293668da89de19b860a12b80b241e91411aacb122cc895a45c468b13a866a040839a134857e1bc849a29e95222df8c6e2ef8bc24d5854e37d8689153c85a20844eb19a81020e684d215f86f21c3854e19a81020e6a5be38886aa451896a13a8669237c0b2100460b19a81020e684d215f86f21c3849a1be860208887d27eea1521828be237a896d182c60a55789791bee8062868be22628b322378e6e228410319a866e28781023888e2a19a8a7a19b802e1e3924a68a81be3088b2292886fa2c18be603189f92c8da2a30881be3fc924a1e3a7b609f9246107836e29693862118b1e0158156261a94a28389d612283d24d688b92c7c086027896a13ac0b213a4a5b68aa4e63f680c5107da2a492886611f841e46e8a5a0bf4b1b25b868b377897a3d8410319a924629e838e19b84f217c85ee179815a68aa4e64938996027818e38981028b7a44e8c7a442911868a7ce423f040a2de7cea44e822a31e910a44608f890227c850e2ca410316ca2c28b3a05e0409e61063cb1a16c9f3a822a31e912818e9104b1b8b5a2c28979e62825a2dd2c1eab217a93c929ec79a00b4a7390785ba7ff4a1f4409a2915fd322491831d14ac5b215f85e630d852a1449e8115fc5b215f84aa211852a7a8495f4408a79230c4f219a47bb17a85ee1ee436317a85ee0d848732ac81e9208e1527ee47ff2efaced16bc5ae16e85b27e546bf11f91a913dc48646a402f19b866a00b849a128924a0e644eb1fbadb100bc4ea19b866a68a84ea13d882219b866a1af8f263e0831e17a8ade00b8032008804228788c20db8d751afc4ea13d866a34691464478e9a3f78e7220880b219b88722308f823058d6e0bd8ed61af95161ff932521cc0b2100866e19a864e2578a1ea03836e0f98b42aa8a4fd208c66e19a9a2a2088fb649f895e28748233c0866e19a8f0a28788c230a831d13dc66e13d866913ac0b219b866a4408c2213a882238a8a4e4c885ea17b8a722c1866a2088aba44088724224b0719a84ea2088e2a293932217b8aba02c864eae788725b5a4925af4a734c8815a29c836230e809e275922a3f64a731208c95208c4ea308a57629c8f2513acc2213a8e2a2084a7b19b9a2a19a4a73af891964c848c368a8486230487319b866a38a8e2213a8a4e4c885e6056924e21c4a4f026928513ad33e13a4a1f11f88c1279c71e014495f3e091023059a2a208c31e1afc4ea1a1cf2e3c98d1a2d28f020088da5124cbf6257444b)) (q (packedGroup 6 0xf9417b09681da05f817a5d78d7a5b4417f080914d05ec25a3ce81da3598ab62a3997e0d895ce5d287ee05e817e924417b26392129a1a67a07b8ea63ce8f421e6867a0d68c0605e851e0e792390d8c2028e68f8e5e28f4220683620d98b961e8acfa39195cd0d8c6525b441db3a98ede477a5ba26381da4a3425b2ad8b6a2d895ce415975d076cea63b791de9c7a5963d0820249f883e19d858aa0f417f193978a2ad825a2a38e3637183825de81da2e5997e3e3819a573974a9a88b6a3bc817d076d38e5e28ea62ad881e39d89128d4901a049921a47790263b68a0a39c81d69a881da0ac974a2c987eab048179096d75e193978a07b8d7a0968b963e3820245383611ecc0b219496d219480b239d822a10a96d64ad87b21fd895e05e496f1fb974d257e7b633396ce6d287710d9c81e218a5b22b883663d0425b20780b245f8912b21928e1548f7a09649132ad8e763a98ae62d38b6257c97825d7928e668938e1548f7a20c8b26ac3912a44348eb8e99eaa241a3a1231c49a1288649230e40290489ae49c489380885a67f84587161ac3d21dc01a15d486796f8dce3d98e5513ac86613a9eb9219c58e1699e8d214c4ca7ae484721185ba4bf48478f185a2804460b1828587169858520ac9ee94848230da80551f1cef65ac8e8e3a58a9642f47879ed80021e3477302c96bd107cca232e841d10bc42e20047472398b3e0388d611d0c6e28aa436307b975e35e8361030c0b203096d51bfd8e227646fb3c18eb50c7ced60c746f72ddab2d166cdf6166431f02c831d1afd06217146bb34284a51a3c28eaf185e11a2c08eb1a8ca22d2466f6dd91a119ac7ea014463718d864b00684d518dc26668a815a25d809e18d83da5ac4637099801a68a89ce3c4460b8b785968f7460344d89e517ec3ba1214457212845517dc52231fa24d0c1c7420c145ef006aa99061dee67b689ae7724153021815206145eb2849861175ccfa000900d16bc6221878459078c47a078848516ae30626ba311166c01a38e458b0d485a915fccba32a89ee5ac456f02c92250cec3420ce456700d8505153cd0a294453f14f9ef6908890690b453f14f9ef2242a42514fc902175452b85885a685144f78e585228ac44ef1689dd9132c5a616e9dc512fc4ca12f44eb15c9ea1134ce1a169887512fc4be8f644cb16985728dd44bf163a33512ecd8a015448b122a1ae1689f81122c5ba3b844831bf8d69106d2722689416902438337e8fed0c1dee2af49e4d001c006281430317984bd09ccd725ac421308494fe4408c1a2c48b722dd973a56e82723dd956218da65909cd74a0c1974d084d1025d292e62a082125ce82722c38b7639d96960788faa446974228c801a040427308a91025d292e6306827214f93322f889825a596b20ff8e76000971d09cd2e64408c1a5048a824818e9a9ed9c9a991a6a239d88ce27096960e081e209c8301084cb720848892360a6e50fdc60e64143330cc92a50e4ccf626b8db6001e56e00143634a3978a5d78ef21ae434316885a6809431f03095150b1c74a6a8426700685e1059c16694140033a48e8a00088a1085c01a4da41ff2bb878507bc0b25b441c7243a52100fe4a200f41032e685a6165a2c903cca9e295897eaed8dea28340d7006839100bc566177401f0239919006c02e04085e617a866a007a5be19b80d62b7801a0dd878a1dc89ea75a8e023748b320f9914642d8ca61598166085a0c252c847d035c01a040802e179866a45580c500bc10217985ee17a85f219a801e19b81ee29e802e158a39a11c80f23e080d503cce2238980f100bc102007866a2b781ee17985ea00b87721c3acf100bc66a19b801e04085ea17b85e607b802e44081c6a138ade1bc81fe3f1847208fe6a263941ff71388c6244841a01c41ef040801e19b866a00681fe12081ee26a8ec103ce5be1268e2e0d090b64258cae1a480f234f84ba1e141ef006866e04081fe12085e617b85ea17c866a007a5be38a8e2208f826625a80f326a80f20b19e367849e3277881ee76f426796f808e3fa813a04a86922368d3e255423f96f89aa3e489de08f9146a858ca6159423f25a80f202c8b8e0b141ff0e18361040c10207f8dee385866a007849a305914aa7d937500be5be42d802d03cc0f24ae8c8602c80fe0fd41ff099810307f801e19b866a0068f264528d1a3f7870e1c0abe2451810208f426707f801e19a82660068b7e3c9914a3468fde45180b5099c66e07f8d6e04e801a0998e26035c01e126866a3058f264528d1a1c3937613f80d62d4884a9e2426707f801a19a801e96f866e38b8342425a4163c982661aa8b161c387027b24217007849a0088042221801907fce2a007866e19a80c63e0801a07f821608fc4867d9421707f878a0c741ff2939a2906fc216238410321b85f640e40c71fd805101ac4ee16385b289d401f01a866a031801e1e39321007c0c6013806a08f866a388884638a81fe040801e19b837668a8ff206f88662128cda) (packedGroup 6 0x2c951203c950e2fd989e54540f311280b2545881254480f2433950503cc44a9ed92ba3a6827e02c95163bc881298296b20308bea77c80b254492329f68a3203c9509112e80e33280b254483fe3dd8ef6a1194f910bcb7a030441ba1a80c1105c6d633c842e36c441302c96a1103c33602d43d31d787990efc0b25df42db10688c10a2c4d60a2839906fd30206f426702785e106fc1be1924207006aa1d070c01a38d862215d41bf00681be299aa1d06fca66440801a37e930215d81be61388d22de9846a6741bf4c08dfa006849a06f820618f41bf440801a4c0857637e8a66126809a06f804208281c1055c2fa01c40eb90a890290c40e7127849a01a4027b208026136a87a1bc960e750902901ad1b201c4047948864a17088cd00ac01a0998bea00a88f21788a764a0912d00ac01a2ae8266440809e272a5be135804600a806a38d88e6104840a19e8df232da0ca08084120ae8446adb864613e835d01ac4d6055929210488e500ac2660118072006a5be135802a01a8622039406b006a5be011802a027870601a918646840e72f18bea0278c2613581564a4861610589fa27680ea46c406b006a5be0998aba272804600a8bc62fa809e309806a01c84d60558bd22f7910238d8d0e03982daa6389da1f282ba0ef9d2a40b8602b279ad239682c9039ce361358bd22f7844a10589fa1f289da10386ce0ae80ea0f48d4a03993ea951444badb8bd22f7867a0b9a1521918cb6a84840d01ac4d60558be62f48bde2f1861e1f0885a38d867aa6382e632d840e1d7800d011c266055934d00ac49a12885d200a804612782662f9839a27284f23888e16392856a285806a11293b5239c47a46844b32bb9015099c4b296f826512ce5be12c801a135815a08344b312c80120068235004ca9e004a58512cc9c62748bee09f912e00684b11b9c6e684e86ea82346e71b986e282e48ab04980c120ecb469fc47739a88e963a393711cfc96a030473b02c97410e9c4120e946fb37da65ab3085ee1be8ebe2efaa22228855a2c642733de8271119cdf620e42930a4a3c910acaea01c435319780710b4c65201c4273404900a20cacb2079425f2db8c0e2458071081dd4a4f88d4a34488a107bcd7a01c41db13085e105dd15a46840c305d80c2a038c9d030c20607680c205d81ee02c8ef63dd92f650399725d698caa7d8e8ea5f8ba65c8420707b8205076ced605dc17607641ef05d80b2685417705d80c230581ee3e08739081c0b25ce4177311817507bc17602c81ee4a7973907bc17607b87a202c92f61198b7e327a6765c8837665ca8623e0929aa7d8dfe08541ef05d82f63e08f263a6866905dc1ee02c80c205d80b220497b61fa8bf6014a7b65d641ef07b80b205dc1765ce41ef02c95be263921a409a62a05d80b25ce8c9e19a80b25ce898e486a636030820607b95bd081c98e486a636484917a31080b24bd8ea60308b5a91ba4669f68c521fb8e725d68bfa9a8975203c93324d28a3a54041ef9eda4665d640a700680a505dc17610a952a07b417754a80c202c81765408c9e2d6883e006922a07582224d28a3ab078f0249f8f8e45991761968e7e45e96165d4825e5ac827205c972217892be60f41ef05d80b203081da32795022b8881e060ed3e01c417705d82d208a80b203092f63278e760ff97220828dfa33380c606041770308b5a02c934a05d81da3a981ee5d4ab1e457acfa965927e9c795665c886760d4881a1cf41ef3c0841202c96b239c81ee066972107bd24203041db02c976105dc0b25d880b20308c9e3c081765d4897a5ac417702c822a0ff97222078ae23a9934a2d68bfa489ab1ea7baa6645788aa371801a075807279e9109030c0b25d7407303080b2257807236a40c302c817601c877203081ee91987ea5b3a7b6014417702c95aa25796d601c8772a2e80c207b8b5e02c895e5b580721dc8812919a7da31496ce2fe96c605d96c29828e723a9949d05dc0b203081ee9cd8a3253b88f65b2407302c895e0308072422817602c895e5b58072076881a26280c207bab9eb3e962a07594ee5b2865a28e8cbe218417702c895e5b580720768eb220680c207b95aa3f88b5e0d6883e104aab219d873e42aa68698d9212081407302c895e5b580c207b817656a983eb59807105dc83226280c205d88e61fd80521a4878a9df8cceb008d2e27e847e0cb91c5239c0b2239498b02c895e0308f8e2628832422498b3e3807202c895e5b580c207b81e625ece72072495fa3181da50380c207b8abaa558b5a9228c51244d17a834a971030c0b23e080c1239cf8e12d87f65ad40c30308ed65b540c33ce80c205d88e6196885e4a787724798d6e4a6a9f63bc96c23be8bb22d88c09239d29e92487711cec73aad382f5220e1b63baa0991f9c08602385e111dc85611d8f7119ec5e241f84d5162c8e62a6439f1d3909214143678c689068c242c70b1addd0d8c616135425b2078ae221841db02c96b901ac7e622089f201a417f0da8322)))) (q (q (q (packedGroup 6 0x3c780521789fde2689fe2a37838e7f49fca04bc6f21c29fc60629f51025c0960068c2204b825b6dd819b05d80c504bc01a04b817b2029b1d04bc01a0a59041025c01a0258f760ce40973058bf230780b2064817a313915e96e812e7de809600680b23078c222a38a6e030819a0a4825a5e1898eac097450a4c0b25dc898eac0973d096e90615e82ee39c8341066cd321ed9ada5a8412f2fc80b205e8c2204b819a0bb883a09680c20c2aae201c417b0068c1602c8c1e5e0817a5aa80960a48f9263287b25e280d6b4a9fce20c973105ecc1605ea80e5e2425b0068a8e4bf419b04b82ee3058c1e2fc8bc602c9782315916699e825a1188c2e3e1aa26066972d096cc1630780b211e8d321fd87ee0149746307930a305978208a83fe333972d04bc0b2096856a0a48f263058bf23079782315846230b8f765e1989e1fd812e0148f5212d972d096cc1e15a8d3202c8c1e09687ee5d1425b3078c165e0822a0ff972e9e197861ec825915ac29200683433078c22178a8de39542933088f1e0a4864e16189e60d045631a5869e5c744f7212801a867446f11b80a5104d0ae3268c061459b990e0c55a13541973ae808e00d80421ac81962648a7eb208fd22fa960d0dee0361a0a17286b8e1233cac5a86c43138459e0e08ea0290abde3a813a1b5011c2ae20a8c22278932a17280450bfcb8203042e713184d503ac0ea7c142cb135817615642370c18071067cc5a3c9413708d813638184d6178815a05d81b626f8616376807104dc19e178828e38e8e7605d81b608dab9a35984d605689be174827e0b28e72342813604491723c69c9a2e18a6a1f29bda6fb9be226787b504dce7617881b6ace828e135815a26f81ae1748b2604d837a93a87b62e584122d6ab1eb5891650b2c07239d8d6606dab3a0a389be06b827e0b28b2604d8aaa0de8c0224ba4ea25487b62e584121e68bfa28aa9422bb90650b2ce7600d811223880c29a88ac61ed8b962fe98ca3cd856eab84237178817606d828e135815a26f81ae1748e3608d8c3a16b4237178828e0678e7638d817606dab3a135815a26f822a08da046887a1a6706861685642372e5817617881b61ed8a2a0e08411067c5e205d81b6ace828e135815a26f85d235481260c88236067a822a2b900d08dc4d6178815a05d81b626fab3a0a385d235483222aa81ae043856a0da81261bf827e0b9871a1c983d640c877238d419f178817606dab3a135815a26f828e1748d520c89d421a9ac1208d8e36067937237b8c5a348423717881b6ace84d605689be17481ae043856ab1f812603084d6178815a01c828e26f80961ed8b9628f9312856850a84a417717884d605d93160568596493417708d84d6178815a08380ee174817600aa5765ac858e3a58e8e0bf80c229d96360b242ff241890220d8e1e0404177178817603b85e2135815a073809e16382361f3888e174810224080c225a85622ea42d317d831108dc4d6178815a174929213d823668a87ce43d93520bf8e3a3dd82d265f87990bfc5e2135815a08d81ce027858e68a8a8e030890620d8e1e1824237135867a32d8ca63f68236174827e00a882a0bf894a16391ae38780c2241883513dc4d63f6867a08d85d209f807213d802a0bf894a46b8a8203080fa02944f713585e2056820e4a69c9a1d784f639c878a1789a2a135815a4a48f92239aa62a55ac064568c5238d8c4a45944f701c84f616985b289f475f13585e205687ce68a820e9a88f0a2a2819a1e288e5165c286468458f74e85a674e85968af4573241875e15c85a68d6456f23b856e2898a0514fc90a23f9f121639e9513cc53e1cf41932d68b4e5e0413f2cd8b1696f90b625540d702c80d65ab88125a58b962ff8bf64aa8806a518ea62d38192014a6161a485629a3813e37b8ec613f913a3b78b363e540d702c88064079006207978a03584f201440d7919915e946ade69858692158a68e04faab2a188ca244e83f2a3880d5284e3d2241a3b9176c5da8f34a0f77ea082241a0850d9c3667a247133b18711282e3ae241a3c1258c9620304a0702c9779279db7610d49db308820e3cc49cf29d80c1268c486122498b1c3909d257de1e78599b678e9e3223dcd92105405b0538059230c2b630f80a50aac2aa23043030c08612230cfb2029481b1e6ab79203cb162bbaa5515ac36e15a48030c8878a4718696b0347cb09a837a0218c420688b2630e93de26647c3169a1e91d7c80e8ed47072a380c115ac37a3d344bf41b8cde1b28801112c8d203043a72a780861bd88f90c7c09a2d28ca63a5a4a241f84bd0b4e152216ab6d029c31e02940f320f90e9029c56a03c8f0200687060b483a61e2847e02942d311280b25448b5a03c8f0254594fa0ff8cca48882d2087470711280b25448b5a03c8f0254592ba121ad663329f22488883e49f94fa6cb881a08786f2165a12115ac05203c8f0202c951215a94fa0ff8f0e332456b03c84f31fd827103cc0f201487ea34140f3341844a) (packedGroup 6 0x24f8346013aa161558289013c04e02589be0a785e1025c072031801e177404f013801e412aabe0e6809612186e601440979a88c1631c87ba11c403b00b8022ae6801e00e828a02582861708072031c79ea0b4097008803a00785de178403b307802e008801ea8586f663dad8a00d85460e6ab121e785522d9402f0088092007803a22da82242e8f0202488b6329a8221fc813a0a2802e40881361a38286413403b09f8022024893e249803a2ee8c1e305ab8e3a580961e681021c9ab7204a801a04d403b008809200ea5ea031879a024802224f892600ea5ea0318e963cc8bda09f81021c9812eadc98f504bc01a178828693b8135040c7561d440c73a580971c793421ca403b249893e09f8022ae68a9e227a8ce7268e9a3c08efa00e8732af3ab7a27b96123b1876e10a8e16358403b72684ce2278a9e24f827e008801e00e81120a284a2025403b024803a23e879a3b189ed00ec03a63d4023962a8de347849a024801e00680220318112136832a2c940c7247801a0088092347ab8eaf1a8de126ab9a3cc8bce27b83a63538e35008e58aa378092347ab8e126801e15d8022044891e13691a6025c55627040230248d1eae3abc6a378a7e029898aafb81f1007c01e006810296f85e1007c01a04085e200887e6025801e2438f323468b49007c022006810217887e62d2801a0408576178802200780963468f3208380c62278c9229840c7006810215d80961788d1a3cc820e0628022031801e02981b201caa16195838e0698f820a49fde04b93b906cc09614f41a722485ba8f64103040815a008801e4934103008801a1f9801e1359a2a25da5be26191ae830407f01f8319031c01a0258f2e3c080c64658435031c01a0ce4043786862e0929f69008c022007810268a89aa0408022006809613a80423cc8e720c78fc9010c01a41888262f8a5be46b85720304023006857617880961a1801a0c2802200a818a9bca72a03089060b140233e0809600685d2b308576178801e02989a232480c60698f922d6a95606c8f329a88ee60838022010816208b8fb2288847e21f80b22218806aa8a9ee25b41b300685e2031870e4ee41a700780969288fde1c0870e49f847e0fb419b3a38f2505ede9a23f890a7a541778d8a3562409e9d012c96a030804a05d8a0a7ac417723f890a7ab404b25a804a030416b2849ebd028c43e05e404b8f09eb6240a3b1007c01a02885e20668d1a069804a2a3801d012c19a00680a20ce8f1a4a6819a00680a2178911e00680a217890b60668096069833a3c68fde05d8576164804a09f870e3a6a8de06c82b2082816a2fb844211e8b8263141b32a381a700680a2178819a05d804a030a58a06281b20b1801a03085e296290b60d0884602581a63878f2d069c01a3c68339066c01a0288576178804a0258f32083802296f818a06680c206c81a60b141b323f890621182a20c2419b00680a215d80963cc820e00885e206681a73448b49066c01a01280a215da6a23c980963cc8efe3be820e008804206685e296f8f8240d8b362a38576058804200885d20ac812611e8e361878cc1066c5d22c58b7a2e0847a3308a8e2ea92c105dc0a200685e296fa571028c0a2040804a0a58a4d040c01a06640a3006825a025801a135809a012828648080a24818296040906212d84d2262a8dd012c01a0129041028c01a13585d20258f0292880a24bb404b132804a006866d012c4ca00681a6012817606c89da1c387c286641b30069041012c4ca00681b2069804a13b89d9012c01a012453f928920513bd11246844cb0068489117e44a7ce8906910401f0078b4905ec44211188bd04fc0b2aa840a31c09111025c01a3078c2205ea8de02580a2132813e03082c623f81890b1ceee205413f308809605e8c1ea3780a212d82c630584ca122827615d8a222f1812604f847a4b0845d132cc22025817a307a8de02884b60b19b760a1904112dca2225a80c20d09b7614f88250d0c18a240830b21484ca13b418b06285a216ea3b5028c17a3448c1e308a8de02580724188b4a0ce80a23c78e560c281ea06286522679fdd0b1cc1e308817aa3780962888c160299a2a07b80c2006833a2688f1e2e082c642d8d1225688d24b287de39542c702981ee0309a2a288a8de00689a22e0895623492ca21993b907bca4a29084ad05ec17a006860905ecf1e18d8f1e05e80962888c222f08bba2ed801a17885d205d84d643d920209b82862f2815a0159316027858e4818902030896a3dd8a8a1b38e061e382c61ab87be2eb417b00691a1025c09605c817a07b86de38a85e107bc01a07b430b16885ba8f6a3b605ca0e210886ea33f80528e086f24ee41ef0258172305833a3c78c1e308a8de05e8e1e07b85a216ea39617680c22a380b2b188e5617ea1ad07be8de0a48a8e16e80c216881ee76b429305c80b2b188e564b4848905ec09605c801a21141030409b7605e418b7f485a680240973058c1e30880960299a2a196801a7f987f6)) (q (packedGroup 6 0x2c974500fc57a1cf403b00f801e0d3928e15b820a05c809600e92ae01c8a22b07916645ea8fa15e403b05c837600e878a04b834e4a381e60928bfa00f801e01c856e08281720258a2216daae215e403b02c803e007856e08281720d3928e0258a22b07916645e929600e9746568844900ec03e007856e08281720aa846234a80960d3928e0cf8c1e113a8c60c983ba16d81ca15a85e239c803a069420f2dd840d079c03e007856e082817215a809505cc29e16d8ea60d3928e00f801e06d824a2fe81a206b81722d6820a15b833e079820e02c80ae4ab82ee4a5931a5d1844e33e833234a95b609c901e0728c5228f8b9239e9162aeaaa6697daa4d113cc1e2dd83760f9900e44a83821e142ef02c8bfa0cfa7b65d180720bb91e20bf42ef1e283760f9817e0bb8056a41827256d429fa31834e02b92ad082c29e0d3928e0808d2a082873a07e81f6075801e15b833e116844e0bb83325d189324a5832e3d2445b0d3928e00f801e470a93e4578afa448a6ee09281b615a80a50a7c34e4a3820234a81fa07d81d60a780b2113d28e02b92ae1139746a31900e25e85b5113c0ae4ab928e919915e9fe844ba3185b50a7c33e0bb83ba0cc80b25d191fa24c8e724a584ea3d2411b1ce844aa91403f00f854e046824a00f8a2201c857203b928e2d59422459917a2b4a6c1046c56a00fc03e046846e304411b02c803e046929601c857203b928e0a78e520f08d7a116873a28c90a2438a4f25d191ee113445b25f801e06da5e10a7c29e0a1ad82178444f6108e72b5f403f00f928e11bab7500fc24a046929615c8a3e02c845a11383ca0ed803e94b82d9113c24a1139295116c0b215c824a04692960a1844f394a9ea0f0802255d9745046c11a0d3c46e959411b02c807215c810e04680ee0cf928e02b92ae1e2834e01585620c8871a12a844e44188025d184e29198d7a459905a14d444f0cf811a043834e015832202b92ae1e280b2158871a1c88d1a451960e2f98aaa0dd827e15c82760a882860f38712a01935e26d8e5a0ea434f0d3829e0a1801e113434f01c834e1938652068844f15585750d3c0ae4ab801a1e2a199087c2722cf40af4a380b202b8b5a5039746922a46502bd28e02b872e0d785b650f818102bd28e02c821e5d18b46007834e08ba46602b916624485b5100c2fe15c83dd087c21e08b834f1cb928e0ff8d2a118836e11684624a3835e16d844e640867d087cc1e007872e02c928e2d7940e10085b63ab867e0878e723cc8ee63d1834e48790821048661161cf5a216444f0db8202113445b2158202116435b0de844a10a434f0d68b6a3a9a8323aa921245ea67a9a1834d121c096029820211e422b08898e504cc22a04c412b08a8129089c22a089410708a810511fc22a11f42bf08a8485029c2be02942b70ad80a50aec2ba029411f04780a515ec706029411304480a515cc8aa02941b706d80a515bc5de029456b2a080a50a0c28202942970a580a50a9c2a6029426f09b80a50a6c29a029429f0a780a5153ca9202942a30a880a50a3c28e029420b08280a5080c202029446b11a80a509ac26a02941fb07e80a5068c1a202941af06b80a50a1c286029410f04380a5118c462029411b04680a507dc1f6029427709d80a5151c01e1be4467006846514fc01e1f1430f007830d0c0c5e60c044ef00791e913ac01e48b44d3007916d133ce5e15344cb007901112dc01e402447300790e9110cd12b20443f0078f8d04cc8ee04c443723b88b9030c966030442b25580c10e9c95a030437b29780c10d1c936030434324e80c1047c11e030433b24980c10cac922030431f36080c10c6c896030430b36180c10b5c92e03042c725480c10acc94603042af25080c10a4c94e030411304480c1045c116030412304880c10a2cb72030427323680c1098c8d6030425b02c9725092c0b25cf422f02c95b9083c0b24b841e702c92e906cc01a37041a7afc8ad5062c5d21e5413b007826104dc01e079412f007908d049ed523878c75040c37e58840db05f8055031ca8603040930078271013c03aa3780aa347ab8e262a52d00ec91e02a8d1eae38f32962803a1268efe3be8ba900ec03a2478f2500ec91e1268d1e02aab8e024802200e8f3227b8d5a317807100ee8de02a8d1eae3a58a024803a004802201340bf08b80970ac80a5013d1a61268b720078f329288bce3be89ee26c88d696891ce0b5804e1718d6e2a380a691484860ab80720de895e08e852e81f404f23591ce2dca5a20258c6a0aa80da01340972dca5a22a38e121d184860134093a37a58a2dc80aa347ab8e12680222478f263cc89ee3608e2a968403ba3780aa3478039013c57607482a900be1961b5a1b5008c092008802e347a8de00eeb8e9ed912900bc022024802e00ea74900fc74283d402f008809200ba7b622c803b007803900bc022024801e00b803b049801a412402f008a82230793f2403803e1804023ae68092007802200b803a97a88b202f8d16) (packedGroup 6 0x86586d2016a1aa05087a2040811e43a855218aa17286c8d9a86b8052105870e86d411f323868a96f8ba225882fe1e641031e8a09a86586d21cb875a46790ea426a5be3d990f2868a1b635e8889016c08a127a1aa0508c76034805a1d3875a86581d603587a600090ea157918202189fa0408055016e09a84586e201e80d26ed9bbab1a9d9e32ea1b2016811e1b182e23e9820f0f58799047e1161e8811e0078551047d04285cadaa9179a5d016e09a84586e201ea1960b380ae1e884721838626410a172016a03502be196000811e1e9860e867408b05080ae31d83c21e6814202b8c76034808a127874e1d6a19603587a600089faaac40af373820e1d3875a865a19e43a80ad083ec82328870a94b8c8eb1a87922e883c62584143050a199079e1ae09e9189050e82e87aa1e6169851a45aa14e05081e618a9b2d079ce3687b828e15a8d8e7dcabc687781a702c8391050e82e879916a023851a85380d26f19bce87a8ce2169812a04c82fe0798ca232e8d563e9a1ee0dd836a3639d1e3fe8142069a179079e1e6146a14e87a85a6a0b81e617186127dc823280f41e787aa1e6a0b916a146a14e034808e04a81320bf85060dd83e233885a685ea486466a57a02484e6374818e80f41a7b15816f41d8fa236c412f07781d6410812e00088324008c8e18a862612781e6034ac6a3288d5a05b85ce02192ee1e683b20f5a6bd05bc0d2127808e4bb89fa2f68be2069816e0098055079d0420aa8c76026a87a257852e872a22e88ca22a3668415077c1d6410812e0008832189ac6e07780e2778aa2a12f878d038c1d620cac7e038ac6e18981e614880fa18c83120ac8d12b2083de0e541e70758832189ac6e0ae84d63528d122af8579077d0423e2a03e09eaa2904bc1d618987a204784fe1eb812d063c626075411f0758626063800204787ae80c411f06381d64109002000aaf207799b608e852e14887ae861a112047a179077c00207787ae85e41dfb1b862a00085761eb806701981a71098e35063c1d618a9042000aaf285da1ce189a03a04b814e06381a661885027879f6e41c82323ef82b6a28a1be125a09d075cd2606fc7d200041a76f09bbe0639e1e034ac6e767a1ca87385ea871842686f418f08e852e148a1be872a11a047cd4a344ac823c5811d04be03a865a1be3c5875ab1a9e1e08e807214b8522872a11a344ac82047c79a2af8401046e196183885e87040ff9a882e9035e1fe848852686740c71d9874e1d687629af9bd203184322f79bbe1f680ad031c5826f080af1e9800100ec9ce38d402b0318419000c03a00a80ae4ab928e000838e01c80d616d80feb598ffe34a8bf6579812e2fa9c9903fc0724a5802a00e800203f928e124812e02c8119035c00200e80fe02c802a4a380d64a5849204b811b3ff8bf22fe89160848249035c00200e802a4a38ffe00a928e2fe8bf6092939e04b403b00a928e00080d6288a7da45791220de873a273824a25c8bfa458838e15e82be02b92ae006811a201803aae584527138e120fc81d66d48fd627f85b63cf89f5046c01a00a928e00080d60de873a0e3857a0af89ce09280ae4aba5de34a884a71384f6ae581d6197865a3878fd687f919288040d700a928e00080d6075801a0468d2a0d5803a10ea51a457a46604b940eb5985b500ec0b200e411b00a80ae4ab928e000838e080884a08882be1ce8a3a869885e87e40d7046802a02b92ae4a380020e380d60af8a3a713a93634a40d7006802a02b92ae0cf80020e380d611e8386212811e007848606b88be09ca8bd047c11e04488bd035c01a00a80ae4ab80b2000928e2d79c4e0ae8d2a03b83560e8a6ca00ec80695381a500acf8200aa50a031825e000402b3b585b6000838e0bd40230348131000c22e000928e06f873a00885b63df803aa13a7ae4ab8d2a07780c6166402308b80024a380229fb8d29008c22e000928e3ce803a40780723a9ad3e43291269fd400308b803a03585b60008d2a4078ae20604003008929600a8c4602b92ae08a8bea03585b6007833e3a9a7529a8812e3a480023a2925a156955d008c02a31180ae4ab822a008820e04ba466459917a2d180d634d85b500acc4602b92ae00e836e03585b6008801e0cf873a28e884a2d68ea6b07916645e802a4a589ba1e290160bc80723b78d6600681b20c1402b311803a1ce8a3ab07916645e8b5a03585b602b92ae0cf95a204ba96a33ea699008c29e04b802a079833e33e8b76007a7b6307900e2a885d62b38e8a063925a156a74e008429f00a8b5a079833e919916645e80d616d95a24a5878a26e8ea60dd884a01ca96a3b78e7235e84ea082c116336402b00a80d7a3181e500acc4600e847e07985b63a980d61e283c20f592969d4812e006820a0928c1a6108ace44a841e229802a0e084a6a83420b291a69a43940d700e8c4611f81e63949296441812e91991764368072035ad3d079d2ae31180ad072c99a2cf81320ce41a73198d2905ce926178412f))) (q (q (packedGroup 6 0xb583e22cf926a161409b0198dda00ba9260059042864a23a87d89921bca242084a1d5020c01600b8e0a38785760fe9e3d005c06600b801601f86be020808e3879e3d023ddbe78680a60939e29020c01600b806601f86be020a1467d882460298e1e85b4083145801600b806601f86be34e804301080a501fd30e01bc06e1438516845406f019aae68514017019802e005801e01b8b0e0b1807e85383d60418dda019802e3878e0685685e2858a1660e281b680b8a1aae689f2855899e095407f00b806e0b18b0e005801e02683d60418082142807e3878e06178a1320e281b602b8a1a03d40830198082376406f005801e01b808e02680ca020c02e84580ce3878e06178a1ae86c8d8e0208996ae69311020c02e052810a020a09a86883c2ae682ae04181b5033c6ca1b8879e0f0a099032c02e023801601b8e1e007850a84a8e0617887e684ca13636380caae6a12633d899e916919a45499d227ca02a1978269032c15a06d824280a80ca04c82d661d8c3208940af84da12aae6ab3a849a02a285899e27c8255026d32e847408f005807f0198dd901ec15a6b9406f0058066376806600b806e387a15901bc02e0058066853a10e6ea9ba6128801e17887e6858815a381a166363806e1e7879a1b28aeea96a0ca4c7a15501bdbaa6e983c20eca092a9686e201ea0ca052899e8554017005802e1afa1f638788c21869b2d009c3220da83e1005c02ea49808e1af8d12110806e005820e01f82d60a488c20328fc2058926a1e6802615c8be6b5e822501fc08e01f83b203392d501fe92609f8d12a968abd005dbb60059aa501bc08e00ba87a01b8e1e3c9406f00ba9261bc8442023a87a1af88c23f0837e03f406700b8d4a0198d1201fac6e02380d2a49806e02b875a1e281d62af812a1af861215e82b501bc02e019807e035806eb1b809a1da80dd026c09a07540d7a4990b6352808eb1b849e1af860e15584b2062409ba4990b6352ac6e127869a1a5876a06c407f026806600b80d60aa86be01f800201b80ae04b80e2785409b00b806603582aa1af806e02680df077a179026c02e01980d60aa944a1af809a01f80023448d4a12786a21bb88a2037862a1ff925d037c02e352806603582aa01f800202686ee1af849e344ab0e49740d701f800200b8d4a18486260379042985921501fc06601f8612189818e02ba28501fc02e0aa805a67180661af8d12491806e387a19288ea0528868d921398cf605b406f00b8066344806e01fa0360aa805a49186be671a1ae85ca1a2364814e33d816eb1940c73de800101fc02e352861218980de01f81d6000869204e406f019802e352ac6e42da9263de800201f86be183818a867869a01b407f85caaf21ea876a8674067135802e18480660c588c1019c02e1848d4a019ac6a01f4067184806601fc126016406713e849e007855a185860e05686120218dbe2bb802e352849e01f8d0a1ae8cae2af80661de407f300874e1b383c24b580670b182d6031405b18c82b900bc02e0168102b2a84d6468860e035806613591a201f4103146850a84b407f154806f00087a604640670168c760508b8a183874e32e8d5a35580d615486c6ab48f6e854405b040807e016802e050811e01b85c6075862a1d6900204b806501bc11e050810201f805a00b8576034808e126806e0738de501bc576b1a861618485521838ca2000811ab2087a6829a1fe7dda202881a04201b842246fa56e97041cf15d899215487621d68576000811a1e9a20a1b580521c280fd047c10201f805a00b8142047830215d411f02685c6a1e895e14ba22a88ca1ca084a185040c07e00b86564108616122815a38d809a15a81cd01fc02e01f811e169852a146a22901fc14200b805a01f89920408222079a1c9088c51a85281e71b58051047c14200b805a01f8992040808e1c284c62c081e6146a14a858821285085c67d8842233fa15635eab8e047804d084c7ae23d41e788aa1ca07985c686187ae1529189079e22a33c808e7df806e1088cfe475a2122abab8e0138436047cf320d188cd016c02e05086f202b807e26481023fa8059040e16a146a231016c1421bc802e0168576040874e15486b5040ce721bca52e01f808e040a22a7dfa21226ba8f2047a0ae2b68871047c2deae241031469f62855a16233b8aae2ac84822c0405b05086f200b809a1368ca2016810201fc07e14b9085040ccaa328839d01fe15e1459e2d016c02e050805a2e28b021ba8051016c3c2960402f050a1aa01694c68518512845899286d8ce600b86f23fa8a7e32aa1ae01fa1720228d921e8816e150407f94ba1a286d85521718dd21b09f6a82688820b089ae10886ea01f402f007814201694c686aa146144a116264a1b686b802e040a196393848e15480021e9a19e187a1b238da5f621aa1a235e8345040d04285caaf2079408b1bc80021ad87aa1d2a19d016c142016808a02bc74e1bc878d022c142865808a00080ae1e9875a867408b022a09a) (packedGroup 6 0x3628065026c01e06d856e016c9de00985e1003c01a01e8e3601c807a03680260e08106016ab9a97a86da2a783420ca80fe026849e22881260038b2e2038556135400f1278a9e003a6be09f9cd61e7878e1d3878639b412732b8e6639686ce1808ac21e688ca1e3409b0ca8342009838298485d213588a227b85560268b3e396ab8e3cc409b9848b3a2bb81220268821048c79a045c2d205e40ff041807a036805a1b6831d016c10603f807201e80da009805a2af84363528d4240f8a9e178811e06d827e01b80fa06fa2fa00281260ec81c9016c02613585d204180fe01c807a03683820d082ae0ca81160c788a217881b627189d227b81be309812231090c21848059048cb3e2fb8e5a9a841172a9831e2284107009826503fd10203f807a03680260c782661b640ff01e80da1748d01033cf9a07480ce07e405b11f8059036cd0e38d40cb17f8361027e19e789823a810407b009809e01e80c30a582a6178409f027807b00680264958079027c09e0a6802d027c026041407b17884d6027807902ac61601a40a70488485009c02694b404f4d58001009c026013406711e8015009d102004c01207880260294063a3a870243e403b1728121009c12a004cd1e126803a019834604580120edac820c88026018815d004c49a00e806604582ae15c834644080c2172806234780aa049827e004836a0728e363538d1e02a812609f80121268e4227b8f5621e840a5acabfa47193e9030c03a0198346308849a23389e223c898603f8d8a1c096b100ed10200e406734780aa076403b3088d1e02a812609f8012126806600e8436064818e05f8062015816621d403b01980da02a8d1e049827e004849a273803a3858e0602f80c215d8b3609c81b621e81ce028847d00ec9ce01980da02a8c22347812600e85ca16f8e22278a74e26181dd00ec9ce01980aa308827e3478012126803a0c7818a23c85c630980ca003418b09f80121268bee260813b31696b1019c0da02a8d1e049849a06281e610d89ce23385ca019803a0c789ed019c0aa27388ce17285c634781261268e0636780663c6857e37240db02a8d1e049849a036818a079843627388ce172813a2138e41079c33606483ee0f9836e11f413b02a8d1e38e81da27340db02a8c22347812609f8012126801a0368e3a02f857606d8c2621e81ce11f844604e86f2b0840bf17180bd036c0aa347812609f801212689ca273857610d8166064818e03641df12680c20198b3209c88a2015817e075e87a1fe402734780aa049802607541db9ed8435075cd1e02a812612680560dc81ce03f8436064990d073c3deb2083e906fc2be0054193a1eac82992418f02a8d1e049837223283361c383e5062c1b615a88cd061c2fe10b847905ec01a05e417705d873d05ec072001c0061979ea5001c01e0619ee605e800677241870629ee605e9dca26589a60619ede34780aa064418b00685e205ec01e05e9e921709ea6171818a217860e7b5418bb35807105ec01e05e801a0629ee208d818e06f81b63c9804e3849eda4b3803d06fc53a21d418f05e801a062853a135920a1c080727b18c5e1eb800218a87d105ec01a14e857614e9ee6063817a09b9e21063deea0639ede36690763e890c6788826e77b89f23758c8236c418f006818e14e8575064c6da15e418f0a59e21062ce067bb417b77b9e926189ee905dc17a05d416f36381a502cc0b2064400702c8005051c0b2051405f02c805d01dc0b201d416302c8cfd054c0b25cb414f02c9785052c0b25e2413b06f90a61ea87a68cf40f303c800104bcb9e02540bf18880bd01bca3601b411f30880520c3811d042c01e042412b0af8041049c2fe2dd8435048c2be00b411f1fa8001046d29e00040ff04880fd00acc163e08029042c5c21728649041c56e178410306b81d9038c5d2153acf23e080e238e84ce4a640ff045805503dcca232a935d038c19aa7d8215037c55200040b70db82fe02d89ba212812208240d72aa8bd62f7926601540d300685d202040cf11f802d02bcbbea2d40930248001029c07215b8015026c372087408f10f800101fc0ee0ea807e01c408b02d82a247140833dd854501bca4a281406709880c1010c01a00bc072005c02e0198016410807e03b806e020808e0108516850a15a09480a606b944aa1ea1621bca16a084a149010c08e00b807e01b808203b8016010808a512809a000408f00b807e01b80820059042023808a0009216026c70e19c408b005a172020807e01b87a2022aaf1023c07e0198516858806600b807e01b8082110a092005a142410921615d86ca1c386f2671a16a852a15633c8ab21eb8e4e3a1a59a498408301f80668668516853407f0059042019802e020809a785807e023944a7889e321c386f278e8212787409b005806600b809a381857602b838a18f40cb17489ee9d38dca396857d02bc02e005904248584d61f985761748e06019827e18e863eb1e826a054939604c836a0c898e220082c6)) (q (packedGroup 6 0x7540473dd85ed00edf327b39f0e0589e0500dc01a0088002007803a039803649682e613180a900dc046008801a00e80e60078002003803e0408ed238d82964d7857615580720208d7a00d80566f78a02162403709f80362aa804e118832201293ce191808ab0b404b3568d5e18383ae322404700e828209b81c100ec01a17480220078002006807200e8e0649682e613186160be403b000801e003801200680e1004c0120c2802215e86aa0c78d66000827e006801e1748102012812e068803a49688a20b2855a27b84aa2c2863e1908dae2018be6011805a63984fa12e8479016c4e201ca5462d082fe061847604f8ede47791ee47da5ba417a83614c92b210492a1011c76a159acad00ec022007801215e801a0c7830a1aa804a04b81a200081021748d6600e86761a68e6a39886a601582720e980462d08186138a80e0668f3204f8bf23b791de47ca71e98d87363148f4100eccc6008801e004857a006831e0c286aa012812e068800204085d2016803a13580620c88c5a1b3406300d807211e8c3a22f884a0fd8121016c01e068805609c83a603680460a284fab748c5a40a403b00680220078002040803a0188efa181403b11e818600e404b000801a04085d200881f607e820209b805611e81864d785e21a9803b05f8d8a2fa81d5004c022007803a06881ae09b8d66000801a174801200d804a01384620c8805a1a5886d016c26e0a580220348192b0b8aca03a404f0028b6211e8c3a02888be6398806215813e3b791de47ca5ba98da836608a656052404b00d801a1748002012847a02898e6b1f404b35280360c88abe35284c6342a75a141401300685d2008801e00e81a206b826e0008056012804e13e8abe32a84c6342816600481d9013c02200e826e00781ae068801a174804a000804e11e8abe0078caa1318d0a08f81d9013c01e01c8abe32a84c63428116004c3ba1e28011011ca02011404b0068dee3518d4a350804a18f403b008801e000801a13780f615d8abe3518d4a350803a1558102012c0ce015804722b889a73f87d611e403b3508d4a3518dee000802200685e209f8aaa00e8a220a08e1e191880601180623c940472aa8d423518d6611e836a0ebaa5a2dd9d7600287b612b81ea101a956693a94100ec00a15d80a602584620eb861ab2482da1ed825a0ff84ad000c01e000866a01180f20718e6a00e400301487ea016846e1188022007805200680de00081ba06280920a5802604f804a38d803e3718b6221781b62fc8c1e01386760199ce2054814e3e78d31019d1de47ca5ba98da3523148149016c0521fa81ba5128189011c11a11e403b08080f204981c9008c0d2006828613782760a880ee17885761f9803a37b861e1858046016801e03780261558aee01989ea1e08b323ae842a4d7814200d92d601c8d7a008885e9c0406700684de0f2879e1bc935e3ae81fd016c286006806601693b9019c01a0a18276034803a37b804615d861618782a2037805a0648021016c3ca1e640470028576185861e1f985e2137ab9a34490b602e8abe037855615c811201599060659c2e1e6a3868fea3ee01d9fe900ec00a0a1801a15d85e203482760a88e36359ab9a42d80de00e8192b1b8646b0b846a118879a0b6982245f84ad00ec01a0a88e3a0a185e249e8e3615d90b615687e600682861378cae05c827e09d8f82a1888a23518d4a191884a11e810e035807d008e2f681ca3868fd81f27064013b2b8725002c022002810a277801e03f839a17c800d002c00a0d48099002c01e008811e47a827e231807a00482ca002813a21089ed002d102008809a3508d4a0c7903e01c80fa01b81be0029cde8be83d6057401301e8aba440801e008805a06a811e47a8c22231809a00485c6252803a34489d60f68c26011a86602b8e06316a87a1bb80664b18d4235281321df8056b0b821a18f407b0088e36440801e231811e02680720818de237b813a27b83da13182e60c6861601b8c79008c07a01c810a00841db1e88819000c46600041d31e885d5073e4a200041cb2eb8001071d22200041bb132800106dc30e000419b1e888dd064c7a20d7413704d8001063edea000418b12d800105ec4d200041671e8ab79051d52a00041431e8aac904cc7e2000412720f8001008c09a00881262738e1e365412702689ce03e8d7a1979eb5008d102007807a04785d206e809a06fa7b6049843e000814202c8a56273802204c8d7a08681463848646201884a04f8ede47791ee96ea4f2a0da6da0ef4147007807a06e81aa30e811e6c4819a948a9f62b182160f38dfd050c11e215853d049ebfa005407b007807a071a8f204781260068e1e178870e0508071049d10202682be11f8146387801a137801e178807a24389ce02696b2047a7b613b8126944870e0d2807235e9ff68e4823281f415f2668131051c01e01e81c5049c11e1c5a8f1041e3d68ef9fe60519ec1026c56a02640ff00989dd036c2fe15c83a5019c0721c08062) (packedGroup 5 0x34800e47791f296ea6367118c52919982207a8bf2263801a062817a063acb2073400f0028b5a0008c46034801239c800e3598ede3a88afe2bd813e3a986666088a46711915e459a51a2b4801e00680927958f360058382008805201c891a06f830a0c780321a688a1008c0d2199809239c8e82053a6a200840170348666024800219a84c233582be115400f004800e005800a1268e720008c46034801a024801e00980366089c4645d90da00e814e3a08052a18a6a201c81beb4f83761e2ac1220182f206c403b000801e0098c469718b7604a40370028002311a8ca62781ee2918a3aa55828a0d68255005c01200083520348e7200d88060648135003c012003801500dc00a00080d221890d650fa6367119821005ce72062800a006800231180d2064a6a217884d60569ae6021806a1838612027847e21f82bd003ce7231180160038051008c1d25794017006800201c81be005878a0c183b62a240132d680d2a5aa8763b68ea204f800e014800a03498220008a46711801e4598ad2457a51a1998c4600680c601c9e569cf81be3cd80b60cb8cd5003c7ea0244007002801a0008556186aa36acf87e66b940030108006000800e00780c5003c00a00080220038c46001801e034818a0638026a5580b201c813e314916645e8ede3598d7a00f400f003800200d8f420048b960018146063814a02cad2aa14882e477a7ba146807100dc0060244013001808d003c11a001c01e0038006006800200d838232e8cd2067400700480061268d1200d8cba340401300e800600680220048026055403b001800e35280021278036331819d003c006381800e3e08011001c022001801a00e8e3600680ca01a403b03080070068026008803e00d8caa01282960a0804e384800201c80063f3803a176816a36381a68ec9eae147a2e5001c04a008829600d804600080720068576009803e18380561a686f2064a3f623a852e001405701280220a0829600d80460138e120068576183800201c802600fa86206488ea015805a7739f0205b9ef1016c03e00688ea14ba00290e816e9094057015852e8fa87a690d40577b487a67bf403b0068fce4728c5e1c3ac821bc802600e8056017852e3ee85aa8c1a0d624aa315015de6e79d9e860589dfd00ec026706851600e404f0068576009803e2838e32117861604183667069f3601c404b009802201180360068e3602f857605d81ae1ea84f23be87ea014a86201c862ab0b8c5e11883d2))))) (q (packedGroup 2 0x6802e0038006034814a000847e0238812a0d921e4368181001c00a007801a3e0802a001801213585e215589be01c8d9600040134a68efab3c8f82000801a1678e3a288807219787768e740074a68efab3c8f82007801a87dab96001ab4eae184d5003c00a2d68002) (packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10674 : Store4 := (N (N (N (N (L 4650039322884967428 13040393805 26217623596 4650039322884967428) (L 23798817417 38427 7470925982226448 23798817417) (L 85667 60657319 25005945886 85667) (L 16930540702870 9024756340350174 58555552 16930540702870)) (N (L 37556871 43603 51199006 37556871) (L 12389946041476 25475661 45166636 12389946041476) (L 88621 66969295 54093902 88621) (L 50163359 220447 17620140072972 50163359)) (N (L 72205 36375 54101582 72205) (L 14864921996424 130783 14043777636410 14864921996424) (L 50157223 64349877 30118297676 50157223) (L 20746823 214359 20746823 20746823)) (N (L 4165213707 25473621 30115982432 4165213707) (L 21650814607 118467 55617564 21650814607) (L 24609384083 128747 15418175045690 24609384083) (L 5984022775292528652 214393 5984022775292528652 5984022775292528652))) (N (N (L 99975 13040392777 34142498942 99975) (L 7330465535302792 113355 14592994486288 7330465535302792) (L 24338844293 27576905 47274028 24338844293) (L 17205419664554 131839 29976775718 17205419664554)) (N (L 20573393543 108179 92323 20573393543) (L 40185491 59095765 52506696 40185491) (L 11815437 67490513 48852026 11815437) (L 101059 197931 27963506768 101059)) (N (L 23257750155 114393 58820192 23257750155) (L 15481371 24202299619416 17479751498810 15481371) (L 62750375 65143 30120394836 62750375) (L 14114132489 213345 14114132489 14114132489)) (N (L 54338191 49753 14183106911304 54338191) (L 21650813585 28625445 26890768412 21650813585) (L 24340417173 67499765 8950874281383994 24340417173) (L 15145852569740 213919 15145852569740 15145852569740))) (N (N (L 18094597 28105347729 99868 18094597) (L 76309 128735 47263772 76309) (L 20217226609670 17211874710698 27425544236 20217226609670) (L 30253 206083 58555568 30253)) (N (L 27015844485 8600134121530564 48842298 27015844485) (L 41758355 113365 47802520 41758355) (L 23667758244 32004743344 58813536 23667758244) (L 11428729413 222127 23932753970 11428729413)) (N (L 27560057477 126675 14594746656812 27560057477) (L 49102491 7931769028452512 14177439071260 49102491) (L 46488209 60009 25012299834 46488209) (L 5912387943877871624 197987 5912387943877871624 5912387943877871624)) (N (L 74257 56994457 10877012555792 74257) (L 21650550928 64342693 34139077660 21650550928) (L 24340154516 67237084 29976762380 24340154516) (L 6020121941324106766 215423 6020121941324106766 6020121941324106766))) (N (N (L 43326085 30253879953 26894700572 43326085) (L 28635900563 128667 27420301340 28635900563) (L 10492233063875594 66969323 93364 10492233063875594) (L 25684700831 212253 67223216 25684700831)) (N (L 11279883 61017 52528712 11279883) (L 11015690987656 65119 25012285498 11015690987656) (L 50160295 8813030826419378 27697650746 50160295) (L 8036082504795268 210255 34420637800 8036082504795268)) (N (L 14041896524426 126663 30115981408 14041896524426) (L 81439 54885 93212 81439) (L 21035957896210 33355371 15418174521402 21035957896210) (L 20748875 199021 20748875 20748875)) (N (L 21647138441 63069 14175560022032 21647138441) (L 18979 62771943 17481623703580 18979) (L 13081309170838 13449173917031518 29973626916 13081309170838) (L 8389164252632206 26219716624 8389164252632206 8389164252632206)))) (N (N (N (L 71301 10892384785 51211416 71301) (L 28093784713 63003 12806019642384 28093784713) (L 87715 8671741968485542 27690310686 87715) (L 95803 9024756340341950 58540140 95803)) (N (L 43848327 109267 45172268 43848327) (L 77335 25475613 92312 77335) (L 11818533 130799 55666772 11818533) (L 66944695 198949 23936974898 66944695)) (N (L 3896777221 60951 55617571 3896777221) (L 14864921995400 114335 14181216590906 14864921995400) (L 50157199 64342741 34144844876 50157199) (L 52792967 212315 52792967 52792967)) (N (L 10611335695 23374409 34142514302 10611335695) (L 7824008820896918 124611 58769436 7824008820896918) (L 32662973107 128699 17479759363130 32662973107) (L 15146256012484 215971 15146256012484 15146256012484))) (N (N (L 99979 10891858449 17948 99979) (L 7330465535301768 128733 7471888054907920 7330465535301768) (L 30783396517 31333140680 47798316 30783396517) (L 17205419664538 67501793 29976777770 17205419664538)) (N (L 27015844487 6128983214411523140 92227 27015844487) (L 41759383 59095757 58798176 41759383) (L 28596773 67490481 52522056 28596773) (L 102083 199979 31184732264 102083)) (N (L 23257750149 111303 26219730988 23257750149) (L 8140307 24202299619408 41434140 8140307) (L 16378902432910 64874167 34146942036 16378902432910) (L 5912387943877872708 215393 5912387943877872708 5912387943877872708)) (N (L 41754251 45641 14183643782220 41754251) (L 30241275545 61196997 25012237340 30241275545) (L 32930883237 67496669 8951011720338490 32930883237) (L 15146256009356 210303 15146256009356 15146256009356))) (N (N (L 37032581 59089613 51210268 37032581) (L 11416119813 114331 47788060 11416119813) (L 48057991 25028547102796 28499290156 48057991) (L 30237 208131 29985169488 30237)) (N (L 27017945737 7755433910044820 48793146 27017945737) (L 48049811 113357 25011761210 48049811) (L 23667758220 34422235312 66677886 23667758220) (L 28642218693 214345 34406481970 28642218693)) (N (L 11839114384516 114375 15419380383788 11839114384516) (L 49100435 9022690991124640 14589757504540 49100435) (L 90797 25854391406680 13768907067450 90797) (L 31325522569 204131 31325522569 31325522569)) (N (L 18702439554060 59093705 24196954128 18702439554060) (L 30107057304 60132005 14593515615260 30107057304) (L 32796664996 65661148 29980432396 32796664996) (L 6020685853485732878 219519 6020685853485732878 6020685853485732878))) (N (N (L 51714693 54891153 28505319452 51714693) (L 24333593221 8811378329097370 27688737820 24333593221) (L 49109675 122603 48851002 49109675) (L 34275686071 210207 67223148 34275686071)) (N (L 37558923 45591 53516323 37558923) (L 7610840062175368 48671 28501946452 7610840062175368) (L 62743207 125557 28502960186 62743207) (L 8036632260609156 221519 34423783540 8036632260609156)) (N (L 14041895736452 102039 26894756936 14041895736452) (L 19666394952726 54887 48788508 19666394952726) (L 21043475932706 33355323 17482174757964 21043475932706) (L 54368971 209261 54368971 54368971)) (N (L 21647137417 47643 14587878455312 21647137417) (L 20003 64869095 17482160576540 20003) (L 16930540709030 26267917806686 29974151206 16930540709030) (L 8389164252630158 26220240912 8389164252630158 8389164252630158)))) (N (N (N (L 99973 13040393801 26221293626 99973) (L 7330463521249416 6237280849675981850 14592726050832 7330463521249416) (L 91811 119401 34132786206 91811) (L 25684698795 9024756338244798 29976774692 25684698795)) (N (L 6977933276680327 108227 51206188 6977933276680327) (L 8138259 24422989 93336 8138259) (L 6051088909 122575 58812512 6051088909) (L 66944671 197927 49897632 66944671)) (N (L 6047408653 6165082517612825622 55617603 6047408653) (L 79387 115297 14593533454394 79387) (L 62750379 64342709 30118821966 62750379) (L 102985 207763 102985 102985)) (N (L 38084231 45653 15419384053818 38084231) (L 7824008820894862 8530729332999330 66649116 7824008820894862) (L 25146254995 66975419 17482175282252 25146254995) (L 14321218848908 199555 14321218848908 14321218848908))) (N (N (L 99987 59089615 83484 99987) (L 13381139 113307 8949631693648912 13381139) (L 15691169481860 29153899 25009615916 15691169481860) (L 17205419660442 131809 29975173162 17205419660442)) (N (L 27017941639 6128138514200037396 100020 27017941639) (L 40185479 115421 66662526 40185479) (L 28596749 67478193 53570636 28596749) (L 104131 205107 46219372 104131)) (N (L 27552717445 126681 26220255276 27552717445) (L 15482395 24202299617360 13765120637980 15482395) (L 16380783056014 66973367 15417367117868 16380783056014) (L 5911824443228325896 220075 5911824443228325896 5911824443228325896)) (N (L 41754247 59093717 20438857744 41754247) (L 30241275537 61196965 28501911580 30241275537) (L 32930883221 34425399516 8951424037201978 32930883221) (L 14919441935 211867 14919441935 14919441935))) (N (N (L 43324037 54893201 47793692 43324037) (L 24333593235 108187 25004373020 24333593235) (L 60649127 25028547102764 30109909036 60649127) (L 23069 209815 58548332 23069)) (N (L 13763258682500 8600134121530516 51213370 13763258682500) (L 48053911 49759 28501422164 48053911) (L 23667755148 34420662448 26892341306 23667755148) (L 8036632798268098 212301 34411200580 8036632798268098)) (N (L 14038137640068 126687 17480964701228 14038137640068) (L 49100427 9022690991120544 45111324 49100427) (L 90769 128635 14043784976442 90769) (L 7614145052117128 207203 7614145052117128 7614145052117128)) (N (L 19499129481 59093657 12801165244432 19499129481) (L 30107057296 29151847 14595394670620 30107057296) (L 32796664980 67234012 29972569102 32796664980) (L 6020685853485730830 26210220048 6020685853485730830 6020685853485730830))) (N (N (L 51726981 59089553 30115938332 51726981) (L 28635902613 113245 28494047260 28635902613) (L 61692587 66969319 52521032 61692587) (L 50165407 213279 34401751048 50165407)) (N (L 53288587 48663 53516355 53288587) (L 14864921996436 115423 34139091070 14864921996436) (L 50160271 30722645 30113579066 50160271) (L 8036632797480068 212309 34411208772 8036632797480068)) (N (L 14041896524420 126615 27431627852 14041896524420) (L 19666394952718 6381115388755739682 53516316 19666394952718) (L 10774259677545490 130811 14043785500730 10774259677545490) (L 53843595 218023 53843595 53843595)) (N (L 23798817421 63059 23123220496 23798817421) (L 26147 61198023 23126890526 26147) (L 16930540709014 26267917802590 29975199786 16930540709014) (L 107089 13770105589776 107089 107089)))) (N (N (N (L 71303 13040393745 34134110334 71303) (L 7330465535302796 114397 12806288077840 7330465535302796) (L 20079520533026 27577929 12806023312414 20079520533026) (L 13081846043802 8989227831901374 29973600292 13081846043802)) (N (L 70153 124627 92195 70153) (L 8138247 24422941 48836666 8138247) (L 28596779 62771921 66676862 28596779) (L 17480431529118 200999 26352894020 17480431529118)) (N (L 10342375949 111315 58803808 10342375949) (L 8141339 12391577405141072 15418167181370 8141339) (L 50155151 64334517 34145369166 50155151) (L 14114132549 211297 14114132549 14114132549)) (N (L 41755279 25473609 14045667956808 41755279) (L 7824008685366414 28627557 47802396 7824008685366414) (L 32664021683 65922747 8950599403475002 32664021683) (L 15146256012428 201607 15146256012428 15146256012428))) (N (N (L 6836920372497540 54894225 34332 6836920372497540) (L 7400970914441363 114379 77852 7400970914441363) (L 15692243223684 61707947 26888671276 15692243223684) (L 17205014647962 205711 34418283562 17205014647962)) (N (L 20573393541 6128983214411523092 48788515 20573393541) (L 48050839 58043085 14591654406188 48050839) (L 23801973389 34422247600 55667796 23801973389) (L 100933 208179 14317583900722 100933)) (N (L 27560059533 111255 13770112929836 27560059533) (L 41760403 9022690991124688 14039999593500 41760403) (L 16380783053966 17487962426550 8950872402335788 16380783053966) (L 5912387943877872648 221537 5912387943877872648 5912387943877872648)) (N (L 54345359 56994505 12802261546000 54345359) (L 30241272465 64342725 30112530460 30241272465) (L 32930876053 67237108 29972568076 32930876053) (L 6020685853485732934 213375 6020685853485732934 6020685853485732934))) (N (N (L 51712645 59089609 51211292 51712645) (L 28628560531 128715 26883428380 28628560531) (L 60640903 122479 34136456236 60640903) (L 50165431 220433 32002367598 50165431)) (N (L 71179 45639 52512328 71179) (L 48049799 48719 34138566782 48049799) (L 50160299 32302643 27429214266 50160299) (L 7473132551373956 216397 34414346320 7473132551373956)) (N (L 7189451020506244 114327 27431626828 7189451020506244) (L 9998687764228108 52837 92188 9998687764228108) (L 46488209 33355379 14181223930938 46488209) (L 8177644761352328 209251 8177644761352328 8177644761352328)) (N (L 21647138445 56988313 14038120544272 21647138445) (L 30107054224 29150759 15420031537180 30107054224) (L 32796657812 130687 29976763406 32796657812) (L 7825252091006094 13423421184016 7825252091006094 7825252091006094))) (N (N (L 10231303 7895689420968080 34142485532 10231303) (L 28635900549 25475669 34131213340 28635900549) (L 61699755 122599 53569612 61699755) (L 66944699 218399 34401753100 66944699)) (N (L 53302923 60999 53577292 53302923) (L 14863981684872 114383 13768899727418 14863981684872) (L 62750385 64349909 34140126266 62750385) (L 101959 217429 17620154753092 101959)) (N (L 73231 8670640303869078 28505369684 73231) (L 19666394950670 117411 54041628 19666394950670) (L 25146780339 128755 14593541318714 25146780339) (L 8247326714725514 211321 8247326714725514 8247326714725514)) (N (L 28093784717 63051 25002275856 28093784717) (L 84643 64868007 47791134 84643) (L 16929599868054 26267916754014 58548384 16929599868054) (L 10892384841 51195932 10892384841 10892384841)))))
set_option maxRecDepth 524288 in
private def p10674 : Prog := (q (q (packedGroup 6 0xdd478303181b9179c53e13084120d88781036c1ce035c0d6036801d0dec5e60de43df10083dd0ebc35e0eb47230ea835e11647071ae87121c146f314b83ce0f180360dd46971a582c611344ff13f86f11c5c7161ae87071a683461c146f713686f5059c1661c847a71ad87a31a485711e2c3820f8478703483f11dfcb96115474b1d285911bfc6fe1df47831168b921dbc79213747230b0811d140c5020f84163058811d157c722157476b168878e0ac43df0ec83dd118c2be0bc43732ea846204f83711c9c0ce18046f7154846504bc4e204b456b15a8b8d166c19a1e242bb15f8bb90adc56a2f341bb15d81b90acc56a16641fb07e82b9088c1fa0ad420f07e82b107dc1f608841f307c820d0f8c56e0f8445f110845d115c442115459715a859515cc5721bd41bf15d81bd1bec5721be46f315c86f10fac56e0fa43df15b83dd0f9c56e0f946ff1ee876d122c7c612246731f187c1142c7d214245bb1f48769163c7ca16345ab1e985b9163c7a216e455f1ea85b9142c786142448b1e08489000c72600041b715d81b5137c56a1634313137855e0c4445315c86fd076c71a076421f07f821d0dac3520da43770d48375113c44e19c411f114811d169c57a16a459f15e85a5119c57a167444711184650efc35a0ef436f0d4836d0dcc3520dc43ef15f83ed0fcc57e0fc43f715f83f51c3c5821c347031608701072c58607241c716181c51c1c5821c146030cc8601073c586073467f1a1867e18c412f05e818204b84e5155c57a155459315a85911d9c1d604e44771f187650c5c55a0c541db15681d90d2c7121ae84750bdc6ba0d282f51f5c7da15c87d61bd47cf15e8bc51d5c71a1de447716087cd064c5461ad819211cc75611d847208641db15e81da2f2464316086421c084b20348bb91e2c4d21ad875508cc4e208c445b11084591dec58615684ea07585a51dcc3a21a9476315e85a6167874f10e81e11c8c0021e287210cfc6c60cf43370af832e0d981a606a833508cc68e08c473315d8731044c2aa10d81111ccc48606d433f0cf82f502ec58202e472f0cb83651c2c57a2f2463b1d8872d11ac7da1dc43671b186390c5c71a10b42f716082f50c4c4460d942f71c4870908fc6761c4851508cc4461588469086c57208640b302c831228640b328482f62508a160af82f21b1831606a81a614a830e02c857a211884a05784ea0be82321a5823e08985ca007868a04d82e9180c58605a81a207343a319d85150c4c32626a40b326a874e1b1831202c8a16211884a28482be0c581a606a81a207a81e60cdc15e0bc82fa12684e6089817e04d801d0c4ca160c4834628b431328a856a1a482f628686b61bd87d61f6878e2f389a90bdc32e28542f30bc84ba0bd421b0c481b505cc15e138817904ec58618040bb0cd80b902cc94204e857a02c84ea2f0413b25089aa28a80b2285815e04e81722848a162118326286821a0af802a0b8413b15a8bce1e487d21de85461348139086c2be0ba82e21a2821904ec1220c98a1a1b18a1204e8a26110845e19d86e502cc55a25083a226a8a2a15a8bce1e487d21cc8a160578bb627e818e23e89aa14e8a161598a2202c808e2cf81ae0c986d60488a1a2ef8a110e8c94226a8a2a15a8bce285815e1e587c61d987921f4877a134853a15985622888a261108bd6048817a06184ee0138a1e10483620e886a21154bd71108a16057856a2f387921f4877a134845a0d88a1e2e6c0662e64bb7146850e2ed8a15139c05e014801d10bc57a10b84e61674bd304886760ba470b19187092f3c4d215185912f2c43a16a4bc715685a511ac13a11a4bc31c685a52efc2be0ba4bbb10783f52edc3420714557155842616741ef03381ed2ecc51a14c86e51edc4461ed47431d887412e1c32e0be45b71f685b51e6c5860ce8b851cdc79a1cd4baf111855e11a446311184690d9c3661184bab11184611f3c6461c0463b0af831518cc63218e85c91d5c5721d5479b1f6878d16dc57216d4757164878e1f685b71cd87d616d474f0c98a191d2c78e1cfc7da1f546cb15986e1180c33205a8b8517fc57606681b516dc1b612186f516cc15e05e45af1e6873d0f5c7d21cc423318085fe12f40bb1b2869a1c140b302c800602e407300f81f208c822216b85b608383d601c423307c874a1d387ca1f387461d5820e16c807301c82311edc55211a43d70f587451baca360c989ad1b7c386007461b06a81a600745eb18685ea18a85ba1ec87ca1e845171b785161ba437b0d483791cac72a1ed47af1f287491d6c5ba1ca87ad1c7c71e1d64ba317881fe2e84ba707f82192e8c03208647530d4803a17983710f5c7ca1d443cb0f585120f245a31f6873510cc57a13984321684b9f13b817d2e6c4ee0604b971e48b931f487792e3c54606b858e1cc87d21e443c30ec83c111ec48611e86f50c6c6c608d83192e2c6c61b943131bd873e1e687e5061c18612781710c3c31214c830d2e1c1a20714b8315a84c214f8591) (q (packedGroup 6 0x25383261e9893d0c4c6ba05b430313482b62e0859224e85421a3831224c42fb0be83261c189250bec70625c42771e8850606d416f1a683460be830209d8b49032c05605b80c90f6c2be0cb87da0b1c32a02c422325f832624b420f0c989ed056c15e061815a0b1411f069811d046c20e04682210f4c19a1e043af0cb87d90dfc37e0eb43b30d883d10dec3b20de43d3132854a115422f1a2822d0e5c4d6152836211586a20e543bf1c6841a1bd434f03187420d3438718783bd0dec4060f8434f10583b2122431f13687b50c2c3561b742ff1c686e10bec69a0d1870d09bc3b209b40bb1c480b90b8c6ba1c486e1087c032087415317085c61a7815100ec03a0de42df0d889890b6c79e0da42d7126849e0be42d31a48a650b2c49214d42c709e84e50a3c402212421f178821d0a2c41e19287850a1c21209a423b10483621df84dd08ac23a08a85c90a0c1fe0b8427f168873e06e85061e842730cb8461054c35611284bd025c092025801d032c0ca0898271047c2ca054811d056c49a1ee404b056804909ec20a08082fd09cc386012426f110854a142425b20b882a00742570578181072c16a0d081c9094c54a116424f1c686c9011c202011424b0cc86fd01cc4da01c424706885861b1856614d40770ec8075086c4da1548ba907cc5321b840b710d80f1029c00a00580a602d819710a80f9041c6c614d4103040840210488d1040c8d610288cd03ec3520d687c503cc3520d5806613b83a903bc3520d685660f440af08d82620b5830d01cc552111403f18f8636172402b01c802a00f821a2e880b22c182562bc407315e858607a803e00a80fe03e8b2603b8aee01c8b2e0f6857e02c832a26f407303e8b2201c803e094830a08680b20b58b0a09182562c6407304080ae2bf858616080f20d3802a12a84ae0bf81f20a48aee2cb85ea03f80720f68b25040c0ae2bf85ea16180ae2bf802a15e84ae12480f608682da23e40af00f80b203c826e02b865604040af12a80f2161858209c84a609f86060d381960b1820a09b802a00f8522147850e188821a1b8868a17282aa196801600283520f180ad040cb1e0938b3503ec0fa00a40f32c880f200a40fb03e85e903cc28203e8b0100ac02a0408aee040828e09e802a2c88526148824a03c81060b481f20a1831d092cae22c2824a2bb82862c5402b00a8b32040c1020a341f7224888e139417f13585b900ac28e04084c202f8029041c57a12b858612488f900acae205f85ea00f810600a85ea12a858215e84ae161849208682d60b782fe0d381e609481f5041c5ea00f857a12b8586124802a0a486620418942086402b19485da042802a2e9417f00f817e02c425314885260a2831d040c4c21498522040819609b831d05fc252096410317a810215e8586079852212b850e124817e0b686e5065c4aa16084ae1618195130cae62c885ea09e810215e84ae1618492094821a250825b0968b0d0a3cade09e825a2c1427b00f80b108bc68217240f303c85e9011c5c208b801d010c0460108295059c12a05941f7198810605f407315f858215e85862a28a0629c88962a3403f07d824200f82a217a8b022bc827a09b82722ba8afa01c8af500fc1f600f808209a428317a8b0107dc1f6149852208682d61f4421b148850e1b941f712a84ae16181f608682820c9899613082d20be428307d82820a38326130c57a160849227189ca166854214f89ba270868e2eb428f161828d0a0c03e020821a12a84ae0b482fe0a08272099428f0c98995097c53e166421b07d832626c41f729489b615f8a721618a0215e8a7a00f808214884aa12b850e063894e08c8a7613080ea23f82a209986e60b582fa0a082fd07cc4aa16084ae161834e0a382fd065c34e09c82fd00fc2a609782622c885d60908b2a17481f21d187ae0a182820a28aee2c48b2e00f81f5046c66e046819608645d709782a62c241f717b81f5167c18e15181ad097c25e175859e15e858607a81022b849430b788fb05f81e5175c25e175859d225c19226f476b0318a7117ac57a16181e9167c25e15e8586079852212b850e124859e05f45d715e858603d81e9167c2de1b9425f2b7825e2bf43a713a859d03ac0c6103876a06e40770e0840a0f8402700980ea01d402f0e985d600b8375133c4ce0ac45cf17385e91cdc46e12084de1cd81b51e7c5de14545bb10485b90b9c68a0b9463b18e879d1b6c896209808a1fc468715484da167456315886861b6484b15084dd01dc07602a476f08d826116ec36214f83c2067c5ba1db41630678161211c23609947db08d830d1f5c64619745fb152845d17dc5fa17d84bd1f2c7ca137445b0d884591f4c2360c746f31a285151b2c31615684261bc86c91f2c7d61e347c715983c51f0c55a1ae86e11e2c51211947770d685351bfc1a20d9448b03187890e7c54a0f086fe115436f11d848a0e781460db47431dd874206e436f013818105dc49a12e817500dc0360db47bb12e81791eac5de) (packedGroup 6 0x18080be0cc813a068858a01684ee074818202287f9002c1a2162800a0068016004825a0ce831a1e681ce003889a07480be02287f5060c1a2060889d039c23a0cf888214e80e620b82530928825093c32a22840e7039823f22b824a22e40e7068840208f8332180824a02f831a1c986da03987f108fc1a21618152055833a0c6832a200423b0d6844a091410715e835a112855a04141bb06381b9086c0662e74143027810d01cc352002801a01c821a1a38141077c326208410310a809e0f240cf07480cd03bc4ea07787cd029c0a603b409b1b18586068809903cc3fa03c810107cc51a07c42271568465083c71a15687621268349082c71a15541ef1a081ed081c6861d386f5080c9f62ad8aca0ca83262a781a62b441fb077802107dc7de1ce86b611e85fd033c0ce07241ef1af8695022c54602280e70398595071c20a08082f1064c19224441bf0688181064c8f60c9832a245890a0698901060c33a0c64173134874a1e940fb109871a15686e2145824e14b80f9016c16a003c1c607b81cd001c00e0018069007c4ee0c2801e01683a9039c63a039416f1a3851504bc46a1cf812d056c2a600f865d04bc3ea0f9847e13f411b1318251031c40e16580c61e34117168873e1be84521418731043c2360a8826503ec5de0f140c711a85a203181be06e8482140409b112877501ec22609c406f0828281017c2aa1f540530c98ab1013c5662e24023017816e014820602680222988a4a08c82be047804e159842a0ca80b20ab809e04381160f3807a07d404f0818a920e28a820d8804e0ca80b20ab8b4d013c7520b98369008c09a017818e05b805213585460ad878e1e487961688b9219c84760cf80220b48a3208c81b6297848202e8a5a159842a2e2832a19d80b21a984560ab838e2d44023014816e017809a0ad878e1e48b920cf8546135802210a80fa013827e02f8119013c56629382320478b8a2a58676115845e0d781220f183ba056402305b815e014805e063809a0ad878e16887922e4879611d833e15184d615d81921a4847206d84fa1ac86ae120814e05281fa214884e215885a28f84120e58a46138817204b81820db812201b804e184860e15a855e008839907ec05e06382b61e385a201484d605b809a15187922e4879611d833e06481b6052848209f80be11c86ae1ac86920c182320af820e184860e08e887a21d858e16a87b21c7862607e8b6108ec4120e5888622285aa1c781fa2d98b5e1968b45064ca4e2a182320af8a961798bd208e409b081805e044805e0c9809a014805e0ad879611d87922e4878e168818e05b8a3629f823209f8a7606d80be12080ba29b842a046c32a02c82ae027810d02ec4120e5409b01787060c98a51017c9b2014816e08184d6017830602e8692271809a133878e1e487961cf8b9219c84761e8850613c86b21ab8736207881626b82320af89c20e589ba159842a2e28b5e19d811a1a9875e184860e1d6409b1b1838a0fe840a10489ae26f89ba08c83b615983ce0f186e602687a9017c16e081805e27289c626d89ae166823214f89c105dc78e1cf89ca1e989b5017c16e057820601486ba1c4869a190870218b81762dc86a209e8b760178b6e10a81922908a3e2928382133878e11a83dd064c68a1a0882218c405f1c4838a0e4838e2ce8b6a0178352177867e0dd41771c4864e2db89c610289bd02ec0ba272416f081891e05b895625681922538176252420f0ad879619c87920f58546063805213586a619d82ea04881ae0ca808202c82ae1458b56194810d05dc3da251416f0818946247816e0f6894905bc91e252894e25582b61e385a217f81460c441130c98a79015c2de26040530818056014811201984ee0958a61047c12a04741130148056044816e05d820e273417713b806608c82562e689e227681462e0878e168873e09d41130158052044816f0ad878e168818e2e6814606d411304480ba26c40532958a3a044805605b805e014886e21c861a1cb416f2958a3a015815e04482560af849a2e14113015816e04481760838326277417713b80660958ac1044c05605b81760448326083823e14f89da08c82fd08fc59a278411308389d60ad80661e38ac609f80be0444177015817608f825e0bfc326273425f08c8b9a05185fe168878e0ad8b82276423f083805505dc05608384d213b80662a8823205d8aba108823e1e48b922af853e2e6818612d81221c8423f0ad8b822794177015806605d820e2a8823213485421648abe1e48b92048823e17e417705d8349083c06613b825505bc16e2a98326274416f015823205b8a6a083832627c825e27a416f1ae8a56057816d081c55a1c68709015c05608182fb1b1822315682fd081c55a10c822106ac68e0c741a70af83ad015c05625540630ca88a5015c9460be89520c0878e168894a0aa84360af832e0d9830e1f6818a06981aa08181ba02f8112043805601880a600742fb25482fa259832624842fb0c0878e1cf82fa))) (q (packedGroup 6 0x1864037000899d00cc002208402b0008819009c232008c00226b401f01c80f9006c00226c401700088e1003c002266400b0a280d219282ba14484961d84007267899a0d889a5000c32a02c8006000802601540070c9801a00281ea0008036001815e0c440070018a51000c2c6090802a0ad878e168801e00181ba02f818e06d814e0528486120814600d805608c879611d87922e4854600282a6008817216d811605f886221a8a761ac86ae18b80020058a6e02e8a6a0328436019821a0398109000c006219885e063802a0ad879619c87920f584d2006800a07a88fe2d6800e03085ce00086a61ca867a18a4023001806d007c00600a85460068a0a05c8a01001c2c6015823600d811e00a82b61e483d61e385a2006800a0a9805a06381b606e814602f8232211876e020803207f821616781220018022050808602480fe03d803a025801e01080460a5804a18f863600f84b208b8075011c0460a48616198404302b8051001c1ea0a9876e08581fe211803208d818605e84ee001806a02a8042013868200f405b01581a600689fd015c32628d8a320cb82c608d80520a9810d014cbb20c6402b002802a0c9832a02c8a620698a7900ac00a29240270a885821c486460d286f2199849a12e84a201f805d006c036023805202d854605c8a5200680b6151817203388fd006c0260ca80b60ad879619c878e151800a02c801a1518172294402702d86e9006c1ee026834205c886221a80e211a84d21a4805a02f80de0358a72084811a10386761a2812e1a9862e18282a605680a209886622d2826a1b586d229b801a10f818a020802600a809d014c32a00280a6014824a0444053002805601440a70ca800a03183262b0409b04a82c2058408f0ca82f6031806f0c98a7d016c1560d081c607b858607281ce14a85322ec81f21a2803e0364057002815100dc32a02c805a015803615181722534057015805b25281be0cb800a07982a62d2403700d81261c180e9015c00a03c40370cf897a069896d002c2c6016803600281fa029805613286921c6843a0ab866619a862e18281161ef8771015c2c6015803600281fa156871a10e82e208882ae145881220386c2026405700d800a07e81b2083896d002c2c6041805a0238192153803601581b204081ee13286921c6806208886f2145800a1aa86761e887de1f88b9219c845e1a98122182806e05641030be808e040410705b808f0be832600d805606c806208886aa1e887e616b876a06e40631c6841a004405704c80560be8165015c0561c582fa00d81b201683262b6871a0c580fa13285160048ace08086760fe841a02383620e78ad5015c1320be813900dc0360be832628040371d580360c983160be897d00dc32607680620c5871a01680a613282fa2378982015808e105803610689860e8839d00dcb7e00d8b41018c0fa016c06208c82fa04f805a07e810504fc05a06382fa018823201c83261548aaa1c6842e0ef8aa60d38aad016c2fa01882321548326283871a01640731368209018c07213685521c6842e155816a04f8062251416f0be810504fc71a05b896101dc6ce01d41331c487c1005c2ae005406315484da1a381aa0dc813e04c85be1588532018416b1c68205059c32624640db0a9834205a818a06081ce05980da0378212028801a09841830d0816a0628166060418b0d081ee14681c21b9829e0a6868a08a418314d80da1b5811905fca521668a61054c1be2a6413b0c98ac5049c326264411b04d82120bb410f098821e09941070c98905040c32624340f30c9898d03ac32625c40a725d83260298989039c12a02540c706f80b1028c0a20a140b706f82c5029c96a069832a257409f0de809e11b819d027c37a0df83c1021c35a021409b08b866617c8669021c356021800900fc64a002803d022c56e09b407f10d807d021c41e0fb407f17d861501dc2ce113406305a8342036405b07583a500bc99607589c500ac48e0b2401b01f8385005c09e10a8102198802e042400f153808604981ad002c00e0be8009004c55a169822613a81e1002c00e1b1800a220835a112801600684d2216802a0168692004818a13d8506063853603187ca1ff87ea15980f1004c882002800e006885a13480ea01d80121fa832a1fb40130038882002801a21684d203a806201d80120af81b200881e608c80b603c82b21e48b9221f808a026824e20d409b0468bd20ec408b20c832a2274013004882d01dc00e002888213480ea01880761fd880622e810e08c80b602088be05f88b501dc1a6003406306580a606987f5016c83e231832a06988a9006c83a23088b20698061005c33e00340130ca8899002c012077880a00280160068841005c8420688105004c8421618156004801601684ea1d98151016c00a2108012006c83a06f8061005c2f62104013210800a0778756232400b210800a003c1de21a400b026835a1128246039823e12784d222084020a3878e11a800a18080be01d8252) (q (packedGroup 3 0x1a485721f985ae00b400b0e98686002402f0f4802e247401f0008006272401700089c5004c00226d400f004841a0378041002c3161c6800200782fa002893224b892a0d882da0c8803e2de400b0008939001c04a005871a10e86f603b800200781da0c582da00d800e0018b7e0ff800a2684017012871a00080161de88d9012c04a06c80021c6843a1bd80ee24e801e24c83160b6892e0d88b7e0ff800a24d404b06c800223682fa23a86b606681f6239801e00088ee08c8062064808a23c40431928041011c00224740430fd83f2125878900fc2a602c403300c833500ec032) (packedGroup 2 0x18002003800a05d4007000804600180162e08026270400b0068002247832e001802a00280220af836600c82d601e803a07a813616c400b0008009003c7060064007000871a001400b09289ad001c00604c89c9001c00a00180e2106800d002c6ee007855a00289be16282fa00486b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10674 : (runProg 5 (evenMask 217) (s10674,get4 s10674 0) p10674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h30 h32 h60 h64 h78 h84 h87 h118 h120 h124 h126
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xac:=zu 35 0 [39,51,3] (by decide)
  have Xad:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xae:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xag:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xai:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xaj:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xak:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xal:=zu 35 1 [33,51,3] (by decide)
  have Xam:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xao:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xap:=zs 35 (by decide)
  have Xaq:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xar:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xas:=zu 38 0 [39,54,6] (by decide)
  have Xat:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xau:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xaw:=zs 39 (by decide)
  have Xax:=zu 35 0 [33,39,51] (by decide)
  have Xay:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xaz:=zl 35 0 [34,39,43,51,3] (by decide)
  have XaA:=zl 38 0 [39,36,34,46,54] (by decide)
  have XaB:=zl 35 1 [34,33,43,51,3] (by decide)
  have XaC:=zl 38 1 [39,36,34,46,6] (by decide)
  have XaD:=zl 36 1 [37,38,32,52,4] (by decide)
  have XaE:=zu 39 0 [38,37,35] (by decide)
  have XaG:=zl 26 1 [27,30,18,10,58] (by decide)
  have XaH:=zs 21 (by decide)
  have XaI:=zu 30 1 [26,22,14] (by decide)
  have XaJ:=zu 22 1 [20,18,30] (by decide)
  have XaK:=zu 24 1 [25,26,8] (by decide)
  have XaL:=zu 17 1 [21,25,1] (by decide)
  have XaM:=zl 28 1 [29,30,24,20,60] (by decide)
  have XaN:=zu 21 0 [17,29,5] (by decide)
  have XaP:=zu 22 1 [18,30,54] (by decide)
  have XaQ:=zu 15 1 [14,11,7] (by decide)
  have XaR:=zu 25 1 [24,17,9] (by decide)
  have XaS:=zl 18 0 [19,16,22,2,50] (by decide)
  have XaT:=zu 29 0 [28,31,21] (by decide)
  have XaU:=zl 21 1 [20,23,17,29,53] (by decide)
  have XaV:=zu 33 0 [35,37,41] (by decide)
  have XaW:=zc 11 (by decide)
  have XaX:=zu 23 1 [22,21,7] (by decide)
  have XaY:=zl 15 1 [14,13,11,7,31] (by decide)
  have XaZ:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xba:=zl 20 0 [21,22,16,4,52] (by decide)
  have Xbb:=zu 30 1 [28,26,14] (by decide)
  have Xbc:=zu 22 1 [23,18,30] (by decide)
  have Xbd:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xbe:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xbg:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xbi:=zs 28 (by decide)
  have Xbj:=zu 21 0 [20,17,29] (by decide)
  have Xbk:=zu 30 1 [26,22,62] (by decide)
  have Xbl:=zu 22 1 [20,30,6] (by decide)
  have Xbm:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xbn:=zu 24 1 [25,26,56] (by decide)
  have Xbo:=zu 17 1 [21,25,49] (by decide)
  have Xbp:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xbq:=zu 21 0 [17,29,53] (by decide)
  have Xbs:=zl 22 1 [23,20,18,6,54] (by decide)
  have Xbt:=zu 15 1 [14,11,47] (by decide)
  have Xbu:=zu 25 1 [24,17,57] (by decide)
  have Xbv:=zu 18 1 [22,26,2] (by decide)
  have Xbw:=zu 29 0 [28,31,13] (by decide)
  have Xbx:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xby:=zu 33 1 [35,37,41] (by decide)
  have Xbz:=zu 23 1 [22,21,55] (by decide)
  have XbA:=zl 15 1 [14,13,11,31,47] (by decide)
  have XbB:=zl 25 1 [24,27,29,17,57] (by decide)
  have XbC:=zu 20 1 [21,22,28] (by decide)
  have XbD:=zu 30 1 [28,26,62] (by decide)
  have XbE:=zu 22 1 [23,18,54] (by decide)
  have XbF:=zl 33 1 [32,35,41,49,1] (by decide)
  have XbG:=zl 24 0 [25,26,28,16,56] (by decide)
  have XbI:=zl 26 1 [27,24,30,18,58] (by decide)
  have XbK:=zu 28 1 [30,24,20] (by decide)
  have XbL:=zu 21 0 [20,17,5] (by decide)
  have XbM:=zu 30 1 [22,14,62] (by decide)
  have XbN:=zu 22 1 [20,30,54] (by decide)
  have XbO:=zc 4 (by decide)
  have XbP:=zl 14 1 [15,10,6,30,46] (by decide)
  have XbQ:=zu 24 1 [25,28,8] (by decide)
  have XbR:=zc 0 (by decide)
  have XbS:=zl 17 1 [16,19,21,1,49] (by decide)
  have XbT:=zl 28 1 [29,30,20,12,60] (by decide)
  have XbU:=zu 21 0 [29,5,53] (by decide)
  have XbW:=zl 22 1 [23,20,30,6,54] (by decide)
  have XbX:=zu 15 1 [14,7,47] (by decide)
  have XbY:=zu 25 1 [24,9,57] (by decide)
  have XbZ:=zu 18 1 [22,26,50] (by decide)
  have Xca:=zu 29 0 [31,21,13] (by decide)
  have Xcb:=zc 5 (by decide)
  have Xcc:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xcd:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xce:=zu 23 1 [22,7,55] (by decide)
  have Xcf:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xcg:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xch:=zu 20 1 [21,22,52] (by decide)
  have Xci:=zu 30 1 [28,22,14] (by decide)
  have Xcj:=zu 22 1 [23,30,6] (by decide)
  have Xck:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xcl:=zl 24 0 [26,28,16,8,56] (by decide)
  have Xcn:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xco:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xcp:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xcq:=zu 21 0 [20,29,53] (by decide)
  have Xcr:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xcs:=zu 22 1 [18,30,6] (by decide)
  have Xct:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xcu:=zu 24 1 [25,28,56] (by decide)
  have Xcv:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xcw:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xcx:=zc 3 (by decide)
  have Xcy:=zu 21 1 [23,17,5] (by decide)
  have Xcz:=zs 33 (by decide)
  have XcA:=zl 22 1 [23,18,30,6,54] (by decide)
  have XcB:=zu 15 1 [11,7,47] (by decide)
  have XcC:=zu 25 1 [17,9,57] (by decide)
  have XcD:=zu 18 1 [22,2,50] (by decide)
  have XcE:=zu 30 1 [28,26,22] (by decide)
  have XcF:=zu 22 1 [23,20,30] (by decide)
  have XcG:=zl 33 1 [32,35,37,41,1] (by decide)
  have XcH:=zu 23 1 [21,7,55] (by decide)
  have XcI:=zl 15 1 [13,11,7,31,47] (by decide)
  have XcJ:=zl 25 1 [27,29,17,9,57] (by decide)
  have XcK:=zu 20 1 [22,28,52] (by decide)
  have XcL:=zu 30 1 [28,22,62] (by decide)
  have XcM:=zu 22 1 [23,30,54] (by decide)
  have XcN:=zs 34 (by decide)
  have XcO:=zu 24 1 [25,26,28] (by decide)
  have XcQ:=zl 26 1 [27,24,18,10,58] (by decide)
  have XcR:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XcS:=zu 39 0 [38,37,47] (by decide)
  have XcT:=zu 7 1 [3,15,23] (by decide)
  have XcW:=zl 62 1 [63,60,58,54,46] (by decide)
  have XcZ:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xdb:=zu 54 1 [55,62,38] (by decide)
  have Xdc:=zs 5 (by decide)
  have Xde:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xdg:=zu 57 1 [56,61,25] (by decide)
  have Xdh:=zu 6 0 [7,4,14] (by decide)
  have Xdj:=zu 14 1 [15,12,6] (by decide)
  have Xdn:=zu 39 0 [37,35,47] (by decide)
  have Xdo:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xdq:=zu 51 0 [49,59,35] (by decide)
  have Xdr:=zu 63 1 [62,61,55] (by decide)
  have Xds:=zu 3 1 [2,7,11] (by decide)
  have Xdw:=zu 55 1 [51,63,39] (by decide)
  have Xdx:=zu 5 1 [4,7,21] (by decide)
  have XdA:=zl 47 0 [46,45,43,63,15] (by decide)
  have XdC:=zu 6 1 [7,22,38] (by decide)
  have XdF:=zu 61 1 [60,63,57] (by decide)
  have XdH:=zu 39 1 [37,35,7] (by decide)
  have XdI:=zs 9 (by decide)
  have XdK:=zl 52 1 [53,54,60,36,20] (by decide)
  have XdL:=zb 0 4 (by decide)
  have XdM:=zu 3 1 [1,7,35] (by decide)
  have XdN:=zl 41 1 [40,43,45,33,57] (by decide)
  have XdQ:=zl 55 1 [54,53,51,39,23] (by decide)
  have XdR:=zu 5 1 [1,21,37] (by decide)
  have XdU:=zl 47 1 [46,45,43,39,15] (by decide)
  have XdV:=zs 7 (by decide)
  have XdY:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xea:=zu 39 1 [35,47,7] (by decide)
  have Xeb:=zu 9 1 [8,25,41] (by decide)
  have Xed:=zu 54 1 [55,52,62] (by decide)
  have Xeg:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xei:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xej:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xel:=zs 14 (by decide)
  have Xeo:=zu 7 1 [6,3,15] (by decide)
  have Xer:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xet:=zu 39 0 [38,37,7] (by decide)
  have Xeu:=zu 7 1 [3,15,39] (by decide)
  have Xew:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xex:=zl 62 1 [63,60,58,46,30] (by decide)
  have XeA:=zs 10 (by decide)
  have XeC:=zu 54 1 [55,62,22] (by decide)
  have XeD:=zu 5 0 [7,1,13] (by decide)
  have XeF:=zl 11 1 [9,15,3,27,43] (by decide)
  have XeH:=zu 57 1 [61,49,41] (by decide)
  have XeI:=zu 6 0 [7,14,38] (by decide)
  have XeN:=zu 39 0 [37,35,7] (by decide)
  have XeO:=zl 7 1 [5,3,15,23,39] (by decide)
  have XeQ:=zl 51 1 [50,49,59,35,19] (by decide)
  have XeR:=zu 63 1 [62,61,47] (by decide)
  have XeS:=zu 3 1 [2,7,35] (by decide)
  have XeT:=zl 41 0 [40,43,45,33,57] (by decide)
  have XeW:=zu 55 1 [51,63,23] (by decide)
  have XeX:=zu 5 1 [7,1,21] (by decide)
  have Xfa:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xfc:=zu 6 1 [4,14,22] (by decide)
  have Xff:=zu 61 1 [63,57,45] (by decide)
  have Xfh:=zu 39 1 [37,47,55] (by decide)
  have Xfi:=zu 9 0 [13,1,41] (by decide)
  have Xfk:=zu 3 1 [7,11,35] (by decide)
  have Xfl:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xfo:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xfp:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xfs:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xft:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xfu:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xfx:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xfz:=zu 39 1 [35,55,7] (by decide)
  have XfA:=zu 9 1 [11,1,25] (by decide)
  have XfB:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XfC:=zu 54 1 [55,52,22] (by decide)
  have XfF:=zl 11 1 [10,9,15,3,43] (by decide)
  have XfH:=zs 57 (by decide)
  have XfI:=zl 5 1 [4,1,13,21,37] (by decide)
  have XfK:=zl 14 0 [15,12,10,30,46] (by decide)
  have XfN:=zu 7 1 [5,3,15] (by decide)
  have XfQ:=zl 62 0 [63,60,58,46,30] (by decide)
  have XfS:=zu 39 0 [38,35,47] (by decide)
  have XfT:=zl 7 1 [6,5,3,23,39] (by decide)
  have XfU:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XfV:=zs 51 (by decide)
  have XfW:=zl 62 1 [63,60,54,46,30] (by decide)
  have XfX:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xgb:=zu 54 1 [55,38,22] (by decide)
  have Xgc:=zu 5 0 [7,13,21] (by decide)
  have Xgd:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xge:=zs 12 (by decide)
  have Xgf:=zs 47 (by decide)
  have Xgg:=zu 57 1 [61,49,25] (by decide)
  have Xgh:=zu 6 1 [7,2,22] (by decide)
  have Xgj:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xgm:=zu 39 1 [38,47,55] (by decide)
  have Xgq:=zu 63 1 [61,55,47] (by decide)
  have Xgr:=zu 3 1 [2,11,35] (by decide)
  have Xgs:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xgv:=zu 55 1 [63,39,23] (by decide)
  have Xgw:=zu 5 1 [7,1,37] (by decide)
  have Xgz:=zl 47 0 [46,43,39,63,15] (by decide)
  have XgB:=zu 6 1 [2,14,22] (by decide)
  have XgE:=zl 61 1 [60,63,57,53,45] (by decide)
  have XgG:=zu 39 1 [37,55,7] (by decide)
  have XgH:=zu 9 1 [8,11,25] (by decide)
  have XgJ:=zl 53 0 [52,55,49,61,21] (by decide)
  have XgK:=zl 3 1 [2,1,7,19,35] (by decide)
  have XgL:=zl 41 1 [40,43,45,57,9] (by decide)
  have XgO:=zl 55 1 [53,51,63,39,23] (by decide)
  have XgP:=zl 5 1 [4,7,1,13,37] (by decide)
  have XgS:=zl 47 1 [46,45,39,63,15] (by decide)
  have XgT:=zs 60 (by decide)
  have XgU:=zu 7 1 [6,5,3] (by decide)
  have XgX:=zl 61 1 [63,57,53,45,29] (by decide)
  have XgZ:=zu 39 1 [47,55,7] (by decide)
  have Xha:=zu 9 1 [11,25,41] (by decide)
  have Xhb:=zs 45 (by decide)
  have Xhc:=zu 54 1 [55,50,62] (by decide)
  have Xhe:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xhg:=zu 57 0 [59,49,41] (by decide)
  have Xhh:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xhj:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xhk:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xhm:=zu 7 1 [5,15,23] (by decide)
  have Xhp:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xhr:=zu 39 0 [38,47,7] (by decide)
  have Xhs:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xhu:=zu 51 0 [50,59,35] (by decide)
  have Xhv:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xhw:=zs 3 (by decide)
  have XhA:=zu 55 1 [54,51,39] (by decide)
  have XhB:=zu 5 0 [7,13,37] (by decide)
  have XhE:=zl 47 0 [46,45,43,39,15] (by decide)
  have XhF:=zu 57 1 [61,41,25] (by decide)
  have XhG:=zu 6 1 [7,14,22] (by decide)
  have XhK:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XhL:=zu 39 1 [38,55,7] (by decide)
  have XhM:=zl 8 1 [9,10,12,24,40] (by decide)
  have XhP:=zu 3 1 [1,7,11] (by decide)
  have XhQ:=zl 41 0 [40,43,45,57,9] (by decide)
  have XhT:=zl 55 1 [54,53,51,63,23] (by decide)
  have XhU:=zu 5 1 [7,21,37] (by decide)
  have XhX:=zl 47 1 [46,45,43,39,63] (by decide)
  have XhY:=zl 58 1 [59,56,62,50,26] (by decide)
  have XhZ:=zu 6 1 [14,22,38] (by decide)
  have Xic:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xie:=zu 39 1 [35,47,55] (by decide)
  have Xif:=zu 9 1 [8,11,41] (by decide)
  have Xih:=zs 54 (by decide)
  have Xii:=zb 7 5 (by decide)
  have Xij:=zs 4 (by decide)
  have Xio:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xiq:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xit:=zu 7 1 [6,5,15] (by decide)
  have Xiw:=zs 62 (by decide)
  have Xiy:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xiz:=zu 9 1 [1,25,41] (by decide)
  have XiB:=zu 54 1 [55,50,22] (by decide)
  have XiE:=zl 11 1 [10,9,3,27,43] (by decide)
  have XiG:=zu 57 1 [56,61,41] (by decide)
  have XiH:=zs 6 (by decide)
  have XiI:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XiJ:=zl 14 0 [15,10,6,30,46] (by decide)
  have XiM:=zu 7 1 [5,15,39] (by decide)
  have XiP:=zl 62 0 [63,58,54,46,30] (by decide)
  have XiQ:=zc 2 (by decide)
  have XiR:=zl 35 0 [33,39,43,51,3] (by decide)
  have XiS:=zl 29 0 [28,25,21,13,61] (by decide)
  have XiT:=zu 35 0 [33,39,3] (by decide)
  have XiV:=zu 54 1 [62,38,22] (by decide)
  have XiW:=zl 20 0 [21,22,16,28,52] (by decide)
  have XiX:=zl 26 0 [27,24,18,10,58] (by decide)
  have XiY:=zs 43 (by decide)
  have XiZ:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xjb:=zu 51 1 [50,55,35] (by decide)
  have Xjc:=zu 57 0 [59,41,25] (by decide)
  have Xje:=zu 21 1 [20,23,5] (by decide)
  have Xjf:=zu 37 1 [36,39,33] (by decide)
  have Xjg:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xjh:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xji:=zu 41 1 [45,33,9] (by decide)
  have Xjj:=zu 28 1 [30,20,12] (by decide)
  have Xjk:=zb 5 5 (by decide)
  have Xjl:=zu 30 0 [31,28,62] (by decide)
  have Xjm:=zu 19 0 [18,17,51] (by decide)
  have Xjn:=zu 22 1 [20,18,6] (by decide)
  have Xjo:=zu 55 1 [54,63,39] (by decide)
  have Xjp:=zu 25 1 [27,9,57] (by decide)
  have Xjq:=zu 30 1 [26,14,62] (by decide)
  have Xjr:=zu 35 1 [43,51,3] (by decide)
  have Xjt:=zu 23 0 [21,19,31] (by decide)
  have Xju:=zu 39 1 [38,37,35] (by decide)
  have Xjw:=zu 26 1 [27,24,10] (by decide)
  have Xjy:=zl 62 0 [60,58,54,46,30] (by decide)
  have XjB:=zu 21 0 [20,5,53] (by decide)
  have XjD:=zl 27 1 [26,25,31,11,59] (by decide)
  have XjE:=zl 17 1 [16,19,21,25,49] (by decide)
  have XjH:=zu 37 1 [33,45,5] (by decide)
  have XjI:=zl 54 0 [55,52,50,62,22] (by decide)
  have XjJ:=zu 25 0 [24,29,9] (by decide)
  have XjK:=zb 7 0 (by decide)
  have XjL:=zu 30 0 [28,26,14] (by decide)
  have XjM:=zu 19 0 [17,23,3] (by decide)
  have XjN:=zu 35 1 [34,33,51] (by decide)
  have XjO:=zl 49 1 [51,53,57,33,17] (by decide)
  have XjP:=zu 22 1 [20,6,54] (by decide)
  have XjR:=zl 31 0 [30,27,23,15,63] (by decide)
  have XjS:=zu 47 1 [43,39,15] (by decide)
  have XjT:=zl 23 0 [22,21,19,7,55] (by decide)
  have XjU:=zu 39 1 [38,35,7] (by decide)
  have XjW:=zu 26 1 [27,18,10] (by decide)
  have XjX:=zu 33 1 [35,41,1] (by decide)
  have XjZ:=zu 21 0 [23,29,5] (by decide)
  have Xka:=zu 37 0 [39,33,5] (by decide)
  have Xkc:=zs 58 (by decide)
  have Xke:=zs 18 (by decide)
  have Xkg:=zu 25 0 [29,17,9] (by decide)
  have Xkh:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xki:=zb 9 0 (by decide)
  have Xkj:=zl 19 0 [18,17,23,27,51] (by decide)
  have Xkk:=zu 35 1 [33,39,51] (by decide)
  have Xkm:=zu 22 1 [30,6,54] (by decide)
  have Xkn:=zu 26 0 [24,30,18] (by decide)
  have Xko:=zu 21 0 [20,23,29] (by decide)
  have Xkp:=zu 39 1 [37,35,47] (by decide)
  have Xkq:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xkr:=zu 24 1 [26,8,56] (by decide)
  have Xks:=zu 41 0 [33,57,9] (by decide)
  have Xku:=zu 28 0 [29,24,12] (by decide)
  have Xkv:=zb 3 5 (by decide)
  have Xkw:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xkx:=zu 35 0 [34,33,51] (by decide)
  have Xkz:=zu 22 1 [23,20,54] (by decide)
  have XkA:=zu 25 1 [24,27,17] (by decide)
  have XkB:=zb 9 5 (by decide)
  have XkC:=zs 30 (by decide)
  have XkD:=zl 18 1 [19,16,26,2,50] (by decide)
  have XkE:=zu 35 0 [33,51,3] (by decide)
  have XkG:=zu 55 1 [54,51,63] (by decide)
  have XkI:=zu 30 1 [28,14,62] (by decide)
  have XkJ:=zu 35 1 [39,43,51] (by decide)
  have XkK:=zu 39 0 [37,47,7] (by decide)
  have XkL:=zs 56 (by decide)
  have XkM:=zl 26 0 [27,30,18,10,58] (by decide)
  have XkN:=zl 33 0 [32,35,37,49,1] (by decide)
  have XkO:=zu 21 0 [20,17,53] (by decide)
  have XkP:=zu 51 1 [49,55,35] (by decide)
  have XkQ:=zl 57 0 [56,61,49,41,25] (by decide)
  have XkR:=zl 26 1 [24,30,18,10,58] (by decide)
  have XkS:=zl 43 1 [41,47,35,59,11] (by decide)
  have XkU:=zu 21 1 [20,17,5] (by decide)
  have XkV:=zu 37 1 [36,33,5] (by decide)
  have XkW:=zl 24 1 [26,28,16,8,56] (by decide)
  have XkX:=zu 41 1 [33,57,9] (by decide)
  have XkZ:=zu 28 1 [30,20,60] (by decide)
  have Xla:=zb 6 2 (by decide)
  have Xlb:=zu 30 0 [31,26,14] (by decide)
  have Xlc:=zu 19 0 [18,23,3] (by decide)
  have Xld:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xle:=zu 22 1 [20,18,54] (by decide)
  have Xlf:=zu 55 1 [54,63,23] (by decide)
  have Xlh:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xli:=zu 20 1 [21,22,4] (by decide)
  have Xlj:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xll:=zu 23 0 [21,19,7] (by decide)
  have Xlm:=zu 39 1 [38,37,55] (by decide)
  have Xln:=zu 26 1 [27,24,58] (by decide)
  have Xlo:=zu 62 1 [63,58,54] (by decide)
  have Xlp:=zu 33 1 [35,37,49] (by decide)
  have Xlr:=zu 21 0 [23,17,29] (by decide)
  have Xls:=zs 37 (by decide)
  have Xlu:=zl 27 1 [26,25,19,11,59] (by decide)
  have Xlx:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xly:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xlz:=zu 25 0 [24,29,57] (by decide)
  have XlA:=zl 41 1 [40,43,33,57,9] (by decide)
  have XlB:=zl 59 0 [58,57,63,51,27] (by decide)
  have XlD:=zb 7 2 (by decide)
  have XlE:=zu 30 0 [28,26,62] (by decide)
  have XlF:=zu 19 0 [17,23,51] (by decide)
  have XlG:=zu 35 1 [34,33,3] (by decide)
  have XlH:=zs 50 (by decide)
  have XlI:=zu 55 1 [51,39,23] (by decide)
  have XlJ:=zl 25 1 [24,29,17,9,57] (by decide)
  have XlK:=zs 32 (by decide)
  have XlL:=zu 47 1 [43,63,15] (by decide)
  have XlM:=zl 20 1 [21,16,28,4,52] (by decide)
  have XlN:=zl 35 1 [34,39,43,51,3] (by decide)
  have XlP:=zu 26 1 [27,18,58] (by decide)
  have XlR:=zu 33 1 [37,41,49] (by decide)
  have XlT:=zu 21 0 [23,29,53] (by decide)
  have XlU:=zu 37 0 [39,53,5] (by decide)
  have XlW:=zu 24 1 [25,8,56] (by decide)
  have XlX:=zu 28 0 [29,30,24] (by decide)
  have XlY:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xmb:=zu 22 1 [23,20,18] (by decide)
  have Xmc:=zu 25 0 [29,17,57] (by decide)
  have Xmd:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xmf:=zb 9 2 (by decide)
  have Xmg:=zl 19 0 [18,17,27,3,51] (by decide)
  have Xmh:=zu 35 1 [33,39,3] (by decide)
  have Xmi:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xmj:=zu 39 0 [38,35,7] (by decide)
  have Xmk:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xml:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xmm:=zu 21 0 [20,23,5] (by decide)
  have Xmo:=zu 51 0 [49,59,19] (by decide)
  have Xmp:=zs 24 (by decide)
  have Xmq:=zu 39 1 [37,35,55] (by decide)
  have Xmr:=zu 57 0 [56,59,41] (by decide)
  have Xms:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xmu:=zu 21 0 [17,5,53] (by decide)
  have Xmv:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xmw:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xmy:=zu 28 0 [29,24,60] (by decide)
  have Xmz:=zb 5 0 (by decide)
  have XmA:=zl 18 0 [16,22,26,2,50] (by decide)
  have XmB:=zu 35 0 [34,39,51] (by decide)
  have XmD:=zu 38 0 [36,34,54] (by decide)
  have XmE:=zu 25 1 [24,27,9] (by decide)
  have XmF:=zu 29 0 [31,25,21] (by decide)
  have XmG:=zb 11 0 (by decide)
  have XmH:=zu 30 0 [31,28,26] (by decide)
  have XmJ:=zu 19 0 [18,17,23] (by decide)
  have XmL:=zu 22 1 [23,6,54] (by decide)
  have XmM:=zl 38 0 [36,34,46,54,6] (by decide)
  have XmN:=zu 25 1 [27,17,9] (by decide)
  have XmP:=zl 47 0 [46,45,43,39,63] (by decide)
  have XmQ:=zl 20 0 [21,16,28,4,52] (by decide)
  have XmR:=zu 35 1 [39,43,3] (by decide)
  have XmT:=zl 22 1 [20,18,30,6,54] (by decide)
  have XmU:=zu 39 0 [35,47,7] (by decide)
  have XmW:=zu 26 1 [27,24,30] (by decide)
  have XmX:=zl 33 0 [32,35,41,49,1] (by decide)
  have XmZ:=zu 21 0 [20,29,5] (by decide)
  have Xnb:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xnc:=zu 27 1 [26,25,11] (by decide)
  have Xne:=zb 0 1 (by decide)
  have Xnf:=zu 17 1 [25,1,49] (by decide)
  have Xni:=zu 37 1 [39,33,5] (by decide)
  have Xnj:=zu 54 0 [52,62,38] (by decide)
  have Xnk:=zs 25 (by decide)
  have Xnl:=zu 28 1 [24,20,12] (by decide)
  have Xnm:=zb 6 4 (by decide)
  have Xnn:=zu 30 0 [31,26,62] (by decide)
  have Xno:=zu 19 0 [18,23,51] (by decide)
  have Xnp:=zu 55 1 [54,39,23] (by decide)
  have Xnr:=zu 23 0 [21,31,7] (by decide)
  have Xns:=zu 39 1 [38,37,7] (by decide)
  have Xnu:=zu 26 1 [27,30,18] (by decide)
  have Xnv:=zu 62 1 [63,58,30] (by decide)
  have Xnw:=zu 33 1 [35,37,1] (by decide)
  have Xny:=zu 21 0 [23,17,5] (by decide)
  have Xnz:=zu 37 0 [36,33,5] (by decide)
  have XnB:=zl 27 1 [26,31,19,11,59] (by decide)
  have XnD:=zl 37 1 [36,39,33,45,5] (by decide)
  have XnE:=zl 54 0 [55,52,62,38,22] (by decide)
  have XnF:=zu 25 0 [24,17,57] (by decide)
  have XnG:=zl 41 1 [40,45,33,57,9] (by decide)
  have XnH:=zl 59 0 [58,57,63,43,27] (by decide)
  have XnJ:=zb 7 3 (by decide)
  have XnK:=zu 30 0 [28,14,62] (by decide)
  have XnL:=zu 19 0 [17,3,51] (by decide)
  have XnM:=zu 35 1 [34,39,3] (by decide)
  have XnN:=zl 61 1 [60,63,57,45,29] (by decide)
  have XnP:=zu 47 1 [39,63,15] (by decide)
  have XnQ:=zl 35 1 [33,39,43,51,3] (by decide)
  have XnR:=zu 39 1 [38,47,7] (by decide)
  have XnT:=zu 26 1 [24,30,18] (by decide)
  have XnV:=zs 17 (by decide)
  have XnW:=zu 33 1 [37,41,1] (by decide)
  have XnY:=zu 21 0 [23,5,53] (by decide)
  have XnZ:=zu 37 0 [33,45,5] (by decide)
  have Xoa:=zu 24 1 [26,28,8] (by decide)
  have Xoc:=zu 28 0 [29,30,20] (by decide)
  have Xod:=zb 3 1 (by decide)
  have Xoe:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xof:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xoh:=zu 54 1 [55,50,38] (by decide)
  have Xoi:=zu 25 0 [29,9,57] (by decide)
  have Xok:=zu 29 0 [28,31,25] (by decide)
  have Xol:=zb 9 3 (by decide)
  have Xom:=zs 20 (by decide)
  have Xon:=zu 35 1 [33,43,51] (by decide)
  have Xop:=zl 22 1 [23,20,18,30,54] (by decide)
  have Xoq:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xor:=zu 21 0 [20,23,53] (by decide)
  have Xot:=zu 51 0 [59,35,19] (by decide)
  have Xou:=zu 24 0 [25,26,28] (by decide)
  have Xov:=zu 57 0 [56,59,25] (by decide)
  have Xow:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xoy:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xoz:=zl 53 0 [52,55,61,37,21] (by decide)
  have XoA:=zl 24 1 [25,26,28,16,56] (by decide)
  have XoB:=zu 28 0 [30,24,20] (by decide)
  have XoD:=zb 5 2 (by decide)
  have XoE:=zu 35 0 [34,51,3] (by decide)
  have XoF:=zu 22 1 [23,18,6] (by decide)
  have XoG:=zu 25 1 [24,27,57] (by decide)
  have XoH:=zu 29 0 [31,25,13] (by decide)
  have XoI:=zb 11 1 (by decide)
  have XoJ:=zu 30 0 [31,28,14] (by decide)
  have XoK:=zu 19 0 [18,17,3] (by decide)
  have XoL:=zl 38 1 [39,36,34,46,54] (by decide)
  have XoM:=zu 55 1 [54,51,23] (by decide)
  have XoN:=zu 25 1 [27,17,57] (by decide)
  have XoO:=zl 20 0 [22,16,28,4,52] (by decide)
  have XoP:=zu 35 1 [39,51,3] (by decide)
  have XoR:=zs 23 (by decide)
  have XoS:=zl 39 0 [38,37,35,55,7] (by decide)
  have XoU:=zu 26 1 [27,24,18] (by decide)
  have XoV:=zl 33 0 [32,37,41,49,1] (by decide)
  have XoX:=zl 27 1 [26,25,31,19,59] (by decide)
  have XoZ:=zb 0 2 (by decide)
  have Xpa:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xpb:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xpc:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xpd:=zu 37 1 [39,45,5] (by decide)
  have Xpe:=zu 54 0 [50,62,38] (by decide)
  have Xpf:=zu 25 0 [24,29,17] (by decide)
  have Xpg:=zu 59 0 [58,57,51] (by decide)
  have Xph:=zu 28 1 [24,20,60] (by decide)
  have Xpi:=zb 6 5 (by decide)
  have Xpj:=zu 30 0 [31,14,62] (by decide)
  have Xpk:=zu 19 0 [18,3,51] (by decide)
  have Xpl:=zu 35 1 [34,33,39] (by decide)
  have Xpm:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xpn:=zu 31 0 [30,29,23] (by decide)
  have Xpo:=zu 47 1 [45,63,15] (by decide)
  have Xpp:=zu 20 1 [22,28,4] (by decide)
  have Xpq:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xpr:=zu 23 0 [19,31,7] (by decide)
  have Xps:=zu 39 1 [38,35,55] (by decide)
  have Xpu:=zu 26 1 [27,30,58] (by decide)
  have Xpw:=zu 62 1 [63,54,30] (by decide)
  have Xpx:=zu 33 1 [35,41,49] (by decide)
  have Xpy:=zu 21 0 [23,17,53] (by decide)
  have Xpz:=zu 37 0 [39,33,53] (by decide)
  have XpB:=zl 57 1 [56,59,49,41,25] (by decide)
  have XpC:=zl 27 1 [25,31,19,11,59] (by decide)
  have XpD:=zl 17 1 [16,21,25,1,49] (by decide)
  have XpF:=zs 49 (by decide)
  have XpG:=zl 21 1 [20,17,29,5,53] (by decide)
  have XpH:=zu 25 0 [24,9,57] (by decide)
  have XpI:=zl 59 0 [58,63,51,43,27] (by decide)
  have XpJ:=zu 30 0 [26,14,62] (by decide)
  have XpK:=zu 19 0 [23,3,51] (by decide)
  have XpL:=zu 35 1 [34,51,3] (by decide)
  have XpN:=zu 22 1 [18,6,54] (by decide)
  have XpO:=zl 55 1 [54,53,51,63,39] (by decide)
  have XpP:=zs 26 (by decide)
  have XpR:=zu 21 0 [20,23,17] (by decide)
  have XpS:=zs 36 (by decide)
  have XpT:=zu 51 0 [50,59,19] (by decide)
  have XpU:=zu 26 1 [24,18,10] (by decide)
  have XpV:=zl 62 1 [63,58,54,46,30] (by decide)
  have XpW:=zl 17 0 [16,19,21,25,1] (by decide)
  have XpY:=zu 37 0 [33,53,5] (by decide)
  have XpZ:=zu 24 1 [26,28,56] (by decide)
  have Xqa:=zs 41 (by decide)
  have Xqc:=zu 28 0 [29,24,20] (by decide)
  have Xqd:=zb 3 4 (by decide)
  have Xqf:=zu 22 1 [23,20,6] (by decide)
  have Xqg:=zs 38 (by decide)
  have Xqh:=zu 25 0 [17,9,57] (by decide)
  have Xqj:=zb 9 4 (by decide)
  have Xqk:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xql:=zu 35 1 [33,43,3] (by decide)
  have Xqm:=zl 55 1 [54,51,63,39,23] (by decide)
  have Xqn:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xqo:=zu 62 0 [60,54,30] (by decide)
  have Xqp:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xqq:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xqr:=zu 24 0 [26,28,56] (by decide)
  have Xqs:=zu 63 1 [62,55,47] (by decide)
  have Xqt:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xqu:=zu 21 1 [20,23,17] (by decide)
  have Xqv:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xqw:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xqx:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xqz:=zb 5 4 (by decide)
  have XqB:=zu 54 1 [50,62,22] (by decide)
  have XqC:=zb 11 2 (by decide)
  have XqD:=zp true [11,21] [32] 0 1 (by decide)
  have XqE:=zp true [7,21,41] [] 0 0 (by decide)
  have XqF:=zp true [14,19,28] [] 0 0 (by decide)
  have XqG:=zp false [15,30] [46] 0 1 (by decide)
  have XqH:=zp true [14,19] [32] 0 1 (by decide)
  have XqI:=zp true [11,19,21] [] 0 0 (by decide)
  have XqJ:=zb 14 5 (by decide)
  have XqK:=zp false [5,39,63] [] 0 0 (by decide)
  have XqL:=zp true [19,38] [32] 0 1 (by decide)
  have XqM:=zp true [11,28,37] [] 0 0 (by decide)
  have XqN:=zb 42 2 (by decide)
  have XqO:=zp true [26,47] [32] 0 1 (by decide)
  have XqP:=zp true [13,19,41] [] 0 0 (by decide)
  have XqQ:=zp true [26,28,47] [] 0 0 (by decide)
  have XqR:=zb 59 2 (by decide)
  have XqS:=zp true [11,62] [32] 0 1 (by decide)
  have XqT:=zp true [7,26,41] [] 0 0 (by decide)
  have XqU:=zp true [19,21,25] [] 0 0 (by decide)
  have XqV:=zp false [18,23] [46] 0 1 (by decide)
  have XqW:=zp true [19,26,28] [] 0 0 (by decide)
  have XqX:=zb 20 0 (by decide)
  have XqY:=zp false [15,23,39] [] 0 0 (by decide)
  have XqZ:=zp true [19,47] [32] 0 1 (by decide)
  have Xra:=zp true [11,28,62] [] 0 0 (by decide)
  have Xrb:=zp true [19,41,47] [] 0 0 (by decide)
  have Xrc:=zb 47 1 (by decide)
  have Xrd:=zp true [35,38] [32] 0 1 (by decide)
  have Xre:=zp true [13,25,35] [] 0 0 (by decide)
  have Xrf:=zp true [28,37,62] [] 0 0 (by decide)
  have Xrg:=zc 7 (by decide)
  have Xrh:=zp true [13,19] [32] 0 1 (by decide)
  have Xri:=zp true [11,13,25] [] 0 0 (by decide)
  have Xrj:=zp true [19,21,37] [] 0 0 (by decide)
  have Xrk:=zp false [23,30] [46] 0 1 (by decide)
  have Xrl:=zp true [11,25,26] [] 0 0 (by decide)
  have Xrm:=zp true [19,26,47] [] 0 0 (by decide)
  have Xrn:=zp true [21,41] [32] 0 1 (by decide)
  have Xro:=zp true [13,14,38] [] 0 0 (by decide)
  have Xrp:=zp true [25,26,28] [] 0 0 (by decide)
  have Xrq:=zb 48 0 (by decide)
  have Xrr:=zp true [7,13,14] [] 0 0 (by decide)
  have Xrs:=zp true [13,26,62] [] 0 0 (by decide)
  have Xrt:=zp false [5,23] [46] 0 1 (by decide)
  have Xru:=zb 62 2 (by decide)
  have Xrv:=zp true [13,35] [32] 0 1 (by decide)
  have Xrw:=zp true [11,13,37] [] 0 0 (by decide)
  have Xrx:=zp true [19,25,26] [] 0 0 (by decide)
  have Xry:=zb 13 1 (by decide)
  have Xrz:=zp false [23,63] [46] 0 1 (by decide)
  have XrA:=zp true [19,35] [32] 0 1 (by decide)
  have XrB:=zp true [11,26,28] [] 0 0 (by decide)
  have XrC:=zp true [19,28,38] [] 0 0 (by decide)
  have XrD:=zb 38 0 (by decide)
  have XrE:=zp false [15,51,63] [] 0 0 (by decide)
  have XrF:=zp true [25,47] [32] 0 1 (by decide)
  have XrG:=zp true [13,19,26] [] 0 0 (by decide)
  have XrH:=zp true [25,28,47] [] 0 0 (by decide)
  have XrI:=zb 53 0 (by decide)
  have XrJ:=zp true [7,13,38] [] 0 0 (by decide)
  have XrK:=zp true [13,35,62] [] 0 0 (by decide)
  have XrL:=zp false [15,17] [46] 0 1 (by decide)
  have XrM:=zp true [7,25] [32] 0 1 (by decide)
  have XrN:=zp true [11,26] [32] 0 1 (by decide)
  have XrO:=zp true [7,25,28] [] 0 0 (by decide)
  have XrP:=zp true [14,19,38] [] 0 0 (by decide)
  have XrQ:=zp false [15,53] [46] 0 1 (by decide)
  have XrR:=zp true [19,21] [16] 1 0 (by decide)
  have XrS:=zp true [11,19,25] [] 0 0 (by decide)
  have XrT:=zp true [19,25,41] [] 0 0 (by decide)
  have XrU:=zb 17 0 (by decide)
  have XrV:=zp false [15,23,24] [] 0 0 (by decide)
  have XrW:=zp true [11,28,38] [] 0 0 (by decide)
  have XrX:=zb 44 1 (by decide)
  have XrY:=zp true [26,62] [32] 0 1 (by decide)
  have XrZ:=zp true [13,19,47] [] 0 0 (by decide)
  have Xsa:=zp true [26,28,62] [] 0 0 (by decide)
  have Xsb:=zc 8 (by decide)
  have Xsc:=zp true [13,19] [16] 0 0 (by decide)
  have Xsd:=zp true [7,28,41] [] 0 0 (by decide)
  have Xse:=zp true [19,21,26] [] 0 0 (by decide)
  have Xsf:=zp false [20,23] [46] 0 1 (by decide)
  have Xsg:=zp true [11,19,47] [] 0 0 (by decide)
  have Xsh:=zp true [19,26,35] [] 0 0 (by decide)
  have Xsi:=zb 20 1 (by decide)
  have Xsj:=zp false [15,23,51] [] 0 0 (by decide)
  have Xsk:=zp true [21,25] [32] 0 1 (by decide)
  have Xsl:=zp true [13,14,19] [] 0 0 (by decide)
  have Xsm:=zp true [19,41,62] [] 0 0 (by decide)
  have Xsn:=zb 47 2 (by decide)
  have Xso:=zp true [37,38] [32] 0 1 (by decide)
  have Xsp:=zp true [13,26,28] [] 0 0 (by decide)
  have Xsq:=zp true [28,38,62] [] 0 0 (by decide)
  have Xsr:=zb 62 0 (by decide)
  have Xss:=zp true [13,25] [32] 0 1 (by decide)
  have Xst:=zp true [11,13,26] [] 0 0 (by decide)
  have Xsu:=zp true [19,21,41] [] 0 0 (by decide)
  have Xsv:=zp false [23,39] [46] 0 1 (by decide)
  have Xsw:=zp true [19,28] [32] 0 0 (by decide)
  have Xsx:=zp true [11,25,28] [] 0 0 (by decide)
  have Xsy:=zp true [19,26,62] [] 0 0 (by decide)
  have Xsz:=zb 35 2 (by decide)
  have XsA:=zp false [15,24,63] [] 0 0 (by decide)
  have XsB:=zp true [21,47] [32] 0 1 (by decide)
  have XsC:=zp true [13,14,41] [] 0 0 (by decide)
  have XsD:=zp true [25,28,35] [] 0 0 (by decide)
  have XsE:=zb 48 3 (by decide)
  have XsF:=zp true [7,13,25] [] 0 0 (by decide)
  have XsG:=zp true [13,28,41] [] 0 0 (by decide)
  have XsH:=zp false [5,30] [46] 0 1 (by decide)
  have XsI:=zb 62 4 (by decide)
  have XsJ:=zp true [13,41] [32] 0 1 (by decide)
  have XsK:=zp true [11,13,38] [] 0 0 (by decide)
  have XsL:=zp true [19,25,28] [] 0 0 (by decide)
  have XsM:=zb 14 0 (by decide)
  have XsN:=zp false [53,63] [46] 0 1 (by decide)
  have XsO:=zp true [11,26,41] [] 0 0 (by decide)
  have XsP:=zp true [19,28,41] [] 0 0 (by decide)
  have XsQ:=zb 38 5 (by decide)
  have XsR:=zp false [15,57,63] [] 0 0 (by decide)
  have XsS:=zp true [26,35] [32] 0 1 (by decide)
  have XsT:=zp true [13,19,28] [] 0 0 (by decide)
  have XsU:=zp true [25,37,62] [] 0 0 (by decide)
  have XsV:=zb 53 5 (by decide)
  have XsW:=zp true [7,13,41] [] 0 0 (by decide)
  have XsX:=zp true [13,37,62] [] 0 0 (by decide)
  have XsY:=zp false [15,18] [46] 0 1 (by decide)
  have XsZ:=zp true [7,26] [32] 0 1 (by decide)
  have Xta:=zp true [11,28] [32] 0 1 (by decide)
  have Xtb:=zp true [7,25,41] [] 0 0 (by decide)
  have Xtc:=zp true [14,19,62] [] 0 0 (by decide)
  have Xtd:=zp false [17,23] [46] 0 1 (by decide)
  have Xte:=zp true [19,21] [32] 0 1 (by decide)
  have Xtf:=zp true [11,19,26] [] 0 0 (by decide)
  have Xtg:=zp true [19,25,47] [] 0 0 (by decide)
  have Xth:=zb 18 0 (by decide)
  have Xti:=zp false [15,23,30] [] 0 0 (by decide)
  have Xtj:=zp true [11,28,41] [] 0 0 (by decide)
  have Xtk:=zp true [19,38,47] [] 0 0 (by decide)
  have Xtl:=zp true [28,47] [32] 0 1 (by decide)
  have Xtm:=zp true [13,19,62] [] 0 0 (by decide)
  have Xtn:=zp true [26,37,62] [] 0 0 (by decide)
  have Xto:=zp true [13,19] [16] 1 0 (by decide)
  have Xtp:=zp true [7,28,62] [] 0 0 (by decide)
  have Xtq:=zp true [19,21,28] [] 0 0 (by decide)
  have Xtr:=zp false [20,53] [46] 0 1 (by decide)
  have Xts:=zp true [11,19,62] [] 0 0 (by decide)
  have Xtt:=zp true [19,26,37] [] 0 0 (by decide)
  have Xtu:=zb 24 3 (by decide)
  have Xtv:=zp false [15,23,53] [] 0 0 (by decide)
  have Xtw:=zp true [21,26] [32] 0 1 (by decide)
  have Xtx:=zp true [13,14,35] [] 0 0 (by decide)
  have Xty:=zp true [21,25,47] [] 0 0 (by decide)
  have Xtz:=zc 10 (by decide)
  have XtA:=zp true [7,11,13] [] 0 0 (by decide)
  have XtB:=zp true [13,26,41] [] 0 0 (by decide)
  have XtC:=zp true [28,41,62] [] 0 0 (by decide)
  have XtD:=zc 6 (by decide)
  have XtE:=zp true [13,26] [16] 1 0 (by decide)
  have XtF:=zp true [11,13,28] [] 0 0 (by decide)
  have XtG:=zp true [19,21,47] [] 0 0 (by decide)
  have XtH:=zp false [23,53] [46] 0 1 (by decide)
  have XtI:=zp true [19,28] [32] 0 1 (by decide)
  have XtJ:=zp true [11,25,41] [] 0 0 (by decide)
  have XtK:=zp true [19,28,35] [] 0 0 (by decide)
  have XtL:=zb 37 1 (by decide)
  have XtM:=zp false [15,33,63] [] 0 0 (by decide)
  have XtN:=zp true [21,62] [32] 0 1 (by decide)
  have XtO:=zp true [13,19,21] [] 0 0 (by decide)
  have XtP:=zp true [25,28,37] [] 0 0 (by decide)
  have XtQ:=zb 48 4 (by decide)
  have XtR:=zp true [7,13,28] [] 0 0 (by decide)
  have XtS:=zp true [13,35,41] [] 0 0 (by decide)
  have XtT:=zp false [6,15] [46] 0 1 (by decide)
  have XtU:=zp true [7,13] [32] 0 1 (by decide)
  have XtV:=zp true [13,47] [32] 0 1 (by decide)
  have XtW:=zp true [11,13,41] [] 0 0 (by decide)
  have XtX:=zp true [19,25,35] [] 0 0 (by decide)
  have XtY:=zb 14 1 (by decide)
  have XtZ:=zp false [3,15,63] [] 0 0 (by decide)
  have Xub:=zp true [11,26,62] [] 0 0 (by decide)
  have Xuc:=zp true [19,28,47] [] 0 0 (by decide)
  have Xud:=zb 41 1 (by decide)
  have Xue:=zp false [23,33,63] [] 0 0 (by decide)
  have Xuf:=zp true [26,37] [32] 0 1 (by decide)
  have Xug:=zp true [13,19,37] [] 0 0 (by decide)
  have Xuh:=zp true [26,28,37] [] 0 0 (by decide)
  have Xui:=zc 9 (by decide)
  have Xuj:=zp true [7,19,21] [] 0 0 (by decide)
  have Xuk:=zp true [14,19,21] [] 0 0 (by decide)
  have Xul:=zp false [15,20] [46] 0 1 (by decide)
  have Xum:=zp true [7,35] [32] 0 1 (by decide)
  have Xun:=zp true [11,62] [16] 1 0 (by decide)
  have Xuo:=zp true [7,26,28] [] 0 0 (by decide)
  have Xup:=zp true [14,25,28] [] 0 0 (by decide)
  have Xuq:=zp false [17,53] [46] 0 1 (by decide)
  have Xur:=zp true [11,19,28] [] 0 0 (by decide)
  have Xus:=zp true [19,25,62] [] 0 0 (by decide)
  have Xut:=zb 18 1 (by decide)
  have Xuu:=zp false [15,23,33] [] 0 0 (by decide)
  have Xuv:=zp true [19,47] [16] 1 0 (by decide)
  have Xuw:=zp true [11,28,47] [] 0 0 (by decide)
  have Xux:=zp true [19,38,62] [] 0 0 (by decide)
  have Xuy:=zb 47 0 (by decide)
  have Xuz:=zp true [35,37] [32] 0 1 (by decide)
  have XuA:=zp true [13,25,26] [] 0 0 (by decide)
  have XuB:=zp true [28,35,62] [] 0 0 (by decide)
  have XuC:=zc 1 (by decide)
  have XuD:=zp true [13,19] [32] 0 0 (by decide)
  have XuE:=zp true [11,13,19] [] 0 0 (by decide)
  have XuF:=zp true [19,21,35] [] 0 0 (by decide)
  have XuG:=zp true [19,28] [16] 0 0 (by decide)
  have XuH:=zp true [11,21,41] [] 0 0 (by decide)
  have XuI:=zp true [19,26,41] [] 0 0 (by decide)
  have XuJ:=zb 24 5 (by decide)
  have XuK:=zp false [15,24,39] [] 0 0 (by decide)
  have XuL:=zp true [21,35] [32] 0 1 (by decide)
  have XuM:=zp true [13,14,37] [] 0 0 (by decide)
  have XuN:=zp true [21,37,62] [] 0 0 (by decide)
  have XuO:=zb 47 5 (by decide)
  have XuP:=zp true [7,11,28] [] 0 0 (by decide)
  have XuQ:=zp true [13,26,47] [] 0 0 (by decide)
  have XuR:=zp false [5,15] [46] 0 1 (by decide)
  have XuS:=zb 62 1 (by decide)
  have XuT:=zp true [13,26] [32] 0 1 (by decide)
  have XuU:=zp true [11,13,35] [] 0 0 (by decide)
  have XuV:=zp true [19,21,62] [] 0 0 (by decide)
  have XuW:=zp false [23,54] [46] 0 1 (by decide)
  have XuX:=zp true [11,25,62] [] 0 0 (by decide)
  have XuY:=zp true [19,28,37] [] 0 0 (by decide)
  have XuZ:=zb 37 3 (by decide)
  have Xva:=zp false [15,39,63] [] 0 0 (by decide)
  have Xvb:=zp true [25,37] [32] 0 1 (by decide)
  have Xvc:=zp true [13,19,25] [] 0 0 (by decide)
  have Xvd:=zp true [25,28,38] [] 0 0 (by decide)
  have Xve:=zb 48 5 (by decide)
  have Xvf:=zp true [7,13,37] [] 0 0 (by decide)
  have Xvg:=zp true [13,35,47] [] 0 0 (by decide)
  have Xvh:=zp false [6,23] [46] 0 1 (by decide)
  have Xvi:=zp true [7,21] [32] 0 1 (by decide)
  have Xvj:=zp true [13,62] [32] 0 1 (by decide)
  have Xvk:=zp true [11,13,62] [] 0 0 (by decide)
  have Xvl:=zb 14 4 (by decide)
  have Xvm:=zp false [5,15,63] [] 0 0 (by decide)
  have Xvn:=zp true [19,37] [32] 0 1 (by decide)
  have Xvo:=zp true [11,28,35] [] 0 0 (by decide)
  have Xvp:=zp true [19,28,62] [] 0 0 (by decide)
  have Xvq:=zb 41 3 (by decide)
  have Xvr:=zp false [33,39,63] [] 0 0 (by decide)
  have Xvs:=zp true [26,41] [32] 0 1 (by decide)
  have Xvt:=zp true [13,19,38] [] 0 0 (by decide)
  have Xvu:=zp true [26,28,41] [] 0 0 (by decide)
  have Xvv:=zb 59 0 (by decide)
  have Xvw:=zp true [7,19,28] [] 0 0 (by decide)
  have Xvx:=zp true [14,19,26] [] 0 0 (by decide)
  have Xvy:=zp false [15,23] [46] 0 1 (by decide)
  have Xvz:=zp true [11,13] [32] 0 1 (by decide)
  have XvC:=zl 3 0 [2,1,7,11,35] (by decide)
  have XvD:=zu 9 0 [11,13,41] (by decide)
  have XvF:=zu 7 0 [6,23,39] (by decide)
  have XvG:=zl 9 1 [8,11,13,1,41] (by decide)
  have XvI:=zu 5 0 [7,21,37] (by decide)
  have XvJ:=zu 7 1 [6,15,39] (by decide)
  have XvM:=zs 8 (by decide)
  have XvN:=zu 11 1 [9,3,27] (by decide)
  have XvP:=zu 6 1 [4,14,38] (by decide)
  have XvQ:=zl 9 0 [8,11,13,1,25] (by decide)
  have XvR:=zu 7 0 [3,23,39] (by decide)
  have XvS:=zl 5 0 [4,7,1,21,37] (by decide)
  have XvT:=zu 11 0 [10,9,3] (by decide)
  have XvU:=zu 11 1 [15,27,43] (by decide)
  have XvV:=zu 13 0 [9,5,29] (by decide)
  have XvW:=zu 3 1 [1,11,35] (by decide)
  have XvZ:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xwb:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xwd:=zu 6 0 [4,14,38] (by decide)
  have Xwf:=zu 7 0 [6,5,23] (by decide)
  have Xwg:=zu 9 1 [11,1,41] (by decide)
  have Xwi:=zu 7 1 [6,5,23] (by decide)
  have Xwj:=zs 2 (by decide)
  have Xwk:=zu 11 1 [10,3,27] (by decide)
  have Xwl:=zu 3 0 [7,11,19] (by decide)
  have Xwm:=zu 6 1 [7,4,14] (by decide)
  have Xwn:=zu 9 0 [8,11,13] (by decide)
  have Xwp:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xwq:=zu 6 1 [7,14,38] (by decide)
  have Xwr:=zu 9 0 [11,25,41] (by decide)
  have Xwt:=zu 14 1 [15,12,30] (by decide)
  have Xwv:=zu 7 0 [5,3,23] (by decide)
  have Xww:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xwx:=zu 5 0 [13,21,37] (by decide)
  have XwA:=zu 11 1 [9,27,43] (by decide)
  have XwC:=zu 6 1 [4,22,38] (by decide)
  have XwD:=zl 9 0 [8,11,1,25,41] (by decide)
  have XwF:=zl 7 0 [6,5,3,15,23] (by decide)
  have XwI:=zl 5 0 [4,7,13,21,37] (by decide)
  have XwJ:=zl 11 0 [10,9,15,3,27] (by decide)
  have XwM:=zu 11 1 [3,27,43] (by decide)
  have XwO:=zl 6 1 [7,4,2,14,38] (by decide)
  have XwR:=zl 7 0 [5,3,15,23,39] (by decide)
  have XwU:=zu 5 1 [4,7,37] (by decide)
  have XwV:=zu 7 1 [15,23,39] (by decide)
  have XwW:=zl 11 0 [9,15,3,27,43] (by decide)
  have XwY:=zu 6 0 [2,14,38] (by decide)
  have Xxb:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xxc:=zu 7 0 [6,5,39] (by decide)
  have Xxe:=zu 11 1 [9,15,3] (by decide)
  have Xxf:=zu 3 0 [7,11,35] (by decide)
  have Xxg:=zu 6 1 [7,4,22] (by decide)
  have Xxh:=zu 9 0 [8,11,41] (by decide)
  have Xxj:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xxk:=zu 14 1 [15,6,30] (by decide)
  have Xxm:=zu 7 0 [5,3,39] (by decide)
  have Xxn:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xxp:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xxq:=zu 7 1 [5,3,23] (by decide)
  have Xxs:=zu 11 1 [15,3,27] (by decide)
  have Xxt:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xxu:=zs 1 (by decide)
  have Xxw:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xxy:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xxz:=zu 7 1 [5,23,39] (by decide)
  have XxA:=zl 11 0 [10,9,15,27,43] (by decide)
  have XxE:=zl 3 1 [2,1,7,11,19] (by decide)
  have XxG:=zu 5 1 [4,21,37] (by decide)
  have XxH:=zl 7 1 [6,5,3,15,23] (by decide)
  have XxI:=zu 11 1 [10,15,3] (by decide)
  have XxJ:=zl 6 0 [7,4,2,14,22] (by decide)
  have XxL:=zl 3 1 [2,7,11,19,35] (by decide)
  have XxM:=zu 7 0 [6,3,23] (by decide)
  have XxO:=zu 7 1 [6,3,23] (by decide)
  have XxQ:=zu 11 1 [9,15,27] (by decide)
  have XxR:=zu 3 0 [7,19,35] (by decide)
  have XxS:=zu 9 0 [8,13,41] (by decide)
  have XxV:=zu 9 0 [13,25,41] (by decide)
  have XxX:=zl 14 1 [15,12,10,6,46] (by decide)
  have XxY:=zu 7 0 [5,23,39] (by decide)
  have XxZ:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xya:=zl 5 0 [4,7,1,13,37] (by decide)
  have Xyb:=zu 7 1 [5,3,39] (by decide)
  have Xyc:=zs 11 (by decide)
  have Xyf:=zu 11 1 [15,3,43] (by decide)
  have Xyh:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xyi:=zu 6 1 [2,22,38] (by decide)
  have Xyj:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xym:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xyn:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xyq:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xyr:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xys:=zu 7 0 [6,5,3] (by decide)
  have Xyu:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xyv:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xyw:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xyx:=zu 11 1 [10,15,27] (by decide)
  have Xyy:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xyz:=zu 14 1 [15,12,10] (by decide)
  have XyA:=zl 3 1 [1,7,11,19,35] (by decide)
  have XyB:=zu 7 0 [6,3,39] (by decide)
  have XyD:=zu 7 1 [6,15,23] (by decide)
  have XyE:=zu 11 1 [9,15,43] (by decide)
  have XyF:=zu 3 0 [11,19,35] (by decide)
  have XyG:=zu 6 1 [7,2,38] (by decide)
  have XyH:=zu 9 0 [11,13,25] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u96 := (R u32 (zs 31 (by decide)) 32)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u56 := (R u120 (zs 55 (by decide)) 120)
  have u62 := (R u126 (zs 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk43.1.1.2.1.2.2
  have Xaf:=bk45.1.1.2.2.1
  have Xah:=bk107.1.1.2.2.1.1
  have Xan:=bk109.1.1.2.1.1
  have Xav:=bk109.1.1.2.1.2
  have XaF:=bk65.1.2.2.2.2.1
  have XaO:=bk65.2.1.2.2.1.1
  have Xbf:=bk1.1.2.2.2.1.2
  have Xbh:=bk65.1.2.2.2.2.2
  have Xbr:=bk65.2.1.2.2.1.2
  have XbH:=bk1.1.2.2.2.2.1
  have XbJ:=bk65.2.1.1.1.1
  have XbV:=bk65.2.1.2.2.2.1
  have Xcm:=bk1.2.1.1.1.1
  have XcP:=bk65.1.2.2.2.1.2
  have XcU:=bk45.1.2.1.2.1
  have XcV:=bk113.2.1.1.1.2.1
  have XcX:=bk65.2.1.2.1.2.2
  have XcY:=bk43.1.2.1.1.2.1
  have Xda:=bk45.2.2.1.1.1
  have Xdd:=bk43.1.2.1.2.2.1
  have Xdf:=bk107.2.2.1.2.1.1
  have Xdi:=bk43.2.1.2.1.2.2
  have Xdk:=bk113.1.1.2.1.2.1
  have Xdl:=bk109.2.2.2.1.1
  have Xdm:=bk65.1.1.2.1.1
  have Xdp:=bk109.1.2.2.2.1
  have Xdt:=bk107.1.2.1.2.1.2
  have Xdu:=bk107.1.1.1.2.1.1
  have Xdv:=bk109.2.2.1.1.1
  have Xdy:=bk107.1.2.2.2.2.2
  have Xdz:=bk45.1.1.1.1.2.1
  have XdB:=bk43.2.2.2.2.1.2
  have XdD:=bk43.2.1.2.2.2.2
  have XdE:=bk49.1.2.2.1.2.1
  have XdG:=bk1.1.2.2.1.1
  have XdJ:=bk109.2.1.1.2.2.2
  have XdO:=bk107.1.1.2.1.1
  have XdP:=bk109.2.1.2.2.2.1
  have XdS:=bk107.1.2.2.1.2.2
  have XdT:=bk109.1.1.1.1.1
  have XdW:=bk107.2.1.2.1.1
  have XdX:=bk113.1.2.2.2.2.2
  have XdZ:=bk65.1.2.1.2.2.2
  have Xec:=bk109.2.1.2.1.1
  have Xee:=bk1.2.2.1.2.2.2
  have Xef:=bk43.2.1.1.1.1
  have Xeh:=bk43.2.2.1.2.1.1
  have Xek:=bk107.1.2.1.2.2.2
  have Xem:=bk49.1.1.1.2.1
  have Xen:=bk45.2.2.2.2.2.1
  have Xep:=bk45.2.1.1.1.1
  have Xeq:=bk113.2.1.2.1.2.2
  have Xes:=bk65.1.1.1.2.1
  have Xev:=bk45.2.1.1.2.2.2
  have Xey:=bk65.2.1.2.1.1
  have Xez:=bk107.1.2.1.1.2.1
  have XeB:=bk45.2.1.2.2.2.2
  have XeE:=bk43.2.1.1.2.1.2
  have XeG:=bk107.2.2.1.1.2.1
  have XeJ:=bk43.2.1.2.1.2.1
  have XeK:=bk113.1.2.1.1.2.2
  have XeL:=bk109.2.2.1.2.2.2
  have XeM:=bk65.1.1.2.2.1.2
  have XeP:=bk109.2.1.1.1.1
  have XeU:=bk107.1.1.1.1.1
  have XeV:=bk109.2.1.2.2.2.2
  have XeY:=bk107.1.2.2.2.1.2
  have XeZ:=bk45.1.1.2.1.1
  have Xfb:=bk107.2.2.1.2.2.2
  have Xfd:=bk43.2.1.1.2.2.2
  have Xfe:=bk113.1.2.1.2.2.2
  have Xfg:=bk65.1.2.1.2.1.2
  have Xfj:=bk109.2.1.1.1.2
  have Xfm:=bk107.1.1.2.1.2.1
  have Xfn:=bk109.2.1.2.1.2
  have Xfq:=bk107.2.1.1.1.2.2
  have Xfr:=bk109.1.1.1.2.2.2
  have Xfv:=bk107.2.1.2.2.2.1
  have Xfw:=bk113.1.2.1.2.1
  have Xfy:=bk65.1.2.2.1.1
  have XfD:=bk65.2.2.1.2.1.2
  have XfE:=bk43.1.2.2.2.1.1
  have XfG:=bk43.2.2.1.1.2.1
  have XfJ:=bk107.1.2.1.2.2.1
  have XfL:=bk49.1.1.2.1.2.1
  have XfM:=bk45.2.2.2.2.1.2
  have XfO:=bk45.1.2.2.1.2.2
  have XfP:=bk113.2.1.2.2.1
  have XfR:=bk65.1.1.1.1.2.2
  have XfY:=bk107.1.2.1.1.2.2
  have XfZ:=bk43.1.1.2.1.1
  have Xga:=bk45.2.1.2.2.1
  have Xgi:=bk43.2.1.2.2.1.1
  have Xgk:=bk109.2.2.2.2.1
  have Xgl:=bk65.1.2.1.1.1
  have Xgn:=bk1.2.2.2.1.2.1
  have Xgo:=bk109.1.2.2.1.2
  have Xgp:=bk49.2.2.1.1.2.2
  have Xgt:=bk107.1.1.1.1.2.1
  have Xgu:=bk109.2.2.1.1.2
  have Xgx:=bk107.2.1.1.1.1
  have Xgy:=bk45.1.1.1.2.2.1
  have XgA:=bk107.2.2.2.2.2.1
  have XgC:=bk107.2.1.2.1.2.2
  have XgD:=bk113.1.2.1.2.2.1
  have XgF:=bk65.1.2.1.1.2.2
  have XgI:=bk109.1.2.1.2.2.1
  have XgM:=bk107.1.1.1.2.2.1
  have XgN:=bk43.2.2.1.2.1.2
  have XgQ:=bk107.2.1.1.2.1.1
  have XgR:=bk109.1.1.1.2.2.1
  have XgV:=bk107.2.1.2.2.1.2
  have XgW:=bk49.2.1.2.1.2.1
  have XgY:=bk65.1.2.1.1.2.1
  have Xhd:=bk43.2.1.1.1.2.1
  have Xhf:=bk107.2.2.1.2.1.2
  have Xhi:=bk107.2.1.1.2.1.2
  have Xhl:=bk109.2.2.2.1.2.2
  have Xhn:=bk45.1.2.2.1.2.1
  have Xho:=bk113.2.1.2.1.2.1
  have Xhq:=bk65.1.1.2.1.2.1
  have Xht:=bk109.1.2.2.2.2.2
  have Xhx:=bk107.1.2.1.2.1.1
  have Xhy:=bk43.1.1.1.2.1.2
  have Xhz:=bk45.2.1.2.1.2.2
  have XhC:=bk107.1.2.2.2.2.1
  have XhD:=bk45.1.1.1.1.1
  have XhH:=bk43.2.1.2.2.2.1
  have XhI:=bk49.1.2.1.2.2.2
  have XhJ:=bk109.2.2.1.2.2.1
  have XhN:=bk109.2.1.1.2.1
  have XhO:=bk113.2.1.2.2.2.1
  have XhR:=bk107.1.1.1.1.2.2
  have XhS:=bk109.2.1.2.2.1
  have XhV:=bk107.1.2.2.2.1.1
  have XhW:=bk109.1.1.1.2.1
  have Xia:=bk107.2.1.2.1.2.1
  have Xib:=bk113.2.1.1.1.1
  have Xid:=bk65.1.2.1.2.1.1
  have Xig:=bk109.1.2.1.2.1
  have Xik:=bk43.1.2.2.2.1.2
  have Xil:=bk107.1.1.1.2.2.2
  have Xim:=bk43.2.2.1.1.2.2
  have Xin:=bk49.2.2.2.2.2.2
  have Xip:=bk107.2.1.1.1.2.1
  have Xir:=bk49.1.1.1.1.2.2
  have Xis:=bk45.2.2.2.2.2.2
  have Xiu:=bk107.2.1.1.2.2.1
  have Xiv:=bk49.2.1.1.1.2.1
  have Xix:=bk1.2.1.1.2.1.2
  have XiA:=bk45.2.2.1.1.2.1
  have XiC:=bk65.2.2.1.1.1
  have XiD:=bk43.1.2.1.2.2.2
  have XiF:=bk107.2.2.1.1.2.2
  have XiK:=bk113.1.1.1.1.2.1
  have XiL:=bk109.2.2.2.1.2.1
  have XiN:=bk45.1.2.1.2.2.1
  have XiO:=bk113.2.1.1.2.2.2
  have XiU:=bk49.1.2.2.2.2.1
  have Xja:=bk109.1.1.2.2.1
  have Xjd:=bk113.1.1.2.1.1
  have Xjs:=bk113.2.1.1.2.1
  have Xjv:=bk49.2.2.2.2.1
  have Xjx:=bk43.2.1.2.1.1
  have Xjz:=bk1.1.2.2.2.2.2
  have XjA:=bk49.1.1.2.1.2.2
  have XjC:=bk49.2.1.2.2.2.2
  have XjF:=bk107.1.1.2.1.2.2
  have XjG:=bk113.1.2.1.1.2.1
  have XjQ:=bk107.1.2.2.1.1
  have XjV:=bk113.2.2.2.1.2.1
  have XjY:=bk113.1.1.1.2.1
  have Xkb:=bk113.2.2.1.2.2.1
  have Xkd:=bk45.1.2.1.2.2.2
  have Xkf:=bk107.1.1.2.2.2.1
  have Xkl:=bk49.2.1.1.2.2.2
  have Xkt:=bk43.2.2.2.2.2.1
  have Xky:=bk49.1.2.2.2.1
  have XkF:=bk49.1.2.1.1.2.2
  have XkH:=bk109.2.2.2.2.2.2
  have XkT:=bk113.1.2.1.1.1
  have XkY:=bk107.2.2.1.2.2.1
  have Xlg:=bk109.2.2.1.2.1
  have Xlk:=bk113.2.1.1.1.2.2
  have Xlq:=bk49.1.1.2.2.2.2
  have Xlt:=bk49.2.2.1.2.2.2
  have Xlv:=bk107.1.1.2.2.1.2
  have Xlw:=bk113.1.1.1.1.1
  have XlC:=bk109.1.2.1.2.2.2
  have XlO:=bk113.2.2.2.2.1.2
  have XlQ:=bk43.2.1.1.2.2.1
  have XlS:=bk113.1.1.1.2.2.1
  have XlV:=bk113.2.1.2.2.2.2
  have XlZ:=bk107.1.2.1.1.1
  have Xma:=bk49.1.2.2.1.1
  have Xme:=bk109.1.2.1.1.2
  have Xmn:=bk45.1.1.2.2.2.2
  have Xmt:=bk113.1.1.2.1.2.2
  have Xmx:=bk107.2.2.2.1.1
  have XmC:=bk49.1.2.2.1.2.2
  have XmI:=bk45.2.1.2.1.1
  have XmK:=bk113.1.2.2.1.2.1
  have XmO:=bk109.2.2.2.2.2.1
  have XmS:=bk113.2.1.2.1.1
  have XmV:=bk49.2.2.2.1.2.2
  have XmY:=bk49.1.1.1.2.2.1
  have Xna:=bk109.1.1.2.2.2.2
  have Xnd:=bk45.1.2.2.2.2.1
  have Xng:=bk43.1.1.2.2.1.1
  have Xnh:=bk113.1.1.2.2.2.2
  have Xnq:=bk107.1.2.2.1.2.1
  have Xnt:=bk113.2.2.2.1.2.2
  have Xnx:=bk49.1.2.1.1.2.1
  have XnA:=bk49.2.2.1.2.1
  have XnC:=bk45.1.2.2.1.1
  have XnI:=bk109.1.2.2.1.1
  have XnO:=bk1.2.1.2.2.1.1
  have XnS:=bk113.2.2.2.2.2.2
  have XnU:=bk43.2.2.1.1.1
  have XnX:=bk113.1.1.1.2.2.2
  have Xob:=bk43.2.2.2.1.2.2
  have Xog:=bk49.1.2.1.2.2.1
  have Xoj:=bk43.1.2.2.1.2.1
  have Xoo:=bk49.2.1.1.1.1
  have Xos:=bk45.1.2.1.1.1
  have Xox:=bk113.1.1.2.2.1
  have XoC:=bk109.1.2.2.2.2.1
  have XoQ:=bk113.2.1.1.2.2.1
  have XoT:=bk49.2.2.2.1.1
  have XoW:=bk109.1.1.2.2.2.1
  have XoY:=bk45.1.2.2.2.1
  have Xpt:=bk113.2.2.2.2.1.1
  have Xpv:=bk43.2.1.2.2.1.2
  have XpA:=bk113.2.2.2.1.1
  have XpE:=bk107.1.1.2.2.2.2
  have XpM:=bk49.2.1.2.1.1
  have XpQ:=bk1.2.1.2.2.1.2
  have XpX:=bk113.1.1.1.1.2.2
  have Xqb:=bk43.2.2.2.1.2.1
  have Xqe:=bk49.1.2.1.2.1
  have Xqi:=bk43.2.1.1.1.2.2
  have Xqy:=bk107.2.2.2.2.2.2
  have XqA:=bk49.1.2.2.2.2.2
  by_cases h28 : (∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
    have u92 := (R u28 (zs 27 (by decide)) 28)
    have u27 := (R u60 (R u32 (R u28 (zu 27 0 [26,31,59] (by decide)) 28) 32) 60)
    have u26 := (R u60 (R u32 (R u28 (zu 27 0 [25,31,59] (by decide)) 28) 32) 60)
    have u20 := (R u60 (R u32 (R u28 (zu 27 0 [31,19,59] (by decide)) 28) 32) 60)
    have u12 := (R u60 (R u32 (R u28 (zu 27 0 [31,11,59] (by decide)) 28) 32) 60)
    have u31 := (R u32 (R u30 (R u28 (zu 31 0 [30,29,27] (by decide)) 28) 30) 32)
    have u24 := (R u32 (R u30 (R u28 (zu 31 0 [29,27,23] (by decide)) 28) 30) 32)
    have good : Claims4 f s10674 := ⟨⟨⟨⟨⟨(R u1 XcR 1),XcS,(R XqD u12 12),(R u1 XcR 1)⟩,⟨XcT,XcU,XqE,XcT⟩,⟨(R u113 XaF 113),XcV,(R (R XqF u20 20) u84 84),(R u113 XaF 113)⟩,⟨(R XaG u92 92),XcW,(R (R XqG u16 16) u31 31),(R XaG u92 92)⟩⟩,⟨⟨XcX,(R u45 XcY 45),(R (R XqH u20 20) u84 84),XcX⟩,⟨(R XcZ u78 78),Xda,(R (R (R XqI u12 12) u20 20) u84 84),(R XcZ u78 78)⟩,⟨XaH,(R u120 Xdb 120),(R (R (R (zp true [19,25,38] [] 0 0 (by decide)) u20 20) u26 26) u84 84),XaH⟩,⟨(R u87 XaI 87),XqJ,(R XqK u64 64),(R u87 XaI 87)⟩⟩,⟨⟨Xdc,Xdd,(R (R XqL u20 20) u84 84),Xdc⟩,⟨(R Xde u92 92),(R u109 Xdf 109),(R XqM u12 12),(R Xde u92 92)⟩,⟨(R u87 XaJ 87),(R u126 Xdg 126),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u20 20) u84 84),(R u87 XaJ 87)⟩,⟨Xaa,XqN,Xaa,Xaa⟩⟩,⟨⟨Xdh,Xdi,(R XqO u27 27),Xdh⟩,⟨Xdj,Xdk,(R (R (R XqP u20 20) u78 78) u84 84),Xdj⟩,⟨XaK,(R u126 Xdl 126),(R XqQ u27 27),XaK⟩,⟨Xab,XqR,Xab,Xab⟩⟩⟩,⟨⟨⟨Xdm,Xdn,(R XqS u12 12),Xdm⟩,⟨Xdo,Xdp,(R XqT u27 27),Xdo⟩,⟨XaL,(R u60 Xdq 60),(R (R (R XqU u20 20) u26 26) u84 84),XaL⟩,⟨(R XaM u94 94),(R u126 (R u120 Xdr 120) 126),(R XqV u24 24),(R XaM u94 94)⟩⟩,⟨⟨Xds,(R u109 Xdt 109),(R (R (R (zp true [19,25] [16] 1 0 (by decide)) u20 20) u26 26) u84 84),Xds⟩,⟨Xdu,Xdv,(R (R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u20 20) u84 84),Xdu⟩,⟨(R u30 XaN 30),(R u120 Xdw 120),(R (R (R XqW u20 20) u27 27) u84 84),(R u30 XaN 30)⟩,⟨(R u113 XaO 113),XqX,(R (R XqY u16 16) u24 24),(R u113 XaO 113)⟩⟩,⟨⟨Xdx,Xdy,(R (R XqZ u20 20) u84 84),Xdx⟩,⟨Xdz,(R (R XdA u16 16) u64 64),(R Xra u12 12),Xdz⟩,⟨(R u87 XaP 87),(R u60 XdB 60),(R (R Xrb u20 20) u84 84),(R u87 XaP 87)⟩,⟨Xac,Xrc,Xac,Xac⟩⟩,⟨⟨(R u87 XdC 87),(R u60 XdD 60),Xrd,(R u87 XdC 87)⟩,⟨XaQ,XdE,(R (R Xre u26 26) u78 78),XaQ⟩,⟨XaR,(R u126 XdF 126),Xrf,XaR⟩,⟨(R Xad u118 118),Xrg,(R Xad u118 118),(R Xad u118 118)⟩⟩⟩,⟨⟨⟨XdG,XdH,(R (R (R Xrh u20 20) u78 78) u84 84),XdG⟩,⟨XdI,XdJ,(R (R (R Xri u12 12) u26 26) u78 78),XdI⟩,⟨(R (R XaS u20 20) u23 23),(R XdK u118 118),(R (R Xrj u20 20) u84 84),(R (R XaS u20 20) u23 23)⟩,⟨(R u32 (R u30 XaT 30) 32),XdL,(R (R Xrk u24 24) u31 31),(R u32 (R u30 XaT 30) 32)⟩⟩,⟨⟨XdM,XdN,(R (R (zp true [19,28] [16] 1 0 (by decide)) u20 20) u84 84),XdM⟩,⟨XdO,(R u126 XdP 126),(R (R (R Xrl u12 12) u26 26) u27 27),XdO⟩,⟨(R (R XaU u94 94) u118 118),(R u120 (R XdQ u118 118) 120),(R (R (R Xrm u20 20) u27 27) u84 84),(R (R XaU u94 94) u118 118)⟩,⟨XaV,XaW,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),XaV⟩⟩,⟨⟨XdR,XdS,Xrn,XdR⟩,⟨XdT,XdU,(R Xro u78 78),XdT⟩,⟨(R u87 XaX 87),(R u60 (R u28 (zu 59 0 [57,51,27] (by decide)) 28) 60),(R (R Xrp u26 26) u27 27),(R u87 XaX 87)⟩,⟨XiR,Xrq,XiR,XiR⟩⟩,⟨⟨XdV,XdW,(R Xrr u78 78),XdV⟩,⟨(R (R XaY u78 78) u96 96),XdX,(R (R Xrs u27 27) u78 78),(R (R XaY u78 78) u96 96)⟩,⟨(R (R XaZ u92 92) u94 94),(R u126 (R (R XdY u94 94) u118 118) 126),(R Xrt u24 24),(R (R XaZ u92 92) u94 94)⟩,⟨Xae,Xru,Xae,Xae⟩⟩⟩,⟨⟨⟨XdZ,Xea,(R Xrv u78 78),XdZ⟩,⟨Xeb,Xec,(R (R Xrw u12 12) u78 78),Xeb⟩,⟨(R Xba u23 23),(R u120 Xed 120),(R (R (R (R Xrx u20 20) u26 26) u27 27) u84 84),(R Xba u23 23)⟩,⟨Xbb,Xry,(R (R Xrz u24 24) u64 64),Xbb⟩⟩,⟨⟨Xee,Xef,(R (R XrA u20 20) u84 84),Xee⟩,⟨(R Xeg u92 92),(R u45 Xeh 45),(R (R XrB u12 12) u27 27),(R Xeg u92 92)⟩,⟨(R u87 Xbc 87),Xei,(R (R XrC u20 20) u84 84),(R u87 Xbc 87)⟩,⟨Xbd,XrD,(R (R XrE u16 16) u64 64),Xbd⟩⟩,⟨⟨(R Xej u78 78),Xek,(R XrF u26 26),(R Xej u78 78)⟩,⟨Xel,Xem,(R (R (R (R XrG u20 20) u27 27) u78 78) u84 84),Xel⟩,⟨(R (R Xbe u26 26) u27 27),Xen,(R XrH u26 26),(R (R Xbe u26 26) u27 27)⟩,⟨Xaf,XrI,Xaf,Xaf⟩⟩,⟨⟨Xeo,Xep,(R XrJ u78 78),Xeo⟩,⟨(R u49 Xbf 49),Xeq,(R XrK u78 78),(R u49 Xbf 49)⟩,⟨(R Xbg u92 92),(R Xer u64 64),(R XrL u16 16),(R Xbg u92 92)⟩,⟨Xag,(R XrM u26 26),Xag,Xag⟩⟩⟩⟩,⟨⟨⟨⟨Xes,Xet,(R (R XrN u12 12) u27 27),Xes⟩,⟨Xeu,Xev,(R XrO u26 26),Xeu⟩,⟨(R u113 Xbh 113),Xew,(R (R XrP u20 20) u84 84),(R u113 Xbh 113)⟩,⟨Xbi,Xex,(R (R XrQ u16 16) u118 118),Xbi⟩⟩,⟨⟨Xey,(R u109 Xez 109),(R (R XrR u20 20) u84 84),Xey⟩,⟨XeA,XeB,(R (R (R (R XrS u12 12) u20 20) u26 26) u84 84),XeA⟩,⟨(R u30 Xbj 30),(R u120 (R u87 XeC 87) 120),(R (R (R XrT u20 20) u26 26) u84 84),(R u30 Xbj 30)⟩,⟨(R u87 Xbk 87),XrU,(R (R XrV u16 16) u24 24),(R u87 Xbk 87)⟩⟩,⟨⟨XeD,XeE,(R (R (zp true [19,41] [16] 0 0 (by decide)) u20 20) u84 84),XeD⟩,⟨(R XeF u92 92),(R u109 XeG 109),(R XrW u12 12),(R XeF u92 92)⟩,⟨(R u87 Xbl 87),(R u126 XeH 126),(R (R (zp true [19,37,62] [] 0 0 (by decide)) u20 20) u84 84),(R u87 Xbl 87)⟩,⟨Xah,XrX,Xah,Xah⟩⟩,⟨⟨XeI,XeJ,(R XrY u27 27),XeI⟩,⟨Xbm,XeK,(R (R (R XrZ u20 20) u78 78) u84 84),Xbm⟩,⟨Xbn,(R u126 XeL 126),(R Xsa u27 27),Xbn⟩,⟨(R Xai u118 118),Xsb,(R Xai u118 118),(R Xai u118 118)⟩⟩⟩,⟨⟨⟨XeM,XeN,(R (R (R Xsc u20 20) u78 78) u84 84),XeM⟩,⟨XeO,XeP,Xsd,XeO⟩,⟨Xbo,(R (R XeQ u84 84) u124 124),(R (R (R Xse u20 20) u27 27) u84 84),Xbo⟩,⟨(R Xbp u94 94),(R u126 XeR 126),(R Xsf u24 24),(R Xbp u94 94)⟩⟩,⟨⟨XeS,XeT,(R (R (R (zp true [19,25] [32] 0 0 (by decide)) u20 20) u26 26) u84 84),XeS⟩,⟨XeU,XeV,(R (R (R Xsg u12 12) u20 20) u84 84),XeU⟩,⟨(R u30 Xbq 30),(R u120 XeW 120),(R (R (R Xsh u20 20) u27 27) u84 84),(R u30 Xbq 30)⟩,⟨(R u113 Xbr 113),Xsi,(R (R Xsj u16 16) u24 24),(R u113 Xbr 113)⟩⟩,⟨⟨XeX,XeY,(R Xsk u26 26),XeX⟩,⟨XeZ,(R (R Xfa u16 16) u64 64),(R (R (R Xsl u20 20) u78 78) u84 84),XeZ⟩,⟨(R u87 Xbs 87),Xfb,(R (R Xsm u20 20) u84 84),(R u87 Xbs 87)⟩,⟨Xaj,Xsn,Xaj,Xaj⟩⟩,⟨⟨(R u87 Xfc 87),(R u60 Xfd 60),Xso,(R u87 Xfc 87)⟩,⟨Xbt,Xfe,(R (R Xsp u27 27) u78 78),Xbt⟩,⟨Xbu,(R u126 Xff 126),Xsq,Xbu⟩,⟨(R Xak u118 118),Xsr,(R Xak u118 118),(R Xak u118 118)⟩⟩⟩,⟨⟨⟨Xfg,(R u120 Xfh 120),(R (R Xss u26 26) u78 78),Xfg⟩,⟨Xfi,Xfj,(R (R (R Xst u12 12) u27 27) u78 78),Xfi⟩,⟨(R u87 Xbv 87),(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56) u62 62),(R (R Xsu u20 20) u84 84),(R u87 Xbv 87)⟩,⟨(R u32 (R u30 Xbw 30) 32),(zb 0 5 (by decide)),(R Xsv u24 24),(R u32 (R u30 Xbw 30) 32)⟩⟩,⟨⟨Xfk,Xfl,(R (R Xsw u20 20) u84 84),Xfk⟩,⟨Xfm,(R u126 Xfn 126),(R (R Xsx u12 12) u26 26),Xfm⟩,⟨(R (R Xbx u94 94) u118 118),(R u120 (R Xfo u118 118) 120),(R (R (R Xsy u20 20) u27 27) u84 84),(R (R Xbx u94 94) u118 118)⟩,⟨Xby,Xsz,(R (R XsA u16 16) u64 64),Xby⟩⟩,⟨⟨(R Xfp u78 78),Xfq,XsB,(R Xfp u78 78)⟩,⟨Xfr,Xfs,(R XsC u78 78),Xfr⟩,⟨(R u120 (R u87 Xbz 87) 120),(R (R u60 Xft 60) u64 64),(R XsD u26 26),(R u120 (R u87 Xbz 87) 120)⟩,⟨Xal,XsE,Xal,Xal⟩⟩,⟨⟨(R (R Xfu u16 16) u24 24),Xfv,(R (R XsF u26 26) u78 78),(R (R Xfu u16 16) u24 24)⟩,⟨(R (R XbA u78 78) u96 96),Xfw,(R XsG u78 78),(R (R XbA u78 78) u96 96)⟩,⟨(R (R XbB u92 92) u94 94),(R u126 (R (R Xfx u94 94) u118 118) 126),(R XsH u31 31),(R (R XbB u92 92) u94 94)⟩,⟨Xam,XsI,Xam,Xam⟩⟩⟩,⟨⟨⟨Xfy,(R u120 Xfz 120),(R XsJ u78 78),Xfy⟩,⟨XfA,(R u109 XfB 109),(R (R XsK u12 12) u78 78),XfA⟩,⟨(R u87 XbC 87),(R u120 (R u87 XfC 87) 120),(R (R (R XsL u20 20) u26 26) u84 84),(R u87 XbC 87)⟩,⟨XbD,XsM,(R (R XsN u64 64) u118 118),XbD⟩⟩,⟨⟨XfD,XfE,(R (R (zp true [19,37] [16] 0 0 (by decide)) u20 20) u84 84),XfD⟩,⟨XfF,(R u45 XfG 45),(R (R XsO u12 12) u27 27),XfF⟩,⟨(R u87 XbE 87),XfH,(R (R XsP u20 20) u84 84),(R u87 XbE 87)⟩,⟨XbF,XsQ,(R (R XsR u16 16) u64 64),XbF⟩⟩,⟨⟨(R XfI u78 78),XfJ,(R XsS u27 27),(R XfI u78 78)⟩,⟨(R (R XfK u16 16) u31 31),XfL,(R (R (R XsT u20 20) u78 78) u84 84),(R (R XfK u16 16) u31 31)⟩,⟨(R (R XbG u26 26) u27 27),XfM,(R XsU u26 26),(R (R XbG u26 26) u27 27)⟩,⟨Xan,XsV,Xan,Xan⟩⟩,⟨⟨XfN,XfO,(R XsW u78 78),XfN⟩,⟨(R u49 XbH 49),XfP,(R XsX u78 78),(R u49 XbH 49)⟩,⟨(R XbI u92 92),(R (R XfQ u31 31) u64 64),(R XsY u16 16),(R XbI u92 92)⟩,⟨Xao,(R XsZ u27 27),Xao,Xao⟩⟩⟩⟩,⟨⟨⟨⟨XfR,XfS,(R Xta u12 12),XfR⟩,⟨XfT,(R u45 XfU 45),(R Xtb u26 26),XfT⟩,⟨(R u113 XbJ 113),XfV,(R (R Xtc u20 20) u84 84),(R u113 XbJ 113)⟩,⟨XbK,XfW,(R Xtd u24 24),XbK⟩⟩,⟨⟨XfX,(R u109 XfY 109),(R (R Xte u20 20) u84 84),XfX⟩,⟨XfZ,Xga,(R (R (R (R Xtf u12 12) u20 20) u27 27) u84 84),XfZ⟩,⟨XbL,(R u120 (R u87 Xgb 87) 120),(R (R (R Xtg u20 20) u26 26) u84 84),XbL⟩,⟨(R u87 XbM 87),Xth,(R (R (R Xti u16 16) u24 24) u31 31),(R u87 XbM 87)⟩⟩,⟨⟨Xgc,(R u43 Xgd 43),(R (R (zp true [19,41] [32] 0 0 (by decide)) u20 20) u84 84),Xgc⟩,⟨Xge,Xgf,(R Xtj u12 12),Xge⟩,⟨(R u87 XbN 87),(R u126 Xgg 126),(R (R Xtk u20 20) u84 84),(R u87 XbN 87)⟩,⟨Xap,XbO,Xap,Xap⟩⟩,⟨⟨(R u87 Xgh 87),(R u60 Xgi 60),Xtl,(R u87 Xgh 87)⟩,⟨XbP,(R u113 Xgj 113),(R (R (R Xtm u20 20) u78 78) u84 84),XbP⟩,⟨XbQ,Xgk,(R Xtn u27 27),XbQ⟩,⟨(R Xaq u118 118),XbR,(R Xaq u118 118),(R Xaq u118 118)⟩⟩⟩,⟨⟨⟨Xgl,(R u120 Xgm 120),(R (R (R Xto u20 20) u78 78) u84 84),Xgl⟩,⟨Xgn,Xgo,Xtp,Xgn⟩,⟨(R XbS u84 84),Xgp,(R (R Xtq u20 20) u84 84),(R XbS u84 84)⟩,⟨(R XbT u94 94),(R u126 (R u120 Xgq 120) 126),(R Xtr u118 118),(R XbT u94 94)⟩⟩,⟨⟨Xgr,Xgs,(R (R (R (zp true [19,25] [32] 0 1 (by decide)) u20 20) u26 26) u84 84),Xgr⟩,⟨Xgt,(R u126 Xgu 126),(R (R (R Xts u12 12) u20 20) u84 84),Xgt⟩,⟨(R u30 XbU 30),(R u120 Xgv 120),(R (R (R Xtt u20 20) u27 27) u84 84),(R u30 XbU 30)⟩,⟨(R u113 XbV 113),Xtu,(R (R (R Xtv u16 16) u24 24) u118 118),(R u113 XbV 113)⟩⟩,⟨⟨Xgw,Xgx,(R Xtw u27 27),Xgw⟩,⟨Xgy,(R (R Xgz u16 16) u64 64),(R Xtx u78 78),Xgy⟩,⟨(R u87 XbW 87),XgA,(R Xty u26 26),(R u87 XbW 87)⟩,⟨Xar,Xtz,Xar,Xar⟩⟩,⟨⟨(R u87 XgB 87),XgC,(R (R XtA u12 12) u78 78),(R u87 XgB 87)⟩,⟨XbX,XgD,(R (R XtB u27 27) u78 78),XbX⟩,⟨XbY,(R u126 (R XgE u118 118) 126),XtC,XbY⟩,⟨Xas,XtD,Xas,Xas⟩⟩⟩,⟨⟨⟨XgF,(R u120 XgG 120),(R (R XtE u27 27) u78 78),XgF⟩,⟨XgH,XgI,(R (R XtF u12 12) u78 78),XgH⟩,⟨(R u87 XbZ 87),(R (R XgJ u56 56) u62 62),(R (R XtG u20 20) u84 84),(R u87 XbZ 87)⟩,⟨(R u32 (R u30 Xca 30) 32),Xcb,(R (R XtH u24 24) u118 118),(R u32 (R u30 Xca 30) 32)⟩⟩,⟨⟨(R XgK u84 84),XgL,(R (R XtI u20 20) u84 84),(R XgK u84 84)⟩,⟨XgM,(R u45 XgN 45),(R (R XtJ u12 12) u26 26),XgM⟩,⟨(R (R Xcc u94 94) u118 118),(R u120 (R XgO u118 118) 120),(R (R XtK u20 20) u84 84),(R (R Xcc u94 94) u118 118)⟩,⟨Xcd,XtL,(R (R XtM u16 16) u64 64),Xcd⟩⟩,⟨⟨(R XgP u78 78),XgQ,XtN,(R XgP u78 78)⟩,⟨XgR,XgS,(R (R (R XtO u20 20) u78 78) u84 84),XgR⟩,⟨(R u120 (R u87 Xce 87) 120),XgT,(R XtP u26 26),(R u120 (R u87 Xce 87) 120)⟩,⟨Xat,XtQ,Xat,Xat⟩⟩,⟨⟨XgU,XgV,(R XtR u78 78),XgU⟩,⟨(R (R Xcf u78 78) u96 96),XgW,(R XtS u78 78),(R (R Xcf u78 78) u96 96)⟩,⟨(R (R Xcg u92 92) u94 94),(R u126 (R (R XgX u94 94) u118 118) 126),(R XtT u16 16),(R (R Xcg u92 92) u94 94)⟩,⟨Xau,(R XtU u78 78),Xau,Xau⟩⟩⟩,⟨⟨⟨XgY,(R u120 XgZ 120),(R XtV u78 78),XgY⟩,⟨Xha,Xhb,(R (R XtW u12 12) u78 78),Xha⟩,⟨(R u87 Xch 87),(R u120 Xhc 120),(R (R (R XtX u20 20) u26 26) u84 84),(R u87 Xch 87)⟩,⟨(R u87 Xci 87),XtY,(R (R XtZ u16 16) u64 64),(R u87 Xci 87)⟩⟩,⟨⟨bk65.2.2.2.1.1,Xhd,(R (R (zp true [19,37] [32] 0 0 (by decide)) u20 20) u84 84),bk65.2.2.2.1.1⟩,⟨(R Xhe u92 92),(R u109 Xhf 109),(R (R Xub u12 12) u27 27),(R Xhe u92 92)⟩,⟨(R u87 Xcj 87),(R u60 Xhg 60),(R (R Xuc u20 20) u84 84),(R u87 Xcj 87)⟩,⟨Xck,Xud,(R (R Xue u24 24) u64 64),Xck⟩⟩,⟨⟨(R Xhh u78 78),Xhi,(R Xuf u27 27),(R Xhh u78 78)⟩,⟨(R (R Xhj u16 16) u31 31),(R u49 Xhk 49),(R (R (R Xug u20 20) u78 78) u84 84),(R (R Xhj u16 16) u31 31)⟩,⟨(R Xcl u27 27),(R u126 Xhl 126),(R Xuh u27 27),(R Xcl u27 27)⟩,⟨Xav,Xui,Xav,Xav⟩⟩,⟨⟨Xhm,Xhn,(R (R Xuj u20 20) u84 84),Xhm⟩,⟨(R u49 Xcm 49),Xho,(R (R Xuk u20 20) u84 84),(R u49 Xcm 49)⟩,⟨(R Xcn u92 92),(R (R Xhp u31 31) u64 64),(R Xul u16 16),(R Xcn u92 92)⟩,⟨Xaw,Xum,Xaw,Xaw⟩⟩⟩⟩,⟨⟨⟨⟨Xhq,Xhr,(R Xun u12 12),Xhq⟩,⟨Xhs,Xht,(R Xuo u27 27),Xhs⟩,⟨(R (R Xco u20 20) u26 26),(R u60 Xhu 60),(R Xup u26 26),(R (R Xco u20 20) u26 26)⟩,⟨(R Xcp u94 94),Xhv,(R Xuq u118 118),(R Xcp u94 94)⟩⟩,⟨⟨Xhw,(R u109 Xhx 109),(R (R (R (zp true [19,25] [16] 0 0 (by decide)) u20 20) u26 26) u84 84),Xhw⟩,⟨Xhy,Xhz,(R (R (R Xur u12 12) u20 20) u84 84),Xhy⟩,⟨(R u30 Xcq 30),(R u120 XhA 120),(R (R (R Xus u20 20) u26 26) u84 84),(R u30 Xcq 30)⟩,⟨(R Xcr u96 96),Xut,(R (R Xuu u16 16) u24 24),(R Xcr u96 96)⟩⟩,⟨⟨XhB,XhC,(R (R Xuv u20 20) u84 84),XhB⟩,⟨XhD,(R XhE u16 16),(R Xuw u12 12),XhD⟩,⟨(R u87 Xcs 87),(R u126 XhF 126),(R (R Xux u20 20) u84 84),(R u87 Xcs 87)⟩,⟨Xax,Xuy,Xax,Xax⟩⟩,⟨⟨(R u87 XhG 87),XhH,Xuz,(R u87 XhG 87)⟩,⟨Xct,XhI,(R (R (R XuA u26 26) u27 27) u78 78),Xct⟩,⟨Xcu,XhJ,XuB,Xcu⟩,⟨(R Xay u118 118),XuC,(R Xay u118 118),(R Xay u118 118)⟩⟩⟩,⟨⟨⟨(R u65 XhK 65),(R u120 XhL 120),(R (R (R XuD u20 20) u78 78) u84 84),(R u65 XhK 65)⟩,⟨XhM,XhN,(R (R (R (R XuE u12 12) u20 20) u78 78) u84 84),XhM⟩,⟨(R Xcv u84 84),XhO,(R (R XuF u20 20) u84 84),(R Xcv u84 84)⟩,⟨(R Xcw u94 94),Xcx,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R Xcw u94 94)⟩⟩,⟨⟨XhP,XhQ,(R (R XuG u20 20) u84 84),XhP⟩,⟨XhR,XhS,(R XuH u12 12),XhR⟩,⟨Xcy,(R u120 (R XhT u118 118) 120),(R (R (R XuI u20 20) u27 27) u84 84),Xcy⟩,⟨Xcz,XuJ,(R XuK u16 16),Xcz⟩⟩,⟨⟨XhU,XhV,XuL,XhU⟩,⟨XhW,XhX,(R XuM u78 78),XhW⟩,⟨(R u87 XcA 87),(R XhY u124 124),XuN,(R u87 XcA 87)⟩,⟨Xaz,XuO,Xaz,Xaz⟩⟩,⟨⟨(R u87 XhZ 87),Xia,(R XuP u12 12),(R u87 XhZ 87)⟩,⟨XcB,Xib,(R (R XuQ u27 27) u78 78),XcB⟩,⟨XcC,(R u126 (R (R Xic u94 94) u118 118) 126),(R XuR u16 16),XcC⟩,⟨XaA,XuS,XaA,XaA⟩⟩⟩,⟨⟨⟨Xid,(R u120 Xie 120),(R (R XuT u27 27) u78 78),Xid⟩,⟨Xif,Xig,(R (R XuU u12 12) u78 78),Xif⟩,⟨(R u87 XcD 87),Xih,(R (R XuV u20 20) u84 84),(R u87 XcD 87)⟩,⟨(R u87 XcE 87),Xii,(R XuW u24 24),(R u87 XcE 87)⟩⟩,⟨⟨Xij,Xik,(R (R (zp true [19,35] [16] 1 0 (by decide)) u20 20) u84 84),Xij⟩,⟨Xil,(R u45 Xim 45),(R (R XuX u12 12) u26 26),Xil⟩,⟨(R u87 XcF 87),Xin,(R (R XuY u20 20) u84 84),(R u87 XcF 87)⟩,⟨XcG,XuZ,(R (R Xva u16 16) u64 64),XcG⟩⟩,⟨⟨Xio,Xip,(R Xvb u26 26),Xio⟩,⟨(R Xiq u16 16),Xir,(R (R (R (R Xvc u20 20) u26 26) u78 78) u84 84),(R Xiq u16 16)⟩,⟨(R u120 XcH 120),Xis,(R Xvd u26 26),(R u120 XcH 120)⟩,⟨XaB,Xve,XaB,XaB⟩⟩,⟨⟨Xit,Xiu,(R Xvf u78 78),Xit⟩,⟨(R (R XcI u78 78) u96 96),Xiv,(R Xvg u78 78),(R (R XcI u78 78) u96 96)⟩,⟨(R (R XcJ u92 92) u94 94),Xiw,(R Xvh u24 24),(R (R XcJ u92 92) u94 94)⟩,⟨XaC,Xvi,XaC,XaC⟩⟩⟩,⟨⟨⟨Xix,Xiy,(R Xvj u78 78),Xix⟩,⟨Xiz,XiA,(R (R Xvk u12 12) u78 78),Xiz⟩,⟨(R u87 XcK 87),(R u120 (R u87 XiB 87) 120),(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u20 20) u26 26) u84 84),(R u87 XcK 87)⟩,⟨(R u87 XcL 87),Xvl,(R (R Xvm u16 16) u64 64),(R u87 XcL 87)⟩⟩,⟨⟨XiC,XiD,(R (R Xvn u20 20) u84 84),XiC⟩,⟨(R XiE u92 92),(R u109 XiF 109),(R Xvo u12 12),(R XiE u92 92)⟩,⟨(R u87 XcM 87),(R u126 XiG 126),(R (R Xvp u20 20) u84 84),(R u87 XcM 87)⟩,⟨XcN,Xvq,(R Xvr u64 64),XcN⟩⟩,⟨⟨XiH,(R u107 XiI 107),(R Xvs u27 27),XiH⟩,⟨(R (R XiJ u16 16) u31 31),XiK,(R (R (R Xvt u20 20) u78 78) u84 84),(R (R XiJ u16 16) u31 31)⟩,⟨XcO,(R u126 XiL 126),(R Xvu u27 27),XcO⟩,⟨XaD,Xvv,XaD,XaD⟩⟩,⟨⟨XiM,XiN,(R (R Xvw u20 20) u84 84),XiM⟩,⟨(R u113 XcP 113),XiO,(R (R (R Xvx u20 20) u27 27) u84 84),(R u113 XcP 113)⟩,⟨(R XcQ u92 92),(R (R XiP u31 31) u64 64),(R (R Xvy u16 16) u24 24),(R XcQ u92 92)⟩,⟨XaE,(R (R Xvz u12 12) u78 78),XaE,XaE⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10674 ok10674)
  · have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s39266 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 3 (by decide)),(zp false [5,30,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨bk45.1.1.1.2.2.2,(zp true [25,26] [32] 0 0 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u28 28),bk45.1.1.1.2.2.2⟩,⟨(R (R u30 XiS 30) u62 62),(zp true [14,28,41] [] 0 0 (by decide)),(R (R u30 XiS 30) u62 62),(R (R u30 XiS 30) u62 62)⟩,⟨Xga,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),Xga,Xga⟩⟩,⟨⟨XvC,(zb 35 1 (by decide)),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u28 28) u64 64),XvC⟩,⟨(R u87 XcD 87),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u87 XcD 87),(R u87 XcD 87)⟩,⟨XiT,(zp true [21,28,41] [] 0 0 (by decide)),XiT,XiT⟩,⟨XiU,(zp false [24,30] [40] 1 0 (by decide)),XiU,XiU⟩⟩,⟨⟨(R u87 XhG 87),Xrg,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),(R u87 XhG 87)⟩,⟨(R u87 Xcj 87),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u87 Xcj 87),(R u87 Xcj 87)⟩,⟨Xam,(zp true [28,41,47] [] 0 0 (by decide)),Xam,Xam⟩,⟨(R u87 XiV 87),(zp false [3,9,39] [] 0 0 (by decide)),(R u87 XiV 87),(R u87 XiV 87)⟩⟩,⟨⟨XvD,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (R (zp false [18,27,53] [] 0 0 (by decide)) u28 28) u118 118),XvD⟩,⟨Xbu,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Xbu,Xbu⟩,⟨(R u43 Xgd 43),(zp false [6,17] [46] 0 1 (by decide)),(R u43 Xgd 43),(R u43 Xgd 43)⟩,⟨(R u126 XeL 126),(zp false [3,30,54] [] 0 0 (by decide)),(R u126 XeL 126),(R u126 XeL 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 5 (by decide)),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨Xdj,(zp true [26,35] [32] 0 0 (by decide)),(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u118 118),Xdj⟩,⟨(R u87 XcL 87),(R XuF u84 84),(R u87 XcL 87),(R u87 XcL 87)⟩,⟨(R u109 XeG 109),(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),(R u109 XeG 109),(R u109 XeG 109)⟩⟩,⟨⟨Xij,Xvq,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Xij⟩,⟨(R XiW u23 23),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R XiW u23 23),(R XiW u23 23)⟩,⟨Xal,(zp true [21,47,62] [] 0 0 (by decide)),Xal,Xal⟩,⟨XfP,(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u118 118),XfP,XfP⟩⟩,⟨⟨XvF,XsZ,(R (R XsR u16 16) u64 64),XvF⟩,⟨(R u87 XbW 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 XbW 87),(R u87 XbW 87)⟩,⟨XeN,(zp false [3,9] [40] 1 0 (by decide)),XeN,XeN⟩,⟨(R u120 (R XgO u118 118) 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 (R XgO u118 118) 120),(R u120 (R XgO u118 118) 120)⟩⟩,⟨⟨(R XvG u78 78),(zp true [14,25] [32] 0 1 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u28 28),(R XvG u78 78)⟩,⟨(R XiX u28 28),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R XiX u28 28),(R XiX u28 28)⟩,⟨XiY,(zp false [6,54] [46] 0 1 (by decide)),XiY,XiY⟩,⟨(R Xer u64 64),(zp false [5,6,23] [] 0 0 (by decide)),(R Xer u64 64),(R Xer u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 2 (by decide)),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨(R XiZ u96 96),(zp true [28,41] [32] 0 1 (by decide)),(R XiZ u96 96),(R XiZ u96 96)⟩,⟨XaV,(R Xsy u84 84),XaV,XaV⟩,⟨Xir,(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),Xir,Xir⟩⟩,⟨⟨XvI,(zb 48 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),XvI⟩,⟨XbL,XqT,XbL,XbL⟩,⟨Xja,XsU,Xja,Xja⟩,⟨(R u120 Xjb 120),(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),(R u120 Xjb 120),(R u120 Xjb 120)⟩⟩,⟨⟨XvJ,(zp true [11,28] [32] 0 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),XvJ⟩,⟨Xbe,(zp true [11,47,62] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨(R u120 XgG 120),(zp false [3,39] [46] 0 0 (by decide)),(R u120 XgG 120),(R u120 XgG 120)⟩,⟨(R u60 Xjc 60),(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),(R u60 Xjc 60),(R u60 Xjc 60)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.1.2⟩,⟨XaG,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),XaG,XaG⟩,⟨Xiu,(zp false [9,51] [40] 1 0 (by decide)),Xiu,Xiu⟩,⟨(R u126 (R u120 Xgq 120) 126),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R u126 (R u120 Xgq 120) 126),(R u126 (R u120 Xgq 120) 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 29 5 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨XaL,(zp true [41,47] [32] 0 1 (by decide)),XaL,XaL⟩,⟨XcN,(zp true [21,25,28] [] 0 0 (by decide)),XcN,XcN⟩,⟨Xjd,(zp false [20,54] [40] 1 0 (by decide)),Xjd,Xjd⟩⟩,⟨⟨(R XgP u78 78),Xui,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R XgP u78 78)⟩,⟨Xje,(R Xrw u78 78),Xje,Xje⟩,⟨Xjf,Xtn,Xjf,Xjf⟩,⟨(R (R Xjg u56 56) u62 62),(zp false [3,5,18] [] 0 0 (by decide)),(R (R Xjg u56 56) u62 62),(R (R Xjg u56 56) u62 62)⟩⟩,⟨⟨XvM,(R (zp true [13,21] [16] 0 0 (by decide)) u78 78),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),XvM⟩,⟨Xjh,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Xjh,Xjh⟩,⟨Xji,Xrt,Xji,Xji⟩,⟨XgA,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),XgA,XgA⟩⟩,⟨⟨XvN,(R Xuv u84 84),(zp false [23,39,51] [] 0 0 (by decide)),XvN⟩,⟨Xjj,(zp true [14,21,41] [] 0 0 (by decide)),Xjj,Xjj⟩,⟨XeP,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),XeP,XeP⟩,⟨Xjk,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),Xjk,Xjk⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 2 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.2.1⟩,⟨XdT,Xvb,(R (R (zp false [27,39,53] [] 0 0 (by decide)) u28 28) u118 118),XdT⟩,⟨(R u32 Xjl 32),(zp true [14,35,38] [] 0 0 (by decide)),(R u32 Xjl 32),(R u32 Xjl 32)⟩,⟨XeV,(zp false [17,20] [46] 0 1 (by decide)),XeV,XeV⟩⟩,⟨⟨XeS,(zb 37 0 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),XeS⟩,⟨Xjm,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Xjm,Xjm⟩,⟨Xar,(zp true [21,35,38] [] 0 0 (by decide)),Xar,Xar⟩,⟨XgD,(zp false [24,54] [40] 1 0 (by decide)),XgD,XgD⟩⟩,⟨⟨XvP,Xru,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),XvP⟩,⟨(R u87 Xjn 87),(zp true [11,21,28] [] 0 0 (by decide)),(R u87 Xjn 87),(R u87 Xjn 87)⟩,⟨XaC,(zp true [35,41,47] [] 0 0 (by decide)),XaC,XaC⟩,⟨(R u120 Xjo 120),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u120 Xjo 120),(R u120 Xjo 120)⟩⟩,⟨⟨XvQ,(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),XvQ⟩,⟨Xjp,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Xjp,Xjp⟩,⟨Xgx,(zp false [6,20] [46] 0 1 (by decide)),Xgx,Xgx⟩,⟨XhJ,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),XhJ,XhJ⟩⟩⟩,⟨⟨⟨Xgl,(zb 18 3 (by decide)),(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Xgl⟩,⟨Xbm,Xvs,Xbm,Xbm⟩,⟨Xjq,(R XuV u84 84),Xjq,Xjq⟩,⟨(R (R XdA u16 16) u64 64),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R (R XdA u16 16) u64 64),(R (R XdA u16 16) u64 64)⟩⟩,⟨⟨XfD,XrX,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),XfD⟩,⟨(R u87 XbC 87),(zp true [7,21,35] [] 0 0 (by decide)),(R u87 XbC 87),(R u87 XbC 87)⟩,⟨Xjr,(zp true [25,26,47] [] 0 0 (by decide)),Xjr,Xjr⟩,⟨Xjs,(R (zp false [27,57] [46] 0 1 (by decide)) u28 28),Xjs,Xjs⟩⟩,⟨⟨XvR,Xum,(zp false [17,18,39] [] 0 0 (by decide)),XvR⟩,⟨(R u32 Xjt 32),Xvo,(R u32 Xjt 32),(R u32 Xjt 32)⟩,⟨Xju,(zp false [3,18] [40] 1 0 (by decide)),Xju,Xju⟩,⟨Xjv,(zp false [3,17,30] [] 0 0 (by decide)),Xjv,Xjv⟩⟩,⟨⟨XeA,(zp true [14,26] [32] 0 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),XeA⟩,⟨Xjw,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Xjw,Xjw⟩,⟨Xjx,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Xjx,Xjx⟩,⟨Xjy,(zp false [5,9,23] [] 0 0 (by decide)),Xjy,Xjy⟩⟩⟩,⟨⟨⟨Xid,(zb 24 2 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Xid⟩,⟨(R u49 Xjz 49),Xtl,(R u49 Xjz 49),(R u49 Xjz 49)⟩,⟨Xby,(R XsP u84 84),Xby,Xby⟩,⟨XjA,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),XjA,XjA⟩⟩,⟨⟨XvS,(zb 51 1 (by decide)),(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),XvS⟩,⟨XjB,Xtp,XjB,XjB⟩,⟨XaD,(zp true [25,47,62] [] 0 0 (by decide)),XaD,XaD⟩,⟨XjC,(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),XjC,XjC⟩⟩,⟨⟨Xhm,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),Xhm⟩,⟨XcO,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),XcO,XcO⟩,⟨(R u120 XgZ 120),(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),(R u120 XgZ 120),(R u120 XgZ 120)⟩,⟨(R u126 XeH 126),(R (zp false [3,20,27] [] 0 0 (by decide)) u28 28),(R u126 XeH 126),(R u126 XeH 126)⟩⟩,⟨⟨XvT,(R (zp true [19,21] [32] 0 0 (by decide)) u84 84),(R (zp false [23,27,51] [] 0 0 (by decide)) u28 28),XvT⟩,⟨(R (R XjD u96 96) u124 124),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R (R XjD u96 96) u124 124),(R (R XjD u96 96) u124 124)⟩,⟨Xep,(zp false [9,57] [40] 1 0 (by decide)),Xep,Xep⟩,⟨XiQ,(R (zp false [5,17,27] [] 0 0 (by decide)) u28 28),XiQ,XiQ⟩⟩⟩,⟨⟨⟨Xey,(zb 31 2 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Xey⟩,⟨(R XjE u84 84),(R XtA u78 78),(R XjE u84 84),(R XjE u84 84)⟩,⟨XjF,Xty,XjF,XjF⟩,⟨XjG,(R (zp false [23,27] [40] 1 0 (by decide)) u28 28),XjG,XjG⟩⟩,⟨⟨(R Xhh u78 78),(zb 57 3 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Xhh u78 78)⟩,⟨(R (R XaU u94 94) u118 118),(R Xvk u78 78),(R (R XaU u94 94) u118 118),(R (R XaU u94 94) u118 118)⟩,⟨XjH,(zp true [26,41,62] [] 0 0 (by decide)),XjH,XjH⟩,⟨(R (R XjI u23 23) u56 56),(zp false [3,5,39] [] 0 0 (by decide)),(R (R XjI u23 23) u56 56),(R (R XjI u23 23) u56 56)⟩⟩,⟨⟨Xgn,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),Xgn⟩,⟨(R u30 XjJ 30),(R (R XrZ u78 78) u84 84),(R u30 XjJ 30),(R u30 XjJ 30)⟩,⟨XgL,XsH,XgL,XgL⟩,⟨(R (R u60 Xft 60) u64 64),(R (zp false [3,24,53] [] 0 0 (by decide)) u118 118),(R (R u60 Xft 60) u64 64),(R (R u60 Xft 60) u64 64)⟩⟩,⟨⟨XvU,Xtw,(zp false [23,51,54] [] 0 0 (by decide)),XvU⟩,⟨(R Xcp u94 94),Xup,(R Xcp u94 94),(R Xcp u94 94)⟩,⟨Xfj,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Xfj,Xfj⟩,⟨XjK,(zp false [5,23,33] [] 0 0 (by decide)),XjK,XjK⟩⟩⟩⟩,⟨⟨⟨⟨Xes,(zb 14 3 (by decide)),(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Xes⟩,⟨(R u30 XvV 30),XrF,(zp false [30,33,39] [] 0 0 (by decide)),(R u30 XvV 30)⟩,⟨XjL,(zp true [14,37,62] [] 0 0 (by decide)),XjL,XjL⟩,⟨(R u126 Xfn 126),(R (zp false [17,27] [40] 1 0 (by decide)) u28 28),(R u126 Xfn 126),(R u126 Xfn 126)⟩⟩,⟨⟨XvW,XrD,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),XvW⟩,⟨XjM,(zp true [7,14,41] [] 0 0 (by decide)),XjM,XjM⟩,⟨XjN,(zp true [21,37,38] [] 0 0 (by decide)),XjN,XjN⟩,⟨(R XjO u118 118),(R (zp false [27,33] [40] 0 0 (by decide)) u28 28),(R XjO u118 118),(R XjO u118 118)⟩⟩,⟨⟨(R u87 XhZ 87),(zp true [14] [16,32] 0 1 (by decide)),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u118 118),(R u87 XhZ 87)⟩,⟨(R u87 XjP 87),(zp true [11,21,62] [] 0 0 (by decide)),(R u87 XjP 87),(R u87 XjP 87)⟩,⟨Xaw,(zp true [37,41,47] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨(R u120 XeW 120),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28),(R u120 XeW 120),(R u120 XeW 120)⟩⟩,⟨⟨XgH,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R (zp false [20,23,27] [] 0 0 (by decide)) u28 28),XgH⟩,⟨(R Xcg u94 94),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Xcg u94 94),(R Xcg u94 94)⟩,⟨XjQ,(R (zp false [6,27] [40] 1 0 (by decide)) u28 28),XjQ,XjQ⟩,⟨(R u126 (R XgE u118 118) 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 (R XgE u118 118) 126),(R u126 (R XgE u118 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,XqX,(zp false [6,18,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨XaQ,XqO,XaQ,XaQ⟩,⟨(R (R u32 (R (R XjR u16 16) u28 28) 32) u64 64),(R XrT u84 84),(R (R u32 (R (R XjR u16 16) u28 28) 32) u64 64),(R (R u32 (R (R XjR u16 16) u28 28) 32) u64 64)⟩,⟨XjS,(zp false [18,24] [40] 1 0 (by decide)),XjS,XjS⟩⟩,⟨⟨bk65.2.2.1.2.2.2,Xrc,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.2.2.1.2.2.2⟩,⟨(R u87 XcK 87),(zp true [7,21,47] [] 0 0 (by decide)),(R u87 XcK 87),(R u87 XcK 87)⟩,⟨XaB,Xvd,XaB,XaB⟩,⟨Xew,(zp false [30,51] [40] 1 0 (by decide)),Xew,Xew⟩⟩,⟨⟨(R XvZ u16 16),(R Xvz u78 78),(zp false [17,20,23] [] 0 0 (by decide)),(R XvZ u16 16)⟩,⟨(R (R XjT u23 23) u56 56),Xuw,(R (R XjT u23 23) u56 56),(R (R XjT u23 23) u56 56)⟩,⟨XjU,(zp false [3,24] [40] 1 0 (by decide)),XjU,XjU⟩,⟨XjV,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),XjV,XjV⟩⟩,⟨⟨Xhy,(zp true [14,28] [32] 0 1 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Xhy⟩,⟨XjW,(R XrK u78 78),XjW,XjW⟩,⟨(R u60 Xfd 60),(zp false [9,23] [46] 0 1 (by decide)),(R u60 Xfd 60),(R u60 Xfd 60)⟩,⟨XcW,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),XcW,XcW⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 0 (by decide)),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28),bk65.1.2.2.1.2.2⟩,⟨(R u113 Xbh 113),Xrd,(R u113 Xbh 113),(R u113 Xbh 113)⟩,⟨XjX,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),XjX,XjX⟩,⟨XjY,(R (zp false [20,27] [40] 1 0 (by decide)) u28 28),XjY,XjY⟩⟩,⟨⟨Xdx,(zb 53 2 (by decide)),(R Xuu u16 16),Xdx⟩,⟨(R u30 XjZ 30),(zp true [7,41,62] [] 0 0 (by decide)),(R u30 XjZ 30),(R u30 XjZ 30)⟩,⟨Xka,Xvu,Xka,Xka⟩,⟨Xkb,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Xkb,Xkb⟩⟩,⟨⟨Xeu,Xun,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Xeu⟩,⟨Xcu,(R Xro u78 78),Xcu,Xcu⟩,⟨(R u109 XfY 109),(zp false [5,9] [46] 0 1 (by decide)),(R u109 XfY 109),(R u109 XfY 109)⟩,⟨Xkc,(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),Xkc,Xkc⟩⟩,⟨⟨(R (R Xwb u16 16) u28 28),(R XuG u84 84),(zp false [23,30,33] [] 0 0 (by decide)),(R (R Xwb u16 16) u28 28)⟩,⟨Xbi,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Xbi,Xbi⟩,⟨Xkd,(R XrL u16 16),Xkd,Xkd⟩,⟨Xcb,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Xcb,Xcb⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 0 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),bk65.2.1.1.1.2.1⟩,⟨Xke,XuP,Xke,Xke⟩,⟨Xkf,(zp true [21,26,37] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨XhI,Xsv,XhI,XhI⟩⟩,⟨⟨Xwd,(zb 59 1 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u28 28),Xwd⟩,⟨(R (R Xcc u94 94) u118 118),(zp true [11,14,28] [] 0 0 (by decide)),(R (R Xcc u94 94) u118 118),(R (R Xcc u94 94) u118 118)⟩,⟨(R Xay u118 118),(zp true [28,35,47] [] 0 0 (by decide)),(R Xay u118 118),(R Xay u118 118)⟩,⟨(R u120 (R u87 XfC 87) 120),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u120 (R u87 XfC 87) 120),(R u120 (R u87 XfC 87) 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,28] [16] 0 0 (by decide)) u78 78),(R (zp false [18,23,27] [] 0 0 (by decide)) u28 28),bk65.2.2.2.1.2.1⟩,⟨(R u30 Xkg 30),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u30 Xkg 30),(R u30 Xkg 30)⟩,⟨Xef,(zp false [5,54] [46] 0 1 (by decide)),Xef,Xef⟩,⟨(R (R u60 (R Xkh u28 28) 60) u64 64),(R (zp false [3,27,51] [] 0 0 (by decide)) u28 28),(R (R u60 (R Xkh u28 28) 60) u64 64),(R (R u60 (R Xkh u28 28) 60) u64 64)⟩⟩,⟨⟨Xhe,(zp true [21,37] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u28 28),Xhe⟩,⟨(R Xcw u94 94),(zp true [14,26,28] [] 0 0 (by decide)),(R Xcw u94 94),(R Xcw u94 94)⟩,⟨Xig,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Xig,Xig⟩,⟨Xki,(zp false [5,23,57] [] 0 0 (by decide)),Xki,Xki⟩⟩⟩⟩,⟨⟨⟨⟨Xhq,(zb 17 1 (by decide)),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Xhq⟩,⟨(R XfK u16 16),(zp true [26,28] [16] 1 0 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R XfK u16 16)⟩,⟨(R u87 XcE 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 XcE 87),(R u87 XcE 87)⟩,⟨(R u45 XfG 45),(zp false [17,33] [40] 1 0 (by decide)),(R u45 XfG 45),(R u45 XfG 45)⟩⟩,⟨⟨(R XgK u84 84),XsQ,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),(R XgK u84 84)⟩,⟨(R Xkj u28 28),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R Xkj u28 28),(R Xkj u28 28)⟩,⟨Xkk,(zp true [21,38,47] [] 0 0 (by decide)),Xkk,Xkk⟩,⟨Xkl,(R (zp false [27,39] [46] 0 1 (by decide)) u28 28),Xkl,Xkl⟩⟩,⟨⟨Xwf,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Xwf⟩,⟨(R u87 Xkm 87),XtJ,(R u87 Xkm 87),(R u87 Xkm 87)⟩,⟨XfS,(zp true [38,47,62] [] 0 0 (by decide)),XfS,XfS⟩,⟨(R u120 (R XhT u118 118) 120),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R u120 (R XhT u118 118) 120),(R u120 (R XhT u118 118) 120)⟩⟩,⟨⟨Xwg,(zp true [14,21] [32] 0 0 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Xwg⟩,⟨Xkn,(R XuQ u78 78),Xkn,Xkn⟩,⟨Xek,(zp false [6,39] [46] 0 1 (by decide)),Xek,Xek⟩,⟨(R u126 (R (R Xfx u94 94) u118 118) 126),(zp false [3,51,57] [] 0 0 (by decide)),(R u126 (R (R Xfx u94 94) u118 118) 126),(R u126 (R (R Xfx u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 4 (by decide)),(R (zp false [6,27,30] [] 0 0 (by decide)) u28 28),bk1.1.2.1.2.2.2⟩,⟨(R (R XaY u78 78) u96 96),(zp true [28,35] [32] 0 1 (by decide)),(R (R XaY u78 78) u96 96),(R (R XaY u78 78) u96 96)⟩,⟨(R u113 XaO 113),(R Xsh u84 84),(R u113 XaO 113),(R u113 XaO 113)⟩,⟨XdU,(zp false [18,30] [46] 0 1 (by decide)),XdU,XdU⟩⟩,⟨⟨Xdc,Xtz,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Xdc⟩,⟨(R u30 Xko 30),(zp true [7,25,37] [] 0 0 (by decide)),(R u30 Xko 30),(R u30 Xko 30)⟩,⟨Xaf,(zp true [25,35,41] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨(R u60 Xdq 60),(zp false [30,54] [46] 0 1 (by decide)),(R u60 Xdq 60),(R u60 Xdq 60)⟩⟩,⟨⟨Xwi,XqD,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Xwi⟩,⟨(R u120 XcH 120),(zp true [11,35,62] [] 0 0 (by decide)),(R u120 XcH 120),(R u120 XcH 120)⟩,⟨Xkp,(zp false [3,30] [46] 0 1 (by decide)),Xkp,Xkp⟩,⟨XfH,(R (zp false [3,18,27] [] 0 0 (by decide)) u28 28),XfH,XfH⟩⟩,⟨⟨Xgt,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),Xgt⟩,⟨Xbg,(R XsX u78 78),Xbg,Xbg⟩,⟨Xia,(zp false [9,30] [40] 1 0 (by decide)),Xia,Xia⟩,⟨Xhv,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xhv,Xhv⟩⟩⟩,⟨⟨⟨Xwj,(zb 29 0 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),Xwj⟩,⟨Xco,(zp true [38,41] [32] 0 1 (by decide)),Xco,Xco⟩,⟨XcG,(R Xrb u84 84),XcG,XcG⟩,⟨XiK,(zp false [20,39] [40] 1 0 (by decide)),XiK,XiK⟩⟩,⟨⟨Xgw,(zb 54 0 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Xgw⟩,⟨(R u30 Xbq 30),(R Xri u78 78),(R u30 Xbq 30),(R u30 Xbq 30)⟩,⟨Xkq,(zp true [26,35,47] [] 0 0 (by decide)),Xkq,Xkq⟩,⟨(R (R XgJ u56 56) u62 62),(zp false [54,57] [40] 1 0 (by decide)),(R (R XgJ u56 56) u62 62),(R (R XgJ u56 56) u62 62)⟩⟩,⟨⟨XfT,(R (R Xsc u78 78) u84 84),(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u118 118),XfT⟩,⟨Xkr,(R (R XtO u78 78) u84 84),Xkr,Xkr⟩,⟨Xks,(zp false [5,18] [46] 0 1 (by decide)),Xks,Xks⟩,⟨Xkt,(zp false [3,23,39] [] 0 0 (by decide)),Xkt,Xkt⟩⟩,⟨⟨Xwk,(R Xvn u84 84),(zp false [23,33,51] [] 0 0 (by decide)),Xwk⟩,⟨(R u30 Xku 30),(zp true [14,21,28] [] 0 0 (by decide)),(R u30 Xku 30),(R u30 Xku 30)⟩,⟨(R u45 XfU 45),(R Xul u16 16),(R u45 XfU 45),(R u45 XfU 45)⟩,⟨Xkv,(zp false [5,20,23] [] 0 0 (by decide)),Xkv,Xkv⟩⟩⟩,⟨⟨⟨Xwl,(zb 33 4 (by decide)),(R (zp false [9,27,33] [] 0 0 (by decide)) u28 28),Xwl⟩,⟨Xkw,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Xkw,Xkw⟩,⟨Xkx,(zp true [21,26,62] [] 0 0 (by decide)),Xkx,Xkx⟩,⟨Xky,XuW,Xky,Xky⟩⟩,⟨⟨Xwm,(zb 59 4 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28),Xwm⟩,⟨(R u87 Xkz 87),(R XqI u84 84),(R u87 Xkz 87),(R u87 Xkz 87)⟩,⟨Xas,Xrf,Xas,Xas⟩,⟨(R u120 Xdb 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Xdb 120),(R u120 Xdb 120)⟩⟩,⟨⟨Xwn,(R (zp true [13,35] [16] 0 0 (by decide)) u78 78),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Xwn⟩,⟨XkA,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),XkA,XkA⟩,⟨Xhd,(zp false [6,9] [40] 1 0 (by decide)),Xhd,Xhd⟩,⟨XfM,(zp false [3,30,33] [] 0 0 (by decide)),XfM,XfM⟩⟩,⟨⟨Xge,XsB,(R (zp false [27,30,39] [] 0 0 (by decide)) u28 28),Xge⟩,⟨(R u32 (R u30 Xbw 30) 32),(zp true [14,26,62] [] 0 0 (by decide)),(R u32 (R u30 Xbw 30) 32),(R u32 (R u30 Xbw 30) 32)⟩,⟨Xhb,(R (R XrQ u16 16) u118 118),Xhb,Xhb⟩,⟨XkB,(R (zp false [5,27,39] [] 0 0 (by decide)) u28 28),XkB,XkB⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 11 4 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),bk1.1.1.1.2.1⟩,⟨Xgy,(zp true [25,26] [32] 0 1 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u28 28),Xgy⟩,⟨XkC,(zp true [14,28,47] [] 0 0 (by decide)),XkC,XkC⟩,⟨Xhz,(zp false [17,18] [40] 1 0 (by decide)),Xhz,Xhz⟩⟩,⟨⟨Xwp,Xsz,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),Xwp⟩,⟨(R XkD u84 84),(R Xvf u78 78),(R XkD u84 84),(R XkD u84 84)⟩,⟨XkE,(zp true [21,28,47] [] 0 0 (by decide)),XkE,XkE⟩,⟨XkF,(zp false [24,33] [40] 1 0 (by decide)),XkF,XkF⟩⟩,⟨⟨Xwq,Xsr,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Xwq⟩,⟨(R u87 XcM 87),(R Xsg u84 84),(R u87 XcM 87),(R u87 XcM 87)⟩,⟨Xau,XtC,Xau,Xau⟩,⟨(R u120 XkG 120),(zp false [3,9,51] [] 0 0 (by decide)),(R u120 XkG 120),(R u120 XkG 120)⟩⟩,⟨⟨Xwr,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [18,33,51] [] 0 0 (by decide)),Xwr⟩,⟨XbY,(R Xre u78 78),XbY,XbY⟩,⟨XhC,(zp false [6,18] [40] 1 0 (by decide)),XhC,XhC⟩,⟨XkH,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),XkH,XkH⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,Xth,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Xwt,XsS,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u118 118),Xwt⟩,⟨XkI,(R Xrj u84 84),XkI,XkI⟩,⟨Xgf,(R Xuq u118 118),Xgf,Xgf⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 5 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨(R Xba u23 23),(zp true [7,21,25] [] 0 0 (by decide)),(R Xba u23 23),(R Xba u23 23)⟩,⟨XkJ,Xrp,XkJ,XkJ⟩,⟨Xho,(R (zp false [27,54] [40] 1 0 (by decide)) u28 28),Xho,Xho⟩⟩,⟨⟨Xwv,(zp true [7,28] [16] 0 0 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Xwv⟩,⟨(R u87 XcA 87),XsO,(R u87 XcA 87),(R u87 XcA 87)⟩,⟨XkK,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),XkK,XkK⟩,⟨XkL,(zp false [3,17,20] [] 0 0 (by decide)),XkL,XkL⟩⟩,⟨⟨(R Xww u78 78),(zp true [14,26] [16] 0 0 (by decide)),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u118 118),(R Xww u78 78)⟩,⟨(R XkM u28 28),(R XsG u78 78),(R XkM u28 28),(R XkM u28 28)⟩,⟨Xdi,(zp false [6,57] [46] 0 1 (by decide)),Xdi,Xdi⟩,⟨(R XfQ u64 64),(R (zp false [5,6,27] [] 0 0 (by decide)) u28 28),(R XfQ u64 64),(R XfQ u64 64)⟩⟩⟩,⟨⟨⟨Xfg,(zb 23 5 (by decide)),(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Xfg⟩,⟨(R (R XcI u78 78) u96 96),(zp true [28,47] [16] 0 0 (by decide)),(R (R XcI u78 78) u96 96),(R (R XcI u78 78) u96 96)⟩,⟨XkN,(R XtK u84 84),XkN,XkN⟩,⟨Xem,(zp false [18,54] [40] 1 0 (by decide)),Xem,Xem⟩⟩,⟨⟨Xwx,XsE,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Xwx⟩,⟨XkO,(zp true [7,26,47] [] 0 0 (by decide)),XkO,XkO⟩,⟨Xav,(zp true [25,38,41] [] 0 0 (by decide)),Xav,Xav⟩,⟨(R u120 XkP 120),(R (zp false [33,53] [46] 0 1 (by decide)) u118 118),(R u120 XkP 120),(R u120 XkP 120)⟩⟩,⟨⟨XfN,Xta,(zp false [17,23,33] [] 0 0 (by decide)),XfN⟩,⟨XbG,(R (R Xsl u78 78) u84 84),XbG,XbG⟩,⟨(R u120 Xie 120),(zp false [3,39] [46] 0 1 (by decide)),(R u120 Xie 120),(R u120 Xie 120)⟩,⟨(R XkQ u62 62),(zp false [3,18,57] [] 0 0 (by decide)),(R XkQ u62 62),(R XkQ u62 62)⟩⟩,⟨⟨XgM,(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u28 28),XgM⟩,⟨XkR,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),XkR,XkR⟩,⟨(R XkS u124 124),(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),(R XkS u124 124),(R XkS u124 124)⟩,⟨XbR,(R (R Xvm u16 16) u64 64),XbR,XbR⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,Xcb,(R (zp false [9,17,27] [] 0 0 (by decide)) u28 28),bk1.2.1.1.1.2.2⟩,⟨Xbo,(zp true [41,62] [32] 0 1 (by decide)),Xbo,Xbo⟩,⟨Xaa,(zp true [21,25,35] [] 0 0 (by decide)),Xaa,Xaa⟩,⟨XkT,(zp false [20,57] [40] 1 0 (by decide)),XkT,XkT⟩⟩,⟨⟨Xio,(zb 57 0 (by decide)),(R XuK u16 16),Xio⟩,⟨XkU,(R XsK u78 78),XkU,XkU⟩,⟨XkV,(zp true [26,38,41] [] 0 0 (by decide)),XkV,XkV⟩,⟨Xih,(zp false [3,5,23] [] 0 0 (by decide)),Xih,Xih⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(zp false [17,39,51] [] 0 0 (by decide)),bk1.2.2.2.2.2.1⟩,⟨XkW,(R (R Xug u78 78) u84 84),XkW,XkW⟩,⟨XkX,(R (zp false [5,27] [40] 1 0 (by decide)) u28 28),XkX,XkX⟩,⟨XkY,(R (zp false [3,24,27] [] 0 0 (by decide)) u28 28),XkY,XkY⟩⟩,⟨⟨XwA,(R XqZ u84 84),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),XwA⟩,⟨XkZ,(zp true [14,21,47] [] 0 0 (by decide)),XkZ,XkZ⟩,⟨Xgo,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u28 28),Xgo,Xgo⟩,⟨Xla,(zp false [5,23,24] [] 0 0 (by decide)),Xla,Xla⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,XsM,(R XqK u64 64),bk1.1.1.2.1.2.2⟩,⟨Xfr,(zp true [25,38] [32] 0 1 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u28 28),Xfr⟩,⟨(R u32 Xlb 32),(zp true [14,35,47] [] 0 0 (by decide)),(R u32 Xlb 32),(R u32 Xlb 32)⟩,⟨(R u126 Xgu 126),(zp false [17,23] [40] 1 0 (by decide)),(R u126 Xgu 126),(R u126 Xgu 126)⟩⟩,⟨⟨Xgr,XtL,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Xgr⟩,⟨Xlc,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Xlc,Xlc⟩,⟨Xld,(zp true [21,35,41] [] 0 0 (by decide)),Xld,Xld⟩,⟨Xib,(zp false [24,54] [46] 0 1 (by decide)),Xib,Xib⟩⟩,⟨⟨(R u87 XwC 87),(zb 62 3 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),(R u87 XwC 87)⟩,⟨(R u87 Xle 87),(zp true [11,21,35] [] 0 0 (by decide)),(R u87 Xle 87),(R u87 Xle 87)⟩,⟨Xag,(zp true [35,41,62] [] 0 0 (by decide)),Xag,Xag⟩,⟨(R u120 Xlf 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u120 Xlf 120),(R u120 Xlf 120)⟩⟩,⟨⟨XwD,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(zp false [18,51,57] [] 0 0 (by decide)),XwD⟩,⟨XcC,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),XcC,XcC⟩,⟨XhV,Xvh,XhV,XhV⟩,⟨Xlg,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Xlg,Xlg⟩⟩⟩,⟨⟨⟨(R u65 XhK 65),(zb 18 5 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),(R u65 XhK 65)⟩,⟨Xlh,(zp true [26,47] [16] 0 0 (by decide)),Xlh,Xlh⟩,⟨(R u87 XbM 87),(R Xrx u84 84),(R u87 XbM 87),(R u87 XbM 87)⟩,⟨(R (R Xfa u16 16) u64 64),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R Xfa u16 16) u64 64),(R (R Xfa u16 16) u64 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 5 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.1⟩,⟨(R u87 Xli 87),(zp true [7,21,37] [] 0 0 (by decide)),(R u87 Xli 87),(R u87 Xli 87)⟩,⟨Xlj,(zp true [25,26,62] [] 0 0 (by decide)),Xlj,Xlj⟩,⟨Xlk,(R (R (zp false [27,63] [40] 1 0 (by decide)) u28 28) u64 64),Xlk,Xlk⟩⟩,⟨⟨(R XwF u16 16),(zp true [7,38] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R XwF u16 16)⟩,⟨Xll,XqM,Xll,Xll⟩,⟨(R u120 Xlm 120),(zp false [3,18] [46] 0 1 (by decide)),(R u120 Xlm 120),(R u120 Xlm 120)⟩,⟨Xin,(zp false [3,17,39] [] 0 0 (by decide)),Xin,Xin⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,28] [16] 0 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Xln,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Xln,Xln⟩,⟨XhH,(zp false [9,17] [40] 1 0 (by decide)),XhH,XhH⟩,⟨Xlo,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),Xlo,Xlo⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,Xtu,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.1⟩,⟨(R u49 Xcm 49),(zp true [28,62] [16] 1 0 (by decide)),(R u49 Xcm 49),(R u49 Xcm 49)⟩,⟨Xlp,(R Xuc u84 84),Xlp,Xlp⟩,⟨Xlq,(zp false [20,23] [40] 1 0 (by decide)),Xlq,Xlq⟩⟩,⟨⟨XwI,(zb 51 5 (by decide)),(R XrV u16 16),XwI⟩,⟨(R u30 Xlr 30),(zp true [7,35,37] [] 0 0 (by decide)),(R u30 Xlr 30),(R u30 Xlr 30)⟩,⟨Xls,(zp true [26,28,35] [] 0 0 (by decide)),Xls,Xls⟩,⟨Xlt,(zp false [39,54] [40] 1 0 (by decide)),Xlt,Xlt⟩⟩,⟨⟨XiM,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),XiM⟩,⟨XaK,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),XaK,XaK⟩,⟨Xiy,(R (zp false [3,53] [46] 0 1 (by decide)) u118 118),Xiy,Xiy⟩,⟨(R u126 Xgg 126),(zp false [3,20,33] [] 0 0 (by decide)),(R u126 Xgg 126),(R u126 Xgg 126)⟩⟩,⟨⟨(R (R XwJ u16 16) u28 28),(R Xte u84 84),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u118 118),(R (R XwJ u16 16) u28 28)⟩,⟨(R (R Xlu u84 84) u124 124),(R Xvx u84 84),(R (R Xlu u84 84) u124 124),(R (R Xlu u84 84) u124 124)⟩,⟨XfO,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),XfO,XfO⟩,⟨Xcx,(zp false [5,17,30] [] 0 0 (by decide)),Xcx,Xcx⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 31 4 (by decide)),(zp false [9,18,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R XbS u84 84),(zp true [7,11,14] [] 0 0 (by decide)),(R XbS u84 84),(R XbS u84 84)⟩,⟨Xlv,(zp true [21,25,62] [] 0 0 (by decide)),Xlv,Xlv⟩,⟨Xlw,(R (zp false [23,27] [46] 0 1 (by decide)) u28 28),Xlw,Xlw⟩⟩,⟨⟨XiH,(zb 57 4 (by decide)),(R (R XsA u16 16) u64 64),XiH⟩,⟨(R Xlx u118 118),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R Xlx u118 118),(R Xlx u118 118)⟩,⟨(R Xai u118 118),(zp true [26,47,62] [] 0 0 (by decide)),(R Xai u118 118),(R Xai u118 118)⟩,⟨(R (R Xly u23 23) u56 56),(zp false [3,5,51] [] 0 0 (by decide)),(R (R Xly u23 23) u56 56),(R (R Xly u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R Xss u78 78),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.2.1⟩,⟨(R u30 Xlz 30),(R (R Xtm u78 78) u84 84),(R u30 Xlz 30),(R u30 Xlz 30)⟩,⟨XlA,(zp false [5,33] [46] 0 1 (by decide)),XlA,XlA⟩,⟨(R (R u60 (R XlB u28 28) 60) u64 64),(R (zp false [3,27,30] [] 0 0 (by decide)) u28 28),(R (R u60 (R XlB u28 28) 60) u64 64),(R (R u60 (R XlB u28 28) 60) u64 64)⟩⟩,⟨⟨XwM,(zp true [21,28] [16] 0 0 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),XwM⟩,⟨(R XaM u94 94),(zp true [14,25,41] [] 0 0 (by decide)),(R XaM u94 94),(R XaM u94 94)⟩,⟨XlC,(R XqG u16 16),XlC,XlC⟩,⟨XlD,(zp false [5,23,39] [] 0 0 (by decide)),XlD,XlD⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,Xvl,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk65.1.1.1.2.2.1⟩,⟨(R Xiq u16 16),(zp true [25,62] [16] 1 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),(R Xiq u16 16)⟩,⟨XlE,(zp true [14,38,47] [] 0 0 (by decide)),XlE,XlE⟩,⟨(R u45 XgN 45),(R (zp false [17,27] [46] 0 1 (by decide)) u28 28),(R u45 XgN 45),(R u45 XgN 45)⟩⟩,⟨⟨Xfk,(zb 38 1 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Xfk⟩,⟨XlF,(zp true [7,14,47] [] 0 0 (by decide)),XlF,XlF⟩,⟨XlG,(zp true [21,37,41] [] 0 0 (by decide)),XlG,XlG⟩,⟨XlH,(R (zp false [27,33] [40] 1 0 (by decide)) u28 28),XlH,XlH⟩⟩,⟨⟨XwO,(zp true [28] [16,32] 0 1 (by decide)),(R (R Xva u16 16) u64 64),XwO⟩,⟨(R u87 Xcs 87),Xrl,(R u87 Xcs 87),(R u87 Xcs 87)⟩,⟨XaE,(zp true [37,41,62] [] 0 0 (by decide)),XaE,XaE⟩,⟨(R u120 XlI 120),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u120 XlI 120),(R u120 XlI 120)⟩⟩,⟨⟨Xif,(R Xvj u78 78),(zp false [20,23,33] [] 0 0 (by decide)),Xif⟩,⟨(R XlJ u94 94),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R XlJ u94 94),(R XlJ u94 94)⟩,⟨Xfq,(R (zp false [6,27] [46] 0 1 (by decide)) u28 28),Xfq,Xfq⟩,⟨(R u126 (R (R Xic u94 94) u118 118) 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 (R (R Xic u94 94) u118 118) 126),(R u126 (R (R Xic u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,Xsi,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.1.2.2⟩,⟨Xbt,XrY,Xbt,Xbt⟩,⟨XlK,(R Xtg u84 84),XlK,XlK⟩,⟨XlL,(R (zp false [18,27] [40] 1 0 (by decide)) u28 28),XlL,XlL⟩⟩,⟨⟨bk65.2.1.2.2.2.2,Xsn,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨XlM,(zp true [7,21,62] [] 0 0 (by decide)),XlM,XlM⟩,⟨XlN,(zp true [25,28,41] [] 0 0 (by decide)),XlN,XlN⟩,⟨XfV,(zp false [30,51] [46] 0 1 (by decide)),XfV,XfV⟩⟩,⟨⟨(R XwR u16 16),(zp true [11,14] [16] 0 0 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u28 28),(R XwR u16 16)⟩,⟨(R u87 XaX 87),Xra,(R u87 XaX 87),(R u87 XaX 87)⟩,⟨(R u120 Xgm 120),(R (zp false [3,27] [40] 1 0 (by decide)) u28 28),(R u120 Xgm 120),(R u120 Xgm 120)⟩,⟨XlO,(zp false [3,18,20] [] 0 0 (by decide)),XlO,XlO⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.2.2.1⟩,⟨XlP,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),XlP,XlP⟩,⟨XlQ,(zp false [9,24] [40] 1 0 (by decide)),XlQ,XlQ⟩,⟨Xex,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Xex,Xex⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 2 (by decide)),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R u113 XbJ 113),(zp true [35,62] [32] 0 1 (by decide)),(R u113 XbJ 113),(R u113 XbJ 113)⟩,⟨XlR,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),XlR,XlR⟩,⟨XlS,(R (zp false [20,27] [46] 0 1 (by decide)) u28 28),XlS,XlS⟩⟩,⟨⟨XwU,(zb 53 3 (by decide)),(R XqY u16 16),XwU⟩,⟨(R u30 XlT 30),(zp true [7,47,62] [] 0 0 (by decide)),(R u30 XlT 30),(R u30 XlT 30)⟩,⟨XlU,XqQ,XlU,XlU⟩,⟨XlV,(R (zp false [53,57] [46] 0 1 (by decide)) u118 118),XlV,XlV⟩⟩,⟨⟨XwV,XqS,(R (zp false [17,27,30] [] 0 0 (by decide)) u28 28),XwV⟩,⟨XlW,(R XsC u78 78),XlW,XlW⟩,⟨(R u109 Xhx 109),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u109 Xhx 109),(R u109 Xhx 109)⟩,⟨(R u60 XdB 60),(R (zp false [3,23,27] [] 0 0 (by decide)) u28 28),(R u60 XdB 60),(R u60 XdB 60)⟩⟩,⟨⟨(R (R XwW u16 16) u28 28),(R Xsw u84 84),(zp false [23,30,51] [] 0 0 (by decide)),(R (R XwW u16 16) u28 28)⟩,⟨(R u30 XlX 30),(R Xtc u84 84),(R u30 XlX 30),(R u30 XlX 30)⟩,⟨XiN,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),XiN,XiN⟩,⟨XaW,(zp false [5,18,23] [] 0 0 (by decide)),XaW,XaW⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 1 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u28 28),bk65.2.1.1.1.2.2⟩,⟨(R XlY u23 23),(zp true [7,11,41] [] 0 0 (by decide)),(R XlY u23 23),(R XlY u23 23)⟩,⟨XlZ,(zp true [21,26,38] [] 0 0 (by decide)),XlZ,XlZ⟩,⟨Xma,(zp false [23,51] [46] 0 1 (by decide)),Xma,Xma⟩⟩,⟨⟨XwY,XqR,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28),XwY⟩,⟨(R u87 Xmb 87),(zp true [11,14,41] [] 0 0 (by decide)),(R u87 Xmb 87),(R u87 Xmb 87)⟩,⟨(R Xad u118 118),XuB,(R Xad u118 118),(R Xad u118 118)⟩,⟨(R u120 Xhc 120),(zp false [3,6,18] [] 0 0 (by decide)),(R u120 Xhc 120),(R u120 Xhc 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [18,23,33] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u30 Xmc 30),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u30 Xmc 30),(R u30 Xmc 30)⟩,⟨XfE,(zp false [5,57] [46] 0 1 (by decide)),XfE,XfE⟩,⟨XgT,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u28 28) u118 118),XgT,XgT⟩⟩,⟨⟨XiE,(zp true [21,38] [32] 0 1 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),XiE⟩,⟨Xmd,(zp true [14,26,37] [] 0 0 (by decide)),Xmd,Xmd⟩,⟨Xme,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Xme,Xme⟩,⟨Xmf,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Xmf,Xmf⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 2 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨(R Xhj u16 16),(zp true [26,28] [32] 0 0 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),(R Xhj u16 16)⟩,⟨Xbb,(R XqU u84 84),Xbb,Xbb⟩,⟨(R u109 Xhf 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 Xhf 109),(R u109 Xhf 109)⟩⟩,⟨⟨(R Xxb u84 84),(zb 39 2 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Xxb u84 84)⟩,⟨(R Xmg u28 28),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R Xmg u28 28),(R Xmg u28 28)⟩,⟨Xmh,(zp true [21,38,62] [] 0 0 (by decide)),Xmh,Xmh⟩,⟨Xiv,(R (zp false [27,51] [40] 1 0 (by decide)) u28 28),Xiv,Xiv⟩⟩,⟨⟨Xxc,(R XtU u78 78),(R (R XrE u16 16) u64 64),Xxc⟩,⟨(R u87 Xmi 87),(zp true [11,25,47] [] 0 0 (by decide)),(R u87 Xmi 87),(R u87 Xmi 87)⟩,⟨Xmj,(zp true [41,47,62] [] 0 0 (by decide)),Xmj,Xmj⟩,⟨(R u120 (R XdQ u118 118) 120),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u120 (R XdQ u118 118) 120),(R u120 (R XdQ u118 118) 120)⟩⟩,⟨⟨Xha,(zp true [14,21] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Xha⟩,⟨(R Xmk u28 28),(R Xrs u78 78),(R Xmk u28 28),(R Xmk u28 28)⟩,⟨XfJ,(zp false [6,51] [40] 1 0 (by decide)),XfJ,XfJ⟩,⟨(R u126 (R (R XgX u94 94) u118 118) 126),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u126 (R (R XgX u94 94) u118 118) 126),(R u126 (R (R XgX u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨XdG,(zb 20 5 (by decide)),(R (zp false [6,27,33] [] 0 0 (by decide)) u28 28),XdG⟩,⟨(R Xml u78 78),(zp true [28,37] [32] 0 1 (by decide)),(R Xml u78 78),(R Xml u78 78)⟩,⟨(R u113 Xbr 113),(R Xtt u84 84),(R u113 Xbr 113),(R u113 Xbr 113)⟩,⟨Xfs,(zp false [18,33] [40] 1 0 (by decide)),Xfs,Xfs⟩⟩,⟨⟨XeD,XuO,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),XeD⟩,⟨Xmm,Xtb,Xmm,Xmm⟩,⟨Xmn,(zp true [25,35,47] [] 0 0 (by decide)),Xmn,Xmn⟩,⟨(R u60 Xmo 60),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R u60 Xmo 60),(R u60 Xmo 60)⟩⟩,⟨⟨Xeo,XrN,(zp false [17,20,54] [] 0 0 (by decide)),Xeo⟩,⟨Xmp,(zp true [11,37,41] [] 0 0 (by decide)),Xmp,Xmp⟩,⟨(R u120 Xmq 120),(zp false [3,33] [40] 1 0 (by decide)),(R u120 Xmq 120),(R u120 Xmq 120)⟩,⟨(R u60 Xmr 60),(zp false [3,18,33] [] 0 0 (by decide)),(R u60 Xmr 60),(R u60 Xmr 60)⟩⟩,⟨⟨XhR,(zp true [14,47] [16] 0 0 (by decide)),(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),XhR⟩,⟨XbI,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),XbI,XbI⟩,⟨XdW,(zp false [9,30] [46] 0 1 (by decide)),XdW,XdW⟩,⟨(R u126 (R u120 Xdr 120) 126),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Xdr 120) 126),(R u126 (R u120 Xdr 120) 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 29 1 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Xms,(zp true [38,47] [32] 0 1 (by decide)),Xms,Xms⟩,⟨Xbd,(R Xsm u84 84),Xbd,Xbd⟩,⟨Xmt,(zp false [20,51] [40] 1 0 (by decide)),Xmt,Xmt⟩⟩,⟨⟨XhU,(zb 54 1 (by decide)),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),XhU⟩,⟨Xmu,(R Xst u78 78),Xmu,Xmu⟩,⟨Xab,(zp true [26,35,62] [] 0 0 (by decide)),Xab,Xab⟩,⟨(R Xmv u56 56),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R Xmv u56 56),(R Xmv u56 56)⟩⟩,⟨⟨Xhs,(R (R Xto u78 78) u84 84),(R (zp false [17,27,57] [] 0 0 (by decide)) u28 28),Xhs⟩,⟨Xmw,(R (R Xvc u78 78) u84 84),Xmw,Xmw⟩,⟨XeT,(zp false [5,20] [40] 1 0 (by decide)),XeT,XeT⟩,⟨Xmx,(zp false [3,23,51] [] 0 0 (by decide)),Xmx,Xmx⟩⟩,⟨⟨Xxe,(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),Xxe⟩,⟨(R u30 Xmy 30),(zp true [14,21,35] [] 0 0 (by decide)),(R u30 Xmy 30),(R u30 Xmy 30)⟩,⟨Xht,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Xht,Xht⟩,⟨Xmz,(R (zp false [5,20,27] [] 0 0 (by decide)) u28 28),Xmz,Xmz⟩⟩⟩,⟨⟨⟨Xxf,(zb 33 5 (by decide)),(R (zp false [9,27,39] [] 0 0 (by decide)) u28 28),Xxf⟩,⟨(R XmA u23 23),(R XsF u78 78),(R XmA u23 23),(R XmA u23 23)⟩,⟨XmB,(zp true [21,28,35] [] 0 0 (by decide)),XmB,XmB⟩,⟨XmC,(R Xrz u64 64),XmC,XmC⟩⟩,⟨⟨(R u87 Xxg 87),(zb 59 5 (by decide)),(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u28 28) u64 64),(R u87 Xxg 87)⟩,⟨(R u87 Xbc 87),(R XrS u84 84),(R u87 Xbc 87),(R u87 Xbc 87)⟩,⟨XmD,(zp true [28,38,41] [] 0 0 (by decide)),XmD,XmD⟩,⟨(R u120 (R u87 XeC 87) 120),(zp false [3,6,51] [] 0 0 (by decide)),(R u120 (R u87 XeC 87) 120),(R u120 (R u87 XeC 87) 120)⟩⟩,⟨⟨Xxh,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R (zp false [18,27,30] [] 0 0 (by decide)) u28 28),Xxh⟩,⟨XmE,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),XmE,XmE⟩,⟨XiD,(zp false [6,9] [46] 0 1 (by decide)),XiD,XiD⟩,⟨(R u126 Xhl 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 Xhl 126),(R u126 Xhl 126)⟩⟩,⟨⟨XhD,(zp true [21,62] [16] 1 0 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u28 28),XhD⟩,⟨(R u32 (R u30 XmF 30) 32),(zp true [14,28,35] [] 0 0 (by decide)),(R u32 (R u30 XmF 30) 32),(R u32 (R u30 XmF 30) 32)⟩,⟨XiA,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),XiA,XiA⟩,⟨XmG,(R (zp false [5,27,51] [] 0 0 (by decide)) u28 28),XmG,XmG⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 11 5 (by decide)),(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),bk1.1.1.1.2.2.1⟩,⟨XhW,(zp true [25,35] [16] 1 0 (by decide)),(R (R (zp false [27,33,53] [] 0 0 (by decide)) u28 28) u118 118),XhW⟩,⟨(R u32 XmH 32),(zp true [14,28,62] [] 0 0 (by decide)),(R u32 XmH 32),(R u32 XmH 32)⟩,⟨XmI,(zp false [17,18] [46] 0 1 (by decide)),XmI,XmI⟩⟩,⟨⟨Xxj,(zb 35 3 (by decide)),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Xxj⟩,⟨XmJ,(R XrJ u78 78),XmJ,XmJ⟩,⟨Xac,(zp true [21,28,62] [] 0 0 (by decide)),Xac,Xac⟩,⟨XmK,(zp false [24,51] [40] 1 0 (by decide)),XmK,XmK⟩⟩,⟨⟨(R u87 XdC 87),XtD,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u87 XdC 87)⟩,⟨(R u87 XmL 87),(R Xts u84 84),(R u87 XmL 87),(R u87 XmL 87)⟩,⟨XmM,(zp true [28,47,62] [] 0 0 (by decide)),XmM,XmM⟩,⟨(R u120 XhA 120),(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),(R u120 XhA 120),(R u120 XhA 120)⟩⟩,⟨⟨Xfi,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Xfi⟩,⟨XmN,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),XmN,XmN⟩,⟨Xdy,(zp false [6,18] [46] 0 1 (by decide)),Xdy,Xdy⟩,⟨XmO,(zp false [3,33,39] [] 0 0 (by decide)),XmO,XmO⟩⟩⟩,⟨⟨⟨XeM,Xut,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),XeM⟩,⟨Xxk,Xuf,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u118 118),Xxk⟩,⟨(R u87 XaI 87),(R Xsu u84 84),(R u87 XaI 87),(R u87 XaI 87)⟩,⟨(R XmP u64 64),(zp false [17,54] [40] 1 0 (by decide)),(R XmP u64 64),(R XmP u64 64)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 0 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨XmQ,(zp true [7,21,26] [] 0 0 (by decide)),XmQ,XmQ⟩,⟨XmR,(zp true [25,26,35] [] 0 0 (by decide)),XmR,XmR⟩,⟨XmS,(R (zp false [27,54] [46] 0 1 (by decide)) u28 28),XmS,XmS⟩⟩,⟨⟨Xxm,(zp true [7,28] [32] 0 0 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Xxm⟩,⟨(R u87 XmT 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 XmT 87),(R u87 XmT 87)⟩,⟨XmU,(zp false [3,17] [40] 1 0 (by decide)),XmU,XmU⟩,⟨XmV,(zp false [3,17,23] [] 0 0 (by decide)),XmV,XmV⟩⟩,⟨⟨(R Xxn u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R Xxn u78 78)⟩,⟨XmW,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),XmW,XmW⟩,⟨XeJ,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),XeJ,XeJ⟩,⟨(R Xhp u64 64),(zp false [5,6,39] [] 0 0 (by decide)),(R Xhp u64 64),(R Xhp u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 0 (by decide)),(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk65.1.2.1.2.2.1⟩,⟨(R u49 Xbf 49),(zp true [28,47] [16] 1 0 (by decide)),(R u49 Xbf 49),(R u49 Xbf 49)⟩,⟨XmX,(R XuY u84 84),XmX,XmX⟩,⟨XmY,(zp false [18,54] [46] 0 1 (by decide)),XmY,XmY⟩⟩,⟨⟨Xxp,XtQ,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),Xxp⟩,⟨(R u30 XmZ 30),Xsd,(R u30 XmZ 30),(R u30 XmZ 30)⟩,⟨Xna,(zp true [25,41,47] [] 0 0 (by decide)),Xna,Xna⟩,⟨(R (R XeQ u84 84) u124 124),(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),(R (R XeQ u84 84) u124 124),(R (R XeQ u84 84) u124 124)⟩⟩,⟨⟨Xxq,(zp true [11,35] [16] 0 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Xxq⟩,⟨Xnb,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Xnb,Xnb⟩,⟨Xea,(zp false [3,51] [40] 1 0 (by decide)),Xea,Xea⟩,⟨(R u126 XiG 126),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u126 XiG 126),(R u126 XiG 126)⟩⟩,⟨⟨Xil,(R (zp true [19,21] [16] 0 0 (by decide)) u84 84),(R (zp false [23,27,33] [] 0 0 (by decide)) u28 28),Xil⟩,⟨Xnc,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xnc,Xnc⟩,⟨Xnd,(R (zp false [9,53] [46] 0 1 (by decide)) u118 118),Xnd,Xnd⟩,⟨Xne,(zp false [5,17,20] [] 0 0 (by decide)),Xne,Xne⟩⟩⟩,⟨⟨⟨XcX,(zb 31 0 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),XcX⟩,⟨Xnf,(zp true [47,62] [16] 1 0 (by decide)),Xnf,Xnf⟩,⟨Xng,(zp true [21,25,38] [] 0 0 (by decide)),Xng,Xng⟩,⟨Xnh,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Xnh,Xnh⟩⟩,⟨⟨(R Xej u78 78),(zb 57 1 (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R Xej u78 78)⟩,⟨Xcy,(R XtW u78 78),Xcy,Xcy⟩,⟨Xni,(zp true [26,38,47] [] 0 0 (by decide)),Xni,Xni⟩,⟨Xnj,(R (zp false [3,5,27] [] 0 0 (by decide)) u28 28),Xnj,Xnj⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (zp true [13,21] [32] 0 0 (by decide)) u78 78),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk1.2.2.2.2.2.2⟩,⟨Xnk,(R (R Xvt u78 78) u84 84),Xnk,Xnk⟩,⟨XdN,(R (zp false [5,27] [46] 0 1 (by decide)) u28 28),XdN,XdN⟩,⟨(R XhY u124 124),(zp false [3,24,39] [] 0 0 (by decide)),(R XhY u124 124),(R XhY u124 124)⟩⟩,⟨⟨Xxs,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Xxs⟩,⟨Xnl,(zp true [14,21,62] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨XhN,(R (R (zp false [15,27] [46] 0 0 (by decide)) u16 16) u28 28),XhN,XhN⟩,⟨Xnm,(R (zp false [5,23,27] [] 0 0 (by decide)) u28 28),Xnm,Xnm⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XcR 1),XtY,(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),(R u1 XcR 1)⟩,⟨XgR,(zp true [25,47] [16] 0 0 (by decide)),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u28 28) u64 64),XgR⟩,⟨(R u32 Xnn 32),(zp true [14,37,41] [] 0 0 (by decide)),(R u32 Xnn 32),(R u32 Xnn 32)⟩,⟨XhS,Xtd,XhS,XhS⟩⟩,⟨⟨XhP,(zb 37 2 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),XhP⟩,⟨Xno,(zp true [7,14,21] [] 0 0 (by decide)),Xno,Xno⟩,⟨Xaz,(zp true [21,35,47] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XdX,(R (zp false [27,30] [40] 1 0 (by decide)) u28 28),XdX,XdX⟩⟩,⟨⟨(R u87 XgB 87),XsI,(R (R XtM u16 16) u64 64),(R u87 XgB 87)⟩,⟨(R u87 Xbl 87),XuH,(R u87 Xbl 87),(R u87 Xbl 87)⟩,⟨Xao,(zp true [35,47,62] [] 0 0 (by decide)),Xao,Xao⟩,⟨(R u120 Xnp 120),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u120 Xnp 120),(R u120 Xnp 120)⟩⟩,⟨⟨Xxt,(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Xxt⟩,⟨(R XaZ u94 94),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R XaZ u94 94),(R XaZ u94 94)⟩,⟨Xnq,(zp false [6,24] [40] 1 0 (by decide)),Xnq,Xnq⟩,⟨(R u126 XdF 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 XdF 126),(R u126 XdF 126)⟩⟩⟩,⟨⟨⟨Xxu,(zb 19 2 (by decide)),(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Xxu⟩,⟨XbP,(zp true [26,47] [16] 1 0 (by decide)),XbP,XbP⟩,⟨(R Xcr u96 96),(R XsL u84 84),(R Xcr u96 96),(R Xcr u96 96)⟩,⟨(R (R Xgz u16 16) u64 64),(zp false [18,20] [40] 1 0 (by decide)),(R (R Xgz u16 16) u64 64),(R (R Xgz u16 16) u64 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,XbO,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨(R u87 Xch 87),(zp true [7,21,38] [] 0 0 (by decide)),(R u87 Xch 87),(R u87 Xch 87)⟩,⟨Xat,XsD,Xat,Xat⟩,⟨XiO,(R (R (zp false [27,63] [46] 0 1 (by decide)) u28 28) u64 64),XiO,XiO⟩⟩,⟨⟨(R Xxw u16 16),(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),(R Xxw u16 16)⟩,⟨(R u32 Xnr 32),XrW,(R u32 Xnr 32),(R u32 Xnr 32)⟩,⟨Xns,(zp false [3,20] [40] 1 0 (by decide)),Xns,Xns⟩,⟨Xnt,(zp false [3,17,51] [] 0 0 (by decide)),Xnt,Xnt⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,28] [16] 1 0 (by decide)),(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.1.2.2⟩,⟨Xnu,(R XtS u78 78),Xnu,Xnu⟩,⟨(R u60 XdD 60),(zp false [9,18] [40] 1 0 (by decide)),(R u60 XdD 60),(R u60 XdD 60)⟩,⟨Xnv,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Xnv,Xnv⟩⟩⟩,⟨⟨⟨XdZ,(zb 24 4 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),XdZ⟩,⟨(R u113 XcP 113),(zp true [28,62] [32] 0 1 (by decide)),(R u113 XcP 113),(R u113 XcP 113)⟩,⟨Xnw,(R Xvp u84 84),Xnw,Xnw⟩,⟨Xnx,Xsf,Xnx,Xnx⟩⟩,⟨⟨Xxy,XrI,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28),Xxy⟩,⟨Xny,(zp true [7,35,41] [] 0 0 (by decide)),Xny,Xny⟩,⟨Xnz,Xuh,Xnz,Xnz⟩,⟨XnA,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),XnA,XnA⟩⟩,⟨⟨Xxz,(zp true [11,47] [16] 1 0 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u28 28),Xxz⟩,⟨Xbn,(R Xtx u78 78),Xbn,Xbn⟩,⟨(R u45 XcY 45),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u45 XcY 45),(R u45 XcY 45)⟩,⟨(R u126 XhF 126),(zp false [3,20,39] [] 0 0 (by decide)),(R u126 XhF 126),(R u126 XhF 126)⟩⟩,⟨⟨(R (R XxA u16 16) u28 28),(R (zp true [19,26] [16] 0 0 (by decide)) u84 84),(R (zp false [23,27,54] [] 0 0 (by decide)) u28 28),(R (R XxA u16 16) u28 28)⟩,⟨(R (R (R XnB u84 84) u96 96) u124 124),(R XqF u84 84),(R (R (R XnB u84 84) u96 96) u124 124),(R (R (R XnB u84 84) u96 96) u124 124)⟩,⟨XnC,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),XnC,XnC⟩,⟨XdL,(zp false [5,17,39] [] 0 0 (by decide)),XdL,XdL⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 31 5 (by decide)),(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.1⟩,⟨(R Xcv u84 84),(zp true [7,11,21] [] 0 0 (by decide)),(R Xcv u84 84),(R Xcv u84 84)⟩,⟨Xah,(zp true [21,26,28] [] 0 0 (by decide)),Xah,Xah⟩,⟨(R u113 Xgj 113),Xrk,(R u113 Xgj 113),(R u113 Xgj 113)⟩⟩,⟨⟨Xdh,XiQ,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28),Xdh⟩,⟨(R (R Xbx u94 94) u118 118),(zp true [11,14,21] [] 0 0 (by decide)),(R (R Xbx u94 94) u118 118),(R (R Xbx u94 94) u118 118)⟩,⟨XnD,(zp true [28,35,37] [] 0 0 (by decide)),XnD,XnD⟩,⟨(R (R XnE u23 23) u56 56),(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),(R (R XnE u23 23) u56 56),(R (R XnE u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R XtE u78 78),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),bk65.2.2.2.2.2.2⟩,⟨XnF,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),XnF,XnF⟩,⟨XnG,(zp false [5,51] [46] 0 1 (by decide)),XnG,XnG⟩,⟨(R (R u60 (R XnH u28 28) 60) u64 64),(R (zp false [3,27,33] [] 0 0 (by decide)) u28 28),(R (R u60 (R XnH u28 28) 60) u64 64),(R (R u60 (R XnH u28 28) 60) u64 64)⟩⟩,⟨⟨Xeg,(zp true [21,28] [32] 0 0 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),Xeg⟩,⟨(R Xbp u94 94),(zp true [14,25,47] [] 0 0 (by decide)),(R Xbp u94 94),(R Xbp u94 94)⟩,⟨XnI,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),XnI,XnI⟩,⟨XnJ,(zp false [5,23,51] [] 0 0 (by decide)),XnJ,XnJ⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,XqJ,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨Xel,(zp true [25,62] [32] 0 1 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Xel⟩,⟨XnK,(zp true [14,41,47] [] 0 0 (by decide)),XnK,XnK⟩,⟨(R u45 Xim 45),(zp false [17,30] [40] 1 0 (by decide)),(R u45 Xim 45),(R u45 Xim 45)⟩⟩,⟨⟨(R XxE u84 84),(zb 38 2 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R XxE u84 84)⟩,⟨XnL,(R Xuj u84 84),XnL,XnL⟩,⟨XnM,(zp true [21,37,47] [] 0 0 (by decide)),XnM,XnM⟩,⟨XgW,(R (zp false [27,33] [46] 0 1 (by decide)) u28 28),XgW,XgW⟩⟩,⟨⟨XdV,(zp true [38] [16,32] 0 1 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),XdV⟩,⟨(R u87 XaP 87),Xsx,(R u87 XaP 87),(R u87 XaP 87)⟩,⟨XcS,(zp true [37,47,62] [] 0 0 (by decide)),XcS,XcS⟩,⟨(R u120 Xgv 120),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u120 Xgv 120),(R u120 Xgv 120)⟩⟩,⟨⟨Xeb,(R XqH u84 84),(zp false [20,23,39] [] 0 0 (by decide)),Xeb⟩,⟨(R XcJ u94 94),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R XcJ u94 94),(R XcJ u94 94)⟩,⟨XgQ,(zp false [6,30] [40] 1 0 (by decide)),XgQ,XgQ⟩,⟨(R u126 (R XnN u94 94) 126),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u126 (R XnN u94 94) 126),(R u126 (R XnN u94 94) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 2 (by decide)),(R (zp false [6,23,27] [] 0 0 (by decide)) u28 28),bk1.1.2.1.2.1.1⟩,⟨XbX,(zp true [28,35] [16] 0 0 (by decide)),XbX,XbX⟩,⟨(R u49 XnO 49),(R Xus u84 84),(R u49 XnO 49),(R u49 XnO 49)⟩,⟨XnP,(R (zp false [18,27] [46] 0 1 (by decide)) u28 28),XnP,XnP⟩⟩,⟨⟨XiC,(zb 47 3 (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),XiC⟩,⟨XaH,(zp true [7,25,26] [] 0 0 (by decide)),XaH,XaH⟩,⟨XnQ,XrH,XnQ,XnQ⟩,⟨(R u60 Xhu 60),(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),(R u60 Xhu 60),(R u60 Xhu 60)⟩⟩,⟨⟨XgU,(zp true [11,14] [32] 0 0 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),XgU⟩,⟨(R u120 (R u87 Xbz 87) 120),(zp true [11,35,41] [] 0 0 (by decide)),(R u120 (R u87 Xbz 87) 120),(R u120 (R u87 Xbz 87) 120)⟩,⟨XnR,(R (zp false [3,27] [46] 0 1 (by decide)) u28 28),XnR,XnR⟩,⟨XnS,(zp false [3,18,23] [] 0 0 (by decide)),XnS,XnS⟩⟩,⟨⟨Xdu,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Xdu⟩,⟨XnT,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),XnT,XnT⟩,⟨(R u60 XnU 60),(R (zp false [9,27] [40] 1 0 (by decide)) u28 28),(R u60 XnU 60),(R u60 XnU 60)⟩,⟨XfW,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),XfW,XfW⟩⟩⟩,⟨⟨⟨XgY,(zb 26 4 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),XgY⟩,⟨XnV,Xso,XnV,XnV⟩,⟨XnW,(R Xtk u84 84),XnW,XnW⟩,⟨XnX,(zp false [20,30] [40] 1 0 (by decide)),XnX,XnX⟩⟩,⟨⟨XxG,(zb 53 4 (by decide)),(R Xsj u16 16),XxG⟩,⟨XnY,(R (R XuE u78 78) u84 84),XnY,XnY⟩,⟨XnZ,Xsa,XnZ,XnZ⟩,⟨XhO,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u118 118),XhO,XhO⟩⟩,⟨⟨XxH,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [17,27,39] [] 0 0 (by decide)) u28 28),XxH⟩,⟨Xoa,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Xoa,Xoa⟩,⟨(R u109 Xdt 109),(R XuR u16 16),(R u109 Xdt 109),(R u109 Xdt 109)⟩,⟨(R u60 Xob 60),(zp false [3,23,30] [] 0 0 (by decide)),(R u60 Xob 60),(R u60 Xob 60)⟩⟩,⟨⟨XxI,(R XtI u84 84),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),XxI⟩,⟨(R u30 Xoc 30),(zp true [14,21,25] [] 0 0 (by decide)),(R u30 Xoc 30),(R u30 Xoc 30)⟩,⟨XcU,(R XsY u16 16),XcU,XcU⟩,⟨Xod,(zp false [5,18,51] [] 0 0 (by decide)),Xod,Xod⟩⟩⟩,⟨⟨⟨XfX,(zb 33 2 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),XfX⟩,⟨(R Xoe u23 23),(R Xrr u78 78),(R Xoe u23 23),(R Xoe u23 23)⟩,⟨Xof,(zp true [21,26,41] [] 0 0 (by decide)),Xof,Xof⟩,⟨Xog,(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),Xog,Xog⟩⟩,⟨⟨(R XxJ u23 23),Xsb,(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28) u118 118),(R XxJ u23 23)⟩,⟨(R u87 XcF 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 XcF 87),(R u87 XcF 87)⟩,⟨(R Xak u118 118),(zp true [28,37,41] [] 0 0 (by decide)),(R Xak u118 118),(R Xak u118 118)⟩,⟨(R u120 Xoh 120),(zp false [3,6,23] [] 0 0 (by decide)),(R u120 Xoh 120),(R u120 Xoh 120)⟩⟩,⟨⟨XhM,(R (zp true [13,28] [32] 0 0 (by decide)) u78 78),(zp false [18,23,39] [] 0 0 (by decide)),XhM⟩,⟨(R u30 Xoi 30),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u30 Xoi 30),(R u30 Xoi 30)⟩,⟨Xoj,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Xoj,Xoj⟩,⟨Xis,(R (zp false [3,27,54] [] 0 0 (by decide)) u28 28),Xis,Xis⟩⟩,⟨⟨Xde,Xrn,(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),Xde⟩,⟨(R u32 (R u30 Xok 30) 32),(zp true [14,26,41] [] 0 0 (by decide)),(R u32 (R u30 Xok 30) 32),(R u32 (R u30 Xok 30) 32)⟩,⟨Xec,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Xec,Xec⟩,⟨Xol,(R (zp false [5,27,30] [] 0 0 (by decide)) u28 28),Xol,Xol⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 3 (by decide)),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨(R XiJ u16 16),(zp true [26,28] [32] 0 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R XiJ u16 16)⟩,⟨XbD,(R Xse u84 84),XbD,XbD⟩,⟨(R u109 XiF 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 XiF 109),(R u109 XiF 109)⟩⟩,⟨⟨(R XxL u84 84),Xud,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R XxL u84 84)⟩,⟨Xom,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Xom,Xom⟩,⟨Xon,(zp true [21,41,47] [] 0 0 (by decide)),Xon,Xon⟩,⟨Xoo,(R (zp false [27,51] [46] 0 1 (by decide)) u28 28),Xoo,Xoo⟩⟩,⟨⟨XxM,Xvi,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u118 118),XxM⟩,⟨(R u87 Xop 87),XuX,(R u87 Xop 87),(R u87 Xop 87)⟩,⟨Xhr,(zp false [3,5] [46] 0 1 (by decide)),Xhr,Xhr⟩,⟨(R u120 (R Xfo u118 118) 120),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u120 (R Xfo u118 118) 120),(R u120 (R Xfo u118 118) 120)⟩⟩,⟨⟨Xiz,(zp true [14,25] [16] 0 0 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Xiz⟩,⟨(R Xoq u28 28),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R Xoq u28 28),(R Xoq u28 28)⟩,⟨Xhi,(zp false [6,51] [46] 0 1 (by decide)),Xhi,Xhi⟩,⟨Xiw,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u118 118),Xiw,Xiw⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 23 0 (by decide)),(R (zp false [6,27,39] [] 0 0 (by decide)) u28 28),bk1.1.2.2.1.2.2⟩,⟨(R (R XbA u78 78) u96 96),(zp true [28,38] [32] 0 1 (by decide)),(R (R XbA u78 78) u96 96),(R (R XbA u78 78) u96 96)⟩,⟨(R u113 XbV 113),(R XuI u84 84),(R u113 XbV 113),(R u113 XbV 113)⟩,⟨XgS,(zp false [18,51] [40] 1 0 (by decide)),XgS,XgS⟩⟩,⟨⟨Xgc,Xrq,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28),Xgc⟩,⟨Xor,(zp true [7,25,47] [] 0 0 (by decide)),Xor,Xor⟩,⟨Xos,(zp true [25,35,62] [] 0 0 (by decide)),Xos,Xos⟩,⟨(R u60 Xot 60),(zp false [33,39] [40] 1 0 (by decide)),(R u60 Xot 60),(R u60 Xot 60)⟩⟩,⟨⟨XxO,(zp true [11,28] [16] 0 0 (by decide)),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),XxO⟩,⟨Xou,(zp true [11,41,47] [] 0 0 (by decide)),Xou,Xou⟩,⟨XdH,(zp false [3,39] [40] 0 0 (by decide)),XdH,XdH⟩,⟨(R u60 Xov 60),(zp false [3,18,39] [] 0 0 (by decide)),(R u60 Xov 60),(R u60 Xov 60)⟩⟩,⟨⟨XdO,(zp true [14,47] [16] 1 0 (by decide)),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u118 118),XdO⟩,⟨Xcn,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Xcn,Xcn⟩,⟨Xfv,(zp false [9,33] [40] 1 0 (by decide)),Xfv,Xfv⟩,⟨(R u126 XeR 126),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u126 XeR 126),(R u126 XeR 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 29 2 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Xow,(zp true [38,62] [32] 0 1 (by decide)),Xow,Xow⟩,⟨XbF,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),XbF,XbF⟩,⟨Xox,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),Xox,Xox⟩⟩,⟨⟨XdR,Xcx,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),XdR⟩,⟨(R u30 XbU 30),(R XtF u78 78),(R u30 XbU 30),(R u30 XbU 30)⟩,⟨Xoy,(zp true [26,37,41] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨(R (R Xoz u56 56) u62 62),(zp false [3,5,6] [] 0 0 (by decide)),(R (R Xoz u56 56) u62 62),(R (R Xoz u56 56) u62 62)⟩⟩,⟨⟨Xdo,(R (R XuD u78 78) u84 84),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Xdo⟩,⟨XoA,(R (R XrG u78 78) u84 84),XoA,XoA⟩,⟨Xgs,(zp false [5,20] [46] 0 1 (by decide)),Xgs,Xgs⟩,⟨Xfb,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),Xfb,Xfb⟩⟩,⟨⟨XxQ,(R XqL u84 84),(zp false [23,33,54] [] 0 0 (by decide)),XxQ⟩,⟨XoB,(zp true [14,21,37] [] 0 0 (by decide)),XoB,XoB⟩,⟨XoC,(R Xvy u16 16),XoC,XoC⟩,⟨XoD,(zp false [5,20,30] [] 0 0 (by decide)),XoD,XoD⟩⟩⟩,⟨⟨⟨XxR,(zb 34 4 (by decide)),(R (zp false [9,27,51] [] 0 0 (by decide)) u28 28),XxR⟩,⟨(R u87 Xbv 87),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u87 Xbv 87),(R u87 Xbv 87)⟩,⟨XoE,(zp true [21,28,37] [] 0 0 (by decide)),XoE,XoE⟩,⟨XdE,(R (zp false [24,27] [40] 1 0 (by decide)) u28 28),XdE,XdE⟩⟩,⟨⟨(R u87 Xgh 87),XbR,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),(R u87 Xgh 87)⟩,⟨(R u87 XoF 87),(R Xtf u84 84),(R u87 XoF 87),(R u87 XoF 87)⟩,⟨XaA,(zp true [28,38,47] [] 0 0 (by decide)),XaA,XaA⟩,⟨(R u120 (R u87 Xgb 87) 120),(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),(R u120 (R u87 Xgb 87) 120),(R u120 (R u87 Xgb 87) 120)⟩⟩,⟨⟨XxS,(R Xrv u78 78),(R (zp false [18,27,39] [] 0 0 (by decide)) u28 28),XxS⟩,⟨XoG,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),XoG,XoG⟩,⟨Xdd,(R XtT u16 16),Xdd,Xdd⟩,⟨(R u126 XiL 126),(zp false [3,30,51] [] 0 0 (by decide)),(R u126 XiL 126),(R u126 XiL 126)⟩⟩,⟨⟨Xdz,XtN,(R (R (zp false [27,30,53] [] 0 0 (by decide)) u28 28) u118 118),Xdz⟩,⟨(R u32 (R u30 XoH 30) 32),(zp true [14,28,37] [] 0 0 (by decide)),(R u32 (R u30 XoH 30) 32),(R u32 (R u30 XoH 30) 32)⟩,⟨Xda,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Xda,Xda⟩,⟨XoI,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u118 118),XoI,XoI⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,Xry,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.2⟩,⟨bk109.1.1.1.1.2,(zp true [25,35] [32] 0 1 (by decide)),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u28 28) u64 64),bk109.1.1.1.1.2⟩,⟨(R u32 XoJ 32),(zp true [14,35,37] [] 0 0 (by decide)),(R u32 XoJ 32),(R u32 XoJ 32)⟩,⟨Xdv,(zp false [17,20] [40] 1 0 (by decide)),Xdv,Xdv⟩⟩,⟨⟨Xds,(zb 35 5 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Xds⟩,⟨XoK,(R XsW u78 78),XoK,XoK⟩,⟨Xaj,(zp true [21,35,37] [] 0 0 (by decide)),Xaj,Xaj⟩,⟨Xfe,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),Xfe,Xfe⟩⟩,⟨⟨(R u87 Xfc 87),XuS,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R u87 Xfc 87)⟩,⟨(R u87 XaJ 87),(zp true [11,21,26] [] 0 0 (by decide)),(R u87 XaJ 87),(R u87 XaJ 87)⟩,⟨XoL,(zp true [35,37,41] [] 0 0 (by decide)),XoL,XoL⟩,⟨(R u120 XoM 120),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u120 XoM 120),(R u120 XoM 120)⟩⟩,⟨⟨XxV,(R XsJ u78 78),(zp false [18,39,51] [] 0 0 (by decide)),XxV⟩,⟨XoN,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),XoN,XoN⟩,⟨XeY,(zp false [6,20] [40] 1 0 (by decide)),XeY,XeY⟩,⟨Xgk,(zp false [3,33,51] [] 0 0 (by decide)),Xgk,Xgk⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 2 (by decide)),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨XxX,(zp true [26,38] [32] 0 1 (by decide)),(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u118 118),XxX⟩,⟨(R u87 Xbk 87),(R XtG u84 84),(R u87 Xbk 87),(R u87 Xbk 87)⟩,⟨(R XhE u16 16),(zp false [17,54] [46] 0 1 (by decide)),(R XhE u16 16),(R XhE u16 16)⟩⟩,⟨⟨Xee,XqN,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28),Xee⟩,⟨(R XoO u23 23),(zp true [7,21,28] [] 0 0 (by decide)),(R XoO u23 23),(R XoO u23 23)⟩,⟨XoP,(zp true [25,26,41] [] 0 0 (by decide)),XoP,XoP⟩,⟨XoQ,(R (zp false [27,57] [40] 1 0 (by decide)) u28 28),XoQ,XoQ⟩⟩,⟨⟨XxY,(zp true [7,28] [32] 0 1 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u28 28),XxY⟩,⟨XoR,Xub,XoR,XoR⟩,⟨(R XoS u56 56),(zp false [3,17] [46] 0 1 (by decide)),(R XoS u56 56),(R XoS u56 56)⟩,⟨XoT,(R (zp false [3,17,27] [] 0 0 (by decide)) u28 28),XoT,XoT⟩⟩,⟨⟨(R XxZ u78 78),(zp true [14,26] [32] 0 0 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R XxZ u78 78)⟩,⟨XoU,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),XoU,XoU⟩,⟨(R u60 Xgi 60),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u60 Xgi 60),(R u60 Xgi 60)⟩,⟨(R XiP u64 64),(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),(R XiP u64 64),(R XiP u64 64)⟩⟩⟩,⟨⟨⟨XgF,(zb 24 1 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),XgF⟩,⟨(R u49 XbH 49),(zp true [28,47] [32] 0 0 (by decide)),(R u49 XbH 49),(R u49 XbH 49)⟩,⟨XoV,(R XrC u84 84),XoV,XoV⟩,⟨XfL,(zp false [18,57] [40] 1 0 (by decide)),XfL,XfL⟩⟩,⟨⟨Xya,Xve,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Xya⟩,⟨(R u30 Xcq 30),(zp true [7,28,47] [] 0 0 (by decide)),(R u30 Xcq 30),(R u30 Xcq 30)⟩,⟨XoW,(zp true [25,41,62] [] 0 0 (by decide)),XoW,XoW⟩,⟨Xgp,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Xgp,Xgp⟩⟩,⟨⟨Xyb,(zp true [11,35] [32] 0 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Xyb⟩,⟨Xcl,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Xcl,Xcl⟩,⟨(R u120 Xfz 120),(zp false [3,51] [46] 0 1 (by decide)),(R u120 Xfz 120),(R u120 Xfz 120)⟩,⟨(R u126 Xdg 126),(zp false [3,20,23] [] 0 0 (by decide)),(R u126 Xdg 126),(R u126 Xdg 126)⟩⟩,⟨⟨Xyc,(R XrR u84 84),(R (zp false [23,27,39] [] 0 0 (by decide)) u28 28),Xyc⟩,⟨(R (R (R XoX u84 84) u96 96) u124 124),(R Xuk u84 84),(R (R (R XoX u84 84) u96 96) u124 124),(R (R (R XoX u84 84) u96 96) u124 124)⟩,⟨XoY,(zp false [9,54] [40] 1 0 (by decide)),XoY,XoY⟩,⟨XoZ,(zp false [5,17,23] [] 0 0 (by decide)),XoZ,XoZ⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 1 (by decide)),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.2.2⟩,⟨(R Xpa u84 84),(zp true [47,62] [32] 0 1 (by decide)),(R Xpa u84 84),(R Xpa u84 84)⟩,⟨Xpb,(zp true [21,25,41] [] 0 0 (by decide)),Xpb,Xpb⟩,⟨XeK,(zp false [23,24] [46] 0 1 (by decide)),XeK,XeK⟩⟩,⟨⟨(R XfI u78 78),(zb 57 2 (by decide)),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R XfI u78 78)⟩,⟨(R Xpc u94 94),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R Xpc u94 94),(R Xpc u94 94)⟩,⟨Xpd,(zp true [26,41,47] [] 0 0 (by decide)),Xpd,Xpd⟩,⟨Xpe,(zp false [3,5,30] [] 0 0 (by decide)),Xpe,Xpe⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.1.2⟩,⟨(R u30 Xpf 30),(R (R XqP u78 78) u84 84),(R u30 Xpf 30),(R u30 Xpf 30)⟩,⟨Xfl,(zp false [5,30] [40] 1 0 (by decide)),Xfl,Xfl⟩,⟨(R u60 Xpg 60),(zp false [3,24,51] [] 0 0 (by decide)),(R u60 Xpg 60),(R u60 Xpg 60)⟩⟩,⟨⟨Xyf,Xsk,(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),Xyf⟩,⟨Xph,(zp true [14,25,26] [] 0 0 (by decide)),Xph,Xph⟩,⟨XdJ,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u28 28),XdJ,XdJ⟩,⟨Xpi,(zp false [5,23,30] [] 0 0 (by decide)),Xpi,Xpi⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 2 (by decide)),(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨(R Xyh u78 78),(zp true [25,47] [32] 0 0 (by decide)),(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u28 28) u64 64) u118 118),(R Xyh u78 78)⟩,⟨(R u32 Xpj 32),(zp true [14,37,47] [] 0 0 (by decide)),(R u32 Xpj 32),(R u32 Xpj 32)⟩,⟨(R u126 XdP 126),(zp false [17,24] [40] 1 0 (by decide)),(R u126 XdP 126),(R u126 XdP 126)⟩⟩,⟨⟨XdM,XuZ,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28),XdM⟩,⟨Xpk,(zp true [7,14,28] [] 0 0 (by decide)),Xpk,Xpk⟩,⟨Xpl,(zp true [21,35,62] [] 0 0 (by decide)),Xpl,Xpl⟩,⟨Xfw,(R (zp false [27,30] [46] 0 1 (by decide)) u28 28),Xfw,Xfw⟩⟩,⟨⟨(R u87 Xyi 87),(zb 62 5 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u87 Xyi 87)⟩,⟨(R u87 XbN 87),(zp true [11,21,47] [] 0 0 (by decide)),(R u87 XbN 87),(R u87 XbN 87)⟩,⟨Xpm,(zp true [37,38,41] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨(R u120 Xdw 120),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u120 Xdw 120),(R u120 Xdw 120)⟩⟩,⟨⟨Xyj,(R XtV u78 78),(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u118 118),Xyj⟩,⟨(R XbB u94 94),(R Xsp u78 78),(R XbB u94 94),(R XbB u94 94)⟩,⟨XdS,(zp false [6,24] [46] 0 1 (by decide)),XdS,XdS⟩,⟨(R u126 Xff 126),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),(R u126 Xff 126),(R u126 Xff 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 19 3 (by decide)),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.2⟩,⟨Xct,(zp true [26,47] [32] 0 0 (by decide)),Xct,Xct⟩,⟨(R u32 (R u30 Xpn 30) 32),(R XtX u84 84),(R u32 (R u30 Xpn 30) 32),(R u32 (R u30 Xpn 30) 32)⟩,⟨Xpo,XqV,Xpo,Xpo⟩⟩,⟨⟨bk65.2.2.1.2.1.1,Xuy,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.1⟩,⟨(R u87 Xpp 87),XqE,(R u87 Xpp 87),(R u87 Xpp 87)⟩,⟨Xpq,XtP,Xpq,Xpq⟩,⟨XcV,(zp false [30,39] [46] 0 1 (by decide)),XcV,XcV⟩⟩,⟨⟨(R Xfu u16 16),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R Xfu u16 16)⟩,⟨(R u32 Xpr 32),Xtj,(R u32 Xpr 32),(R u32 Xpr 32)⟩,⟨(R u120 Xps 120),(zp false [3,23] [46] 0 1 (by decide)),(R u120 Xps 120),(R u120 Xps 120)⟩,⟨Xpt,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),Xpt,Xpt⟩⟩,⟨⟨XfZ,(zp true [14,28] [32] 0 0 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),XfZ⟩,⟨Xpu,(R Xvg u78 78),Xpu,Xpu⟩,⟨Xpv,(zp false [9,20] [40] 1 0 (by decide)),Xpv,Xpv⟩,⟨Xpw,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Xpw,Xpw⟩⟩⟩,⟨⟨⟨Xfy,XuJ,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Xfy⟩,⟨(R u113 XaF 113),Xuz,(R u113 XaF 113),(R u113 XaF 113)⟩,⟨Xpx,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Xpx,Xpx⟩,⟨(R u49 Xhk 49),(zp false [20,24] [40] 1 0 (by decide)),(R u49 Xhk 49),(R u49 Xhk 49)⟩⟩,⟨⟨Xym,(zb 53 1 (by decide)),(R Xti u16 16),Xym⟩,⟨Xpy,(zp true [7,41,47] [] 0 0 (by decide)),Xpy,Xpy⟩,⟨Xpz,(zp true [26,28,38] [] 0 0 (by decide)),Xpz,Xpz⟩,⟨XpA,(R (zp false [51,53] [46] 0 1 (by decide)) u118 118),XpA,XpA⟩⟩,⟨⟨XcT,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),XcT⟩,⟨XbQ,(R XuM u78 78),XbQ,XbQ⟩,⟨(R u109 Xez 109),(zp false [5,6] [46] 0 1 (by decide)),(R u109 Xez 109),(R u109 Xez 109)⟩,⟨(R XpB u124 124),(zp false [3,20,51] [] 0 0 (by decide)),(R XpB u124 124),(R XpB u124 124)⟩⟩,⟨⟨(R Xyn u28 28),(R (zp true [19,26] [32] 0 0 (by decide)) u84 84),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u28 28) u64 64),(R Xyn u28 28)⟩,⟨(R (R (R XpC u84 84) u96 96) u124 124),(R XrP u84 84),(R (R (R XpC u84 84) u96 96) u124 124),(R (R (R XpC u84 84) u96 96) u124 124)⟩,⟨Xhn,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Xhn,Xhn⟩,⟨XbO,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),XbO,XbO⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,XaW,(zp false [9,23,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨XpD,(zp true [7,11,26] [] 0 0 (by decide)),XpD,XpD⟩,⟨XpE,(zp true [21,26,35] [] 0 0 (by decide)),XpE,XpE⟩,⟨XpF,(zp false [23,39] [40] 1 0 (by decide)),XpF,XpF⟩⟩,⟨⟨XeI,Xvv,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u28 28),XeI⟩,⟨(R (R XpG u94 94) u118 118),(zp true [11,14,26] [] 0 0 (by decide)),(R (R XpG u94 94) u118 118),(R (R XpG u94 94) u118 118)⟩,⟨(R Xaq u118 118),(zp true [28,35,41] [] 0 0 (by decide)),(R Xaq u118 118),(R Xaq u118 118)⟩,⟨(R u120 Xed 120),(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),(R u120 Xed 120),(R u120 Xed 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R XuT u78 78),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u118 118),bk65.2.2.2.2.1.2⟩,⟨XpH,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),XpH,XpH⟩,⟨Xik,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),Xik,Xik⟩,⟨(R (R u60 (R XpI u28 28) 60) u64 64),(R (zp false [3,27,39] [] 0 0 (by decide)) u28 28),(R (R u60 (R XpI u28 28) 60) u64 64),(R (R u60 (R XpI u28 28) 60) u64 64)⟩⟩,⟨⟨XfF,XuL,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u118 118),XfF⟩,⟨(R XbT u94 94),(zp true [14,25,62] [] 0 0 (by decide)),(R XbT u94 94),(R XbT u94 94)⟩,⟨XgI,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),XgI,XgI⟩,⟨Xii,(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),Xii,Xii⟩⟩⟩⟩,⟨⟨⟨⟨XfR,XrU,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),XfR⟩,⟨(R Xyq u16 16),(zp true [26,28] [16] 0 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R Xyq u16 16)⟩,⟨XpJ,(zp true [14,41,62] [] 0 0 (by decide)),XpJ,XpJ⟩,⟨(R u45 Xeh 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 Xeh 45),(R u45 Xeh 45)⟩⟩,⟨⟨Xyr,(zb 38 3 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Xyr⟩,⟨XpK,(R Xvw u84 84),XpK,XpK⟩,⟨XpL,XuN,XpL,XpL⟩,⟨XpM,(R (zp false [27,39] [40] 1 0 (by decide)) u28 28),XpM,XpM⟩⟩,⟨⟨Xys,(zp true [62] [16,32] 0 1 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Xys⟩,⟨(R u87 XpN 87),(zp true [11,25,35] [] 0 0 (by decide)),(R u87 XpN 87),(R u87 XpN 87)⟩,⟨Xet,(zp true [38,41,47] [] 0 0 (by decide)),Xet,Xet⟩,⟨(R u120 (R XpO u118 118) 120),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u120 (R XpO u118 118) 120),(R u120 (R XpO u118 118) 120)⟩⟩,⟨⟨XfA,(zp true [14,21] [16] 0 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),XfA⟩,⟨XpP,(R XtB u78 78),XpP,XpP⟩,⟨Xip,(zp false [6,30] [46] 0 1 (by decide)),Xip,Xip⟩,⟨(R u126 (R (R XdY u94 94) u118 118) 126),(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),(R u126 (R (R XdY u94 94) u118 118) 126),(R u126 (R (R XdY u94 94) u118 118) 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 3 (by decide)),(zp false [6,23,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨XcB,(zp true [28,35] [32] 0 0 (by decide)),XcB,XcB⟩,⟨(R u49 XpQ 49),(R XqW u84 84),(R u49 XpQ 49),(R u49 XpQ 49)⟩,⟨XhX,(zp false [18,30] [40] 1 0 (by decide)),XhX,XhX⟩⟩,⟨⟨Xyu,(zb 47 4 (by decide)),(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),Xyu⟩,⟨XpR,XrO,XpR,XpR⟩,⟨XpS,(zp true [25,28,62] [] 0 0 (by decide)),XpS,XpS⟩,⟨(R u60 XpT 60),(zp false [30,54] [40] 1 0 (by decide)),(R u60 XpT 60),(R u60 XpT 60)⟩⟩,⟨⟨Xit,(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Xit⟩,⟨(R u120 (R u87 Xce 87) 120),(zp true [11,35,47] [] 0 0 (by decide)),(R u120 (R u87 Xce 87) 120),(R u120 (R u87 Xce 87) 120)⟩,⟨(R u120 XhL 120),(zp false [3,30] [40] 1 0 (by decide)),(R u120 XhL 120),(R u120 XhL 120)⟩,⟨Xei,(zp false [3,18,24] [] 0 0 (by decide)),Xei,Xei⟩⟩,⟨⟨XeU,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),XeU⟩,⟨XpU,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),XpU,XpU⟩,⟨XgC,(R (zp false [9,27] [46] 0 1 (by decide)) u28 28),XgC,XgC⟩,⟨XpV,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),XpV,XpV⟩⟩⟩,⟨⟨⟨Xyv,(zb 26 5 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Xyv⟩,⟨XpW,(zp true [37,62] [32] 0 1 (by decide)),XpW,XpW⟩,⟨Xcd,(R Xux u84 84),Xcd,Xcd⟩,⟨XpX,(zp false [20,33] [40] 1 0 (by decide)),XpX,XpX⟩⟩,⟨⟨XeX,XsV,(R (R Xtv u16 16) u118 118),XeX⟩,⟨(R u30 XaN 30),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u30 XaN 30),(R u30 XaN 30)⟩,⟨XpY,(zp true [26,35,41] [] 0 0 (by decide)),XpY,XpY⟩,⟨(R XdK u118 118),(R (R XsN u64 64) u118 118),(R XdK u118 118),(R XdK u118 118)⟩⟩,⟨⟨Xyw,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,51] [] 0 0 (by decide)) u28 28),Xyw⟩,⟨XpZ,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),XpZ,XpZ⟩,⟨Xqa,(zp false [5,17] [46] 0 1 (by decide)),Xqa,Xqa⟩,⟨(R u60 Xqb 60),(zp false [3,23,33] [] 0 0 (by decide)),(R u60 Xqb 60),(R u60 Xqb 60)⟩⟩,⟨⟨Xyx,(R XrA u84 84),(zp false [23,33,39] [] 0 0 (by decide)),Xyx⟩,⟨(R u30 Xqc 30),(zp true [14,21,26] [] 0 0 (by decide)),(R u30 Xqc 30),(R u30 Xqc 30)⟩,⟨Xev,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Xev,Xev⟩,⟨Xqd,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Xqd,Xqd⟩⟩⟩,⟨⟨⟨Xhw,(zb 33 3 (by decide)),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Xhw⟩,⟨(R XaS u23 23),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R XaS u23 23),(R XaS u23 23)⟩,⟨Xap,(zp true [21,26,47] [] 0 0 (by decide)),Xap,Xap⟩,⟨Xqe,(R XtH u118 118),Xqe,Xqe⟩⟩,⟨⟨(R Xyy u23 23),(zb 59 3 (by decide)),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u28 28),(R Xyy u23 23)⟩,⟨(R u87 Xqf 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Xqf 87),(R u87 Xqf 87)⟩,⟨Xqg,(zp true [28,37,47] [] 0 0 (by decide)),Xqg,Xqg⟩,⟨(R u120 (R u87 XiB 87) 120),(R (zp false [3,6,27] [] 0 0 (by decide)) u28 28),(R u120 (R u87 XiB 87) 120),(R u120 (R u87 XiB 87) 120)⟩⟩,⟨⟨XdI,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [18,23,51] [] 0 0 (by decide)),XdI⟩,⟨Xqh,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Xqh,Xqh⟩,⟨Xqi,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Xqi,Xqi⟩,⟨Xen,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u28 28) u64 64),Xen,Xen⟩⟩,⟨⟨XeF,(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [27,30,33] [] 0 0 (by decide)) u28 28),XeF⟩,⟨(R u32 (R u30 XaT 30) 32),(zp true [14,26,47] [] 0 0 (by decide)),(R u32 (R u30 XaT 30) 32),(R u32 (R u30 XaT 30) 32)⟩,⟨(R u109 XfB 109),(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u118 118),(R u109 XfB 109),(R u109 XfB 109)⟩,⟨Xqj,(R (zp false [5,27,33] [] 0 0 (by decide)) u28 28),Xqj,Xqj⟩⟩⟩⟩,⟨⟨⟨⟨Xdm,(zb 17 4 (by decide)),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xdm⟩,⟨Xyz,(zp true [26,35] [16] 0 0 (by decide)),(R Xvr u64 64),Xyz⟩,⟨(R u87 Xci 87),(R Xtq u84 84),(R u87 Xci 87),(R u87 Xci 87)⟩,⟨(R u109 Xdf 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 Xdf 109),(R u109 Xdf 109)⟩⟩,⟨⟨(R XyA u84 84),(zb 41 2 (by decide)),(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),(R XyA u84 84)⟩,⟨(R Xqk u23 23),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R Xqk u23 23),(R Xqk u23 23)⟩,⟨Xql,(zp true [21,41,62] [] 0 0 (by decide)),Xql,Xql⟩,⟨Xeq,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u118 118),Xeq,Xeq⟩⟩,⟨⟨XyB,XrM,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),XyB⟩,⟨(R u87 Xbs 87),XrB,(R u87 Xbs 87),(R u87 Xbs 87)⟩,⟨Xdn,(zp false [3,6] [46] 0 1 (by decide)),Xdn,Xdn⟩,⟨(R u120 Xqm 120),(R (R XtZ u16 16) u64 64),(R u120 Xqm 120),(R u120 Xqm 120)⟩⟩,⟨⟨(R XcZ u78 78),(zp true [14,25] [32] 0 0 (by decide)),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),(R XcZ u78 78)⟩,⟨(R Xqn u28 28),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R Xqn u28 28),(R Xqn u28 28)⟩,⟨(R u107 XiI 107),(zp false [6,54] [40] 1 0 (by decide)),(R u107 XiI 107),(R u107 XiI 107)⟩,⟨Xqo,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Xqo,Xqo⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 1 (by decide)),(R (zp false [6,27,51] [] 0 0 (by decide)) u28 28),bk1.1.2.2.2.1.1⟩,⟨(R (R Xcf u78 78) u96 96),(zp true [28,41] [16] 1 0 (by decide)),(R (R Xcf u78 78) u96 96),(R (R Xcf u78 78) u96 96)⟩,⟨Xcz,(R Xrm u84 84),Xcz,Xcz⟩,⟨Xqp,(zp false [18,51] [46] 0 1 (by decide)),Xqp,Xqp⟩⟩,⟨⟨XhB,(zb 48 1 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),XhB⟩,⟨(R u30 Xbj 30),Xuo,(R u30 Xbj 30),(R u30 Xbj 30)⟩,⟨Xan,(zp true [25,37,41] [] 0 0 (by decide)),Xan,Xan⟩,⟨(R Xqq u56 56),(zp false [33,51] [40] 1 0 (by decide)),(R Xqq u56 56),(R Xqq u56 56)⟩⟩,⟨⟨XyD,(zp true [11,28] [16] 1 0 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u28 28),XyD⟩,⟨Xqr,(zp true [11,41,62] [] 0 0 (by decide)),Xqr,Xqr⟩,⟨(R u120 Xfh 120),(zp false [3,39] [40] 1 0 (by decide)),(R u120 Xfh 120),(R u120 Xfh 120)⟩,⟨(R u60 Xhg 60),(zp false [3,18,51] [] 0 0 (by decide)),(R u60 Xhg 60),(R u60 Xhg 60)⟩⟩,⟨⟨Xfm,(zp true [14,47] [32] 0 0 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Xfm⟩,⟨XcQ,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),XcQ,XcQ⟩,⟨XgV,(zp false [9,39] [40] 1 0 (by decide)),XgV,XgV⟩,⟨(R u120 Xqs 120),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u120 Xqs 120),(R u120 Xqs 120)⟩⟩⟩,⟨⟨⟨Xix,(zb 29 3 (by decide)),(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Xix⟩,⟨Xqt,(zp true [41,47] [16] 1 0 (by decide)),Xqt,Xqt⟩,⟨Xck,(zp true [21,25,26] [] 0 0 (by decide)),Xck,Xck⟩,⟨Xdk,(R Xtr u118 118),Xdk,Xdk⟩⟩,⟨⟨(R Xfp u78 78),(zb 54 5 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28),(R Xfp u78 78)⟩,⟨Xqu,(R XuU u78 78),Xqu,Xqu⟩,⟨Xqv,(zp true [26,37,47] [] 0 0 (by decide)),Xqv,Xqv⟩,⟨(R Xqw u62 62),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Xqw u62 62),(R Xqw u62 62)⟩⟩,⟨⟨XeO,(R (R Xrh u78 78) u84 84),(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),XeO⟩,⟨Xqx,(R (R XsT u78 78) u84 84),Xqx,Xqx⟩,⟨XhQ,(zp false [5,23] [40] 1 0 (by decide)),XhQ,XhQ⟩,⟨Xqy,(zp false [3,23,54] [] 0 0 (by decide)),Xqy,Xqy⟩⟩,⟨⟨XyE,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),(R Xue u64 64),XyE⟩,⟨XbK,(zp true [14,21,38] [] 0 0 (by decide)),XbK,XbK⟩,⟨Xdp,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Xdp,Xdp⟩,⟨Xqz,(zp false [5,20,51] [] 0 0 (by decide)),Xqz,Xqz⟩⟩⟩,⟨⟨⟨XyF,(zb 35 0 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u28 28),XyF⟩,⟨(R u87 XbZ 87),(R XtR u78 78),(R u87 XbZ 87),(R u87 XbZ 87)⟩,⟨Xax,(zp true [21,28,38] [] 0 0 (by decide)),Xax,Xax⟩,⟨XqA,(R (zp false [24,27] [46] 0 1 (by decide)) u28 28),XqA,XqA⟩⟩,⟨⟨XyG,XuC,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),XyG⟩,⟨(R u87 XbE 87),(R Xur u84 84),(R u87 XbE 87),(R u87 XbE 87)⟩,⟨Xae,Xsq,Xae,Xae⟩,⟨(R u87 XqB 87),(zp false [3,9,18] [] 0 0 (by decide)),(R u87 XqB 87),(R u87 XqB 87)⟩⟩,⟨⟨XyH,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R (zp false [18,27,51] [] 0 0 (by decide)) u28 28),XyH⟩,⟨XaR,(R XuA u78 78),XaR,XaR⟩,⟨XeE,(zp false [6,17] [40] 1 0 (by decide)),XeE,XeE⟩,⟨(R u126 Xdl 126),(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),(R u126 Xdl 126),(R u126 Xdl 126)⟩⟩,⟨⟨XeZ,(zp true [25,26] [16] 0 0 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u28 28) u64 64),XeZ⟩,⟨(R u32 (R u30 Xca 30) 32),(zp true [14,28,38] [] 0 0 (by decide)),(R u32 (R u30 Xca 30) 32),(R u32 (R u30 Xca 30) 32)⟩,⟨XeB,(R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64),XeB,XeB⟩,⟨XqC,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u28 28) u64 64),XqC,XqC⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
