import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 765703200144965670) (lf 57349)) (node (lf 128104447385737) (lf 6715371534432717832222) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098994319501459506) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3424599) (lf 1044928579018145834) (lf 1138699)) (node (lf 61026049810447) (lf 7379562407478526738462) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124497688531386436) (lf 113258019799092) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 792708305234821128) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295408773) (lf 878304192522305566) (lf 1062947375842574386) (lf 14295408773)) (node (lf 29140480991253) (lf 9371765736944066543656) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1144016568390189114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867109) (lf 8707655914397899292686) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88255274414891845003001860) (lf 107214598504502) (lf 1071971067906097214) (lf 88255274414891845003001860)) (node (lf 102816283967642) (lf 7084369473998944649260) (lf 102816283967642) (lf 102816283967642)) (node (lf 1728667) (lf 1004392885984198664) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 8560036937906308562980) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204359) (lf 3522871) (lf 8560118003799113007142) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 7379472335485979164702) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 927837188803641390) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 140752454680636) (lf 7047274535) (lf 7047274535))) (node (node (lf 1679533) (lf 3309923) (lf 801737494856351792) (lf 1679533)) (node (lf 792729753094504590) (lf 918821193455861790) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 61028331806735) (lf 837769594302578742) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735087) (lf 1044909887320457224) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416360585) (lf 1144021518340046878) (lf 1044936275599540280) (lf 12416360585)) (node (lf 34638441930791) (lf 7527172394363048755240) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 927847084676726848) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 8560226076996030562318) (lf 8121147447) (lf 8121147447))) (node (node (lf 96218610196615) (lf 954870336271843392) (lf 9003056057440805912656) (lf 96218610196615)) (node (lf 11658630518499585720364) (lf 7527136367765052981292) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1810637) (lf 950356289404665892) (lf 1810637) (lf 1810637)) (node (lf 70926889590881) (lf 7231916400593078714404) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122437) (lf 3375425) (lf 8781587019075087368230) (lf 1122437)) (node (lf 59926403964965) (lf 8264925058224903012382) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 1008906378532012084) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274569) (lf 7674485120582419595272) (lf 7047274569) (lf 7047274569))) (node (node (lf 927837190347636870) (lf 3195253) (lf 1062946276330946608) (lf 927837190347636870)) (node (lf 532529) (lf 774711498374479912) (lf 532529) (lf 532529)) (node (lf 53331750412365) (lf 918834387863830582) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 9002947931467330224136) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671579283) (lf 95668450787374) (lf 107756703432764) (lf 10671579283)) (node (lf 1107986675685277846) (lf 9371873823335123632168) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023575) (lf 954873080487510088) (lf 2023575) (lf 2023575)) (node (lf 113643491687329514818043960) (lf 9002749779680795328532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727112241189) (lf 954875282128011340) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576082975) (lf 8265060173910305767468) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214564942032) (lf 122606687060006) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 8707691955289546227748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 801734196187250730) (lf 13355786375)) (node (lf 1062946280693907620) (lf 7379517371482252951582) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 105561169854516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 6494001586253917896712) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3506557) (lf 9445795912016963928112) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 819747494782468136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 794705) (lf 7822284280641524072506) (lf 794705) (lf 794705)) (node (lf 7047094321) (lf 8707601871202370748430) (lf 7047094321) (lf 7047094321))) (node (node (lf 794655) (lf 116561319460916) (lf 1153035862406725692) (lf 794655)) (node (lf 11511308769138242404392) (lf 7600842279266732589100) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761883) (lf 1144026463994839116) (lf 761883) (lf 761883)) (node (lf 70926889492541) (lf 1098959680723976212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57728185999369) (lf 116561319788628) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 1144008871808794668) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 1153037514493132842) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3260715) (lf 9002776811174164250662) (lf 90119)) (node (lf 128105521160329) (lf 7527028273677414498334) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 9371783754641110941742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1098994319904112696) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3440987) (lf 9002893906963499352106) (lf 1171595)) (node (lf 61027123585039) (lf 8265006123018195828766) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871749) (lf 1144030862041055284) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233612) (lf 8707655911099364409352) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1237139) (lf 878307491057238046) (lf 8707908135768241799218) (lf 1237139)) (node (lf 33538930286613) (lf 7822257249148155150376) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 7822320312737077985344) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 828740400788733966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026915284316102818) (lf 900827140340645946) (lf 1099005860212703294) (lf 1026915284316102818)) (node (lf 1126002723126591642) (lf 819749698234925100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956932425629850) (lf 950373879711924232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678942) (lf 6494019616045590200356) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335435) (lf 3309881) (lf 882796790993616934) (lf 1335435)) (node (lf 102816082649227) (lf 8264916051025648255006) (lf 102816082649227) (lf 102816082649227)) (node (lf 15503843527) (lf 954858786836348974) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1044957723055947856) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3342697) (lf 828759092620623920) (lf 5301854223)) (node (lf 1071953480082833550) (lf 927828392710619166) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 7527136373262611120182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 1152996279987961864) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101165137297544) (lf 900812295390167080) (lf 9002893914660080746552) (lf 101165137297544)) (node (lf 34638307581975) (lf 900812292504485928) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 1008911877701107776) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 9445669792535699652622) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875364007) (lf 107215269625920) (lf 9445795929609149972560) (lf 127005875364007)) (node (lf 35738356244535) (lf 864785694508711980) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 122606552858660) (lf 778271) (lf 778271)) (node (lf 70926889394241) (lf 8781442902787499622436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1220741) (lf 3547567) (lf 9003074048749571244070) (lf 1220741)) (node (lf 59927477755949) (lf 819741997224329246) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 864793387331960884) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032745) (lf 7674512142180183867400) (lf 8121032745) (lf 8121032745))) (node (node (lf 3288457225) (lf 3408249) (lf 8707746005082144538672) (lf 3288457225)) (node (lf 106114751766697) (lf 7822194198753371848744) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465225) (lf 954863184614424630) (lf 5436465225) (lf 5436465225)) (node (lf 7449944113) (lf 9003056017858387312648) (lf 7449944113) (lf 7449944113))) (node (node (lf 12550627467) (lf 918841538044854318) (lf 130849266188348) (lf 12550627467)) (node (lf 1515577) (lf 9371900844932887904296) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 109959485259848) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 792714902438805524) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833174537) (lf 112163273244748) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216672815) (lf 7822347323339725979692) (lf 69823216672815) (lf 69823216672815)) (node (lf 942181) (lf 1004399485335765034) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 90164114718756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 7674674290458467172394) (lf 11208417415)) (node (lf 26941189349391) (lf 8264961087021922041886) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 954873077803057204) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 8560036922513145774088) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 3408255) (lf 828760191998033970) (lf 12013756563)) (node (lf 837769598262853778) (lf 918826688061014056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556937) (lf 7822320309438543102010) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380159482652917808) (lf 747675607495917582) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 352291) (lf 13087211572) (lf 1153049056546455612) (lf 352291)) (node (lf 12416639145) (lf 783720901484331052) (lf 12416639145) (lf 12416639145)) (node (lf 1007643) (lf 1008919574550937678) (lf 1007643) (lf 1007643)) (node (lf 114852675792889672658288700) (lf 9002893894868871446548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104447402149) (lf 123158389522528) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862534705) (lf 900815587817979950) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 122607358148656) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 9445669804630327558180) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3162419) (lf 8560081975002093977638) (lf 548883)) (node (lf 8560118005452542083208) (lf 756691606870229022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 8265006131814288850990) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 129756532932668) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3440993) (lf 8707908131370195288106) (lf 10403045515)) (node (lf 131403519221931) (lf 7527172388865490616350) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832771277) (lf 8322482228) (lf 14832771277) (lf 14832771277)) (node (lf 1067481769849749676) (lf 828737102253850632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 927848736225869854) (lf 101159230996536) (lf 10671546515)) (node (lf 64325255864341) (lf 9371783751342576058408) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 7822338327135587500096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 936826793187835918) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 1008913531397734458) (lf 9002947964452679057476) (lf 1368103)) (node (lf 68723839311931) (lf 7379535393577343860780) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 950352989393338382) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 7674611236765148987428) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7158066364012550996100) (lf 3178813) (lf 1071947978161750054) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 783713200071098398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 95665834098734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1099008065611399276) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3342703) (lf 882802288551755824) (lf 113810124955787)) (node (lf 3288719401) (lf 954849990743326750) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 864791192066850870) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 1062924286098391048) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118759605059720) (lf 878297596391964716) (lf 9445669815625443835960) (lf 118759605059720)) (node (lf 101717107957911) (lf 7822338313941447966760) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1144019866925072448) (lf 1728711) (lf 1728711)) (node (lf 1144050111280365750) (lf 8781713106670514438158) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8486322024707362447522) (lf 918844288233209928) (lf 9003074085033454960744) (lf 8486322024707362447522)) (node (lf 35738356211759) (lf 7600959372857044434988) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 8657838145) (lf 801730897652367396) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 792726997066711082) (lf 13221666949)) (node (lf 130304007577771) (lf 918821190502875166) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 102262634922036) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 6789140484234552836104) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219407) (lf 3506553) (lf 9002947953457562779696) (lf 5436219407)) (node (lf 105564995961000) (lf 9371720700947792756776) (lf 105564995961000) (lf 105564995961000)) (node (lf 5436448841) (lf 1008906380411404342) (lf 5436448841) (lf 5436448841)) (node (lf 8657936489) (lf 9445795890026731372552) (lf 8657936489) (lf 8657936489))) (node (node (lf 1302559) (lf 107214061633582) (lf 1044942872669356092) (lf 1302559)) (node (lf 66524816023607) (lf 92367299215400) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 6789203541226405904404) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786647049) (lf 954876383787122766) (lf 26940786647049) (lf 26940786647049)) (node (lf 96114251527134608856891438) (lf 8265096202707324796972) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 106994141370981130044981282) (lf 122606955495466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1071946878650122276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899282953) (lf 3490127) (lf 882798990016872490) (lf 4899282953)) (node (lf 61026184060967) (lf 7084387480700872769566) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 1144024264971190324) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 765686707470549000) (lf 15906726059) (lf 15906726059))) (node (node (lf 1243022085866012676) (lf 3539327) (lf 9002839868166017318962) (lf 1243022085866012676)) (node (lf 8929061901273685835922) (lf 92367298658344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159329734856) (lf 9371864826031473524794) (lf 123159329734856) (lf 123159329734856)) (node (lf 16846332147) (lf 8560054940210190172174) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1099009158747635772) (lf 1400995)) (node (lf 34638710399027) (lf 864785690750517292) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 116556555026516) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747998) (lf 9445795896623801139220) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 101716168335497) (lf 1144037463741677664) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441873584) (lf 1008901980485484590) (lf 140750441873584) (lf 140750441873584)) (node (lf 8929278100447367282850) (lf 1004417077924724784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 9445777891021384646692) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 801731997298212902) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 774706000816341022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 900815591039369262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 134154579509308) (lf 15369543845) (lf 15369543845))) (node (node (lf 1417355) (lf 3539297) (lf 9003074050948594499626) (lf 1417355)) (node (lf 96218744414351) (lf 900806795214782494) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 7527109351664846848054) (lf 15906480325) (lf 15906480325)) (node (lf 7449960495) (lf 9445561702846107680776) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159239) (lf 107212987891742) (lf 1062950674377441336) (lf 12282159239)) (node (lf 64324987297813) (lf 7822284270745919422504) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 9371864829330008408128) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 1098956382189092878) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811084653856798556166) (lf 1144016570873266234) (lf 9003074065242245660740) (lf 88859811084653856798556166)) (node (lf 35738221977645) (lf 837764096744439852) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101305037) (lf 116008006680590) (lf 15101305037) (lf 15101305037)) (node (lf 70927023808577) (lf 9445498667844487168036) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630585349) (lf 3211583) (lf 7674728331454972461094) (lf 4630585349)) (node (lf 26941055131685) (lf 7379481342685233922078) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 864791188308672564) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1153055659186454644) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198697607) (lf 3457393) (lf 1071953475719888944) (lf 113811198697607)) (node (lf 4362477613) (lf 9371954882630858309662) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 900819989354315830) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696787118) (lf 8781532959386884407304) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302683) (lf 1008913530458210348) (lf 9003074058645175894072) (lf 1302683)) (node (lf 100617327796375) (lf 9371864816135868874792) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 918844283468480584) (lf 2023647) (lf 2023647)) (node (lf 70926621024313) (lf 6493992585651732906004) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1384489) (lf 109964249989192) (lf 9445831971600308535400) (lf 1384489)) (node (lf 69823350956063) (lf 900814491796176940) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345441489) (lf 1153037514090479652) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291655872) (lf 828752495416639524) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 8707655929791062081578) (lf 2617368583)) (node (lf 11879686309) (lf 86869740519454) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 918839882200645684) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 8560027915313891016712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 663601) (lf 3391869) (lf 9003056039848619868208) (lf 663601)) (node (lf 63225610018867) (lf 7084333443002902364200) (lf 63225610018867) (lf 63225610018867)) (node (lf 663629) (lf 1144014369366966326) (lf 663629) (lf 663629)) (node (lf 8657936433) (lf 6493992582353198022670) (lf 8657936433) (lf 8657936433))) (node (node (lf 122056462254222) (lf 107214866432052) (lf 1044949469739221052) (lf 122056462254222)) (node (lf 66524816023593) (lf 6715398563727063498796) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843417) (lf 1008918474770874444) (lf 1843417) (lf 1843417)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727112224777) (lf 113262784905294) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260913) (lf 1008900882584829996) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 1044951123436044330) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 1044925280483262500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11342520453) (lf 3473749) (lf 1071950177185005610) (lf 11342520453)) (node (lf 25841409253391) (lf 8264979101420431556638) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 112158508154932) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 8560054936911655288840) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243039680132456452) (lf 89620801290270) (lf 1071954575231516722) (lf 1243039680132456452)) (node (lf 64325255864371) (lf 7600878305864728363048) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990867) (lf 9371900854828492554298) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 792711603769704462) (lf 2007157) (lf 2007157))) (node (node (lf 55528894308389) (lf 927848737836482614) (lf 1044942872669356094) (lf 55528894308389)) (node (lf 67624193450027) (lf 94566053478444) (lf 67624193450027) (lf 67624193450027)) (node (lf 2056415) (lf 1144037459111116896) (lf 2056415) (lf 2056415)) (node (lf 141304358985975) (lf 6789149506826970382372) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 97318121808009) (lf 139651063988348) (lf 97318121808009) (lf 97318121808009)) (node (lf 140750441873584) (lf 6863008546213539004462) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 1062972119417978928) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 9445804912619148918820) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 7231889380094826070054) (lf 90117)) (node (lf 101716705222793) (lf 6862945487022662680606) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 8264979110216524578862) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1044951124375568440) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3490135) (lf 1062942977796063274) (lf 2885804043)) (node (lf 34637770711055) (lf 7527136360068471586846) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 1008922871206674484) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315497005) (lf 7231916385199915925512) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408773) (lf 864777994168983582) (lf 1098976173398409266) (lf 14295408773)) (node (lf 64324987412517) (lf 7084387486198430908456) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1144016568390221882) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 8781442890692871716878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414894044026257412) (lf 100066497888310) (lf 1098992666072973374) (lf 88255274414894044026257412)) (node (lf 137451504287914) (lf 7379517379178834346028) (lf 137451504287914) (lf 137451504287914)) (node (lf 2056395) (lf 950352988990685192) (lf 2056395) (lf 2056395)) (node (lf 1153061709118619870) (lf 8707610890496253411364) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1335431) (lf 3178809) (lf 8707691956389057855526) (lf 1335431)) (node (lf 102816082665643) (lf 7527046288075924013086) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893181639) (lf 927837189072076846) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 950373883738456132) (lf 7449927719) (lf 7449927719))) (node (node (lf 112161729888388) (lf 3342691) (lf 8707664940288851722288) (lf 112161729888388)) (node (lf 1071953480082866342) (lf 918821193724297246) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 100949364644900102929465414) (lf 837769594571014198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 1062924286098374664) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563844233) (lf 92362466721827) (lf 1062950674377457720) (lf 14563844233)) (node (lf 31339772698647) (lf 7600959370658021179432) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 8265096213702441074752) (lf 974871) (lf 974871)) (node (lf 8523800691) (lf 8707800029585975410702) (lf 8523800691) (lf 8523800691))) (node (node (lf 100616656707719) (lf 1008911880586788928) (lf 9445777915210640457808) (lf 100616656707719)) (node (lf 95509714830349899919687724) (lf 7600923344060025405484) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 794719) (lf 1004399484933111844) (lf 794719) (lf 794719)) (node (lf 70926889590849) (lf 7674638258362913259556) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 9445669805729839185958) (lf 10000343173)) (node (lf 59927477723179) (lf 783713204634501150) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147973) (lf 100063611633716) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 8559928836122088685576) (lf 8121032805) (lf 8121032805))) (node (node (lf 927837191354310794) (lf 3277173) (lf 1098975073886781488) (lf 927837191354310794)) (node (lf 97318524526761) (lf 6715389554328785485864) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 9445669789237164769288) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671579275) (lf 837765199141748782) (lf 114354578505788) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 8265096200508301541416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 9371900862525073948744) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 9445471637450629873684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31339370061863) (lf 954875284275494988) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705583) (lf 918828890037256236) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909264) (lf 950373881725190182) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227907) (lf 8781478931584518651940) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 8707664936990316838954) (lf 10134610055)) (node (lf 1433647) (lf 7527091324072197799966) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 105561438289972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 747672308961034248) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3539325) (lf 9003083061446384140336) (lf 10403094675)) (node (lf 133603213631667) (lf 837761893560385576) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 8265006138411358617658) (lf 114912858317001) (lf 114912858317001)) (node (lf 8657707057) (lf 8781388847497343172622) (lf 8657707057) (lf 8657707057))) (node (node (lf 794689) (lf 123156241842228) (lf 1062977062656868412) (lf 794689)) (node (lf 11511308769138242388008) (lf 7822203208151649861676) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 680011) (lf 1144026463994871884) (lf 680011) (lf 680011)) (node (lf 68727329366077) (lf 1153002877057728532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121824421) (lf 1144030864524427348) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362575929) (lf 1144008871808827436) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 950357389721616432) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 8707800041680603316260) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 792724797909237798) (lf 155655)) (node (lf 6789194545579406164104) (lf 7600815249972386922526) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 14965784636) (lf 15638241477) (lf 15638241477))) (node (node (lf 1269899) (lf 3318163) (lf 8560226092389193351210) (lf 1269899)) (node (lf 91277957943850287122137102) (lf 864777997927317534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 123153356161076) (lf 13758980293) (lf 13758980293)) (node (lf 130307833233580) (lf 9002803816279254106120) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1302679) (lf 900809546275553310) (lf 9003056040948131495986) (lf 1302679)) (node (lf 64325524332597) (lf 8264979106917989695528) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206549) (lf 8265042170506912530496) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676557187077582389300) (lf 8560117990604973473806) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8412490009117514285188) (lf 918841538850160698) (lf 1099008059235991614) (lf 8412490009117514285188)) (node (lf 1126002723126591642) (lf 819749698503360556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1004417075240370184) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 6789167521225479897124) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3391803) (lf 936839987327369254) (lf 1597579)) (node (lf 129205167055019) (lf 774706005379743774) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165191) (lf 1008901982096457774) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1062977069569114216) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3244397) (lf 9002839867066505691184) (lf 5301985295)) (node (lf 1071952929991475342) (lf 927828392979054622) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300615) (lf 7600923349557583544374) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452495) (lf 882780298319216648) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118757323341960) (lf 900827139132686376) (lf 9445615772429915291704) (lf 118757323341960)) (node (lf 93696104730989123407855638) (lf 900812292772921384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1008911877969543232) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 8707908115977032499214) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005338427527) (lf 1144019866924613667) (lf 9445804936808404729936) (lf 127005338427527)) (node (lf 35738356244527) (lf 864785694777147436) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843423) (lf 950373881590972452) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 9002803831672416895012) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1351813) (lf 3178821) (lf 9445795906519405789222) (lf 1351813)) (node (lf 59927477723173) (lf 837756396002246686) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 900822184887795764) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047028777) (lf 6125057697579801018376) (lf 7047028777) (lf 7047028777))) (node (node (lf 5435940873) (lf 3424633) (lf 8560226095687728234544) (lf 5435940873)) (node (lf 864788446912544936) (lf 8264916056523206393896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223439) (lf 954863184882860086) (lf 6510223439) (lf 6510223439)) (node (lf 8657952849) (lf 9445777875628221857800) (lf 8657952849) (lf 8657952849))) (node (node (lf 1269909) (lf 927848737299611694) (lf 134148203724860) (lf 1269909)) (node (lf 35737953558581) (lf 1008898683561574440) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1144024264971583560) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 8560081965106489327636) (lf 8389615731) (lf 8389615731))) (node (node (lf 57728185999399) (lf 112161125793868) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216672799) (lf 927836089292013612) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 950357389318963242) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 936838887815741476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 8560118005998136262698) (lf 13356032135)) (node (lf 61026184060971) (lf 819742001653530654) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 1008916274136809524) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 828760192132251698) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 954855485616848936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912791199944) (lf 900822188377571386) (lf 114912791199944) (lf 114912791199944)) (node (lf 13577380158383141290032) (lf 8707610878401625505806) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 417827) (lf 10939760692) (lf 1071986461069115452) (lf 417827)) (node (lf 12953526441) (lf 9371729710346070769708) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 1144027563506499662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672121417788) (lf 9445669795834234535956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716705222823) (lf 123156242071648) (lf 101716705222823) (lf 101716705222823)) (node (lf 96718788228421268288241712) (lf 918829986595897390) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 122607358165040) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8707908128071660404772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 8707655927592038826022) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 756691607138664478) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907571875973) (lf 864786794020339758) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 129757338239036) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3473761) (lf 8781695107665167712298) (lf 11476787339)) (node (lf 97318524477583) (lf 7822320294045380313118) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 139646433427508) (lf 15906513101) (lf 15906513101)) (node (lf 130307430383788) (lf 7674674271766769500168) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 882806686598266936) (lf 12282159251)) (node (lf 33538661720085) (lf 7379562412976084877352) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 8265060184905422045248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443654372) (lf 1044913185855340558) (lf 16443654372) (lf 16443654372))) (node (node (lf 30239724216359) (lf 107214866939962) (lf 9445669822222513602628) (lf 30239724216359)) (node (lf 33539064504365) (lf 7527109346167288709164) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369941) (lf 950356287928270862) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841345) (lf 8560054952304818077732) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3244349) (lf 1153012772662378534) (lf 1089541)) (node (lf 8633913990596238000266) (lf 6715398556030482104350) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 1144009971320422446) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1153051261139943532) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697611) (lf 3375473) (lf 936845484885508144) (lf 113811198697611)) (node (lf 3288719401) (lf 9371900839435329765406) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 864791192335286326) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 1098953083654225928) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 118759605043336) (lf 900827139401121836) (lf 8707908139066776682552) (lf 118759605043336)) (node (lf 135802102669491) (lf 8265060171711282511912) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 7600977402648716738632) (lf 2023635) (lf 2023635)) (node (lf 70926621122665) (lf 9003074035555431710734) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8486285992611741450374) (lf 927851487487967304) (lf 9445795942803289505896) (lf 8486285992611741450374)) (node (lf 35738356211743) (lf 7822320301741961707564) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1062965521542905892) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 8781451909986754379812) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 7231916403891613597738) (lf 13221798021)) (node (lf 11611234469) (lf 954849988058710046) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 102262903357492) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 738665109706276872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 401417) (lf 3187075) (lf 9445669811227397324848) (lf 401417)) (node (lf 105564995944616) (lf 783718697629237288) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448841) (lf 9371954895824997842998) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 9445831918823750402056) (lf 7315726417) (lf 7315726417))) (node (node (lf 4228112399) (lf 107214061666350) (lf 1062957271447273532) (lf 4228112399)) (node (lf 66524279136297) (lf 1144006672785539112) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 954875279242330188) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 801722101559345172) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128485) (lf 1008919577168183374) (lf 57727649128485) (lf 57727649128485)) (node (lf 96114251527134608588390430) (lf 954857687056285740) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892581) (lf 116009885745194) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1098968476816998436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3375445) (lf 936842186350624810) (lf 9740205152082650513412)) (node (lf 34637904994319) (lf 7527109338470707314718) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 954875276826345524) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 765686707604766728) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243039678052057092) (lf 878294296917508126) (lf 97860696113202) (lf 1243039678052057092)) (node (lf 33538930286643) (lf 1144006672784982056) (lf 33538930286643) (lf 33538930286643)) (node (lf 696403) (lf 8265096210403906191418) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8707628892800135020558) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1153052355081388092) (lf 1466531)) (node (lf 34638710399019) (lf 918828887084269612) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056413) (lf 1144030862041350228) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634616894) (lf 9445831925420820168724) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160359) (lf 10939760760) (lf 128105521160359) (lf 128105521160359)) (node (lf 17181450424) (lf 95665565106222) (lf 17181450424) (lf 17181450424)) (node (lf 1876069) (lf 1044951123838697520) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8781713118765142343716) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 9002812839971183280166) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 6715389548831227346974) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 7822338317239982850094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 140746078969916) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1679499) (lf 3162467) (lf 9445795908718429044778) (lf 1679499)) (node (lf 131403384971431) (lf 9371846796239801221150) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906611405) (lf 7600896327959819272246) (lf 15906611405) (lf 15906611405)) (node (lf 8523735143) (lf 74770951929864) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659209) (lf 89620801880094) (lf 1071957873766400056) (lf 10134659209)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 7822347334334842257472) (lf 974937) (lf 974937)) (node (lf 16443539668) (lf 1152999578522845198) (lf 16443539668) (lf 16443539668))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 9445795923012080205892) (lf 88859811120682653817520134)) (node (lf 68723839311925) (lf 837764097012875308) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843421) (lf 950352989795991572) (lf 1843421) (lf 1843421)) (node (lf 8658083937) (lf 6567833613938326896676) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 8707745999584586399782) (lf 2483200005)) (node (lf 33538393350187) (lf 7527055295275178770462) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877828) (lf 900819985864507444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 6272532570977943535624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198828687) (lf 3482023) (lf 1098975073886765104) (lf 113811198828687)) (node (lf 401453) (lf 86869741076510) (lf 401453) (lf 401453)) (node (lf 8781650092566125265038) (lf 9371846809433940754486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712428351662) (lf 8560226073697495678984) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269907) (lf 107213927415852) (lf 9445795916415010439224) (lf 1269907)) (node (lf 135801968418983) (lf 8265069178910537269288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 927851482454802504) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950943320) (lf 6567779561946705330196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 26940786663461) (lf 109964250021960) (lf 9445804952201567518828) (lf 26940786663461)) (node (lf 34638576148527) (lf 9371846803936382615596) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005191888) (lf 1153044111160246308) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304291655872) (lf 828752495550857252) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 8781442906086034505770) (lf 4765048839)) (node (lf 130304007577765) (lf 1144001175226843166) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 927847081589604404) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 8707601867903835865096) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023082331226120) (lf 3416479) (lf 9445777897618454413360) (lf 1225023082331226120)) (node (lf 92484965266054652776169490) (lf 8264925063722461151272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223433) (lf 7379562422871689527354) (lf 6510223433) (lf 6510223433)) (node (lf 7315529777) (lf 738668408241160206) (lf 7315529777) (lf 7315529777))) (node (node (lf 122056462221454) (lf 105564055535668) (lf 1062963868517138492) (lf 122056462221454)) (node (lf 11511056563710617616424) (lf 6862972516317008347180) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777865) (lf 1008918475039309900) (lf 1777865) (lf 1777865)) (node (lf 1144052310303654074) (lf 9445561709443177447444) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31339370061833) (lf 1144027568137027662) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592317) (lf 1008900882853265452) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 1062965521945559082) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 1062939679261179940) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490004101) (lf 3490133) (lf 1153014971685634090) (lf 13490004101)) (node (lf 61026049810471) (lf 837756400163045406) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 1144026463994478644) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 8707628889501600137224) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220755) (lf 107212987334686) (lf 1098976173398392882) (lf 1220755)) (node (lf 33538661834789) (lf 8264961092519480180776) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728659) (lf 1008908579166224442) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 792711603903922190) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88253503491431971867082756) (lf 1008906383028650038) (lf 1062957271447273534) (lf 88253503491431971867082756)) (node (lf 94905178124558541550665754) (lf 94566321913900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 1144037459111149664) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 747687702123823140) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128104984289445) (lf 6346436652957855711262) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 9445831934216913190948) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 8560054953404329705510) (lf 155653)) (node (lf 128105521225897) (lf 7084306415907579953182) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 837765196256067630) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1062965522885083192) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3359067) (lf 7674728333653995716650) (lf 2885902347)) (node (lf 61027123585063) (lf 7600923336363444011038) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802504260) (lf 116556286296116) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68726792233005) (lf 7674638242969750470664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 864780749256523806) (lf 7674728338052042227762) (lf 1237015)) (node (lf 64324987412501) (lf 7379535391378320605224) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 7527172407557188288576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 9002803819577788989454) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905692598437) (lf 107214598537270) (lf 1153035862406725694) (lf 125905692598437)) (node (lf 137451504287898) (lf 7600878308063751618604) (lf 137451504287898) (lf 137451504287898)) (node (lf 1663131) (lf 950356287525617672) (lf 1663131) (lf 1663131)) (node (lf 1153061709118554334) (lf 8781397866791225835556) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1597575) (lf 3211577) (lf 9002839861568947552294) (lf 1597575)) (node (lf 102815948431499) (lf 7600833264370896437278) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503794375) (lf 8265096203806836424750) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 1004417079266902084) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3260777) (lf 9002812845468741419056) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9371864810638310735902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100948774286038799349235726) (lf 9371783759039157452854) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361574202983892762670) (lf 1071931485487333384) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14564139157) (lf 92369915904040) (lf 1098979471933292600) (lf 14564139157)) (node (lf 65424767508519) (lf 7822320299542938452008) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 954868682172563520) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 8781587005880947834894) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875314855) (lf 1008913531800387648) (lf 8781713142954398154832) (lf 127005875314855)) (node (lf 11658900736126696767532) (lf 7822284272944942678060) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 778319) (lf 116009483075620) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 8560081973902582349860) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 8707908129171172032550) (lf 11074084997)) (node (lf 33538393350181) (lf 783713204902936606) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 100063880069172) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258185) (lf 8707502788712033533960) (lf 7047258185) (lf 7047258185))) (node (node (lf 927837191354310790) (lf 3252619) (lf 7674728336952530599984) (lf 927837191354310790)) (node (lf 106114751783085) (lf 6862963506918730334248) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 927841587118587958) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657952873) (lf 8707908112678497615880) (lf 8657952873) (lf 8657952873))) (node (node (lf 12550660251) (lf 878307492130979886) (lf 127550328651836) (lf 12550660251)) (node (lf 1107986675685179542) (lf 954855488033030184) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510288981) (lf 1008916275747618888) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955257345633878072) (lf 7231889370199221420052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26940786663433) (lf 1008918477656555596) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705567) (lf 918828890305691692) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 1004417077253636134) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 9002839860469435924516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 828755793951522858) (lf 11208351879)) (node (lf 26941189349415) (lf 7600878300367170224158) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 1144019866924613684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 747672309095251976) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3359103) (lf 9445804919216218685488) (lf 12013707411)) (node (lf 133602945163411) (lf 864783491727261736) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 864793391090106426) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577380159482921549904) (lf 9445471634152094990350) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 303139) (lf 123158389325876) (lf 1071984262045827132) (lf 303139)) (node (lf 106115288719529) (lf 8264925065921484406828) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007699) (lf 954876379022393422) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658419804) (lf 1044916484390240276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716168335525) (lf 1144030866671910996) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362575921) (lf 819750793317351470) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 950360688256548912) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8781587017975575740452) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 792724798043455526) (lf 548871)) (node (lf 8560118009301034123428) (lf 7822176178857304195102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747322053) (lf 7527136368864564609070) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 116012436029500) (lf 15638241445) (lf 15638241445))) (node (node (lf 1400971) (lf 3375457) (lf 8707800044979138199594) (lf 1400971)) (node (lf 97318524510375) (lf 864777998195752990) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 123153624596532) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 801715504489578504) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237127) (lf 900827138461597726) (lf 9003074055346641010738) (lf 1237127)) (node (lf 31339638464533) (lf 837761897721184296) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 900825486644019264) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 8707691943194918322190) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1026913085091496068) (lf 927848738104918074) (lf 1153055653616320574) (lf 1026913085091496068)) (node (lf 35738222026805) (lf 9371765739143089799212) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321741) (lf 1044951121154342920) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841401) (lf 765702100633337892) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1044926379994873894) (lf 1335443)) (node (lf 6862972516324592599178) (lf 774706005648179230) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 1008901982364893230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1071984268823871592) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044522893318) (lf 3342701) (lf 9445561724836340236336) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 8265096195010743402526) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 7822284278442500816950) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452463) (lf 936823494652968968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118759605059732) (lf 927848736896958504) (lf 8560226100085774745656) (lf 118759605059732)) (node (lf 93696104730989123407757334) (lf 9371846801737359360040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 9371954901322555981888) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 8781695092272004923406) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875298439) (lf 1144019866924638272) (lf 9445831958406169002064) (lf 127005875298439)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 1004417077119418404) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 9445525689442251440164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1613957) (lf 3195205) (lf 9445831935316424818726) (lf 1613957)) (node (lf 97318390292645) (lf 864777994169122846) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 954865381221548084) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 6272631650169745866760) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 401423) (lf 3449251) (lf 8707800048277673082928) (lf 401423)) (node (lf 97318457409704) (lf 774711502937882664) (lf 97318457409704) (lf 97318457409704)) (node (lf 663631) (lf 9371900852629469298742) (lf 663631) (lf 663631)) (node (lf 8657952817) (lf 8781713103371979554824) (lf 8657952817) (lf 8657952817))) (node (node (lf 1810581) (lf 954870335063883822) (lf 140746078797884) (lf 1810581)) (node (lf 31339772813353) (lf 1008898683830009896) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 8265069198701746569292) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 8707655917696434176020) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727112241161) (lf 112163273277516) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216607263) (lf 927836089560449068) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 950360687853895722) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 1044925280483246116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 8707691958588081111082) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 819742001921966110) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996939) (lf 109959216431156) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 9445480638052814864392) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3473791) (lf 8560118010396182773810) (lf 1220629)) (node (lf 1089971177395601554) (lf 1008898681950601256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123159329751244) (lf 8265060181606887161914) (lf 123159329751244) (lf 123159329751244)) (node (lf 1990771) (lf 6494019603950962294798) (lf 1990771) (lf 1990771))) (node (node (lf 1351843) (lf 13087244340) (lf 1099008059235991612) (lf 1351843)) (node (lf 105565532897448) (lf 819749693805723692) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827037) (lf 1008922872817385556) (lf 1827037) (lf 1827037)) (node (lf 114852675792886373586534460) (lf 9003056024455457079316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318121824393) (lf 123158389555296) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 927837185984856110) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 950367285326413872) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 8781695104366632828964) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 9002803832771928522790) (lf 1106053)) (node (lf 8560118009301034107016) (lf 9371702681051725103134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125908377247941) (lf 864786794288775214) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 130856044576828) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3490145) (lf 9003056036550084984874) (lf 11476885643)) (node (lf 131403519221927) (lf 8265042151815214858270) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 139646433460276) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 1008895937332641822) (lf 936849882932019256) (lf 10671546503)) (node (lf 64325524299813) (lf 7527136365566029725736) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 918839885153534016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443654356) (lf 1062927584633257998) (lf 16443654356) (lf 16443654356))) (node (node (lf 88858040197222780681601030) (lf 102265521143866) (lf 8707908145663846449220) (lf 88858040197222780681601030)) (node (lf 68723570860085) (lf 7600896322462261133356) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369933) (lf 950360685974847502) (lf 8389369933) (lf 8389369933)) (node (lf 8658083961) (lf 8707628904894762926116) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1044926379994890278) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 6862972508620426952734) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 1144009971320455214) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1153051261945249900) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3408241) (lf 1044931877553012784) (lf 96217938911367)) (node (lf 401455) (lf 1008893186003435550) (lf 401455) (lf 401455)) (node (lf 8781650092566125297862) (lf 7822320307239519846454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983726) (lf 7674728314962298044424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 918841537910636588) (lf 9003056044246666379320) (lf 1269787)) (node (lf 101717107859607) (lf 918826691014000680) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 8265060189303468556360) (lf 1728663) (lf 1728663)) (node (lf 70926621122617) (lf 9003083042754686468110) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 9003083092232709718120) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 8265042159511796252716) (lf 69823350956087) (lf 69823350956087)) (node (lf 106390194929471084095537232) (lf 1062972118612672548) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249059040) (lf 9002812838871671652388) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1105927) (lf 3375433) (lf 7674638261661448142890) (lf 1105927)) (node (lf 130303739125925) (lf 1008893184392462366) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 1144016568389681204) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 738665109840494600) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 663561) (lf 3219847) (lf 8707908134668730171440) (lf 663561)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 100063880609846) (lf 6510223437) (lf 6510223437)) (node (lf 7315726385) (lf 6493920524759159963662) (lf 7315726385) (lf 7315726385))) (node (node (lf 86441664369572064459407374) (lf 100066497314868) (lf 1098986069003108412) (lf 86441664369572064459407374)) (node (lf 66524816023605) (lf 1144006672785571880) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777877) (lf 954875279510765644) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 9002812830075578630164) (lf 17114816699) (lf 17114816699))) (node (node (lf 31338833158153) (lf 1008919579315667022) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 954857687324721196) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 950367284923760682) (lf 1925349) (lf 1925349)) (node (lf 3260687) (lf 1153011673150750756) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11342520455) (lf 3391829) (lf 1044928579018129450) (lf 11342520455)) (node (lf 61026184060943) (lf 7600896314765679738910) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 1008918473160097844) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 7231889363602151653384) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 774708756708950046) (lf 936846584397135922) (lf 10182981059645083369476)) (node (lf 31339638579237) (lf 6863008542915004121128) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 954865383637680186) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 6567833601843698991118) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1153055653616320572) (lf 1351717)) (node (lf 33539064487979) (lf 954857684640104492) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 1144030862041382996) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186097745982) (lf 6272640672762163413028) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402121) (lf 13087244408) (lf 128104447402121) (lf 128104447402121)) (node (lf 17181450416) (lf 95665833541678) (lf 17181450416) (lf 17181450416)) (node (lf 7315726437) (lf 1044957720908464176) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 828753594928267302) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 6862963501421172195358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 8265060175009817395246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 140751649374268) (lf 1892455) (lf 1892455))) (node (node (lf 1417349) (lf 3195235) (lf 9445831937515448074282) (lf 1417349)) (node (lf 131403384971407) (lf 7822338308443889827870) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 7822257256844736544822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 882780298319200264) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416376981) (lf 107212987924510) (lf 1098979471933276216) (lf 12416376981)) (node (lf 34638441930803) (lf 864783495485456424) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 8265069192104676802624) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1071934784022233102) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952352403462) (lf 918841539252813888) (lf 8707908152260916215888) (lf 88859811120685952352403462)) (node (lf 68723839311917) (lf 9371783753541599313964) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832804045) (lf 950352990869733412) (lf 14832804045) (lf 14832804045)) (node (lf 8658083905) (lf 792723698397610020) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 59926672416811) (lf 7600842271570151194654) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877768) (lf 927841584031383604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 6493893499862860808200) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3506545) (lf 1153018270220517424) (lf 783713206178758790)) (node (lf 4362477609) (lf 1144001175227400222) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 7822338321638029361206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976937) (lf 8707800026287440527368) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 9445804923614265196600) (lf 1269899)) (node (lf 828762948696850582) (lf 927833890268758056) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023623) (lf 927851482723237960) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943288) (lf 6789140490831622602772) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31338833174565) (lf 1144024269602144328) (lf 9445831973799331790956) (lf 31338833174565)) (node (lf 34638576148511) (lf 7600977387255553949740) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764496) (lf 950352991003951142) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17248813248) (lf 7674674287159932289060) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9002803834970951778346) (lf 9597689991)) (node (lf 15906250925) (lf 6863008537417445982238) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 954868679756480564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 9445471630853560107016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1204243) (lf 3441021) (lf 8781713125362212110384) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 783718702461075496) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223433) (lf 7527136375461634375738) (lf 6510223433) (lf 6510223433)) (node (lf 8657903697) (lf 7674584203072756809742) (lf 8657903697) (lf 8657903697))) (node (node (lf 999886538786652302) (lf 107215269134388) (lf 1071971067906097212) (lf 999886538786652302)) (node (lf 94300641436780481776877608) (lf 7379481350381815316524) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 761931) (lf 9371954907919625748556) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 81368021696532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 57728186064937) (lf 1008922877850550356) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 9371954890327439704108) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 1071972721200316458) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1098968476817014820) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490266249) (lf 3359063) (lf 882798990016888874) (lf 13490266249)) (node (lf 34637770743823) (lf 837756400431480862) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 954876376337989684) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8781415865796572561416) (lf 1941613) (lf 1941613))) (node (node (lf 1220741) (lf 819744752982736926) (lf 1153019369732145202) (lf 1220741)) (node (lf 33538661834773) (lf 819747499211669544) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 1008908579434659898) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 7674638246268285353998) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88255274414894044227608610) (lf 1008913531129298998) (lf 1044949469739221054) (lf 88255274414894044227608610)) (node (lf 102816351084699) (lf 1144008871808237612) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 139646433460344) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 747687702258040868) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101716168319113) (lf 6420223629252828135454) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1153037514895786032) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 6494019617145101828134) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 8707628905994274553894) (lf 548869)) (node (lf 128104984289417) (lf 7379454321087469649950) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 837765196524503086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1071972722139840568) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033517067) (lf 3391835) (lf 8560172049193664806954) (lf 5033517067)) (node (lf 61026049777679) (lf 7822284265248361283614) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 116556554731572) (lf 14027432139) (lf 14027432139)) (node (lf 110016824868412175078228012) (lf 8560081958509419560968) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691241495) (lf 864777994370547742) (lf 8560226096787239862322) (lf 3691241495)) (node (lf 33538930286629) (lf 7527109343968265453608) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771141) (lf 7600959383852160712768) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305913909) (lf 9002812826777043746830) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774711505958748292) (lf 878307492936286266) (lf 1062977062656868414) (lf 774711505958748292)) (node (lf 137451504222362) (lf 8264961094718503436332) (lf 137451504222362) (lf 137451504222362)) (node (lf 2056347) (lf 1004399483054063624) (lf 2056347) (lf 2056347)) (node (lf 1153061708850118878) (lf 9445480653445977653284) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1204363) (lf 3277113) (lf 91263626346534) (lf 1204363)) (node (lf 129205167038635) (lf 7822194193255813709854) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512007) (lf 954858786567913518) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 1044951125986181200) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 3309929) (lf 828759092486406192) (lf 3154370575)) (node (lf 1071953480082866318) (lf 7822347315643144585246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364644900102929465358) (lf 7379562420672666271798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 1098953083654209544) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14564139145) (lf 837761900606865448) (lf 8707746009480191049784) (lf 14564139145)) (node (lf 34638307680295) (lf 8265042157312772997160) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 954868682440998976) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 9002947934765865107470) (lf 17114783987) (lf 17114783987))) (node (node (lf 100617059360903) (lf 107215269593152) (lf 9003074071839315427408) (lf 100617059360903)) (node (lf 11658900734477227950124) (lf 8265006130714777223212) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1040479) (lf 122606552842276) (lf 1040479) (lf 1040479)) (node (lf 8658067521) (lf 8707655926492527198244) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 9445777892120896274470) (lf 13221568645)) (node (lf 59926672416805) (lf 9371729702649489375262) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 1144014369366392884) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 666607515668217864) (lf 8121032777) (lf 8121032777))) (node (node (lf 122889) (lf 3375481) (lf 8560172052492199690288) (lf 122889)) (node (lf 106114751783081) (lf 7084324435803647606824) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465225) (lf 8265096208204882935862) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 8781695088973470040072) (lf 7449944145) (lf 7449944145))) (node (node (lf 12550627475) (lf 900827139535339566) (lf 129749620342844) (lf 12550627475)) (node (lf 1107986125593821334) (lf 954855488301465640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 1008916276016054344) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 792714902304587796) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128487) (lf 1008918479804039244) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638307647519) (lf 9371864818334892130348) (lf 34638307647519) (lf 34638307647519)) (node (lf 876645) (lf 950356289807319082) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 9445561718239270469668) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 7231952432688632627242) (lf 13355835527)) (node (lf 34637904994347) (lf 7822239229252087496734) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 927851479636181044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 7674593206973476683784) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3383707) (lf 9445831940813982957616) (lf 12013723795)) (node (lf 133603213598867) (lf 900812289283096616) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573321) (lf 864793391358541882) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380159482921353264) (lf 6494001589552452780046) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 319523) (lf 10939727924) (lf 1099005860212703292) (lf 319523)) (node (lf 12953526455) (lf 783720901215895596) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 1008919574282502222) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419772) (lf 1098959680723992596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 92919941079177) (lf 123156242038880) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362543153) (lf 864786790262145070) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 116010288382000) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 9002947946860493013028) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 7674638259462424887334) (lf 155659)) (node (lf 8560081976655523119240) (lf 8264898036627138740254) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907840344261) (lf 7822284274044454305838) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 122609505796156) (lf 16443613413) (lf 16443613413))) (node (node (lf 1663115) (lf 3408225) (lf 9445669807928862441514) (lf 1663115)) (node (lf 97318524510351) (lf 9371810767442782191646) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 1144037459110920244) (lf 14027432133) (lf 14027432133)) (node (lf 130307833036972) (lf 7674647250169005228040) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1499287) (lf 918841536971112478) (lf 9445831941913494585394) (lf 1499287)) (node (lf 64325255864357) (lf 837761897989619752) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 900825486912454720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676557187076642734132) (lf 78069486813198) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1026915284114751620) (lf 1008908582051905594) (lf 8707800059272789360708) (lf 1026915284114751620)) (node (lf 35738222026797) (lf 7084387488397454164012) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402717) (lf 1044957718224109576) (lf 8389402717) (lf 8389402717)) (node (lf 8658083965) (lf 765702100767555620) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1062940778772791334) (lf 1597587)) (node (lf 8633913991695816810658) (lf 9371720695450234617886) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1099005866588143720) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3285391) (lf 96761184485424) (lf 96217938911371)) (node (lf 3288719405) (lf 954849990474891294) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 8265006136212335362102) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407143362735) (lf 1044909887320473608) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 972878684649324680) (lf 783720904101576748) (lf 8707800052675719594040) (lf 972878684649324680)) (node (lf 101717107957927) (lf 7600977385056530694184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 105561438748736) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 9003056021156922195982) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715398561535624495238) (lf 1144021520621748288) (lf 8781713156148537688168) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 7527172396562072010796) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089183) (lf 1044951123033391140) (lf 2089183) (lf 2089183)) (node (lf 70926620958785) (lf 6789203550022498926628) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 792726996932493354) (lf 11074183301)) (node (lf 11879686315) (lf 900806791724957726) (lf 11879686315) (lf 11879686315)) (node (lf 114912455598217) (lf 1008908577555300404) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 6493992579054663139336) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 663567) (lf 3473785) (lf 8781587024572645507120) (lf 663567)) (node (lf 105564995961004) (lf 774711503206318120) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395977) (lf 1008906380142968886) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449747505) (lf 9003074032256896827400) (lf 7449747505) (lf 7449747505))) (node (node (lf 14765211796) (lf 1008913530592428078) (lf 936856480001851452) (lf 14765211796)) (node (lf 66524279136309) (lf 9371954888128416448552) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 927853681746493516) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 9002803822876323872788) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061861) (lf 1144026468625399884) (lf 31339370061861) (lf 31339370061861)) (node (lf 96111964126363120197550110) (lf 9371873825534146887724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 942187) (lf 116009885728810) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 1062939679261163556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3457359) (lf 93462649602090) (lf 1122313)) (node (lf 26941189316623) (lf 9371765731446508404766) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 109959484866612) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 6789167505832317108232) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801122323) (lf 3506559) (lf 8781478939281100046386) (lf 46732801122323)) (node (lf 1089973376418857106) (lf 92367030222888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123159329751240) (lf 918836586887086138) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679219) (lf 765690006005432334) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 139648916504628) (lf 1153051255569743932) (lf 1368227)) (node (lf 1531963) (lf 837764092583641132) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 1008922873085821012) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 9003074038853966594068) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289447) (lf 1144037461594194016) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953518256) (lf 954858784151732270) (lf 12953518256) (lf 12953518256)) (node (lf 1597603) (lf 950373882396278832) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 9003056033251550101540) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 801731997163995174) (lf 1138821)) (node (lf 58827831877675) (lf 6420241643651337650206) (lf 58827831877675) (lf 58827831877675)) (node (lf 7822338331541218279556) (lf 9371810776238875213870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 130856849883196) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3514795) (lf 8781713122063677227050) (lf 13624500363)) (node (lf 131403519221903) (lf 900806794946347038) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 7084387493895012302902) (lf 14832738501) (lf 14832738501)) (node (lf 8523735147) (lf 8707691939896383438856) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 1044936275599523896) (lf 12282224791)) (node (lf 64325524299797) (lf 7600923341861002149928) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 918839885421969472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 1071934784022216718) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952419553314) (lf 107214866972730) (lf 9003056050843736145988) (lf 88859811120685952419553314)) (node (lf 68723570860077) (lf 8264979109117012951084) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305045) (lf 1004403881503293454) (lf 15101305045) (lf 15101305045)) (node (lf 70927023808609) (lf 8781415881189735350308) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 1153012772662394918) (lf 2483101701)) (node (lf 1417261) (lf 7084333437505344225310) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 837769590141796404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1099009165123027054) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3441009) (lf 1062946276330930224) (lf 113810124955783)) (node (lf 3288703017) (lf 1008893186271871006) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 900819989085880374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1076488969238724782) (lf 8707745983091911983112) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3959676955) (lf 927848737165393964) (lf 9445777902016500924472) (lf 3959676955)) (node (lf 135802102669479) (lf 918826691282436136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 918844283200045128) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 9445831922122285285390) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322024707295297670) (lf 1008916280780783688) (lf 9445804950002544263272) (lf 8486322024707295297670)) (node (lf 35738356146207) (lf 900814491527741484) (lf 35738356146207) (lf 35738356146207)) (node (lf 141302345474257) (lf 1098994318561935396) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249059008) (lf 9445534696641506197540) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 8560081977201117233194) (lf 2617319431)) (node (lf 15906218155) (lf 86869472083998) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 900825483422728244) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542568) (lf 7674584199774221926408) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5436219401) (lf 3375485) (lf 8781695110963702595632) (lf 5436219401)) (node (lf 32439284441139) (lf 6862972514117985091624) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223437) (lf 1144014369366933558) (lf 6510223437) (lf 6510223437)) (node (lf 8657936465) (lf 6272631653468280750094) (lf 8657936465) (lf 8657936465))) (node (node (lf 122056462254230) (lf 102265520603188) (lf 1153029265336860732) (lf 122056462254230)) (node (lf 66524279119913) (lf 783720896652492844) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272265) (lf 9371900864724097204300) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 828743699323617300) (lf 16846315707) (lf 16846315707))) (node (node (lf 57728185999397) (lf 113262784872526) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 9371900847131911159852) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 950373881993625642) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 936838887815757860) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004103) (lf 3424597) (lf 1062942977796046890) (lf 13490004103)) (node (lf 34637770743847) (lf 7822257243650597011486) (lf 34637770743847) (lf 34637770743847)) (node (lf 8634004080183119200394) (lf 112158239719476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 7674611221371986198536) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645083369476) (lf 878297595452440606) (lf 1062947375842558002) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 7084369471799921393704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728707) (lf 954865383906115642) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 6789194530728616263694) (lf 16846315699) (lf 16846315699))) (node (node (lf 29140078370853) (lf 900827140072210486) (lf 936856480001851454) (lf 29140078370853)) (node (lf 34638576115755) (lf 1008900880973856812) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 123153624793184) (lf 1827019) (lf 1827019)) (node (lf 115457138711701987074490430) (lf 6494001601647080685604) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 101716705222821) (lf 139651063988344) (lf 101716705222821) (lf 101716705222821)) (node (lf 140750441873584) (lf 1144009971319865390) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852597349) (lf 1062965522348212272) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 9445795905419894161444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 828753595062485030) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 7084324430306089467934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 918829989817319470) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 140746079068220) (lf 7449944167) (lf 7449944167))) (node (node (lf 1679493) (lf 3228003) (lf 801737494722134064) (lf 1679493)) (node (lf 131403384938639) (lf 8265060166213724373022) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 8264979114614571089974) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 936823494652952584) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416376969) (lf 1144003926154002462) (lf 1153022668267028536) (lf 12416376969)) (node (lf 31339772796967) (lf 864783495753891880) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 927847084408291392) (lf 974919) (lf 974919)) (node (lf 8523817079) (lf 7674728318260832927758) (lf 8523817079) (lf 8523817079))) (node (node (lf 100617059377319) (lf 927848738507571264) (lf 8781695128555888640080) (lf 100617059377319)) (node (lf 68723570810925) (lf 7379562415175108132908) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810645) (lf 1004396186398179364) (lf 1810645) (lf 1810645)) (node (lf 8658067577) (lf 792723698531827748) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8707800042780114944038) (lf 4630814725)) (node (lf 33538124898341) (lf 7822203200455068467230) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485861384) (lf 954863182198259764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032807) (lf 639585917903945736) (lf 8121032807) (lf 8121032807))) (node (node (lf 927828394254614662) (lf 3178869) (lf 1044931877553029168) (lf 927828394254614662)) (node (lf 401449) (lf 1144001175227432990) (lf 401449) (lf 401449)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 8657952877) (lf 8781587002582412951560) (lf 8657952877) (lf 8657952877))) (node (node (lf 1532059) (lf 1144021519279570988) (lf 9445831945212029468728) (lf 1532059)) (node (lf 1107986675685277862) (lf 927833890537193512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1630359) (lf 8265096218100487585864) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950812216) (lf 738671706776043540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 22542605918217) (lf 927853686511222860) (lf 9445831974898843418734) (lf 22542605918217)) (node (lf 69823216705591) (lf 7822338316140471222316) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942040) (lf 950356289538883622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 8560118002699601379364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 9445525692740786323498) (lf 11208302727)) (node (lf 15906218149) (lf 7084369466302363254814) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 1008911876090232884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108407095464) (lf 6272640657369000624136) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3422724115) (lf 3473789) (lf 9003074054247129382960) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 9371729708147047514152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 663625) (lf 7600923351756606799930) (lf 663625) (lf 663625)) (node (lf 8657903665) (lf 8560027918612425900046) (lf 8657903665) (lf 8657903665))) (node (node (lf 532511) (lf 113262784528436) (lf 1098992666072973372) (lf 532511)) (node (lf 11511308765289750364200) (lf 7527055302971760164908) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007709) (lf 112158508515404) (lf 1007709) (lf 1007709)) (node (lf 70926889558077) (lf 1062930883168141332) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 57727649128457) (lf 116561319755860) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592313) (lf 94566322470956) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 1098994318964588586) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7674728330355460833316) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812293645844612) (lf 3408215) (lf 936842186350641194) (lf 900812293645844612)) (node (lf 61027123585067) (lf 9371783745845017919518) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947140) (lf 1008919572671742004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 9002776794681489833992) (lf 8389501005) (lf 8389501005))) (node (node (lf 1745045) (lf 878301993499017246) (lf 1044932977064656946) (lf 1745045)) (node (lf 64325524299827) (lf 819747499480105000) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 102262903865402) (lf 64327135043605) (lf 64327135043605)) (node (lf 64329148440629) (lf 8560081961807954444302) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88255274378863047984037892) (lf 100066497855542) (lf 1062963868517138494) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 6863008545114027376684) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 950349690455752712) (lf 2056403) (lf 2056403)) (node (lf 140204578889967) (lf 7674593222366639472676) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128105521160357) (lf 756691602306826270) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 9371765740242601426990) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1153044111965552688) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 6789167522324991524902) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p32883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61474f83090616392476080e524661bcc112822706fe0df4285522382ce399c91081e51d2605b49128e49009e063c30b9222a44305a44528e76830f05b40c348a584a622fa0c3c237030d0036006816d2442184c0c6804f1d3e392418b82fd1d8222947475221801a05b49108ebd01ea3a14306924ea48f05b40298619031949160b686172443012c0c645f58c52195a006d2211d1e491c932825300190b660cc80591c810036932926103fe3aec0f28e670c42497c9108e8f037239dc922923b05b220143e087f9033200349338ebd0bea498a933c25f24cb012c9108e8f02da063c30b8ec105fe3a7a3e2c7c50ff5498e9258665101a17443e588a2a4c308dc92dc16d06be07fc75d80f51d0a184c92d525fa4423a3c07a925f24160794923d2471d25497e13180f51d0a05b49238e9303ca399c138826f1d7e390433b809324bb094c118524785e63a7a910c0f51d0a05b49238e49009e48840c7860d0c263aec92dc6d51d7949661248e9ea497199410d5221a48e3924072804f037203d40b6924b1cee488492c8e9303ca07fc9228e6724163aec18d923b0c42470c40285eb0eae1f043fc819900aa00c40a48386a4b3491c724816d24b2470c3799222a4b348840c282e31d3e0c2c3898ec0a4af1a2492ac66d0cde1622929c7b71d8548ee11b923aa4a319ac35a5221a496491c72480e502da48cc1748ec1063649149108e92a48b39dc11b81b901ea4912925d2471c92039407a8e8502da095474f8ebd249648cc1748ec106161d8c74983651d5a0f64673524b84aa3af474f818501ea3a141bf837d04460894113924b0de63b041858e9303fe493e36a8ebaa49703d47428e9f1d5a0f6475e816d2386142c760830b0ec63a4c0f283651cce09b460a450b82da470c072804f1b12362c92581ad080216242858718835b17c401881ad0be200c4397924d82320d12925c16d06d2470a923d247244b489433a524982da185c379818f00320bb2923c1851d3e0c5c916524583ca07fc733920b1d7618840cb87f90f82201491dc21b0cca48c612f8ebca45b3b04452c6f30e2503d60b6825924623a4c91d8e4901ea0c44452521d8ff23ae646a880481eb03d4460c1e304b222fe0b681878096061a452cec10c2e0d7a425c0df05b51f7e13b87df1ced20a609f83848fbf098c142828324391f1e30b86748e1f05b40c740f581ea3b0430b82590ceb05b41afc04b031d03d673380f504b248c474982cb86423ab207ace672476392412c92311d2603d40dc81fb1d7617dc39b8621059613f427f8eb507fa014c30c841b085e193c45287c7104e0d7a165ce6704b205b41658eb500a619d2165d23b1c9200f420183fb01ea07ec75d862104b248c474987370bee06e40b382cb0f7e1fdc0cb835f104a1f0442688c108121f7c387435f86be3a4a3efc25924623a4c39b87df1d7a1a045bc47df8c261a2c33586711d710b2e1fd85f7109622fc20582cb0e1d03d691d8e4904b248c4749922d1d6a0fec300803d09fe491475d8737248e1c3c07a87f70f7e212c20582cb88f219fc3478ebc81eb3a4c0e5862102ce065c23382630016392474982cb07aa0d7441480f50f931f243ef5247839618840b388bf11821efc3e087f7104a065c1ae826307aa0b2a922c259248705b43068188a483234c401523b84b205b4027923b1d7a184c0c7523f8ff248f646a8812a477013c12c92311d2605b40c786171d8248ec73b92211d823a7c3b1824316f548ee12c816d009e063c3068ebb2392023411882910d7a3afa91cc01f046148de2978344a46b167c289484f918a213a919c6f305dd48c602581f7245f05b40c3522d82da014c30c818aa45723143f752298bfe00ec0c152278cf6025c11952258c2e3b0418b8e9ea4473b04910c30b1d3d487e3e2889f0ba148767208ebf0126486e33b82308d27165c2a885bc8d1f1a3c2ea8692a43305a402c827903311f8647387e0818b18a432a40c38186007c06252179cae3a7c1898e489a67137c26c84cd1a6548560b9813b027e0bba909c0570c420662908c0970b11483e30487108cbf197c5038649152d4836467885b9176216a905ce671d0a099473b5209949e191c52b4eb9a41209ec75f84331d71482673b84331ce9197e32586471421197632f85d30cb9481e0e381bb1cb112ee2d584e508de12da228c5ad0975110e22884430a85481633b86b6a40719e411852018ce61aca8ffc7590eae17c28f0d1e102ba47f60a1803088cf18840cd446188ce14ac23051fb87fa143430a841ca3f305b433ac619031d19ce33a86730b1147de09d813d006147d62ad8130a3e7223c8f8c8db10e947be46d888ea3db11d425e487182da05bc10847798b5e150c3bc85888f9b1f3443851eb8b5a108c23784e3096d47a62d584e70977108c25d51e7884616ac27384b6a3cb1d543c251e386d6284235dc7550dee0bba35cc67704690e0e35d85dd0d7104ce1168231027e19e433d8588825304cc297812887030e0c2c38380a3c304440a0815ca3bf1a9c35480c0a3bb0a7c0db51db8c1219528ecc14502ad475e1a583a923ab0b5c19551d38d8e1b048b151d1a3a2058c0af8ab4a3a32a2c0b08d28a39f04e40ab51cd9d7e3af43618e84a397022c0478588a39317a42ea91c7809e063a8e2c16904fe0dcc10d51c381ca0bb28e0c16502fd) (ReplayFast.packedGroup 6 0xa3c75f8e410c464a7e02c819ca53b09dc1b9821b0432172c004819ca537199434342d982e6003472b816505b208d4013809305e2390418d805903350b660068e5702ca098c14782d8a513093c119525b884e00c28e3c3fb09fe1022139ce85001a395c13981bb1cce06e4197817303a61c3675d862f036a01a403580211b12362c17685d70dea150c2ad865a84e73a14386832f25120dbc1398263253639dc92d91c7001a395c2ef86350c5e3afc75d85fb2539496e1b7806524b6390294dce850e1a4a24139829b1d7e47343648ebb2503181c934c1f324d109ce197817304e64a6c0d781b703e618d49408ebaa53b05cc0068e5702ca08e413586670436201c46287ef02fe00ec8e18e48a5370cbc948c17300420bb2139c36f065e05cc6c585df036e01a40328e4124b639dc1be818f1d5a057413981531461496e0068e5702ca09a411c80830432201c46287ef24b54a26386832f02e64a4494d85df251206da94dc173065e0baa948c70d065e05cc94d928925214a6e386832f02e6177c17552919d0a1c34197928b02e606d40f9929b1cee471e74f800d1cae08e41978173238e1fac46988032522020c72091dd1d7e3ab48e2c66723894a6e75d8e850e1a4a5e14d9280a523003472b922325194a2e0b982632516007c01381b70bbe0bc2945c26302e64a2c0db802100ca0bc472085e504d24a42945c2630bba18d411a8ebf04d639da386ce851cce1c341368eac8e1b3a1438688d30fd6496e74f91c7801a395c0b28245106e3b0437991c71d7a17fc0be817f242e00fc75a92258c2a143438b51c782e61bcc92d800d1cae05946c48d8b0c1e230c0bd817f242e18142fd91c31d6a3aec19983fd00a21434221841a9187183c0068e57006600fc01d8eb51c920ff428691c6906f0594301831502f91c367338e850e1a20dc40187f702e6003472b816506364a2c0ca861d0b96188c756800900b23afc72088ab043a39dc33b829d012608d41b78e9f07b20f443b786b49157003494c8e568e1b399c7428173001a395c38682e905da175c2f286f31d824a640068e570c060dbc0b288c31cee3a7c18a817d0fde231441988ab1d7a095c34548c390061fdc10d82190b9600240cc48ab86de3ab474f83d90ec60e8a386ce8502e6003472b8165004e006401780dd01d20394724803b244a4a5c17585d70bca1bb437b86f31d82180c18c81810fde1fc446288af11561f74461929b1d3e003472b83190c064a7475e87630e1a1a1a94ec00d1cae0c6401d8d891b1603dc27e84ff1d6a122420e529b801a395c11b8239046639da94bc00d1cae4a5c94cc2451d3d4a5e1b7800d1cae392401d81651d5a3a7c90b83d9252a05ea912c00d1cae0394724803b10061fdc7338e8502ca171c2e5819900120164720922506de3ab474f9217048a0f640c092958fde2314949c83307414a360b28239043148960138e8502e64a349128ebca51b1984332928d252308d473b5225801a395c0b28661251e39dc11c922504314a3e12b8232a51b19943318e77053a3afa945c00d1cae059418d832f1cce06ec0cb528980420ba292dc33101ce0bb292cc60b06da0cc41998125248b110c2a1862d0cb548ee2a98542a45b003472b85f30c0648b2918c62f001a395c0b2818302f617cc8fdc1b90cad1f0603581b48f7f01448fd418f82de003472b8e9f242e0bec18a8e8f1d820cbc07ac6f32385003607a8e85248a00340f48ebb031e1b549184149811202f20a3c149028e00c20c7c0f51d0a491400681e9031e3aea1afc66b0d15003692280f5001a07fc75d8e850daa3af412f924524b600320c7c6c91d7e1b5475e866b24f900360068e9306be03d49058e671cee05a492281b91d5a0c840cb87f90f8220140c7923b06e63a7a33ac60d0ce90b2e004821c801b3a4c73382cb248a063c73380f506be482c73b81690372003400481950ff21f0474f8805244648ea006d2450b963a4c1af80f5241639dc0b4925903720034742821d10061efc4118ead07ba0d6a0c7c04b01ea49140b682130c1a063a943c8e7118d4a1640387c524312db63338ebe86bf094c0b68b6d0c1a0d7a93fc6710d152db6942825324fe3a4c92c9245001a03d475d8213033e3ab45b6831d1d1e4924760873716f14a1612980f502da023411886710cee4732941c6f31d8149fe92281ff1d7603d4742927f25031b2475f527fa48a07fc75d80f51d0a19dc12986d51d7a49f6309868aa4bb19dc0b68093053a497293dcebd0ec60e9a92cc0f51d0a49dc30992591d7949e613181670642065c0ca862300b23afc14e8e40a4ef08dc33a5275819a3902939c3fd238f126420e449582da471a244c49509121622922c04b248949c64698810a4cf0dcc1d0470d8e1a11e4933418d82da18340c652459d3e4914760800d02da491c0c6860d0c263aec2308ebd0ec62bc4637864d192149be309926d82da0632935c8030f7e20c41d052698c5e195a933c4fd09fe107475a526587fa1072931c8af1185498603281b2a4bf024c35c524f8c5e3aea285c617031305b40c4400da49e1f1c927850b001a3b0474f9223062e39dc72491c90a1600341b7816d011a08ca927c50b001a094c73b92259d3e488e1b98eac915b039491947cb8f9622b2910c8d30fed142e0b6816702d205ac7338e771d1e48840f28e932446)) (q (ReplayFast.packedGroup 6 0x20140be85c70fbd14260068e57037a08dc284483782fa20dc0bd85ff1d82230c75e40f581ea3b0241ac8af1069477e07282e982e60ba23efc08304f2087210fc237049e39dc10f8e6701ee3a4c0068e57037a14260b2825d1d7a17fc74f830702fa1fac46987f710063ab4190929c843f03dc749800d1cae3a7c183825d1d7a17fc330824f1cee08dc0b285090306000c75683d706e649ac10f45099d3e08dc3f588d3100614243f788c510661fac469880301ee3a4c0068e571d3e0c1c12e8ebd0bba08dc0b9808101063904032829303660b2475683d7238a0dcc1d18ebf0ec2477c92945098cc2003472b81652446087a244c23701ee3a4c0068e5702ca060c0bd85fb037a3aec9188e668887165c28943a588861952173c165037a0a140cb4273801a395c1468e671d5a06f493c40f785ce0d9c07b418f81264aaa07bce9f05ce0cbc7338ead01ee0b8c1998331063609cc0b9800d1cae05946c48d8b074a392490b803b0a1239dc1be837f0912063c11b824b0fbe3af404692290ce208c4148828f1d7e3904311868d00b2181c0ce8ebb0fee070416cc8d30fd606020c7c5091cee003490b8e9f06de395c0b2818f0fd61fbc46988c50fee20cc16c8ec124b21f7c5ab829125414966128927a85b3003472b81651b12362c16c8ebb038218840cb824f0fbd12260068e571b12362c30185fb0911063e0068e571c9200ec90b81651b12362c0c74509801a395c724803b242e3a7c0b28d891b1608fc95d88d30fd6063e0c1818f0c06122675d82d91d810e9613983a504ba0e9474f80f7001a395c6c48d8b0a123ad42448e77047e362c6c4827301ee0e942848eb5091239dc0b982e7065e399c75687df1d3e0c6c1b7800d1cae059495d88d30fd64aa40c78ebb040a4962954c00d1cae05940018219100a126446a883925511226308837d06fe19c424486908a130e9474f82e7065e399c75680f705c60c6c0068e5702ca100c302803f256e39dc11f85090fd6234c95dc7f710064a72284ce9f001a395c0b2818302fe063c18a81b91d763b043038508a573003472b823f02ca471410c8ebf01060a5c72052b7874a03dc6c48d8b06fa0dfc914804925650e961d28ebca56b172c0ce43a59d3e003472b824b05ce0cbc7338ead01ee0cc418d836f04e605cc0b283a5118a201c95a824f1cee09dc92545098e2e195c32e85090c5a117a1d2c2e7065e399c07b82e3066209cc0b987fb1d3e003472b824b1d5a0c6c1b781651b164ad41278e77253a200c4698831027e0e1c3aa83db07420e9418a87611d823b0c3dc86930e294ad60068e5704963ab43ef92b51d5a362c2d091d907b6287c0b08ba7024a16f295ac049001a395c1258ead06de0594954883d115e20249258e772567023405152a98092028c0448e4107b649160a983ce85b3182416c42e7801a395c9228ebd05ce0e9e1258e9e85cf491475e800d1cae0b9c9588ec10c0603dc1b781651d3e4aa43b183a7248a3af413992b3049e39dc33282e725623b0474f87632552003472b860301ee0dbc0b28003043e201c40188c511a61fbc418817d074606e41ea836ca567491475e82e725623b0474f92a90ec62dea957d2410fd5491607b92af027e4912958c1730de60bb2957c2e7255b05cc37b82eca48b36246c59229248921464458850a5570a3c118524584e6097492252a982e6003472b831525060bb2953c6070d11497e91087ea831f003472b85fb02ca063a1d3c1830fde231441983a6831f060c0bf818f24594916173817305da48ce2eb85e50d210b9e013801901d20b9c74f823701ee003472b8d891b1608fc1258e771d7a0dfc0519229891a126c2c442e7801a039472480f705ce037490b92291d7a48cc20e8ec0a467003472b803b02ca180c954522981ca003490b8e4901ba003472b816524521fc445787dd007603c2916c1c11ccd1076307871285b3081491640f7a54e05cc0068e5702ca4aac18d832f1d5a399c07b82d9083a3aec2fd8621038205fc3f588d30fee066c0cb805904c609dc1428e411cee497c75f441da5560ccc198827302e636246c58205083a3b0437992330c120394916c7170b3e15549228510883b03dc0068e57062a3a7a16cc173001a395c01d8e4901ca48cc74f83151d8103de955832f1cce3ab4199833106364a9c1398173001a395c0b28d891b1603dc17792330bae17ac37b8ec10c060b640c1817d006600fc01d81c11d6a392475d8443029a052c20c82e58916162216cc5e5001a395c0b287eb11a61fdc16c8ebb0c420704233819700b2098c13b8e411cee024c11a42d98bbe175c102865681ef4aac1978e671d5a0ccc198831b254e09cc0068e5702ca006401780dd01ca0b94724803b083a3b0416c871909fa03dc3ee88af0fe248b40c142d9801a395c0b285d50be618240c18ebb0fd618840e088d30fee0b6220ec00d1cae00ec0b981650c06060c3f587f111a622bc3fb87dd01ee13f427f8eb5083a17543058ebb0c42070416cc2d9032e09dc73b441d801a395c0b28d891b16107420d84431d7618840e0819701421f7a955d2a702e6003472b816505d60ba437980dd01ca3b04724860300760c64954c1830fe222bc3ee80f0a54f09cc0b9800d1cae4a8c73b823f1d3d4a8e74f800d1cae092c95152a5847e092c73b92a39d7a02343389288a543) (ReplayFast.packedGroup 6 0x59416c8e670b9603d47478ead064e199c73b828f1c8201640ce87f911aa204c2e782ca85b30a3414a8b6d1ced001e75680f51d1e001c30e82d9064e0c747338e93052a07ac75f861f1d761c36304865685b31874756826301ea3a3c0068e5702ca0b6475f8291052a0a5c73b8e671c820ddc310805901063aec1108609100e23143fd91fb03290b662e68ead04c603d4747800d1cae05943118e67051a0a4c73b8e4106ee020c1108807118a2054165c46705b9001e756826301ea3a3c0068e5702ca0b2c75e83391d7e001c451883f1002203416c8e77051e0a347208e6700b20c9c0ce43399d5a098c07a8e8f001a395c0b28291052a0a5c73b8e671c820b641938059100e1f140ce400785963af4756826301ea3a3c0068e57000e23543f6880510260b6473b8339074f0dc474f4339801a395c1d380f51d1e3ab41468e67064e003472b833908cf0bec74f433982ca0b6c002818285b305941bb82412495001e3fc8ead001a395c0038ebb0c120b6474982e72462399a16cc609040a195c139c5df0e25001e0068e5702ca3a7c1398007007e00ec2e88eb51c921bb491242739d5a03d4747800d1cae059417d8273047e39dc147828d1c82399c02c83270382119c92f81808597230c756826301ea3a3c0068e5702ca3a7c1b882fb04e608fc73b828f051a39047338059064e06743fb87fb11a623143f5883b046e060438681b905a509ce07a8e8f001a395c17d8ead06e2098c0b281830fd6234c3fb880304360ce473b8e67051e0c9c94f8e40843f179438940f7833a002411040f59d5a20e413182d91cce087c45688ab04e61fac46988030fee03dc749800d1cae03d474281cf02ca0c8493c8197032a39dc2e582ca907303dc749800d1cae03d474281cf05b2082c41c920b043e22b456942d99d5a03dc749800d1cae03d474281cf043e362c18d928b115622b40b991c515a6085416c9274915703d44558e84a38b03d410f88ad04e61fac4698803239a39dc91c8e41053e471291cc0f5019a3a128e6c21f01ea05cc8e64d8b81ea087c0b98d8b247239dc8e6c29b239a4916338808d251d48e66c580f51d0a087c456800d1cae08e413987eb11a6200c8e2829f24e94716742800d1cae08e475f91c51d3d362e07a8e85107239dc07b8e9307ba003472b8239039e087c45682731b131fb446a882506b520e6046821f01ea05cc35c82350ce2473210fc0f71d26003472b80f51d0a0dbc75683dd1d3e0c1c1229295043d0b9e190862305cd0b66317926a84e703dc749800d1cae03d474281cf24b1087e07b8e93001a395c07a8e85039e0c1c4184095812a162207ac83901ea003472b8d891b1604fc74f824b047e3af473b837f245203d410f80f71d2605cc0068e5702ca023474f80a3060e092c019804d1d7a3ad4338860504620a341398e670fee06f416c40f581ee3a4c0068e57247203d2386c3d524890ce6131828d257239da07ac83901ea494c1ea836f1d5a087c07b8e9302e6003472b8d8b027e3a7c1d08833118a1fbc92c81bd03ae399c75d8339106e39040ae8153143103d692988390e1a06e41ea836f01ea49643f788c525263a7a07ac0f71d2605cc00680f51cad1c3610f870d01ee3a4c0b9800d1cae03d4560470d81ee3a4c0b9800d1cae06f40eb870d1ccd49664188e9e81eb0c3418780f51c91494e0068e571d5a087c07b8e9307be2dc491cc3071d3d485e31a8677247206da8f0c5e50d1520e64568ead02e63a7c92c91e1107239dc933821f01ee3a4c0b9800d1cae06f40eb8e671d7618bc90b483982e6496407b8e9307ae087c0068e5702ca0dcc56281bd03ae399c75d88371c8209f40418219100a235441c925306364912929cac516fe0d4c5cc51e1a4a605cc74f925901ee3a4c75683d7115a087c0dc82c710621fac3f688d311aa1fdc401882506b6478418d83211cee399c1b991c516b63afc13e86351c8249ae03281b6a4a705cc74f925901ee3a4c75683d7115a087c5c783731cee494c0dc926790621fac3f688d311aa1fdc41291e0a4a703dc74983d7043e05cc92c8b8f06e639dc0068e57158e494c0de822f1cce177490b5259801a4a9472b525387ae003472b8ac7171e06f41b98e67051a39da927c607246318bc911c1ef0cad208e0b28823104e234c45787f70fe2065c0ca85c50002060290bc28d045a007c0d951e1915a3ab410f80f71d2605cc6c58273045a08bc00f8017004e00ac04985e50cee0bc47208ebf0636043c144835b23c22d6c1d68a16915b03dc749800d1cae0c341878e491d8214260b988ac8913199c14080830439087e2848e67043e01941498489049e39dc11b80f71d26003472b8e9f060e20c43f788c510663ab41eb9266906f0a4c31781ef24c1122607b8e9302e6003472b81b903ae493c0d9421f849e39dc720821f04fa3ab210fc24f1cee020c07b8e93001a395c74f8307043e1222418c00d1cae059441b4489846e003472b81651d5a0dcc10c8807118a1fbc0be85ff04ba3af210fc0f71d26003472b8e9f060e1424733821f049e39dc11b817302ca075c75d862f1d5a0f5c1b98219100e200c46288d30fde20c424483a3007e097475a8ebd07fa182c3b192830be114261278e7701ee142474945c780b209e40b285c7033217142e5817d255e1f7a2e3c1650fee1fe446988d50fd6))) (q (q (ReplayFast.packedGroup 6 0x22de37588cb119a22da074c5af01d14ade0f08e5ca56b04a4095810f06d94abe29f812aa557137c86552a98e861a7c94fd29f119d21ee44b887aa4f316ac93c47d990921f62033c067018121a64738868a54b169c38f92a4907705c441d5275879249d2952c6a10dd21ddc951c83911654a86326854f00e21084264843ca53f1ba445cc8bb11714a762d782e0a52f16c4170527583260cb2407c8ed1176203a568c73f11b32b4446c4843900a210a933d2990e7d47ee23785889c83164c43a4ad191b6232219fc28d067b0cf42a0833e90eb1d2438f84f30a921c0c43a4acf8e9a1c14566c3950ed12b2e8fd873a959303fc087855502592b1e2b9857507092b1627987030a091fde2d887f693f712cc061489f8aea15b444f4817a52e49d44fd85a9102e2b340878ac5159616ac2ac85bf0f16499c56383670f6604b45678ad101da03fc720871f0e922b2427985490b2621d6282887510f6236c44b88c911d2238439d87710d7a1d9294cd1f111914a5e93a89fb0b36058456552758b62205c934c117239d2b0e383873e95830cac40dc37b103620ae46d882a903b1d2440a4817958a2b2c2cd85ab158649644fd8107159e49d49348acd0ab216fc3d98ad10e920f2c40a88eb119a20745608816a52b01040514817958a2b2c93485ab0b3615642df87b315a249644fd8ac324ea2b3c3a4881511ca239c4398e41159a053c40b80ed159213cc2a485930a094a4e943832a9033239c40c4ac5a4b205844fd4ac1827e2b04562528f82163afa946c59f102d1aa6354927ea5171cfc943d28710312b068ea8ac0a50720e4463487d91ce21f4292527f8e4e1cac2f852758f1649d4565927b8b56166c93cc5590b7d49d656687a1159d48d627a9234908f2124423526b81da053a934cac724cf49640af89faa4b316c408591ce9c832b3437c87031c81494e476886f917621ba8eac721069e475291fc54f0c8e1d0a171d1ff05c522ae2d383cd115548e609c88a2a463152c26d85b4902713e42c442e3870a0e1c1718812a44b18bc32c4e41959213d4720521ba39600c2905c0af006147ee28f843c888713d422147e990921fa27dbc3151f6d47be19591d9919a20728e6c67f23794716473881906553b062d787830b0e055a75fc5af239d3ad63a987510be13a4e14090b89d1f16bc3aa87889ccf107c2a1451389ea144a724c6070d15143e27a850e912b225c44a4e4181fe144a6c5c4270a853626303865896db1a5437448c38d521ab42f848ad8e9a0e443b448ab8d421dd2451c5b1113f045c0ab48778b36053a410c84910410e9e1cd83a68fcf1f9c43a483b8ce208c241cc8e711c920c62d38725076a1dca40bc0ff029d20562d3872507961dca409c22b0be1204607e80fb006120262118464900b236c46c480390ee1da446688dc900310fc43a88db10ad1fee46688768fef045c8ec47ef8b4e1d243c983a70ee623643f3c8db11d11f06085812c8d2747bc46c4639821e04b22b4c5690ed1173e44b87e68b93225444b88d088cf043c3968340874f1e4c19cc7490ed10b8608591d885bf16ac34942d98286055a0bfc03f02fd0b2e2a9859f0a2105e6046829b243503d631c86370a8503a63aa872d0f05003e0b786390f81001e2f285e901d20bba002c00d1cae00147429299000e0014742826301ea3a3c0068e5702ca0b2c0bc8e6705b23aec0e992590fd6234c401881106720b84007928d05bd0ce616580051d0a003472b82d91d76074c92c87eb11a6200c0bc8e67000e098c0b285cf04364a5c73b42d98596003472b816506720b642f9860b030600fc75a42d9859605e473382d924d23a4a19cc2cb1d5a00147428e9f07b2001c94a42df9cee0a6493a42d99d5a00147428e9f07b20b2c07a8e8f001a395c18e81cf1b1220c2165c0f51d1e00342338e5682f30014742800d1cae06ec07a8e8f1d5a0c9c003826302ca49643f588d30fee20440ca800b05b503de31780118c0e195a003cead01ea0e9c74740059d5a098c07a8e8f001a395c0b280071d820c0c30186ef00220dbc1bb8e7702e20a3c14682911c82399c75f8059064e188c0ce87f70ff2234c46a87eb10260b7c00292a30305004607a8e8f000e3b04377800d1cae180c181826302ca05e473b80f71cce0a5414982d91d7e39040418221100e23143f78815113e0b84002801103061744120861f1d7a493c75d40f782f239dc07a8e8f000e3b04377800d1cae0c0c756826302ca0c9c16e8817115e1ff440482cb1c820a5c75f86670c4603da165c08300b24ad4110417981ea3a3c0038ec10dde003472b83031d5a098c0b2828f051a0a447208e671d7e0c9c02c862305ba48fc0ce4007801a395c16580070be617fc75e817904a249fa0bcc2cb000e3ab413180f51d1e003472b8e7706ee0ce472082931cce17241938807118a05e22e4cead01ea3a3c1bb826325723a7a0bcc5c90b8a05943fd8815032e05e416e43398672003472b82cb000e17ec75d85ff1d7a029492782aa86730b2c00385c51d5a098c07a8e8f001a395c0b28291052a0a5c73b8e671c820ddc19380590106067490e822085973ab413180f51d1e003472b81650cc2172c16c8e67064e0b2c75f8291052e0ce473b8e411d7a0ddc02c80830c1e06743fc88d5100a086430ec2370d150b2e07a8e8f1d5a0e9c131800d1cae) (ReplayFast.packedGroup 6 0x2e945b8870902a223445d0849f0e2a1a3c054867f1e6602240518015017d231623584bf015219fc25288c509052ea643388ee971f4a6439d48838e9a220a5c0c88b10b214943a1843d020a0d249aa48d1943e48345d28bab174e15642cc85bd09ca2e8c054859325962e7c21085a50a8e12fc279921316e221cc3fd870910d24cb446e84a9094a2eb42b387690eca2ea41ca86bd171e23443aa92c1170148365d28bab174e4b2c5cf85590b3216f42728ba3084216942a384bf09e62dc43848a1f174e15645d4864711a22e04087812b025a01bc906934291a30d3c083872125b221fe43f88d0a6c3041c40e87250a4a23aa9afc70522e9476e304827323b54d761bd882f905e238a9adc6f10e254d66086807ea6af0d3c39f535580de04c29a9c42309694d460878130a69f01d4086812aa61f19241ab874488ff19fc987847ea69b0a74902534b80fa04a29a4c52d0a8204aa9a3c04d082d02d630a841a815f02bc05a80308b6b01942da4ba7974e058450fd259143d4d162d091f7029d4d0e1a487450e7e1934390881706d22e029a0c4a901921ba2952c72525492db605280c916da12f2979c85911164bca99fc46f09794cf630c9264a677042c0ad53398ade053a99bc54102614cd60858130a667159c2415331821a4b8a997c5330b114cb641c88690e921a7c3b8851f0951484e0769212a657100c37c850ea65314f425e520da41a10f2400c4050b2220042815327a4ce1412992c6950ee14c8e2978156a643144498fc04d08314c7637b91c2a6374b3c3b253198946494c3b840b7816e056a98bc08901454c562a08156a627166c2ab85bca623120c987c5670ec94c363848504a6171cb43c453058f3e1d2438f9304a6131d543c14d8b80c6362a983c6a10ee9148e291873ea60b1a7c3b85303893a013420d53018ace1dc297fd1cb01454bf63a4871f0ee14bee1bf8588a5f305140ae52f7813600c297ac047082d4bce381864715954bc6307868aa5df11c42c441198a7e12da089c11902254bb6202850325d711fc974c86510f14b9e40c91d48f9b1f3445e52d5822200c2966c71f254b1d243b952898cfe1b9a93ac6150831493694c85008e3711bc25a47158e36175c38a524b8b3616f290bc5fb238147ce2c587a10e06168c8f98504a4274b3428252078c6a06da8fcc6730d6d477630584189c83067c1a241a383464932473c73b0a3e10ea46dc46b0945235635083c90eed22ae3a488aa91a7010c0238510919b0464465c0610a85044e0898030918b21a442f48bb8f2a4a9243ac79510e904ce0b8813291631c9493a48af8f2a3902454c04b23f1228618b92d482ff18140bf489d82e24a223efc1670fbd226e0b8921690970714903416b82d6212a44bc1cd242521260b4924a832b059c0ca45b582de477216ec16b05b90b6e0b582da8333059c0cc419d82ce06720cbc167032d08760b4821c843305a410c421b82d2086a110c1690441101e1fd840688130fec204440b87f6102a0bec16502f9060e0b28182894b1694252450589e61412280c4f30a01168e2d185b48ee7169c3b941558b5205523bac5a70ee91dc62d387708953169425444a38b4a128a253c5a5094d06060b2818082f705940bd482f909220ba43fc89710fd217644b885c80272314009488591aa2212426c8d510991fb646a87ec90cb22ec4324525919a1492445c8cd1195220646d888090c3236c430488391ce220a41fc83f1161222641f88a890a720fc42947d791161f5a3e8c88b0fa120f6457883c904f22bc41347dd915e1f722e8c8d311361742443c8a10ba1221644e85d08ad722242b54883910a15aa440c8870ad51496440852490ff220c29247c390fe1492009c7c3002548c6310819b82ce066a198c5a32461039e37980e706620bb2972c10b02ad1dde2d3877685b316c416c42cb89ea0b2a244c1690911063e0b8818ea4c305bc930417982e205e2901c171240547962d791e4a3db16b48f646bb82e61aea35cc1710d71106e1fe841a81d713ec075418b82da062a0dac16f036906de0b781b6845b05c411645c18b5617022dec5ab0b7916ee2d585ba836705bc0d941b182de06c20d7c16f035d145e27a85168a2313d4288451589ea145223bc40108ed105e1fe841688330ff420c44b78b5a12da2e1c5ab0b8510b61ff842c846b05c411a422f82e208ba119c171046508c60b88230897316b425c44b58b5a12d225ec5ad09791e262d787888f0316bc3c047858b5e1e1272bc00d1cad0bbe0b982ee85e305cc17842ed82e60bb2175c17305d5470e0b991c282b716c40ad41578b62055a3c1c5af0f051e1e2d78786a597155c965524582e2491241bc16f106d489e0b89226a5c700c4408810902554b862cd85bf8b56155c2df52d98e8a4b645d5415d8b6205728e7c5b1239d4b7e2b9814e884b10942a141598b62056296ed2830e7d49a62d79268a5b7177c32b52d98e0a2dc296bc5ad0846150a96ac31106323ee23f1c82b0fc54b2e2d592caa5a70afc37452d191c2219e44b8866a59f21ec47046598c1a1962966c70916e14b2e2cc84e90b794b262cc92c789ca1272170c5ab05c121664668858a58b1d0c46388e591ce169c4728772a5871d3c2d383bf0e4a1dca960c72d257f16bc34a8788a57b0d4c39087428a0713cc28152bb8b5616fa95cc4210879)) (q (ReplayFast.packedGroup 6 0xf1c580547b879a0f245005369a6d20d8a385d25f050d1bbe30186ef0e1551e61dc83b5075e2972a3bc05728cd51d631a81b2a8e71bbc16e54718642065aa37c057033551b63d787a31af551ae333821c850f0164143946698130ef4604546995ae2b7c1e289fca8cf188c0cc53af8b5e16c49d7546580ca0d12a31c0590c420662a30c05d017d517e31a9260a8bb0c241868fd2a8b73f641879188a8b300dc8e049c3853a08c24e0c9c3138200c2a2bc71f0f2a1dc2a2ac55902593e6e18682f71f35514e3358688a59b1e34966520d88a6182c023841a81c7151c906409181c6024401854518a96163c2d153078e9e4c1a11ac08d0469513e3248647164d513616286b4a8970a44118502181fe144274ace951f7e3e040e48e589d2b3a540de81d51cd13a5674a81bf2041512645c8892a84f10bc32a4ae78c8e2b9a730ce6103a6071c0ef8e4a9cc3509c0ec81c11cc1509ea138e4ea88f511c83a8fcd047242d2a23d447047609147c954479f4a08fc82b54458cee4d8aa21c3bb032640d2a20c02705d950fe0e0817ca87b153426a9434a87707040e38f9c936f27a432389b6a87350e4a1d8fdb04923f22a1dc245048e451aa1ccf9f2182092c85754378382071c7cf54358f564e1aa19c29b036150c6621864915c150be62883bd14ad50b61de83bb146150ae33b822ea85301e403a8030a84f07347bb542583f248ba9f0ca5727c229aaa11cc8b19f60b5c667542182c229ea7a8cf5128423ed41888f3aa8430c3c1868f549ea343c47a883191f5d062630981888b6b18d42da541f8b2e154495d462b8c561cc2a0ec58d0b45506e2ed85ed0e254c8e2ec85eb0e25083e0b7816d041d14562ba93230a29506652b87211491505e2ea86b6a82b06dc39586350f11504e2cf850ea823158c63cc0a909492dce63c86810cfe2dca63ccc790d062deaa07c17302e20e044ab44a38ace128aa06c403087d4fee0ad85850a7e12f25d4c46b0d3e120c5d48770a41704449fd91cf0272056408181152415502e38986150a2150262b98575070d501e3c68749280b1cfc9418770a807177432a54018092013428853ff872e323298ec387263a0e028fec11102b6056408a91fca7fb49fc3c353fb8b3e473c08881390a5e04540ac851101120134018539b80964e6a9fcc3bd189d4fde3a68768a7eb022406053f39d6a1aa63c186a90f094fc62eb82eaa7df1d3c47253ed8b0612729f5c14507094fa6297853f08c54f9e92f8198a6eb179438b50f5872643d2410d2c310424dd29f2c72126e11f8e3f1837a822305040888156a7c70bfc19553e185ae29ea9efcb71080d427e11c909e903704dc1ca874d1035207e1de810723aa04dc40f85cf02a93ace86180d31d654f763c583f4a7b71cfc46c876ca7b304e40a753d7896613b29eac46b094d4f4e1768384a7a3160c3c252d5822a4b5240dc2d7077a206c8ea4ec18f663b029b7c72126dd4c56164868e9d834c5495d852d0a5e3b0243fc87f0e854c562ba8573262a1e0a9e7c64718e14f363a6867f0ed54f2e05d8158a3ab041c8ea53c985ae0ef41ca90f2a78f04ec0a753c5827e053a906c591080a48329e1c6470e8947561de91d4a7831e842c79370a77f1c849bb53bd8ea61e229ddc6850ed54ee6390871f19b14dc63829370a76f1c143818c82a76b08e4123824520ed4ece11f8241216d4ec602786170e1d4ebe9d593ada75a0f341e18a5ca75b28cc1e28bf8a7574e9c1df83cb14694ea632388baa74f0f1c1dd83c914fd4e960289264a6df1e549b753a38b2214129d0c455088a150a316c62d0c56150a9cfc58b0a094e762688800a5d3164424192e90a0905a60b4823902fd443e11f824520bd3ede887939d1f6e43f29cec2ff06063f52887cffb221e45d2472c8e50b454e6e309825f0e1d323e3d58795191d4e666658ab1079635d29cbcd7d07962aea9cac54927271c1c2c89326a72315242c887070e424c9a281c4050a054e3e2c985951aa54e3616482c724054e2e38292dd8e924b743b95389912a168a9c3c73f0b92168a9c2c71f0e42334a9c1c703264d4e0637991c2a6ff0e149018380a6fb095c41d510f85f6443a9bdc223070d4de611385f09043208447853778a921c0c2c99326a6eb0efc8ea52df8b0e4b7a9b9cc430e0631129b8cad1159d47be39291ef11d54dbe96e92c2a6db01f41b4810f23e9484e09f92128823104408182caa6ab4d5422e48e591ca22329b5c7030e7d4bb62a392eca6d321344125367856a1a843745365812600c293ec67124f94d8e0468230a6ab011c932534388021622990c70915994c1e1e1930697431eac5d052d98e3e1cfa566c74d15994b0635882a8910f221c4288406a4271d541c24bad8e921c7c3b2873b0d7a1dc25d5c2950d6d2e9e2d08588974b3ad43c14ba38f3e2f6a5d0c7a517bd2e7e0c18b7190a61fd2289cba70a2623163c5927a8d4f1aac35385f08a27231407f85128163050c058815c8a272e9c4628b710b2e156428885130c2a13d42d593210822028c9ad91ca96e32e9c4628a1f8b2e156416f848f0a2123164628a1e91a3235c3b248c597562e944688ba10b222e9c2ac859b0b7a2dc428c8547173e139c4628ba296e32e9c2ac859b0b7a12fc5d58ba516e21c244688ba10b222eb45d184e7173e101433f920d8a024ba42424bad9756) (q (ReplayFast.packedGroup 6 0x3906396810f06d23902a65c0b323d923f647e88ff0061532648d891d0061531e08680770255531649594c10c2a500420c54c38452088c05150218a9e164420287072041530607f9234a6eb17549ba54bf8e5a1c9c17654bda4d64ddaa5dc55709ce16f2933c595080a499aa5cc52b0b79140e2c8850281c304540708030a8bb0ea41d78a6ea80f1c7ca0353cd8b2a4f329cec54727394cb63c7932c9003151c40041ab82de06aa46ac72511a950fe2fd943ea7670c44a2e53ad84724eca9d5d3ad0ede4eaa455c78f11554e9e3cc93a6a637162c98d450d8c2a1432418c749106152be3148010a86718d4a19544b8cee512aa12c045284905fe0b2817e91370a6c44d54a98b4e22ba6f4c5511bd14e9e3a783af0ee54e261b3810f28a94b3e34f84a30ee91dce38f8772a5930cc426d8893258f22e4375523b89ea48ea933c7032043499c2804ad18e3e2b4419c4f3587fa17ac2ec859f295d3c9e79387a90f42269a793c9a90f5e27d2734c391279934ce84690cd0476456a4b6c96d1a660c2c18a8fc09a6744648b6830f1f9d25b689c8ff5060e45b24b0cd3312c21c0c4b64d338e0e1c144f048038e12200a4e7d2cf0a0927069c488e0936b15142c987030f42200e40185049363165498849358cfe1a0449a4933a64621d44d894a912660ff449585eb1cd200bc0b089dd136a27a4381918b1382156c267897d077a264409f875527a527062f085d9137b19544db91b093634c8c43a893307fa24ac2f385ef0bd617842ec90f91cd21dbc0b089dd136a26c43da91bc936b1a0433f89390142271a4d8c70912c925de2f585d90e3124ee47488050ec924ce0b089ec9257167c81048758bd6176438988751cd2179c2f0859b126624ec495867f0b7e1ecc35987b30056054401280bf136225dc4eb89f7015226d24d8cf3302a6462a49dc02b02a2009443a80bf07fa143c2f385e113ea27844ec80a924f61ecc4fc86b30d3e26c479a493390ea24cc4e692cb137a1ecc93d49338b3600ac0a8802510ea02fc2f385e1127625dc49992cb0b7e26fc3d980a9139e1acc34f8f34927700ac0a88025017e39a42f385e11392275c05480a1127649ec34087b313ee1acc4dac69f1e6124ce2ec85e10caa00ac0a8802510ea02fc7348977136a028449980a9136624dc3238681236124ce7998f2f0d02191c49949b58056054401280bf09d634cc4df80a91e4d21d673485e10bb226d432a898b13822734a5c897710e927062ec85e1136a19541fe850f125627d44dd89e10c8e10148cb89b18e0e25b24c5c3fd08024b2243ac79f07fa143c00e802f005600942d4859b258e27044d885930a92191c8dc91970f664e9c38f88750e7603b446393c51072262c1e292cca58f0ff420092c6a9730ff420092c9139124ae1fe850f1cd219fc49589b913be10148cc870912d124ae4bb892a936b155c273924a92ef0ff428787030e0a2582495c5d90bc219543cf867f0b2a11e41fe850f1cd216a48de91b123321ecc3238649274e26d4495874901da0dac3b2945511ae043c41c881d12ed52de1b5859785920fba287c5510b2e143aa5ac3fd0bd617642a88597295d52ce38191b8a9630ff42f585d90aaa52be389850e937b17842f386b30056054401280bf0bb219544de54ad8eb61622734c5d90bce1a2c0508688937b27d44fc89d91376191c73449b5936a26f445789b8a9571c0c94454a982c227c28cfd19d21961b0c8cf54a78e0e3d44a21d45d05fa4472a1ecf511eb20bd47a050118c92510a7c0c6b509793cb60fc818a9cd31a7c0548f2c9cc31634a1e484b9cc240444258f8103a239a2a52c3fd07fe52762ad8462a1df4fa48fa509fa13e3ec2267c5af09ee0ffc262c72d21dd130626284c1099e26ca262c9bf098a26c2810c555204140467308e871f4a06fc808511b83f6490a87cd49d0f4a17c49d789f4a1df043c2a14fb39f6643bc7e182fb223543be17a82f31fa13ece7d990ef060e43e2a51c70f059249b2a4ec5f113d24ebe3d5879f13d94e9e4e789bd080a279244ec08d11394c6e2a285a2a513164c98d8504a3e713649444de98b2e1442286c50d083520c63c988308edb0aec6e847678ece157c3b64dd18d021b9a6e4c54d23e5270e04986771385369e20d849c9b470f2c1e28b7e9b3f368c6d38dd1048a367a6d3c23b1b4d368e6f48da3047e3722939d3a717c5382e00a801f014536d6a4e8db5048a092c6fc4db59b4609246da4deb809a18449394da99b52382c1228dea9c1f383c6d653a78d3e2f325ffc5af0b624ebc5ff94a3274e0f0465254a38b5e16c45ff93a7275e29baa50c0ab155536ee71a8e21049636ea9bec08d26f9361e0b981710711225e0b388969b0336046c34e0f9be20914707549f82e208cc2f380309b4f08e46d3549d9c2637a41238da6a937023411654998c5e06c2a48c60d040201140c54db183ea52426c7c20705a51eee2d785ab0f7536066c08d8f03a236c26c0c1d31b01525e22c807e835717840d580309b0f368c6c381d91be9525631781b4a927026401854918c5e523e02f81b4a91b199410e4d8183be3602a45cd2b02c22a32a44c69f1845521e31a81b0981301940d74bff8b5e16c49d78a4718122ffaa42c78d185537066d38de903763702a41c04300fd520602f81b2a8ff017c0d7547d8c5e06caa3dd47b142a) (ReplayFast.packedGroup 6 0x571c4b6824d2392063a128c2510d1d2d0e33f87b5267a165423c8b42a5270bf49494cf399e6206c6634b43a76e1c541f78b431906313c3a694ab01da54b4aae8c41077a462a5a1c3ef276e1c54ae380ed2a720b2416295c9168630941ab9124ab9315249448ac50e9a47c458588c9261d309667983c1184954e6347953922d9571e094955d12da571612c9424ab87017405e556d87de04a4ab69570ab270d1419e872905dd4cf623c952a96db03fc495836b025201f402394f091030dacac945cf880a134432385490b5204dc3a7877311d223ac47688ef1102216445c85cf08d210ec21f841f0a422db40aa48bb9a8230a432388ba967f2d549e18b3e80a7014c99e4d659aea4f0c6b2456b81da4f12292c5250ad54b1638f874f078a4b12ae0c5d50bba195aadfc6830dd556f622c865cab77191c8c355b98baa175c3ad55b781ca0bbaadac68329f22f6aad9c42b0a85569632395a4835f06bc0d8806901e956c631593a0ab5f45b486f82451fe949d62a8844324ea37a2785d12102a63c2a9e1c0a9278556b622788d3083156ae30a931e91770f3445d55a9884e48ea797c2451fed12168c481531e5d1206240855d0909569e1899572aa5f1ecca9792baab4b0ad445d55a3878a0f2c64e55a18c922c92ac3c5d70eb6561a573c64915cd477622691dcab3f1aec2c446198c321252acec2c707dd2b162a48ac4ab37181cac68010ab3304fcacbc755070d4c561b583f9262a46f2acac0d31d9d185e0a585888713185c129935b0711564e16483f8ab2301bc565c54f0c8e1344565558f807e181420488510fe605fc1cf8180ab1b1774344558b858a0fbaac4c7632365561e2cd85ab25fd087e2ea821eab0b556420e55838de21d6c2ea935aa5334a6498755818cba3dbc8b691b11fea19241898ae6aabf1d24aaf557f8f660fcaabec25f0d1d55ee390871f160155e63a68749162155de7f581d51d893c36786805d2aeb44cc7e081d91d2d3c3689181531e1955ce15f8aecaae350249e2556fa76e48bc7b7916d21be5546aa88ff4aadb0104ab5c24f256555a630a804d24c9559eaac953eaacb1c0c38a91bcaac70bf41b88c4eaac31cb43c348d18e9a220c46850ada15a44f43649136aabf24ec966555d84ba1a3aaadc5af244e02342c48753046555662eb85e50d11555e64f8b8715f60e5c15b90b6aaab153c9ed5553959e191ca8a48838b52220a69fc5490a9e34faaa8c24506262ddaaa7c81b16155536338822eaa97184c38754ffa9fe1cfaaa4c5952a3d551e342839f0ecd551630b926caa871c7c9c55539872a54e2aa0cc4f07822fc2a9fc60f0e2154f683d905f048a3e62a9dc42b097954e61cf8b96a817167c91ad40b246933ae3268591080a33aaa9bc0b9006154d62b88585029d54ce13080a2aa3f1c14a8f8accaa631c0c3828c3ea7771d349dd52378a5a48da9ddc39727750566342848281c304e48e7815901120382472c74911c954be2969308aa5b1cb40878367025204b42ad9528aa5703fca9553578e424d5aa95c92b0b3e1554a6094b1251a013430a94f10e26531c2f691f6aa5301041f783452a4f07b4a92c05f00fd11ee40291f10b2a1524381850108f62202a91c381065e0a8aa90c4b9097a108c27853bda8a64ef4344551f91ae0f1441c92cc88f711ec3b2551d900a21842ca868526214a2e1a7928aaa371be4a8cc5552981545e469812aaa2b236428d55138e064932a88cbef299e2fa2a87c707249951e61d983ad19495176a3c945d14fd54361cd87050ed1210e1f588430ecd542e35193d50f9a1b9aa84c4d90d464f543e691f2a7ab1a8c9ea4017802a005c05e55078aae139c4044743916e1d0a999c55f26655416382867f0ecd540e1c68391071e2deaa80c71f0b2a1d24382867f0e7653fe46c8764a9fb05c40468030a0b33e9c9d69058a9f742648b6823f1fe953e63aa8ef2903f2a346908cb318c6339c054881ea2034404382870318b9440663187071a4d3bce09f937a9dc33c54770823f1de5418e831908322020dd48a35063a9f241dc1b89062a9f30ddc1b990f6a9ef02a454354f587fe13dc2a1420f8bb6178c32a820e99d7152467554f3852a1e227b2d0ff1eca0c148c454f19256155493a94c0a66314bc99854ef8a4e14d409540eb821203aaa76d0b11f42092c86454eb8a4e14d409654e9835606d2a73c5db0bc64e9432b93e8a55f16048fb85430bc610b21a1c17302de0d0a853c52b255d0f9e1f390a6a15342bc74d81df22890f9e1f183df07ce42ba853d0a721520f9488850a787c20f6c85354e5884e01b2a2ec3ad28b91196232845f0c164992a71c59f0aaa5312a70c05d29bf010403f54dd92ca258c40854db8f7a4c22a6cc55b025604b403e836ca9af04ec0b982f10bd647daa6ac16302be2ada561c5491585365e0af816314a936566cb8d950a85534e2ad892b01fe113c09554d191d220ac1bd52a98f6e4aea440c4f30b22220239ec71f2551146e39e851b0e89533e268864710011fbe38f85950e0a0e6c3f753c38e3e1a7c3bb925327a949362c8854924990af63838549057a192494fd29f261d32d66a08cb5103633a2926c647080a33ae9268744910704dc4414cb98e0e152465c8ceb25171c8494591d499771c1c2c885490a0a4e4c8f8872111924f0c65d54cd86d204c2a55c5492955))))) (q (q (q (ReplayFast.packedGroup 6 0x16a40a8847902620414086894101322c941f782c5017a13ac7b78485102205c44928707184933a60b6926d0bb24b8a4a0c65d0e2a16a423c868f245e2c944a0896d0d0619fc5c58b9b10422f8a4a0cd4316e655dcaba45e3818a35042cd85590b7a12fc93d87b30b5611e4096812929d6042408682e919d252ec227845900f624ac38a88770b0e4bfc43a94fd23ee176c2f1816d0bd21a243598261058a2494ae392930e0e3ecc9c286bd1ed924960b789251282255c8088954a70b529c94952018e0e4a4a674c0c50ab204b408694df025103166a0855924f61ecc2d59201018a046c03e807524e633a404c82c9041a2042674c07d00de03b423c8b6d0e2a16a434783ef058e07e4103926f16e633a4a888f81230e46c41e39372a4e717842f5873129e949be4b689330d0619fca678bb8818b350490091df01fa03b423c8b6d0b3615642de84bf24f61ecc2d58151026214d406294bb24de194c2cb9272a62b17ac2f38401295949ce38a870f07de0b1c1c19273175331f42c8847916e64bfc3a394ab192a4ee45d48c80a4e711e4347896d1f661a0c33f9272a4df043429a80fd10e252949f48811238b4e9404c95b925fd03162ac8131021a03f493d87b30b3616f42d591c52392481c40884eb01320312903c5db0bc61952062c53f0a6a4bfc05195b9011203148f651c98bb2178432a51c58b2e1564098853501fa49ec3d991c5042a1c3c8e49586a38b21c42ac8131021a14fc07e927b0f66166c2de85ab058e13ac8e2847524de028ca5180890422481c25e4475880211d44084933996a3334323893298fb322463e95a327854a4e6668d650cfe1c148c54ccd82a2568c9cc8ccd103633e2937c10d0a6a1764adc881108ea1622900c4790b3615642d5812929d64d3c03c807d10ee161c97f82c9041a21d48fb4f819912568cadd8c689a8349ec3d9859b0ab216f42d5847906ce043c564938902621c5407e8d41027e0fbcaae956b07020e1c0b9857f0b061d647c0926f297601dc22385430e5e0cec900931525254cf635e8484a62b55ac162931705554a4e166809910ea2042937d4e1290613aca94801f00c21cbc051944d09793e061b383ef2ad60e040b9813f070e2b24087936d059207e410393472a52028c30d872f005647fa6a0d38901fa03ec076836715921c5408785590262166c2de84bf24f61ecc2d484791f0243b4ac9805f00fe52ec22c926f0d1e50941668293167e350c5b986491a812cfe59f896d0cfe1a0c5f183c5173549be0b78099058a20442f081b2a1db0d9c1f74c838e06322259fcc830a921c1c9d191f111924c3c59f867f2af24a22641cb491aca19241ab8705226930966128b490a9e0d5c641911720d60dd48764f818ab24e2407d810f06ce04c47c083eea38b04f48fb80bd1edd3e060f695929edf17841ff85e708023e026a1caf115d622bc5794b49968e2d24aa48b089a83461c0a98f2a964b191c3248b25165622bc5964ce98c8e4f3c63488af18dd320e67b950119f130966a08ce92a92350a5a1c5db0bc6195a499d45b224108362ed85e302de05b432a820c84a3094499e87151266320c6b78c8d1686152438380ed01fa4e8c8f888c9261e2d341b58c2507f1320e38a8479276e19fc98a91bd2ab23dbc07680fd24de0fcc1a4836723863edc64193bf1881442e1a98c4092674cf438a8251221635bc6468d7b0e0e1c7c49980ed01fa4e541a4835707f230945a6510b8e2a11e49db867f262a46f4aac83f306920d9c9c28f6f01da03f48e1937724de3edc6414f6fa2ea3dccaae939b21ce569c7fd4f698a924c9a6a3c015014524ce128933d0e2a35bc646870722ea1c7c7b9893306120bf41b38ac319a2231c08383cb238933ce04495c284a34cf41288d6f0a921c5464687070f6a2d0c07680fd274647c4464930f169a0dac1f78c2588f20b24163868f17b630b434180a7262e3cca5a1cc8d267a35bc23c952d19a21c84083834f1586231c4678819117213648ea8cfd278a2b1cab682d506d60cac5a683c70c920afc61695b50dd524ce38f8c8d267a1c546b789330ab61c7c3838549025201f40968b4d020a043c1ab8cd115864e4c88e83cb252524ce6b78c8d0e0e1c5423c93471a8e1014810915506123da2128d33d08f209441b5836707da1c549db8933027e1ed433f875524260e1c5a1812123865564aca90de96874edc38a8b4304ae094c6124b43a76e1c54347956f21be3dbc8b6804b2aa124ce99e8251276e0fb41b3836b0692165423c87b50cfe24cc0768b43190631042a4872127052d0eae48cf292670dac1b38715276e2d0c04c809d28ca442c0938933027603ac1759559184b437c7b7916d2b4e3fd2499c715276e5194174893327f230949de924529ba531c01894e90bb6514c15154dda9c201fc02f82a0984b4edc0a895c32a823094ae481531e32558c7835465aafa49b48c58f6f22da175cab182eb2219442e885817305d20bac010802f2ab24b8c2ad9580a21724cc9fc910b277b3dbc8b695632219442e9a493bd0bb6181c998812b0ab6513c8b38f6d2ac6442a9fcd0c31ece3f7488183012ae52d0e34795572a724fe48c5447b8b5204dc3a6847a84a34cf423c8715276e1ed433f8b43027e0fbc3aa838704a2462c0a98f3301260a3cae58bf1078e3104087952d0e5a5194a6e55cb84a2) (ReplayFast.packedGroup 6 0x23243f08819100a551c28994f91822029c1e381550ad20caa1c4c7550b5e04fc2ad84f51256167c07f94c10822185410f871324fe1bcc07583890132350c018810d24750e2623c92fe867303143a28caf1a56317c40d8ce3027e0d3c38281070e42134c2ad85951a5a1ee41e5881d2716557c47488eb0a921a1440291d91a46144c19c832b01fe530416a82fd05f60e247a14745818a317c08784d30ab603143a28ce311061ef40744883818a220c69185490e2a134c2ad810f0e8a338c69587050b2a34b43dc871f0e924db458d8357227e4e0caa1940515a20c4c1e68695073e3fec608851304b2094ca914883818a134c2ad810f0e8a338c49594c10c2a4d6c38986f310511d1669587050b2a547c5668d2d11ae16bc39688690e8a348c38a84f3110611ac68e92d70f7a38e23a2c4f524764b5c20f84c31a39134e0628c5f018a342c2a78d2b08f21c142698b1b215232bc390834f24ce538c69144d389a6153c1ab80710c9a33ac3a28d23119e24ac42d940ca153031469587051a16134c2ca84792152348c884c4050c8e239a87fc72d1d1d42a62cf855501fe53c4469812ea0431624047933091cf153c473412f821e0da40974fb390323eca808d3b70e0e35ba7d9c8c71585130e23580a9098520ae38f8137078a1d3c962877311d223ac415888b0e760c2c17c837a9f03155c27385ba91cf140443c91f110b623244734f6591163cce324851a9e1b19ec23b45239116148a261c4c309493ace470886709052fbe382870317dd35962ab842309ce117a6a1c3ff24b5320e3828c829a83218440293109977303c65d8c1499d353e42894cdb89b20ad4a854cd388ca3336026845e9977164433f87030e7e53fc4648861266532e62cd85518aa2500493a4cb58aae166c9544c8989ce108c2ab93552a0d31f644588590e8a4cac21d4c6f89b21a0c2414c6999c2544c66d4c4b84723f52612c39f072e31225c5d21102652d261a89376968f1c841a8873e967f181c32a4b258b2a4eea499c3b90766334a492c7030ed122ee3958788915f167c38a456985fa15a2139c5d304e5178e88e83131f89094679a940123ed0316128927b0f66166c2ac85bd0b56054423c8d41018a0d241b583ed2a56178c09f93c5263a03b407d80fd023a04840b8808d24e64b8c45794bb2986030ca7281af09f215fc9e948af8b5211e432e88af1a8613aca6192b30856094c4258065286606bc2be84bc915f16a4592865d0e2a12fc23c8b3f29864df44578b471aea0afc45d48af8cfe1c148d845e388f249ec062952b0e2a0fb41b583491a82166c2ac85bd097e1ecc2d485e301da477c0908925297624cc6a18c7d0c921524612867f26ee52ac45787210e9a3292499c479167e4a4cacd8932967f15242c88707272a141494c957a92672d246668d650c921c148c449258e2a16a432e8b25124a2cfc2a48c252a2622bc63849258b522c944928b49199a42a487f82ff231124962d4950f197222bc65d45e388f249ec062952b0e2a0fb41b583491a82166c2ac85bd097e1ecc0a88877027a24cca6394bb017e249431e8b4308b2566c5d491f7013a2e2c5b98c7d0a92309438185e29717480428d88c910c2201462585e31d661a0c5c54c4b8cfe26c2492c559298e21dc09e813b0b0e16044928041009a312a492c59b0b5621d497f803129fa176c0b6892498974fa4095493388f249ec062952b0e2a0dac1a487b30cba24cc5738b3f0a92309438195132312312c1e28c70984b32549628c52967f32246348c4d0a9e4b12499d27b0f663504062834908f254ac1b5865d10ee04ec1748715167e1c1c499950f013a012c65c868f0cfe5602499d27b0f66350406284792a561c5443b813b05d20dac32e8349167e1c1c2cd85590b7a13ac2c385850b020fb42d5887525fe24cc08f807f29c2018425e85430c621c7478687310bae49b481095810cfe32e259fccb5199a191c7b2493390ee04f409d8559025604349988ce929fa176c492c5e90b9f1a2413040c588f203142cd93c501fa04fc6a085cf07dd178e86f80cd1e65173eab5931c818b35042cd85590b7a12fc93d87b30b56054423c80c50bc603b407d80ff01fa477c38a85cf297624cc08d807708b249cc1f7955d167e02641628031017e0e0c0b6892512da480499e8fb2967f1c542d48479245e2cfc6a18b730c923db4715894181ea06d2499c59b0b9e178c07e80ff018a49ec3d985590b5611e409894e7021a25045d492e3013248bc4994ba98bb2178432b493388f249ec06285ab0b3615643d985e30b9e04c407f94e71282566c6a0853529761c5407e80ed0b7a12fc5d4927b0f6625b449986830cfe2e2e6d18be29283043429a80fd01fe52949f491c525c524ce2ac8131021a166c2de84bf24f61ecc4b688750d0619fc97193b91aca02649ca834f1715173e2f180ff0e2a35048ef80fd01da031493d87b30b3615642de85a902a211e432e8941184a026459283ef058a13ac03f95c300be1214aae82590b522c9438a89331a863db433f8c9518a60f142e749338e0e24ca2e7cc95190e314c2e78c6e9edb3fac89981bd20893c36aac87310ba65632612c06f0cba1c542d484790d1e48bc592926f00fe350c5b98f0d1f02461c8d89109063a4dca4a0d27b0f6603142f180ff01fa197438a8d4123be03b42cd85590b7a)) (q (ReplayFast.packedGroup 6 0x4bce2a392f2a8671534a1a53618b4e4d825d2c72d174939a62ca8e68a6534ca43c35325883e147c99284bc99eb1c2467a4c218152029c6105181a30245fc35e917ca81b07bc16852c98c964b22a02c60d09294fe63b2830b0ed54fa63a4876aa59f13ec27c82ec8eef1ddc28f92cea7b71e9469753d59a621e4469753d38f361e9464a53cf8f4a1e6c6be53c388de54ea286c6470a194ef631887308d0b012c34253bb8eaa04fc2d78387171651142998e8ea73333745678c58a7271be4a8c9100a717163c56753438e0e2fd2799c4f726850d661ac8f328c6718cc35b53878726339a9c2c8cd00fd12e623784b8a7071c1c9ab53738d261daa9b5d53119961c1c6224ad988de2b6425e4f078e9a1a0478351c5a38a30e29aac0a10a254cf62a9845ca3f716b48fd5337a2c21d8c8d45333816654da995c4870b114c9e15d95bea6231c0c39d52eb88de138c9a948138be247fc40952d78c922bfa4adc95b12ba47da75dcebb1fc206fc81e52bf8c8e4b225c7cb8f0a094af6383832aa43714d4086921a885310a42a152a981fe04a294fc52d266d31a632492bc90e3481c438450d80de10f2028c0510a190ece1d98c68a53303145995293809e48ba7d9c7211f664752945c5490e0e4a2a93fc3b928f149d6a2486e8a4e70714a3b526f8d4e1e22935c17302e20e02933c8c70e75496e3e188c9100a5412926c70526ad48fe351855090ff1c8443f523b8bba1a2a908c8eb11161cea612cc250a252c0e1ab8b02a403337440d8ca8a38b2b3c64b51099a82223a854d2cd0fce2b12810c593100520be417876aa02317a43454b21873e2c82783c3970ed5399e02e80309c7315249b54d1d8e060caa23fc59508fd33ae34a888299c30a041104cbb891e4d1a611c0a9184531f62ec803098d30edc5fc49b190c220144d84c0f8c0a060a605c69521fd2c8634087669633019405e419f833e2c5e3968344962704fc9464ac58b262b12581c64d0a351036206892a95b314c42c44ad18a9e191c21084f310fd2b2e2c99552916f19243238b209107166427294b90e3521ae27285bc8f9b15642de44158e2a160c2b9935b082a183c24e473f8b1e15a62a693868aa31ba43e684a88a47081432e44af8b5e1cb40878e8f095e150a221c51d0a450ce6323854f111631f428f923e8657134440f40c58656031407f84790b3615442ac80ff08f224ac2cd85bd08861854ad683fd09ea10442ac812b021a166c2d58568818b057c19c832b018a1cfc6708c5d0ab2349c880859510362b3465688e111ba043c42e888b0f862c649b683691a12564409847c386ae3cca39fc0c502be0ce462e87152202057c06283391a4e0cac2ac859b0b7a12fc93d81510f8632b4390834f10d634242a7873f1192233ca8e88b90f6e144c323867f29f21bac15a8cba90d7349c2ca859b29764aa468d867f29ee11ac66d8c0f29f2144c63792d12a8d1f0e0af8339018a349c19585590b3616f493d85ab08f2043c3e18d090f6e13ac39686470cfe3a3c25784b30d56150c2428b3f1c611f0e08785590b3616f42d5936d25522c6423d872d057e19246fd93a121b115a69ad87130bda47dc8104501925653c407f8047025111ee16894f905a50e2632395a086730ce4195927b018a1eda19cc4fd018a057c880847b0672057c195859109e615642cd85bd097e0314261867f103e0e24280834f1892315c46894bb08d6316a280c59109e6325c65388d1297611ac6554389865615642cd85bd097e03140af833908f6207c261867f0b22152427985a9116e232443585690e420d3c08383890e76315c3e18ae50c7a52ec20f807d08c6316c201846b25d614022b4c3491872329c1ab856915ed207e2c891088ad31d542ac85bd097e52ec03e8cab23ea02a423584a70a824afa261cc63069e32ca23dc33902be0cac2c8854909fa13cc2ac859b0b7a031438a847b249a19fc261874d11a253fc23587211956139c65344c3a49a19fc26185910a9213f4195859b0ab203140a88c9718d2312439094bb264e52f49ed8cdf01da04f409d82fd0152531c05f82e91e0d130e195859b018a04fc45b94bd10d6147c3908ca72976130c655447b8672057c19585910a9215642cd85bd097e03140a88cb3249a1c84687873f2976231c4648d21103e21a443080a908d64f546378ce918290ce60af832b0b22152427e85590b3616f425f80c5021e440419c8349025a04c4076806f0a0a21e48f8885b10ca232423d867f266652aa23dcc6306ae2b2c58f936d1a1d0ce606284fd0656057c880810f0b2213cc2ac859b0b7a12fc2b4924d0cfe2b4419c847b0e9a234446494ab08d6146c0768649025a0da444143398cfe152427e8c6918924db419c8b0295a349343968755116e1e2446488b50d2a146c8f9876d0c920ad428994f918164db456c48b7827e15248f8926b274515a627e91010e5a043c2a485590b7a12fc2d58c63249a343c9b694bb163e34842b4930f015211ac34a88c7261621a42bf8e670949220e58994bb162d1f861cd95048657057c19545018a9216442804745a0224edc64644258e5e1092342c253256515a632482bf253d134e11b92fe87131c8415f864906a61d0a19cc2bf261e192445b432b818a1d1465781070e42134c6958595134a268c62f8705069e206c67183390712348c5619395118e) (q (ReplayFast.packedGroup 6 0x51743d98b6a80cf156495d85bd097e2d9c96584e516ba2d842a78647084210f442a883916d22d9c9828b6b0f66019c3cc85128e7b1cf45b580670f33057c50b473da6da2d742a7810f0ab20da409680ed026201bc3cc82c1283e137c3238b63299e2d7c2cc85bd09ca2d845ab83550e7950ae074822f28561e02aa9d55323a7474c8ac86bd22b5554e8ae91650da645aa9d6d553276a4eb482755539f3a3f3c11e8f8caaa3447c7ea81bd206555260628c1caa8356248dc492f83aa07247bd48a1a05606f47e545e3925e22842f14faf862a3ebaa9dc2ff28f154e6a9c82f9061e3ec2a9ccfb9060643a2a95c79f1859535e39684670d761e0aa68c5af0e5a150c2bf8782a97b1a7ca5e9304a8db1a7c266874923e622cc46dc8691072236c28f8770a83b1e6c38f94d6867f0fb419f52ef8b36053c070c04901c121ae2cc886a8d271a4ca0e489f85ae534496142d9a5de17c2048c55901224cea033c559022e16ac39688a3113e4cec16c85810b7a150c258806680d701ac0d940918122055a9aec72110611da63a6935d0ed1492e2ac924aa6034c0444653d5821a01dc8fa539fa2de3f54120907a83471d243c78770828f49ac3aa872d070e068c0a3488787f6221a6c5c29727ae12cc2dc93f5070613ac3be8d8aa50b4a143ef4f55853218bc930447d88fa10d420345c38ab2170a7a9c52f066a003a79dd3d528da1eac3ca8d2c801f003c0da80690a853c9e79389a513da1e8c4f4485f88a6217a39fc73f0f4a30ac3d18c108e7f30c461687af18291c2e3858180860b1e8439f42fd85fa4e7c7a9831505f63d5217ecf3b05fa3f4c1828fb085fb0bf418b8fb49e773cec79f82ff1e813d4e9cf8f5306063d829cfc31906260c0487d536180ba4c3692c80be968b115432e4b358c060c6401d8180965317ec0c04a11837a0602431c1990012087242fc60b0cb5117e2ad8d43006201dc22f40e781ce54ac5a5477781da4e7a240c83910d21a7c98081530eed039e2ac8b510b3649e42de92590f1612fc508815f163a039c3d98b4516a613cc2c98481166a4b2c2728b29167a10842a380a90d3e4c049b0887315fa4e2457780ed261912065a8859b24f24964508815f163a1ecc5a980e7168a164c2ac85bd097e1e2c33f9539167a52ec59484050902217c43188390ff620742818afd01da4e22a9cc67f015211ac34f93012a6f217c2415359825a4d6409440e79256039c92c8a1102c22d2c24782de81cf5464495861501fe167c2aa952b1696548c16f95ad0256043c08580e715fa28445778b1316a24f24586552ba4b254a60b08a10aa475464495861501fe167c2aa81292b5a0b7a466c5af0e5a233294dc2412535547e6cb8a4d02c2317aa8dcea9086e455aa8bc02b003a028aa89c0290036028aa88c03f0fda21340bf8683080d4f569ea879d0f6235e2a36c79928d94f569ea8d28aa1f1d543da550b95e22bbc57994a915d5541e59b8b35166252a459c5505a1760bf485255018f3e3342a7ac7ab29e953fe509867f141153de3d28abaa9eb1e945a854e9957a1e4455d466f8cae1a24231866f0cda14dc2c454dd8f4253724bec99112fa27a44f689651036245aa73c1af036218bc6c054e3a48e49b43068462a4b71c1492d54dd8e0a1cfa806c2b32019535e2a686470662172439d54c791c2225498d4091826204b402e8043012131f60b68c7d24d9530e022818ca983530486d86c721a5530636786c9234504062aa81012a2d0bae37982eaa97b494c25454b9826e041c1de8154a95b17e444b94a7880e529642687f8a83f1dbca0f945d0f6d51c60e19470a94719e41195479a8f23ed487d830721e151e6a3c8fd305ea4472a3cc2f305f63f12a32c16114dd43d616b90f4a78316c409c8f32a60321a441c84a6a5070d9c564428b83260a2a7acc05904de066279ecf3d060a3f12196c725065908be33c822e8e3313d427c8718894f12a4253851f26013d5e3aa8780968f1824139865a8437199c13f821a926310dc203421981060862497cf571eb20c5479e467b8cf608c2418c54d2781050e09883ef00be07b40d941418f3e057c50b87030a9205045ad87f7253a2d645b58b47250620c20a0c5490e06164c3cf815f142e24c449788ad11ae238446e883910f6222c9d38ac506b22d1c5b580ed102e2d6439688a306d2068c0a08143025201e40184e618f3e144c0af8a1716be165433f8e6116c61c0ca3288c9100a22b43b28b5b0e924a745b54e6196be51e45ac951b0e42144c1a8867f0f3e057c50b8e6116ca507c3db929d16b60e441d482c1108551e65af867f0b2a1a3c3cf851302be285c3fb8b5716b60d541cd8acf0e0a446446e836911160d6440b54658f3e1c0c2a48b4706560d645ac8b5d26da205aa2ecb6716d21e3c3a485a70ab21c7ca2e8b6305be12fca3292cb09ca2d745b086470d3e4c1421088eb2632158c5c0546596d21e3c2d98b5f018a496450b545d96d2164c2ac870329521524076938916b2517450b929702162d6c096834926dd517638f878f07962074aaf88eb0cfe222c5af873b2596191c5ae537f827e026c050937ea8b702e49e1544d804600a405e4f078b1e1e947835449827e535a93fd27f28b939a63d38e68a73f15149cf4d3f8a9a34fa281c5470a0550d62ad94c69703153c5c04bad8f1a2eb29a0c4cd2681) (ReplayFast.packedGroup 6 0xf8c6fd807b249616bc43b80fd01f60b2c2c48101028204c2165d0ab0d76430c23382ca919b156493d87b300f61c542cd877906d21e641a48dfb0f16492c2d985af217621dc076811d239e430c1ed88cd12ae34bc6598d27151a3ecc0628ce71a2e1d5499549578f160e7c1ca851301420bcc4ab8a8b19ca32c41e394f91825255e47c93770e3a1c847478c9691f334440628a86919b30e46318c5d277e31823ccc559027204fc09d814b05d24d3c7a790bb214a54143cc88cb29fa47dc82e837512ad232e04e950302be292a3ccc13f12b6318c04e8c248ef3009401785eb003a133c176879921561de409c814b1e9e541447d815f12b51de620083ff1bf61de408e814e8f331e641ef90c28f3325744d3834f12e919be3848d5288ef0eac52b40f381e62962212c96108ed0ece1d583ad9492506452c8a571692294a1d5c3ab15761c2455743ab8e0a1c1c55843898766197a19cc3ad067229741d58a3286730ea41d88a3485e716bc3bd91cb0672162206fc01b003a0134231861b09d63ad4937407b80f649ec3d985590b36492c2d792b501fa03ec07f871501be0db4098814b02021aec1f387db215642ec86182cba14a0bcc18e8c38820314d479984730b12176c0b681710bd2121c344826125fd037e2ac927b0f6601ec95a80fb01fa037c0b6922f0202538c04c8d42820349ec3d9855900f64ad407e80df245e063407f871501f6492c04c8c7d0296028445184eb0856040426240dfa4f6037c2ac807b0f664ad407f80fb24961c54165865d0f16166c2d985af0296228c1c490d921763eac745865f03b2039c57380c505f612ac85284872b3d0e26451865d0f661f6c21283891f4a057c32f4389862a42d474081d901ce1c1c1c444258f661f6c451865d0f322b9c85a83db217d0b2e32e8dfb1bce36846c28df3062a2b9c0ec8aee81bf156493d87b300f64ad407f871501fa166c92592cb0296228c06f8dfb1bce36843ed831502be296452b80f38e06294a06fc4cf0e5a043c2d784c5084a4e84220842701be00a404c91cb0d1e186c75a40dfa5c6028c2ed81710cde098203dc0df01da21dc2ac80df01da492c079844f05961c5403d8077088e49ec3d985af0b02161c09e8139027e04ec63e84c529b20db417488cb12b6057c45b48cb81da3d447cd83011e7922de47c88fb05fd13162d784c4908b043446544ab916e039c3258d368767031445b43ad875a0eca079d4e10082492c03f810d02b6037c076855926b249ecade87b301e60db438a88cd020337cc4228dfa81bf492c93d95bd0f662d7406f810101e61c5456480410fb601fc086815b095604841f344ab89563d2a564c10116ba037c92595bd21b23d3c08d815b0cbe054c8614101a49649ecade87b300ee01ec227892b020204f409d8c7d02721c540a58f4b1e9e3ce47a387db062a057c4ff864914ad04062ac924b089e24ac2238b5d01be49ec3d9859b10ee1c5408d8121159204041f387da820316bc6fd90ab0ef2150c2c1872d0efa430c08090e302a60f7c1448a3696bb492ca7084e711a52b2608d91ce91a702249b048458cbe1ae60af87da8957197c0a98f48885b174c91d41018f120aa431b948e81bf040493d87b30ab2166c2d780df1e061ab4358877d0ef63bec21684ab1e6a03fc09594010d7112ae93d87b31df61c5478284ab0fb744046978d250e123182216cd93249615642168543023e3bdc1ef811b1daa03cc38a8f050622440463046b98212043417f94fd02de0a82216c44700c210b217fc59b08e503ce2cd924b0ab224ac469844f091e53c206fc10104c649ec3d985590b36492c17f8f050e2a13f449580ff281618543798ef501be123cad640df9daa037c71e92b5025200d40dc80f30fb61f7491087f128ee3b9c0f981e51dfe3b642fd830103010bfe93d87b305fe4e4c77d84ab87b63be217fd27b0f660bfc0858799021649ec3d98ac90df2546493d87b30e1234941cd8ef888ef277c4b4870913e90bfe93d87b302b61be4a8c88448203364c93d87b30ab2166c92585af020204fc94e8755095e162477c928d029e361c799808f090e1c5407e80fb24363c1435c879905fe3bd48e194bf0bca150c25584768d734e4c1ed8efa820349ec3d985590b36492c2d786b90e5a04025abc7030e0a294a422c799108a2b2655d815f1a5d21163848d2502be2aba3cccc610e7b057c52b43b797de4d0c6144101821e056c6c98efb02021c5478283b70e7a4404609473d8e7a2fbc60283ad14851cf660383ad14890ede39e83b7075629f453d870314ed1cf6880873c8203043ca698ac901fe04041b4938502551cf654583c119c91ae693d87b30ab2166c77d933b1df20f6c3cc86b901f603fc17487151dea3c141b882ff2202314235ccefb1b26053c2c3808b0e7a3b9c13b82851dda1ae47814799980228dc1de8bfa8e7b16bca0a934f035d18ce1bb8277064e2fe2257c5af021e1cb487f84af0a8619cc319447582be28c2239c10924350ce633984ad08ed050607d80fd024201f403a820d006211d423984ea80cf2d945b3859b00ce2d642ac92bb0f32144c1a8878b0b7a12fc5b487b71cc205040af92cb16c6285c5ae8339253a0b044228b5b07220ea41f540678b362d9c2ac92bb0f32144c5ab92cb00ce2d7439e8071102d2d5e2ac92bb0f322d9c7308b688f33)))) (q (q (ReplayFast.packedGroup 6 0x164433f8a491d661f82082c10b249649ec3c585b3018a12fc2cd810515622a9c33f859508d6120c529886511be1f82082c72106a2042c082815914b24e5456180ed118e20648eb93c514f905662c8867f1c721c0c6a088c8827b0e6c0ac925b1086289c50683b1058628fa055ca6714c229b4381881e80f701e4925927b0f661e2c2cd85b30b5e0bcc05592cb09ce04f40a0807b1a2a34bc68f8d25271e19fc23584f3278a33944688a8b0272042c45194d880f716cc2ac927b2496166c3d9807901564b2c273813d05e61e2c38a83e7018a01eca6c810b14be293447c8549151a1654390834f26e24f14538407b8f1616bc087872d26da04acade844724b2150c03d86491c5d0f9e2ac8715015616cc93d924b0b361ecc03c92cb09ce04f4179878b18b2345c68885490b260f9c654810f26da04acade8b1524b21924469848515050f9e390834f26e24f1466e413d85e60ab425f878b01da03fc09e83e70862316468b8d110c9215245628b1523e24db44649357195110c6062843118c62a346938139114632cc26193908863031421d846b086110ee5428d1b0cfe4a74a55874d19bd10c692c88f90cfe152497443e781fe03b41798c611a2a34bc68f8d25271e11ac0ac851307ce2b34672929d29f22a2c610950918250f9e23588d711c221a443d85050a3231e492c8a8a82b3551c9688158827b03fc17982ad097e1e2c92c813d1a2a34bc68f8a8b1a4a4e3c33f846b015213cc3758cdb11a222d46098ce52a3a33a209ec0ff01da23e42a4813d018a4e8c54688790cfe4b1a09ec54918b2345c2c98ac5171e47c439088c919524c3c9b68b148157156493d87b305e601e4156924b097e1e2c2cd85b30156496409e843b0c8e0f9c2a780ed01fe23e440f8d170b262b145c788790ff61c8445c88dd19521ba4605939887cf15642cd927b0f161ecc92584bf027a16cc21d864705e601e41f3871511f213cc2a4881f1a2e2a0c2c985a911ce110c218806f25e623749e2939888633b24094812b256a04bc2188349020a21fc65444438cba08141038128887734140628a8087cf16bc0a0413d85e634546978d0d0cfe038ca628d248157156493d87b305e601e43c5859b249616bc27280ab18c234bc68681411a4a164c2a3813d01da14143fd88dd07cd04f609e837b825604b410182a4827b043c9e2813c85e71be4a8c87da827b32c468f8d2f18c233943a6839505ae496454580a9077a52e409b87e2815749ec3d9924b09ca01e42d7813d097e02ac17982ff81420b3a179ce41054b0284169420f821e0d14098812d041b017ca4140aba7261e2c0558c631966343c690842106f6496454640ab855a1e2c1068c39194e32ac323842101562fec152820f0e3a110c39d420f855a108432385510d2a30e43c48e8f0e8e325c10782f31606146c95c843b15ee0d240378403058604a4495851301da32b434094aa854b0294054933b14bd02ae055923e841f2324467880510b6471421d8593080624ac656420d855a1c842528c5718b6191c39d88cf10b622e495086eb0dd22b9434086a30a260b0c5f3413d8a92153c0a08d0880f3083409e8079249612fc93d87b30f1616cc96584e724b20a9410780c5150a2934546846b05760ad433f85950a2628dca7c8a711d662b3a106c13d00f249ec3d982ff041912969ab8443919220141f3cb2126a90dee2d28721020e4d5c4638869282221f217fc0a10576144a179c85510ae21a440284a50aba2b3a152cc61151634bc68f82bb056a0afc054851318262c74a7c8e4119ca32c43a68395026e52e41de82d70fc5083609e807924f61ecc3c59259041a318468a8a8b1a5e0aec15a82bf0cfe16542898c13163a53e47208ce519621d341ca8137077a0b5c417837a841b49ec09e80790f660834107cc591a2e0afc54182bb056a2c542898c0d1c8253e4900420d8b6649ec3d9813d00f21e2c0628a4d151a2a0415d82b5057e4af42ca854f0a2628dc5028a8729f23904a918a7114be0d249f2413d858201e2080c74d0e0a0e6c1aa82d70e4204042b0950d26e2235c28e92e682031c841bd8ac1088620b203dca05163a031458a407980f216bc0a0810124f61ecc03d80ed0fb61e2c92c83e706d21ae41d940798ab216bc0a08101084a49ec3d987db00f6166c925934f041a04ac096807900fa07f410481f106d20bcc17f820f09ca028c09e814e841f056c2d784eb0136083c43b813f02764abca4f83390efa0a9217fd24b0112028c272930c85e71564106812d00f604ac0f8807d00f24d3c2d78141020210942cd924b0132028427593c505e612cc0a78139027602f4a7e82a285e708340ad807b0ab204ac03e924b24f6028427585af02820404096836903e208240fe87b30fb6083c9608338841f3d247cf90bf02be0c64904420d8b3608342c3814e841b0424087810b0a8214d403d85af02820404212927b0f661f6c38a859b2496083404e809f0d1e083c17987888597031c744420f813e012c04e813f05d20bf45b988cb216d08360848559269e166ca7e84730bb605b42f482cb041a047c10742cb8a6a166c8e592cb0b9e028a0a0c59b249615644958f3501fe5464a00940b091e56ac2f686f105fe534a080c07b24f61ecc2ac859b0e2a1de44668101029618e43cc41018ab21c5446690ab24f6166c3d987792176) (ReplayFast.packedGroup 6 0x229c39ec7d100e51cee0228f2c8e3b1bdc17746f182be496455246b9a9e2105a31dc2931631129e3f488f10fca21bc054869f094d102630284090c732dc40bf45cf86ce2c5a2e6c421099212a22e5d301263516a62c5858f190d1586381871f25b915766f28de3063e36fa2a8cdf71bce1d8c6fd451986fa4bea279d3d12651133e93d84c380f21eda258c34907e512be09c92ee827b54642d5813c894b4cc4098447b89660e0a234c46907820f0c50a446994060f34588409182160242221c543089204c221dcadb02c249644fe443188620f0c1e683c9140648e457a443195be2d3c58881610776285491c8b00876705cc0b7833c876317e449843ad828a565a1d5c5cd03350e46311866704f6218a1c6d221248248642e587de86f741d481682791e250d661ac8f7f039a3aea1acc17503b23aea1a8d085086e39da1a5c1b1290e22ea1a1d17320f609ec81943398b5a168456c42ff81761e242c18587097a14fc0ae42bda59e470c37b8588826b01f48fa41058f564f6a05bc10d016d038e9138671012a08ca055c64925a501e6055807900f6496439e4079a4b216bc2ac927b00f20af403d82ff073604d42cd878b0156037c19c8aa1055a29ec9e688df117247cc34a867f249612fc375863d020a238443385950686290c3518aa909ce531454b80e3155d0d0e550924b097e0b0c32f84e7155205062358482820b1a3c0a0871502090ce61cd82ad027e4a74550867f0b2a1d9c47088df11c6219c45c884723e61a5487f8a6b06960fac1d88a4329f2067c515846918dd04d606f82ff057a02ac93d878b0b36492c2d784e9027a546409a813f253a02840a78a97155e28ac07685470b26273c59041358b5e156409e9519249613a406f807b05fe0af4055807924f61ecc2cd81350b264964557413587361e2c92c8a97155e29ec2a3874d100603b41bd814f021e04d49f08a6b07521da217fc0ab00f6057c92c8aba857b1be4a8c80ab00f649640af8476854b0e441c68c9081fb03f4628419f8b5e1d540cf858881fb33d467f4023804600a406040ab8b5e037c07e8139027a546407980aa827b050438a40b3816629641c88a4a81670e341cd8a7c815703f409d81390b0e492c05584e901be01ec03c927b0f6615642d780a1013e052c169837b269e110c05988b70c8e04f48b340fda4f6492c2cd87b300f201ec06f80ab0f16053c07680ff0e2a03f43bd925901e60bfc050849305a639041d68355027a44741028104827b0e641cd8a2c820b45b48b886bd22cd03f62ac927b2496166c3d980790156053c03d80df09d204f417f878b01fa0a92079c3ab01e503f692c85af1e6603fc38a80ed058639048ef83b3075a0d54249809b090e04142c480fd1c0238640fb82fb1b6d04f609f80a108f60b3c720813d033f1d5429992cf1d1e0a441c5413d827e1d542d7932a81fb03ec07e9139026201d440894c90d0223d2082c0fd023a046c43893308157037c055807924f61ecc3c585590b36492c2d7813d020a11ec0a0929d15462944382813f0e2a2a740cf8a630e4215ac9bb419f821e0da40cf8e09095d041609e85af0282041209ec0df015601ec1aa8338820b041406f80ab057a04f419cd25914a10af606f80ab24b229ca09ec0df015649ec3c5813d24b21c1454e8acb152104f638280df015649ec3c59259153a15242c9932126e22374390888b14c61f0c9b68a08820b037c05592591545037e0af807a8167243448592f6815716bc0a0927b0f1616cc062847900f601e492587b30ab2166c08284e7027a1c54055865d24b22d5c32f80df01fa105c05940df96ae11e495a92f50167465c0598a4f080a294a059c39b22cd02ae38a82ad097e1e2c05982cf0686110c9e2835907ce043c08480ab01be0ba419c8351057a07dc5ab918922063f741809208857b448415e912487cf04ac101812c86b3042c3e0820302550d0e15684bf0f1603b41a1925901bf02ac1a880de868703ec07e810f0e5a133c1b48343026201d4a4942f389f20bba06fc31b0e420ecc1d69377073628fc33f83b1108502ce38a859508f212fc92c8e41015619fc1a88721016603b49bb83ad07662a4c1cd955481670b0c34786b124b2110c17981f704064d2405990a7097a160c3c440b3a6921ac425880b305261e2431d80a30ea2037a179d13322720af63829208827b492c08284e724f61e2c2d980c50f16496454c8ab1257a2962082d27b0f1616cc062847900f61ecc92584eb020a0af418d83510e4204f4a6c82f324b22ac2179c0ed0f160d64179413da4f6492c03d878b057a1c841a884bf02b249ec92587b300f201ec3c585b3018a041415e847909d612fc18d94d901da04f41acd259076504f62ca867f06a20ab492c8aa714a611ac09e42f38b223da215ed27b00f611e492584eb0f1616cc06282bd05e64964533936d14a628341cd925a85e72ac49348cca857b156493d807b020a11e492584eb0f1616cc062859105e610c492c87070a9212fc3c585af14da1cb49b68a13057a0d6434a88c90f1247c42bf85050a8603b41f3443194b204e44518c4485e74964381867f24f61ecc03c807b08f2492c275878b0b66031438a82f3073655748b643e7888e429a179ca4926da11ec4ff8a4b06b223647344105a49649ec3c585b3018a12fc085810f020a29945338a6d08d6)) (q (ReplayFast.packedGroup 6 0x21a42a68921094602ac48688ad11e50e9e48e94b501be2634484807b1202244c38185930f4614443aa89210e3e267c71c88c9100a0e9c47d499f86aa23ea4c6c07b1202037ca5a859b12264f14a97891d01da52a4490497d879a3c72235c78f08d525e6487867f123925de34f87250ee1257e32592b889531d542d7840109ee04fc5d340df8952246406f84a91232057c43a89a6895301ec94b899281bf05844f4407b81be01ec4f4816124b2246203dc0df09520f541b785e70bd6166c03d875b278221d448c44c58e06277206fc3fd1256131425482f70bce17ac2f085d901be1acc43a816113e227744f687110f6a4ebc34f8703237d037e1b780df129605441b7816112f9252e2f5802f06ce0bbc23348fd86ce535a326d07920b609147cb45bfa0e641541228f90898b12a41b784f7129616ac2cd84c51d821932262c4a9129652d417b85e70bd617842ec8913123a1c443cf8703098a24348e4864723721ecc35989210d3e46d2262c91d0f3e166c2df92cb0f66243c23589208157132c3d5854d07fa007427b802f07fe00ac012892b12264c6c44888931116216445c8c6911fa02ac950869f121a131449048ad87fa24ac489801d005e00ac012936d11fa4e0c456494b85ee496448b84cb0f56153448e858f0b46223c402938b11f52446050868a91f31e544e744a99222252c0af84a924b2245a254c4a90b36130c2df48ada4b223ea437c553282513162ad84c48f3b02a479044a989520bdc2f385eb0bde17842ec836521f21e744f489f513be132c4ad89688f3b17ac2f785d90952179c2f087bd06ca43e438891c90f3a26dc4f694b313b91e762f585ef0bb212a42f385e10f7a0d9487c871123921e744dd8647084a46e23cec2f7122212a41b284cb1a7e17ac2f785d90bce178487c858f0b46223c4028425115912a62d5836f09ee166c03c84a90c9b04e498a44a980f2244417b88f9137227dc48c8421098e1e74326869f11da21bc05484a891f301e448882f70f5a257c4868921274e1a7c47588ed10b221bc45c88f892bf057c488494b82c6244249bd07b217a08f48b74911a4b224240b089a501be2442496c7031341244617b84cd134e0ff44d7874f0f2a1a7ca2b88ef112a24b44d2931b122124b617b89a7135e1e5434f874f28ae23ac42c88ed10de22e447c8cb5133523e6266854f0c8e108447c491192562682470c29f018120c65198f5105f20c0c79e4803a8f21dd47d795388eeb51e418595388c9b0ebc3a7869f0ee916761fe84010b421272288c5ab0b3604fc79942f785ee267c0af9259122113062aa851085ef0bdc4ec436587fa24aa17bc3fd12560bdc09f836513aa275c26080ed029e16844df89d10e0617ac2ec87110bce1a2426a867f09da469a260c9d713a20d944ea84e11b910d9617b89d707fa17ac2ec859b2a5e4f144ed80ed0e26143ca5489d085ef257c4c682f713a217ac2ec880312f21c4c4eb83fd0a1e27542a689d9072a1c143d0938b0b1e238446e88951116168c25f8365223a0d5c49694b1021e04d42ce84c086cb275c1fe83ff06920d9428d892d0c7a193499e89b290074c8c4eb834f0e420ff428789d51062276217bc02f0bd60bbc4c689d7003a17842ec802509fa1c1c4bb82f712f20d3c16b90f106d624b40da926d20363ed40c981bb02ee252c85282c5126d0bde4eb8549005e17ac177898d13b2164c3a6839506ce0bdc07689b5100623144ea42f789fa25dc4eb8707223a3d8417b90fa94673d44a21943c945b0804a6149cf8f562d3a4bad2551c91257624786b88d4b199c352495b8b1e531c990495784b6446a498c79f1a39242e2a38647262123e69a092b891eb3a04473c0cd1c7d238e0448d4727e9237e3c6954291b7236c3cb87a11869236e6198791186115863c6856091a74fc493641c59ca607147bd45cb89961a7c2e548d18e4a1c845f044a38842131c34f84a328ad219e2c4848725fd1486290886717b515ae1b393508a43133c5bd85590a4204f426f8bdf0c8e153c2d983d5108e01ec92c8be3145a1c7c41580c517362f1458984e517aa2f34383848124cd14865ef813d108e16f416f859917aa4af45e244a78b4215aa0aac297059d04f609e8155259601e42cd93c5162652ec07688d1178a2f1c5e194a9177d055609e92cb0b3652ec92584bf00f2211c4688b93178a2f1c5de8bc324b2288c05483c5026e129ca5e852102a923462d9884711a2234c2358bdf24b2031451648d380f216cc4238be124b20314517446b8e9211aa468c5b3108e2f2c92c80c5144911ae2ca867f09b211ac34f88db2a6d04f65db85b3108e01e42cd924b177612fc467851324b22ee451080c5175e139409e8bb11766129c05494a901da4e249e28b8329722e42467c3d5099d233692f9458919714b43c048bb9456191c51048b788b213c245ac10d0261229e1e483bf16b521fe2ef872f05de0d021d8c039076121ee3c583f290e324bc731486583262192433c16124b228b2423c8c5108d21961dd901890c7177c32d48578092053a423cba117462f62421c7d70ffd20be24791dc905b182c98f481f852a51d240cc543066e2502172c04d05ca4bfa3f2c36f05e11f8e020808929c20a5c9b092eb01451f4e21b80390d0652b201ec03d238d1f0e22786b88f8307bc912479990a61de63e980728ecf) (q (ReplayFast.packedGroup 6 0x36f40b781571b06273c0668d9082af376405a8dc7069205d4037821513a102d630180011b7a05bc27c84f702ae377431a89011b0600dc0ea83e307aa02d433585f10be6181c30781811bb2377c3f8873706c502d61f183d5000236f40ab8ddd1202360c0ea80370942373c30189b902f61fc441380b503de276ca4c40b5800236f40ab8ddd1202360c01b81d507c6373c4dc860302f61fc49318835104e376c1ea82f109f213ec6ec83d71baa02d46ef87370ec60c0c1ae8dca816b13d42939569009a123c40480b487af00046de81571bba24046c180370c0607546e789b902f61fcc4288ddb08fa0f5a1f1cdcf07c600046de81571bba24046c1863502de13e427b85310a4e228c33585f10c0e183c3088dd91bbe37542318737086e3432451c0011b7a055c6ee89011b0612846ed940d1bb21b4c1ebcdd711c21c621a0c66b0d6d0bc60008dbd02ae37744808d8303aa00dc31a84a11b9e180c2c0857f09f213ec35b866b1ba60e1c4dc83d702f61fc441388a306820bc44edc31b06b5228e1a485350a4e050a0abc15702a200046de8dd302a6276c6c841578d2a28440ab80011b7a1284298857d097a20dc6ec81d713e216042bf85331812228c3c48a149423055c2508a11146a360c0ea8a330d2a15fc2998788946b055c5088695094200046de857f0a6652043178dd903ae1e24519cb410d462b7a508c0011b7a27c60f6834913b314d4293813086c7209c1b141579ba61a5425085810afe14d41c3815713b20f0c4f8869f147927c60008dbd0afa14c425e89db811218ea4ecc6a1146912860008dbd0b0215fc2be85310a6614d414a94f3052612f46c88dd302ba0e1c250815314ea276c53f44a1800236f41498dd31b22054c0008dbd09f216042bf838709f6373c6e983711b960bc40d389d9058a14d4149815d0a6215f414a84bd094228941cb8aaa894327641638535000236f4149858102ba364414a8ddd0a6615fca7984a11bae276c50a81d703aa37646c189dd88b2537a4edc0011b7a0a5434f8ddc93b3373c0008dbd1ba60f5c2c0857f0a6a0a4c0ae8d910a6215f414a84bd1bba14cca79815313af2a1434f8a8e8683374c1eb83490a6614d46e5834106e20c7464b49d5885e10dc21c8dd51976375a4e8c0011b7a1b240648ddd053e364238cc0c71b21180e1838dce8b8b182438c43ab81a6360a16dc0d71bad06462f986030e32377a000c4f5000218142ff8dd5001737ac6ed400180021fe43f68533069214d40c8834505b606f427a8a1102fa00fc6ea8deb1372373a000c533069214d40c8834505b6374c19081bd09ea002c93887eb000248c40cd8dd90b8a284401f80371baa48346c14001837a13d4000805714222ca46c186051bb248346ea42dd80b20a0c0ca42db85ea4b3c6e5400b9b9e374c1908533069214d40c88345037a16042bf84f909f60c1c1c382f11b960dc416d82dd00160eaa4e7c04109ee13ec0448e66937f26e46d982431b3926e6125823f1bb51bc63788d18936f174c2ea86b492a741348dc81cd1da502f6012802b0179254626c84e11a69253e12e82590c3525263a28c8a8bc7178c4a493b31e7e0c3c7b04803900654e4a3c494d8042009c05e4803aa76200a4a4c5e327660c1c1858f40920307b44804945814e308a3f2c07b0fca25144a4894789ca16643e649458fca01ec4a989510b3652d4a5d894d1262251a47bc4371d791f964a7816124b223da1d1c2c1056a25121aec35d07460c6c3f248e1811212cc03288e0936b1e3ca3649b38a823d4a080c7a3020126be01c94ac933f1814a884909807e2422204c03f0811173e08785ce8ddf1cb4a15447d8bfa11f2181c3030ddd265e3d0938a93230d3c9ae498d8bfe4a6a48bc605122d095612a927c8c0319ac724403d8c0200f24c5c78d25f925e67b7807a92e7096488d418984be062204bc0971e1919ee04b867a92cb262c03d41ad876606b24b0c79f25e5256626c932692971eac95f47e18f3e1f822c8c59125d924e62a493829243164c9904917807e102a489c77124a61732487c0c514b506a60d48344921b16842cf9264921318149ef817e9203017c40f48fba3663fdc0ec8ed0853f0a7ca2f48f38bfe4702399cfc71f7e1ccc7e2486da7a6323c6454823904621b47d181c71fc121b60e081bb2195208e81e900f03a63dfa2d8c5b10b1214d40ab466f8e0a19ba288c5ff28b11316411835a85ff045cac942f78bae4b6a06fc6b105fd02fe26289ec8157468c8d486bd235501ee436807b0a2202ac06f85e70bd617bc2f085d902c2271c87c80c480f717ac06f85d900f62c4c38885110156054417b802b004a028405f896101523c640b089ed12720e7c4b2451180f602ac2888755120249ea436c07b0156054406f82f70bd600ac2ec802510da23cc4d489a50a2252d43aa8711134226bc381878d017e02a43db8f36915b192415b86e880f702ac45688fb00f6240643a87b480f723ec456878b01be01ec17b87b31322132c2a689970b1e168c448888b132e252c4b9924d12b123ee03d898711e7057c05548ad815601ec93d8161132121b60b080aa874f1c0ca03414190da23ac25140aba4b20bdc1d389170996037c9d7807b12020ff449589130b164c6c4478861015612a44878979028102ae9d7891709960ff4495891326362244445888d1072) (ReplayFast.packedGroup 6 0x1ecc5a682eb05fe058450942eb961e2bfc1a782d71f7644448758313062a477c1758f6684e71c1413988350f662c04588834f072a444241ad259106926e68888fc905ea43ca41ac835137226444d7c161140109ce17f89af0f6626e41ca914b0e2a09cc08785cf0aaa050a4dccb0b02c2280a4d7cb11072a452c4add2830e2921fe45183f288d31e3c3ca8b5085ff044408b815b05fe21fc93043c388d251a21ddc95b07860eec580495b95ea0f2458848a386ce49641a482c9114628044ff91e30e42243450784e129ba284a486c3ed24f523f647e94f51695228e1f682c901ce228c93d88fda9ea1e7c5a648a38592039c1f6927b02c203140508b3284e351ec1388ad4912f174c2ee93fc8b831edc2e0483595f62d34aa78a0e90130daca1481288347068c95186e4818313942cc85c081270a7402e84b3012603023e7c4b309d51f262fd81d923811d9e3408d388ebb16bc2d68382874b182c1d24753809a243238cc7190f5a1e7c60a471998261e9c618471780f61adc9f986b2868b1e941a2469384c24eb442346198ea21d4c46193fc894350b42508a488c074bc43458613100517c61dd8a408b8b1884942450b8bc656dc40144f99d4e3aa43ae8ea289ef41ec13b90328863453421890fc89430ef41e08be488630ddc83d434589aa1a4c9e643018602398a0d2c1a50689106e3cf8ace87ef56149af43d787ae55821f2d3730b450f8e270895a87af0d9c2e788fd08ce0fdc072890102510eae00c807e86030c0481643638aaa48d21aec7050e123322180c1d91ef50bce27d82f285e31394237930284e32b7c1e589fc816b09c405a426d889e4bd210acaf916820f2c505419b9c5638c439b8e04832306440e981d11b1906466bf81df1b5d05ae41387fc81f309b4a3840b58c46065a01ac26b28d5002e0ff818c8003002c6e383ab0016371c0008d9d2736376c51686d51bb1002e0008d9d04b200046ce80b50a16002c6c180011b3a02d49d88d9b006a06e40f181f703f636f46e68dd900ae188407c8dd5086e01cc3e7922103360c6c18f92491b9503e600088a91b3902d600580011b3a377c05a80f90372078c0fb81fb1b7a37346ec85f70e6e18646ec86211b06015c6ea8039086e1d9c32740f980024a4c6ce40b5a9de002e0008d9d284a000412c8d9c800300046e6821506c603e46c8800b019a371a005c5810a6a03e40ae8d910016377c10a80b5000237342bf857d09f614c429981911b7a24046ee84bd06ba0b14a798dd302a605ac958838b24fe275a0b5cdd300760bc46ec85fb016a08dc0008dcd06360cbc6e5830103061fac938816b06e2373a1aec05f040613e427a835d0365064607c8d9100760bc46ec81c10c4201640c887eb24420f5a1aec5d30e2d03e60058ddf042a13e427a83e30e2d002e05a823700760bc46ec85fb0632060c3f59221042a00046e680f91baa0d746de83e50406002a1f2c2f11bb218840e08215008e1fac91084f51b8e3d646c883e30836113c3708dd687c7176c4e7400b85e2376431081c10016364402c83d783320a0c6e9400b842a011c1788dd909ea017403f844f1bae1b4c005435d89ee13ec10a804702de017c0188099016903e605a823700760bc46ec85fb01f10bc610a80b5046e13d49068dd5007e18141788d9b0b8a377c07cc4ff0632060c3f987c901f10bc610a80010242373216dc5812671085616d8dc70002373410a820507ae360c01b85810afe14cc1ae88371b7a374c0df81910fd6488417882d107da1e0c1c3843108750d766c880c71b0508566c18dd906ba376416d8dc7016a0f946eb83e31bba1af410a43e585b6371c1f280b487c7360c38c8dd91b0607641eb84a127ad0b6e6c182db1b060f8c0648d9087c70f8c2f8842f07ae12cc27745f19b060f8c1ae8dd9085e00dc0e881910fd648840008dcd1bba0f646de81f30c5e36243618dda87c7360c0e88037032203246c887eb24420f5c0008dcd07c6376425093d71bba0f643618dbd2502376a250c0b5046e12821f1c1d1006e06440648d910fd648843648ddd11c236f415a889687af0f5c1f18d82894311e424789091ba90f8e0698dc687b309c493943d79b0602d40008dcd07b20f5c10282c31bb20f8c6eb83e58da608521f1c0b504ba376c2c0857f0afa15bc35e80c71bba364425985b101850f662b7852707da4aea1ebcd8305a20f5c0ec81bf1bb236f441b871887af00dc0c887eb24420bc438c4191816a08dc0c891c085e3098c14b82931bba51dc6de421584ba376a05ac21503720bc416980b4842b00046e68215006e00ec6c183638242366a10ac2f1042a02d40008dcd06c6376416982cf040607ac1318d831b7a225c3fc87ed16520c546e74363840a0b4a1aec4f513a90c0e21b89ae85e3085405a80011b9a16042bf857d0a6615bc1f68dd30f060e1c2d88de11b9e1d7c18a8a59192a0f1462942159bbe13d438a40b5816a371a0abc1570e121c145e9415796f21c0c5ba40b5816a37640e98dcf048a00046e6881706d60f9428940b59b9e09140008dcd016a36f40dd881706d6144c1ec8dd2816b373c12280011b9a16042bf81f3102e07446c18db1065e374c1c38dcb05f60dc45b74001800236f405a81571b8e05bc10a8d9101a6273c6c14215819203446c18dd702eb010402f81f5292d055e05a8dc70002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1b3843a972345341f9815306ce290453483c915712e3e09f875516de2e0e12783869703034c85e4b7b846e028a169c23705a52da6a8d916887af49641eb44d196d213444a84b6b89da458426c8b6a96eb35740628d7896e34a640734843908602b246bc2b514810fde003858887af0fdc5b888d724f60f5c5ba80c519f6333c1de914c96eb0f5c6ad8ced1ab232fc40d8c7491af2dc493d8b75018a35e467d8d77078a4f3433f88d722de20e4aae92a507f20d9c6674b759aba33b41e2914c96e32dc41fbd27b156e2d748b783f715692dc693d8b71018a47425b8c15f1a252dbe3478adb22dd2dae2768d4d099a45825b4c4f11a6a137c8b043f787ee29525b3c7032a292d9668980c51a512a6e54d8ab296c716549f44a83950619fc5464b61a17a034c7544b5fa23e3f54aa881d512023aa25aec67f153d2b6e5ae8adb1ab52d76340867f178118ce84c910d231618cc8244a9b95362af256ac5d723c12a7633c875a94232b549134913942248bc027812883531cbc0d448b187924a922d3cfcf05ea43da2a7c7b507e5128e8ff8a9c884323ac8ec88b085170acc14541418c8e153c26f871f1226050421084a310b2032421e45638e3e1a7c2d384210ac5169e38f85a70c8e05042108b8096ab4f2c05d93fa95372afc55289311535069639781a4969f01d40944b49a0ea451413b902c85e326dc1784b41898e128e32384a292c3137c4b046e98c0a0602251c69f0dd222cc434883909452a769bc838692bb01344ae447781e611da3bac3490ee915862a48560936714d44d9438b8eaa0e2a3e4c0370f9111f601c847c905f013441749fb852e27ea0acc79f02b1242e04c868e8887156c22144738a7611ca1d4c79f12150d66037835882030ea408044298b5a1cbc21446a987fe100454e46198c321aa216cd1ff05b108d611a869295cb19fc5724b3182de05c41504b2ba4aa1a2a590c40518312c668ac8fcb038240aa00fc01f036d0bc62cc82f0962f139438d406b8a8603d40354b15828a4dea3f3c7e70a0510fe325843e949f1a0c3408d5e87bb45341ee911e8e574c248f2872b2409037e06f811100f6293a06fc0df017615040ad4b118c52505c2fa4b0b9df23a4c8274b07a612150497c438b828a0e2a18fc31f15c12c1624384910b112c0e564826091871ac403d88c28d4f1a9c0614af9a1d24074193911095ef40b4368902e95d31ec43d38ab695cb13543734adf83763f2a40ac67f10292b761b3846695b71a0c2904ad9aa4213b256ac5830b0a0e12569c6c72169244e34f891293cb137cad243e58b1e1d341ca83e493c727944f18030953b12f403d489f86d656722b2c56515391d3e1e281370e9e227a2b2c56502c235422b2c565153b496454e4565a4f615940af8d111aa61ecc6ab8d5518e61c543828ad315aa43b465e8ad78796430a56acd5704e60fb4162835718360f348924ad3855a0afc5988acf86d60fba44fc395113d15966aa8bbf0d1e1a046a98d5518e61c54382839f22d9158e2b2856291f323e45a84acb83c2075c72d45638ac64c6240ac7490e4a041c1e5881511d223ac40291d90eca1dac9fc93e28d472b2c6b586a318692b2e35094888c7318e448b4ac980960632561c17302da0bf2555c1c120392a9e7548fd503b245a22dfc5bf155608fc5534aab95563f2a431c5d710c52b0611f905284eb41e413a8eee955716fc11d8fa2954f41cc11c90b2952f54f454b8c4b21792a5e887823b1f5912d61ff8401096a01ea548d3ad15222a5c11d82491f292a5e7d382431f112a469d693b504964162542c1ff24852996046823294c33dd47bb823b1ef5294652890010472402a528c245047e3ff2527c0af23f928d62a685a294670efc1e58a4a8cb718b432d4a11808a48ba4fec27307dd27c6139881693af18bca4089d69197232c0d749dba64a10f24ebc10f23ea19724eac24f281127462bf930a9383138437544c58642131249dc0f5290123e63238b2a9147285450994a9141921fe4ff816124f62bb23f4c8f901cd09ce16482730fd221fc94b89fe90ff0b243f4887f0f1602844e08ae88fd31fa4139887f11460b1416480a1027e24ec50481611666548c43b957f01da541a49dc9d10f16165449d8b1313aa058427094ff141a1c24884931a93ab1e2c4788a0e927716543c585b32afe039c062870513fa53fc50a87490d4224eca2b49d18f162cdc50989c182c223c606280e68fd309cc08881450fee10ee12783c387024ab41c342dd84ee086490e82dc85ff15349ab427390fe228c16282c905fe096413943bb82c22bea17fcad315c60bfc57083bb24b227fa1ddc78b014e0eeca5c8af30fd223c446a42ff85fe27fc1dd816115da4e2494180ed2a150eee3d9816115d909ce16482c5114621fc13980e7077649643c583c30f6610ec1e08a13141e163c2a68997137313844e043bb95ae0eec17f83c314061ecc0b08b0a87772bd41dd834f0e421ecc5878b0b05f71c14175c4e1060909ce43f88a3058a0b24139883501ce26e408882ff05d20bac57a834f1f760bec87542eb906a0e5417549b991460b2441a82c5055a039c3b7878b0f6a16cc4dc8add142603149258b37097e13a49d48b2a937316cc1ca8ad71406031458392cb24962c1425f93a8906b44447e489b9061e0c348a585091eb909ce073827316aa) (ReplayFast.packedGroup 6 0x8762fd8479092612648b09157007e16ea077d17301de45a40fa80170307124c363916081df3f5410e81f522e6002400b8479249e40cc0778343092612648b0915703063aa410381688307181401f81bf00ae10d4a53946682d30b343f182aa81df07d410e81688027213c915816507f6181448b8013030603bc0908f62843b07d412e800883eb45cc00481f522de087441f426590be455a0fad17322de00240fa8973107d07d6754917322de3f5418d9033107e45cc31181bf22de07d4120907b006e17fc11b801706463c6c38582870ff20c948ab848f04c90c96426916f0bfe0594331847907f6245c44284fd0dfe1bb49079174864700241478323040a0b32191c28f07e60b3a18dd16f1faa45cc41f81f5046e45bc120907b011a002414682310bba175491141f5a2e645bc0fa883e84df093c9b141f583ea25cc00441f5a2de45cc00481f51d52087610e82658d82458210ec2072b7907d67ea85ff22e6002400b81f520f60874819834300ae06fc31188cd0331087601b85ff08f220dc0f78f1b0912201c406922b109e1f2c0c186c1131a45842479157122e101c384842f168e45d20fac5ff0012093c0fa9033037e516440b87eb040a488488f82e7229907d60468009049e005c0f7828d102e08b4a4c81d5223e0cbc9bf4009801222020c6c2370c0105a63388e488013021400440d783ea3d52004c00909e5021e11b922e801300245168b6080b7017403f403588b212b2004d0bd101645bc85e8b61002e11e424791570c563f5401f916f217a091c70d8e1f0c7a05d481981bb11e6242431c87eb0a8e488492086c322e6021c83d826104ca205ca46805b0412002401a911e810f12fc0378e1b1c3e024c78d826f00b23d6402d81950c4a10f442a887d06524532042c493002d00d633285fd0fd61fcc3fa9221248221443e58195291a21242058687064a0c8c04280870b261d342924017802e06340b480350082035a0b4d39b006a0c6c7ea90bd0d1e16cc45b916903a612fc33e823704ae41ec1eb917327ae13c478d842f089e09a4041915702d2102448487eb0b164c6c920888f043a2184334848287af22dc364916881af097448580a2806b55749cd8ea9217a035c75490bd0b6600d48b480c90d923c6c9eb9172806b3f5485e8607006a08dc1eb4035905e455c30285b309e210bc25f81d10cfa516420489090fd6162c98d92212482223c06488611e36120c9eb846d22e600d41ec907b20660a649be418d802e063422295c50d5e3f5240cc3370a851abe8b785b306360104ab5907b048222dc8b484f1089e455c35786bd22e51cf608f807f088e115c40c4445a2de42f40c68017088a1cf4440d0bd101703648b0473d88b218ae36a9168888b18ac18dc4e122c1063618d804b031a096422281b9245d1116754916f12e645a412c804b2ad6028c83d80890cca3c6c22288c1206609e43e988a922ad17160f1922e888b205c0f185c52065063618d804b1d52005c85e84450372077c0c691688ceb08dc33a4445888a13ce8b791690daa42f2222d0bd1d52035c85e8ea909e616cc75484f108aa1114217882f22ae00e402593d722e61cf481981e929c51cf602b83d90e7a1ffa18dcea9002e0c6c5c044f381923c6a06bc0d722c10c6e7ea8ea922de3874710831b046e090483d808d09e606e455381bf03aa40cc88f862f051a526c09981b1065e2b1a279d16f1faa0c6c120907b011a08dca25917309e6202c41fc6bd22d1202eab5804d22ae10bc046944b22e6202c16682cf040a0fca405c28f051a3c6c8198287133e1fe2279c5b309e613c48b044f3811a512c8b986c122dd0c6e7ea8ea90b6613848b084f3101620bc18d91688c5716cc27844f39faa3aa470e8e2103722a9c0df81d52066447c27684f1106e18bc5a289b30846150c19b82f7035e18ac14a84f286371af48b993d70635202e8ab91610b663aa4278842f09da108ca4e817f0fe61f4401b880b206620dc18d480b80ae01ca3ebc23711511cee309825b0e751f0611b94248d5f4f5c4808f1b20661a960e0868d871a19663f5817e8c4f08dcaa545bb8866101a256c629095913463848520895b080432c443b846e1a3a1eec611263d0f5e3468671152d0da67548fd5154e06fc30387c120650cce1909230802f49ec00b431b818e3c6a16ec1f903f62da2112c7550f0a4c24256852d0b75005e1eb9297002d016e313805b033108661b383f2833b12cc9a6401787ae2dbc00b94f9033a42f410c821b05ba4534112836907ba2d9216ec2c11511086e16082bf163508661fa819d96de005c111907b04c62dac24f823706de0b148a6819d052e0a4c8b990330c46086c406883f0d4a08641dc8b6484332adc5ae825d22dd06765b78ef30b06088c1c0914d058a0b0c83d94f904c62dac24f823706de3c6ca90808304320a543578807101640cc3e287d700b202b4112831b05ba067431091690cba043c70e8e210846156c2a1865706661834aa84225926634b41e58cae802f10ec00b90bd05820ad4608401788760b445b58b6f027e4a3444088d71e36005c4a684d10846156c9b6807d08ca0f0c8a693d7044a45cc31d82852065134627884d122c1235e21d82d1019e031c8b08ea900fa13c2440ca4102be304221dcb6f110210ec85e88d7057e2dc221dcb6f171e2e4478d894d027e)) (q (ReplayFast.packedGroup 6 0x93c37f86b704e517d627884ed08460b1c47e82c50bea04540fa860b858a211c16380c907e2182cade85110cc71b440e08fce8c17031c31245f5a9964a5435b446589e6002400b86930d5e07d423282c9040e1bbc42344658012198c3578ba91686005c27982cd0132027439f86e300121abc32e86930bea182c314870d10de2c44211855b08c91de63bc8c2b0f4a30c239fc0090d5e197434985f50c1618a4386886f1622108c4db84b70ae2160c2c2873f07e604840a747798f5654aa39fc4650a5a1e0a331c0090d26005c0fa84f3058a0a5c33188468e7b033c0dd47198c4a031c1f846ffa7ae186236fc2cd049e1b7a377c1bb01aa1892371c05d2b8647dc97246df859a026447e861905364964ae146d9858e0b143f1829b11f913ce0048105820a13cc69487a71aed13ce3d684f2861f0c3c8af46cd89be2542361c6c310e24072361c6c3037e24bc7dc46c39ca606f474846b78d6e1afc7e7902f037e3a8a35bd0311fa206fc75246af8d5e456c36891588d5f1b5c36e91628d271a4c8ae86bf22b51a4e36586d722d5198e33181ba8d0f40ac8398277228519a6112873e86030c048b28f1305124512315c62b22a210e474e462b886610d475046198c561862332cf1303823b6a331c0cf07e1144628891628c7345647e581d91d3d18ae3158ee904ee3bba315c28304fa4002312ce531d46090473846199e1e409c13c906e837706ec8ad45ff8bfe3f3472981e11f7117fe2ff81d503ae3a822ffd11703b23a42140d16520ea0a0478945fd818e033c00245c3a0de3f24120914686030c040ec8ea51c7e0a2474d43019fa23b6c1448fc885370a6c18045bb8f023d5c1174525aac2225c0da40c9819240ba288cfcd048241d214dc29b0382073472944fd928a2912241c5710b0a215c05143f19e2a0fa676d82411ddd0a6e7e68ea1037e40b2112c29b044a40c413b9078853741bc8a4827b204d09ae1f885af2ac21e1c29681ae846b1c5430d4225850a09fc800421ba9461e120ddd07304823f2a064cf7b0482400200bc0c9001206ec00b41d3837e3a020ddc3f5216e074c79d86d1216a3c9c0dd85250c1a07a430c900b0e7e120c8278277215d06ee85b86d1216a18a479d8f270dae42cc0e986931f3a067477c81bb0d620a6c30c900b09de11643298e81037e09aa0ddc6931e7606ec39f9445160e02840538ae91505074e0b681710d2506ee3498677046906160c281bb038e3f320c2cf7b03a640b2064c009019202840c240c98192005c004927b044a0fd410d81058f620412112c4fd0c52089430681ff0caa4b841fc86d922320fa40828d2909e71e7c69542258c521a4c0b8867707ea13cc11286b10e2e194c27585c2844b166c34986770c52481411a813f0eaa16bc112932f261113ce36c86e322b613b415a86b10e31032600b800909e6032428884fd0a4b18342fa45118d2619dc14d85110b3613f4314865d1f021aca288c6d911fa3f3c0dd902e819303240c2c2bb108d0326279851104c2061406484fd0c524b8432a40c98db21b8c27e915b145a4f5c0648ea28a230a7436c818289e749ec27944fd8db21b7c8b144f3856a0da2256d2d502b5120e129944482bb4b540ae446d9636058450244458dde226a20cc84f007909ae1358b1b04d62c7c3d08b1c8813012c050922e87e314cc2bf878087b31e5c55f43d7823e0fe21b4c8db185e5214616426b84d62d2c3d48b50868749041c8427581a6239a135c7a30f5e2d32134c27504d609a478b432990224d12192c24722c50c8ea9a84bc8637017c020873c85bb0b7472981df1f990b760e981d11d4107160e281d10376398a132c0d922b508760f883f08307033478a40f18b4204ca077c42f0831037606e80f08193032478a4085818e3be200bc009002e42dc35f90b8802f002436c86cd22d5004e0bf9152801300240778013010a1cec12d86131d52446c8b48017037207340c59033002a207a00bc0090026021400b873b1d5211e424c89730312455c8b481e305ba00e41d8903310a6015c3bc408581de002400980171faa02140dc81831d52240481981c1295e45a20c1cfd50cd601bc0df8aa706d240cc314883723d62eaa042c01301de002400b80851d52060c83d890120663f5412e82651e3618048b48621043a529490c426584ba0a5c0aa82cd04060fca042c08501aa45820c1c01301de0024148937c810b0214009c0ef0012005c8b7801322d2060c7ea825904ca5094754426583063f5412c831b206609940fa907b08f2123c8ab830304f23c6c08ac297096627ec23d93f5022a3afa18dc29503c60b320c1c1f520f609040c18ea9120240cc0e08901206618840fa907b048219949428f1b052e01749fa84b304cb1b4c8b0418388f21f243f988510762455c369848f22c1004e0778009002e060c819862922de11e44b98fd503ea41ec3328241063606e45af81bf1d520c8c78d805901061f7c4038265007e004a191c29700ba538467989dd27ea114c972846f0aea127218dc9731faa07d483d82410c520c6c78d838d0fd614440bf8ea922ae081c42f431b852e0c6c8b080d51d52081c4f882d086370a5c4b98fd50c5211e424784b322ae1adc48485d5284d07d6148867704dd060e0778009002e0a540f780a1059903be00b917303ea060c00481f512ae03ba0c1c18322d1) (q (ReplayFast.packedGroup 6 0x1a161a98e3887b353a43d083d88ce71eac55d466fa5ae3352334c07112bd10fe038843e85170a2c46a46658662136c32592748cc71eac3d28cfe8caf1e943d58cd48c6b18d43d086350f22335a31cc6bd219d18de3d287ab192118d666c879719a918c64c58bad0d361a5c38086fb243d182e1f69036863744c41909184846b1e3c11a42dd86d60b720f8c1f10635180602387c28b971e6c2e54069849e01a21bdc29d06f517d63ca8b408bbb07b43c343dd89320f722e2c9d72931068e3c781a28b77294453040af817601ec05745a5856a27022c8c7a515c90a2e407828a802f005c85e457d8f16005a27fcf4d219213fc86f45678b4247ec8fc45258f4a163c4dc8f0680d3023403441f38aca1c0c0f945038f3e0312112c78f044913ce0e08e6c89071c0c2c98e3911b24fda0a0c795028107162c981c48903192c40040db814a036a232d32d1165115e2ca85030b221fec2b388dd0ed511162ac935087af156499a416996ce05a2165d2d5239d0a8e1658f0085031754a01427f8b4a2b42135c65f226909a634f84811166374211ac69f099a1db2112c67f16c508766a792cb1a7908661e5834f11bd07ce3378c7683a7043ca6641c58b2a15920dbc59b239e14bc2de41698b262492004c017001103460b5835a803f007c8a14017802e041200fd15d04fe41ca00bc0d1003e0f5c1498017053e3024ab08454802f034400f83d70526019400b82c908aa10b40db9561011208d2042c62b0389007e0688169003e02140f6890103a609ac79d41d3803e03440b4808503da0864a3f408581a2007c0b4821d290218d4a3f80172ac2074a00fc16901a2007c042826b08a9074e0e98368810b007c0b48017010a09741664085a95e0a8c47e401f83e6034404281ef02d2005c3bc8455020a0b24ab091e50d1e007c1408493044907ce068808503de05a400b866b0c6a0d0435a8779020a0b24347844523d609a40f986dd20e63c4413e914283e73c4c75080cb22b105a608280d107ae0a54354816f058e05a402f852508a905a61eb82c7058a034414a81f3002e1a3c0c4849311fa05a431c43d787ea041219ac3351031087608280d1043a0212151c18904e907ce0f9801701ee03420f9c10501a207bc0f94269892613c2112c1690d8a45720e9d37d04d10346082801701a2074c1fa81f504ba557430084930ef22d2436e868683a7115400b80d10d621ab40e983f5058e0a5c1628601044a23f422b8464844b005c1fa82c509261a3a0e9c66b02da184c38b41c5a2b23a7c21b914e81a3005c068845523ca49120d9c01905d10616046929481a3005c9cd80d107ea19a415180d181a208920b4c6dd0d964592068c1b311fa05a40e28105002e0f5c0c281c51b822d0cade848303a6273c6cc80d11bcd120e008865d08b618b20b4c01704ba05a472485dd002105a60b4829a8653026c19441d3a1662b7c8154185830a402ca1d90b4838b074c0e2900a88cb19947744457819e2c6216ec05f023e0d9c0938940803f007c2dd426984d22c2a13ac2dd1f3a3a040ec90b483e707cc1fc41e983d211640229524810b23d413a8084885310bc27843f181aa456a1bdc62909664812180c127023e18b20e9c1c503a63e7210dc6730c621dfc35940c989de4f0c278401f8c6e007c116406983ea086a00bc017019201a40508301059a07dc00483f302090c0600b800900d2032408282c70811032603480a10012005c0648301051a07d416681ef07e10c0600b800900d20284064884701360c0448082350e310c0600480690142211c00b80c907e21a4c41b81750e3108d631d92390b690326034809b014216840048017046a03240fa949b24060dec09f8b8b1c221afc70a40c9802e01a405082350012115c42380c9059a1de421482070a221abc3688115060110a6214884688af002411a8225844a1de222ac455279e35e43c78d7688ab1e543d5879f1af510a638c81150ddd0fc619b83f086f7384c35f8e16846b13cc00b82c7001208d41bd81f511fa2bdc33183f1a2c61afc8b2437b802e002427982350db20b1c357860b11f908d62798017058e00241bd81f50469086e8f2821a86f713cc00b82c7001201a4050884706f60a5c47e83f10c161cf21bdc2c7046b1a4cade86b711f901a600b806904b2012c2e2801700d208d412c804b12e61a14051808900122bdc3bc837b0da20c0683b82791e2908d6034804b002e0964004922f03670b1c08240698012005c2fa84f308ca120c18093d703ea18d403482c903de07ac4238e0b0a221b7c1f881b70e7248e43bc80a729ee2ad2034c4830bea0c0423284ed0b5a13c421184f30c6a06cc0348025290e005c480816f001208d431a9487136e1fa432b83670bfd0c0627986e306010cde36286d122d50c06241801708ca13b42d684f10bea00241668099013a1e8c56c86a90ae215f42c1833708520c043bc442982de51fca40845708e610a219bd56111950c063f483010c5e51f4a4c84550e1a01a403583370676200c43642358e5a2e94a6895a90896115411a4483802e119427684f1084613cc2fa82c5052a0a4c56c94cb09051e8e60492390c751e1e02095248f0740bc0de91188f03228488a473f886a254237fc0492a691b7e832911904823ee22fac4f30012005c23285f50ef21b7c371c36b07e51b7e36f82cd116e) (ReplayFast.packedGroup 6 0x1854050809d263e03cea1a91f6812f03f409b80970f1649ec646879f1915025e09b80fd06d6025c1a480f3188230dca188a49188630fc03c8549258a311a079c13701fa1c541b58097069203cc6288aef1916295c648942f057e166c925807924f6041c0c884bf19260fb41a592c30d6e42bc47588ed06ea1d8c8ec88b920a2430419686eb04aa50da079c13701fa1c5404b834902b203cc1f682c524f650b43a2918c81e71c541b5834902d2166c03c819103e603cc4ff82bf069507ce1de80c50e2a07cc5788c87192a19242a492c483e707cc575856115e507ce15f8649069642fc0f992cb0cb905a61b58aed14aa1d1415f83bd2185056662683e31496314c03c8c550796158209bc0fd06d618dc2d48349026e2b8428d8c42826f0f6431b83490e4205842d480f3078503f61b58097069204dc2d9859b249601e493d84bf0f160fb40c8871501fa05640b48afd19aa0d7415f8395217505a616b816916a24e5c15f90a08323477c9e382e882b305649b58191072a4b5c5368ccb19b215244154191a176452c0c882bf140106461e282bf160105660ac819101e62ac455f854926dd0646083928b104235d20acc721072a206c1d38483156503f638a8159161a328407e8a7b06d234020acc71502b22bd4652936b1946297464e8649057e064406290d90d2a1a7c64c865d25d6326a0acc159161e29f467b8d03057e1c1c56b41598e421c1410c8a0314fe29dc32482bf0322056486c86950d3e29cc32e92eb14e9086638280c504322c2467c8369857e2b5a10cc54904320284678413786e204da0b4c2d70e2a0e549e4847721f504de04b83e302d235dc6679423156a35b41ca8137077a164c384857d0ed105a61b583490e8a05a42be8369072a1c845a68ab71ade19248ea8549250e1d020b4c3490a0610846688cc70c921d341ca81688a07140c55b928b1add140e39083951036120c55643e399fa29e467d8503014233b21b8c36b069214741dd83e30afa0e541b843e387c6058455d43e382c20f8c55743bb85d61e841b8c1610ce50bae2b4936b06e2138457f8ccb0b160baa1b8c371077628022b4c9910e4205840798ab109c2162ca19451d812e198ca10836b012e0d2428e8af51946163c28dc4e10a35147604b83490a3a15460b08a7c8a3b1c8417d44d7a8362b0a0d9c1b311a50f0626b8a6907822ff226bc3bd0be111a61b38ae088430dac1b38afa87b3058452b43c389c215a21d3c3bf1042147446f43858ec23b3a1b8c9970e0a3d9446e43698d5e333a1a5d0c321760dc485242eb8ad21c8428d4097812e088c16ad409027e053c1b3931c832315241d34097a52e06442d9836b0b360284486809705aa284c5a88b37018a1e2c93c42d58b3604fc0a780ed0b3654bc15882d523c62c4c45142d58b3654bc2d98b132a0e11a447842b18b6628545a98503167109c638f878d26ed025e1b381910b3654bc04c813f029e02842d5836b2496156407d811d02421a6c1e1926b04a6204404b83850afe1d5c0d7884b2b621972113cc7118f624c46494191a52e0d9c1ec836703221684138836b044e135c13993dc844f09c40c88ac705aa0ac4175822707e90bae2cf83490f160fb41758a411572108455b42eb8b42167c1b48b75079a154435b8ccf0ac2331a158c1910b42167c2b9827106d60d2c15882eb07e90ac61a4878b0d5a17245208ab714d22a7c55682b10e421524324867f09b21d0a2e4c0c50b92182c60e436998560da4aa445c9999e32fc35780c483230d9c138813f06d602849e2931d049e095c12983f50f16135c0c88ab70aa3356c0628d7689af2dc4507419196261c54092812109ae526435a81910aa1135e090884b09ae1ed2210c42114d1025e092811d259e470c15e86f52b66025a26bd21305ee470a138c36704e20f66111940907023bcc3ab8305a3864f12138d29706ce09c41b58349060a2bfc0508b13198233542c6936b07b218d49dc84d687b31634589834905d60fd43c584d50a350c16138830507b20c141a48161157e2c4c3928abb01422ac423b8aa30b16135e26b8568860b484c2e4878b26121c9c8e1830507e917263aa836b069605845228a131576064c58980f30da21c541f6904c84e309c4113c13f060a089c98e430593aa4f12175c13f0eaa0e1c113c22704dd09c6175876f06d60d2458980a10b9209c418286e315f90c163c892a511d6222ca94854d060917261a486d90b921b8e3c8858f0e3e54c42b484d702c2298a36cc79106921b8c36c84218e2a0d2421083c9056211dc86146e38e4a1e442c7854d0dc60edc96c8569118e135c41c881d14751b8e21083c90ac2237c52942eb86d60d2458982eb0b1e039c2a687a109c2168c448888b135e0c16390924d1c722baa175c0a105d60c14a3243d982c20f62182c30502c22af2182cc830e420c1426b816115490bae2c7875506960fd43c582eb09c2146c2e4c16114d5146e2a6936b0c92168c2e4851a85d70bac36886d982c2290a175c7210da20edc17546d18e2a064c158816108ee405235bc107079647bc40e4421820e108440e46b5a8fe539a356cb4b156a333c615860b878e064c30586ac8d5f195ca8046ad878e064c806469b817a25e2035c10f0b5e1cb403585ce8d2f2b9c577864b18d91a4e33586b2875700841d546878e420ea2332c2bf0cc9)))) (q (q (ReplayFast.packedGroup 6 0x14845ec80c5178216849e293bb01da2f741e690a88787211c062834f1782129c9df43c18a264a5c1dbc15f14510e1e0de902c86bb163c472435982820cae09e842f05d703fc50f8cb882830bac1ac8bd706562f445e9813d0a421d2442380c50aca05044a38bc886b30cac03c8bd086570584175d259144d0ba626e94510a4108661568219044d0b2649b823b0492426a162d39f058a3fdc1218f98858b08fc125909a85633c2478987371e310a7e07f93d885173b2c0df904684e71af436091a284db530487291b70dc246aa135c26b2196435436090d684d709ac36986c721b909ae31c90cc844f467c36786db235d086636486e12349083e1ac8ebb245a395a0e2c2431dad06ce14782cc835f526c548419385220a3c35441598576252a05ed44d017a1a9a04bc64b1a9101ae6be80c51ac5016e1e080a1059201ac04c805b012e562c91c9389021e156403c924b2506111407d869b0e2a09b4ade83b310224f5402f820f2b261cbc394813f129e128a035c05b00d6064c91c81591575064e035815900b648e455a87a500d6056402d9239156a138491c8ab525062abc98d888f23e206cc94192392a5a11dc3bb40a7827e0e1a035c16102b2025cac58c2b014e06cc02d80972b16056439685cf08ce54b487682eb01f60b2435d806b041a17143c48d45053e01c43258e4282b3056404b887a82b3028404b815909e2064c3da83f904320b24324865d0d9a468a0c9c0a102b2025c1f782eb0592192432e805b09e248e404e86b92506173c38a952503261d148d091970e7e3b220c9c71509c20f2c8d041598366016c04b958b07de0b24035405ba4b2064c0ac8099012e016c66a8985130602742ac8227102203fc622871526d64f5403a8aff0cde19741ab913480b70564462809702b2064c04c81af130229ac4bf809d0ab2089c0e284a501fe4f5403a805b0e2a310c65b8afd0cba0d743258484835f05640c9809700f216cc05081af013a548c13594a901da089c43a88fe84d715940628a66844f5154086887723ee506c5618954835f29bc0628cc2832749640ac88c50326056404c8097035e27cc4fa809d0ab2492c05084a5097e548c6af806f1ae207149ea810d00ea3524a2a8b510c9603b440041c5902209ca0d7c19302b2025c0e2891b123a02845519523156206bc54c8477065506be03c859b0132025c0d741c5832605642d980c5038a16cc06280972afe562c0508369183e358c4f28d38838b166c04c809725c24b2c3d989cd139606be9ea81af10224f120d8c90f18f5064e0ac88c502b2028403c8099012e16ac04e85592a46492c25f822704d60a2c27582b101da03ec38a819318ee06c464287e718d9064e1db82e9268e071404e809706ea05b41e18031094a043403a842b00de017402f926d01ce174c2eb8193069a1cc41628d95108a03342ae43c39392205448c43b79ac235cc6808d4b192619fc1ca845685635154086827312d224644fb874f13250a2e2cd94bb27aa01ec13980fb10220ba438a816d1006259a139c87723ee135c4b3426b844e056492584bf0142025ca918559013a01e42cd80992b164f14935869b01da03ec38a84a5006201bc136805f27aa01d413580e7032709cc0c98c7718da1a5c4004273984e0a2c5574193869a19743849025226a44a40c98b21095509ae6b08d731a9612045a942278142056404b952300f216cc15881af044e09cc076871505d606e41a9826a84e7025c0ac80a100f2027415881af0ab252dc9ac4227aa4616cc54d80c519e2159440d8226835f025ca91809d0b360264a5d93d500f60f0c0d780fb10220ba438a85db02de05b40b885e90d12200c1308a33058a0edc13941af812e548c2ac809d10ee53ac09d91f729fa176c0b685e928361a240d782c504c10f0e1e180fb1022278c4cc891f251625ba1e1c87723ee51240b6941b106225ba158c0972a4615642cd80990b66562c9e2869b01da1c54935881127aa01d4158826b069e09c61a9950a84d719741388565018a2d5c13542b18e4207142d98a9b19060ac406283531ed215920d7c5ab012e0fbc9d582c904e606bc1db43bb856a1a842c840f381e64a32175c09713f9086604b827307f106ce04b854e8363324452b8c43103a324a0acc0970b2e025c2a783c104e60b141e1809701420f2438a928f02b208640d88c8b1ada35dca1183750e1206cc87841b184320d2c38a874522490566947809701420f241e08273058a0f0c04e815907b21c541ba926d0366174c0d88161148629ac9f0886514f505660ac82eb0cc6195c31b834f07750bae208835702c20bac53e41598a9a056438a879f084213842d18891111631a41f1442184b20dd21dbc353224a407c0c983b68823058452c43e382c229221e5c16108ed0f26a8c8501251a506c99180f28787025c1e0854f027e1d545c143c1812e0fba10cc21919160d3466743a78da642d21bac80323be178a1b8c3091ee501d603a88b486d30f1c1e58c3486970f0453c83c118060f1c64f428b814e0a2a196cff1226e0754765428b87921a84145406b8b9e4f542ad947513a201aa16bc4430cb908661ab910a83e714ac29f813082d31c7c3819211259905662c6858b0ac903ce07f841101e5025e92c8367012d04dea8380c5114503f655489b51579025e04b951912564a3407f941b2646) (ReplayFast.packedGroup 6 0x5c42ed817312d61a2c34090628133026403340db8b364f62060d4f900cd02fe2b993ec817b00740b8936480f715f48a6402f8362324a015cc3d1886311c2b18c3a804b084ca02820a803b0d94012927b004a00741ea84c2803b00744d4805b005600942f385d90d162592015c01d055e26a200ec01d004a016c2f385d90d162594a8b401d803a24b44d3401d803a00ac01782af133900be012807b0bce17642cc896509ca1a2c02d85c0805700942f585d90e2201ec2f383ff005602f44b284bb01763b04345937d01b609741d690bb218641741b98986805700ac00e80250bd6176438885e7133a1a2402d87b3126a46f2015c01d0f1600ac3cf89c880570304012401d88f202fc00e82af005d00762ec85e70d12009403d83fd003a10040158d6509ce479c64484b5052e0a745d482012a6502fe2ec84790bce1a2401285eb0e2201ec1fe82af005e19fc6b28c8907462ea410390de805f269c4d0893113350096012802f1352269c4d08703017e04f44ce402f82c600ba05fc5e70bb2244421280250f7a3c9c2f585d90e2246f400e85d90142019c15d90e7059e064c84e82410e1e3fea017c0251e4e17ac2ec871113d227b405f81590f7a09fc050802f237909fe0128f27134a0b044f480bf0bd6176438887bd21ce179c12e868a82b3271c4f480bf13da009409ecf270bd6176438885e70d121ef48e64025804a04f44f480bf00b617ac2ec871100f6179c2f082af0d16167427189bc827b27b402d802f8d02019a012c05b004a09fc033813d0f6a179c2ec868b0bd61c44340802e827b016c2f385d90d16009413f806700f60abc2ce84a9097e138c340815913be04f44c941598b1e15342d1888f100a3c1c0ac8988805f10948de4025804a27e44f0858b13ea016c03d85e70bb21a2c157859d09c626ec212941c804b0074017802b004a058494794c8855f016ca8b427f8bd617642f385ef0bc243e205ec07b0bd617bc1ff85d9162e12ec46180bc8183030403d41699d1210dc864415788663aba0a0c24b1f5904f62a28524820f0b2449b905f0486438206dc7e50746016c157806680e311c492a849c80cf041c06d807100ce48e40a08b8d252e2e7409e8be082834a3c083c06702c2041a09ec9910a41041e515810714361c8406d834f00ce0bec290410780ce058c2898a2b00e228bc94181410a4213846e480ed2a59036e0388b7d00ce05849478a18814b04e49e5807b241501c6052851300e20504033884724b24a0c58981611436287496188e911de201444a80db144610341748a2081b7546437c8067108e163450c8acd0a4101c60388513014b058c033408b83520b8a038c08b014a48e403880670a8a162c4238a2109c2168c44791f12472019c2a2858b06ce043c2ad812d01da036c50c40a5827a223441c8107108e055c052813d1122222c4468839020e1c9442385211162285c44f88170d0a28aa052d2970149055e40e8520827b211c033931b09c2019a083c0a500ce4a5c0b440db89a21412052c0670a8a162c42380db16fe13840b085a31436223409c8839260e02945ac40db8a421d2406d872500ce15142c5884709c205842d1835d143a2234453813910724f2c4bb8b9481b71c9403385450b16211c1df84e127dd01c6083881700e2036c033858b108e0cc44468839027a2354961889f16b504f64238b7f260e227c5ac410780e2036c033858b108e0cc444988b91122216426d85450c96041c9b386650cd205845ac8695170a2d5450d410780ce162c42383311122222c44688390a8a31a49618b9880e3036c033858b108e0cc444688390a42041c09e889f102e055c40e929700e1055e03380db02ae05a60b08a1a82af019c2c588470662223441c80db0a42041c09e813f014b4cec9e580a50b962e12083d297020d04f64238b59103a4a5c50b40db8116019c2c58847066248e444988b909b610bc038881706d60fbc1638a1711764d9a038c0670b16211c19888990fb2224442c84db0a8a0afc325843f0cd219940388405144a1a5421e8a23083e11bc06d84bc820f211c45588d51435022e0b0806780ce14840ab8359011603b4a54806702ae0d64290808b01da2b148f888c910f2216c1f183c10a2604f41db84df0d0e0ea45c6851f0ab214342b5408b876e05a41e0851300ce055c423859b029e04e451780c5178e24f449f808b02760d6409e8559271220244358b8d102e2f3c468810706a609fa0b4c0670782144c2cd814f02724f140ab835907c604f42178521108e0cac50e93891176286c1df81688657019c1f181570782144c290859b278a0d6409e88472712368c323816882af019c1e08513076e166c290884717c24964515815727124f145c48b990e9e2de20abc0670ab249645158521065605042c983b717c21d241f1813d108e03b40ab92890a0a19fc4398bc310d221ac5e580a90d3e1732195c32b00cd0f8e033813d0a8e0d621ecc39b223d0f0e08880af26750f064678066876f01e4033c0670a2649641db406780ce4964514406780ce2e5c4238b7717b2148440d874d072a2e1c1b39283021e05042a48921204223740768129025a01bc2ad89611769019e0338b87252e28a4589814116ee14841e18bd880cf0f04876836707e6019c1e4828d079b56643da43c98b9e1ed2033c067252e28a45898141108e)) (q (ReplayFast.packedGroup 6 0x146c02d459d8dee16722f1c03f181d0a7e2cf829e85c749ac17145678eba159a134c78f04d117865058b3d018a2cba2ecc0db01c301ec07045cd8382399227ec5cd09f9173e71f82431c7517364a294a08b9701b401845c98a4a10f42ea8da68b8b408c8998303224d16a674b82431cdd168e36f85a31f16092c83645a3847e090c7e0459d86fe2a722cbc5971b4236cc1248da48b2f165c122824b1bed165e70882471bcd13e64df80011c2209046d2438589f2165c1c28ed28b2f1d7c3b18ed08b27164c86641e19d2a0c7c2cb81d5039a07847bc459783aa3a5472881cb1c9516462cb859d0b22393a2cec2470492394a2cbce891cb60914751459384963e8a2c8c24b1d01162e10382d08107199c0418ce08ad337cc6fa85888843087c2104563843e129a2b0cfe9235a0c647b540af815e0eda232c28f26750d8e07f8362846b133423282348abb01ec15743c5877a0f14623454f8df254641e545498df2546423b45478cee08ca1afc6130c3909ae33b8230844f184c1af421984d6086436a82268a8b1f5c24e43fd8afa387211bc23707f9149611b8a6487c708dc1f1435f846e0d7a290c23724650a7611b829c814708dc0514025846e00920d9c2370365019e11b891280b7016c033451f846e4c5a216c2370859147611b8e0a830b08dc0c2451b846e2842289c23715b5143611b8ad481e308dc0784505846e2caa281cb1500cd140611b883a89ef2c0c03344eb846e2a12273c2370f8d038e11b80e289c708dc72444dd846e526a26bc2370c05134611b8974898708dc94944bb846e238a25ac23710cd12be11b87e285cb08dc1724155846e0552256c237294508be11b822e895708dc33d44a9846e544a253c23725e1129611b93ba894708dcaa64495846e4aca242c2372ab5120e11b9490890308dc6c74473846e490a238c2372889119e11b944a88bf08dc4e14457846e2dca221c237276110fe11b8494831f08dc0c74179846e05e221ec237244d10c611b920284bf097c033425b84b6019a212c2370e1d094e129806684b30964033425784ae019a04ec09d00cd09361268066849f093c033418b846e062a166c237059908b611b822c859f08dc1674421846e1a42119c237046508c611b8230826708dc09942c38586019a111c22300cd107e1d1812c88230e4c004440d829a472a202c4cf0f790ca604f8328880301ec1ac43ffaa3224ac07f80f3143e56aa11cc00107fe08ec11c8da487ff379c11f8da087fb01240a5922925fd0fe688c873722c50fae1fc83eb21a90fe611d824921210fde8c39081048645121f5c24320ad0d0e910834287c702340788e0a878315f48b743bf829a185a045d15b1f96091c859401d803a022a079c01d01e50ee600e93328653007419443b7803a12b20aec01d02b90b6600e82d8876b007440443af803a1292048c01d01210ea600e84ae874700742394147803a051a1c5c01d08bd0e1e00e881281c300740704377803a4cc2089c01d02250d9600e91fc86bb00749a24359803a2042171c01d05c50d4e00e91f6869f00748ff4031803a00c2198c8f9012f192404b432d873e0e5c571432b9c9a3dd40e48f8a83ab092c0ea8e97037a39aa0eac1d5037e408a15fc23f057d0c961928feb047e4242192c24b04863e4a18fc31f03ae2aaa18fcf7b03963ee218ed117070e3f32187d19d207e072c89742fb80b61a3a17ac32d05ea075c0ec8e9885eb4adc7e342f385e63f3419290b485e70bcc122824b21a90bce7f582491f490ba602d88be85973f4c7fa82491f5506be02d81af00cd0b26164830f1f950b26183830b1fcd0afe0ea8e78855f026c04f826084ff181401f81d708664f7c5944261803a0b2a109c2f307ed082e17a831e822f1a0408b41ad8d621ed20c9c6830d0233020acc3cf107a1f52051c2f301464bfc013871c827b1a0c3408cee822f1a0c5514101899a13642708d4c80f749640148101120a058403d40a18142019a080c16300f705c40b9807b02b204f44b189eb02be24541c58117131e25ec08089e6822f1cb40b78173022e0d1a0acc029134604f603c807b80f600a43db927a80f700a44d189ef02b227bc03d82ad12c600a44d1813d13d60e6c3c9874907d6210441c877313cd05661dc83b5075e24544bd87f7131d01ee03d89ef13d600a44d1896302e205cc0c989c502b20ebc1c0898e832705b40b8802d0bd2176c48841598fde279a03dc17102da00b42cd85590bd2176c03d85bc827b0d544f3407b89261a22016c2611522019a014c02924f609fc09e85ed02da176c0b983ed0e26200a014c05b00ce04f40b8817307020abc2f4816d0bb609fc014819304163ec4120868b20c500a600e817102e60e042f685e902da00b400d802902de176c0ac8213128601ec1f68835035a25c418e8af880f715f40b8816f09ee01ea157c39f0726265214ec5db202109fe02d80670bd205c40b685db0d162a4212ec4e1131d084e0ac817102e60e0402d806702da05bc163892702ee3f247bd832712e20d9c1d9415982e205cc1c0805b00ce05b40b790f320c2405c7d8827702b205dc4a182c7124d082e0c9813d00b6019c1c9817102e60e040b68377106a0fb493d807a832704f402d8067072605c40b6817320c23e3417a906507da10c493d857c82b305b40b9909e827b503c02d80670bd2) (q (ReplayFast.packedGroup 6 0x45c7c18f95064201641b981590159003e1f6805b051a0a54149800f0122025403384a316f6023ca908ad902630404076c1bb01da090c1258f9081db423411f8fe2812b003c1468067052a02542d782c707da03b494f8e8f253e128c02d84f902de026c19492a906ee4f540d3871505ae0dd434b822c80cf0b1c1f6806681db05bc076411b9c9a090c72d40fd838a3b8204ac7b50123003c149828d02de0b1c1f6805b012a4b2c32e80db045a0cc434086031dc2054c048865e812b003c1f687b3012a0a34163805b01fa197406d85a300d608b40738a4f159503f602d829326760a5414682c7055a47a40c380f580b601ac07a8a4f0c06054c77040f5954203f455d40958b560a340b782c700b6017c2ee92cb0aae019c27c806b00822dec925859b07fe0d4c22c844f088e472c38a814f0c36046c07a89410a860d3c394833b0a16314422b906280cf019c02d400f80b610ec02d842d0926493c09883ed012a0b1c0c485ff0526126c02d800f02522764294823701ce10542fe82b08263066c2ee40ed80be0ca204ac19b012a0b1c02d8697073e0cc204ac19b012a177407640f78c26013c0c540edaaba126c246849307ba0fb409489d902de0b1c02d842d01da003c29480fb0652052c11b87b50d76069c0cf807109ae0cb204ac293052a0a3416383ed00b604c43d9843b01ee025409b85dd03e64a7c15f933f29e613bc336835f1cb23b7c0658fe0826304c40cdc3ed026f05bcaae8133a7aa0ca2098c05b085a0fb416380ed0f69003e4ec8131253e15ac29d800e81db16ac2ac820d13b24a7c222800e81b70b1c1744095a0d6445c11f81891f7d0076035801d0057124c925401d80d607d444183ed01364b2c3d9859900b616ac04a801d058e09bc09985d50bca0a04389819b0d021a8c71687371c6d007604a806b03ea220c09b801d09ea287c0a580da803b01ac0fa8883012a04dc02d82cd051a4b2c32e817107da026c04f85990b5600ac2ac924b074625741d7871526b2121c1d5861b02960af400e9592805701ac0fa8883012a016c16683ed013e0cfc03592cb0f661e2c2ac924b0e2a4d6425f880301da00aa09bc05b0f660b3403583ed25961e2c2cc85870b3a053c19f80ed05d615649258715097e200c015c2710055025603583ed01364b2c2cc805b0b56025416382eb026d02560fa826f02660a0404a413780d605c415781f507da026c96587b300b619740d98095026e036c2ce84ad0eae06c438a861b091e492a0d8c71310062b9c7858477226904de04f92cb0b3204fc0a585c90b724d6206dc09f0b32016c2d584b5249502567028e070d7a380a035c05b005e01ac93d83ed087607bc2d1406b87ea016c2d9878b0f6610ec0168495011a166c02680490bda37a49e280db046617949ba83ef06d64854a1c95c105fa0bcc0d88649146611a2017c34907de016c2cd834909521474017814f09460d4a017c05b09621ecc2548325012a166c03582c70b6610ec3c585ab01da0124ab58b7b09f2472c3a381370c920d5c116865d0aae16f425f88ad116620e4a2b802e826f16cc1ff8136864b4cec06d80490a3d025602d84a90752016c1a480950513128c28f409580b60d2428e809503df128c24a40958b3601ac163805b096210ec3c585b3012a52ec32e83890459025625887b300b6025434186811ac61a7c6a7409580d612c434a82ab00b610ec2cd82c70b661ecc3c583491dc2180c0a980950c9208b432e94950aae16f422c8444812b178434f8a1480d712c43d9805b087601ac04a859b29760e0c28e93f52676028c11681ef1dc2180c0a983250d460a245238a3b08d628f2192d09722d608fc7f941ef87061a0c34086bd022e358c60f894512f9028e26e813f0bd90256035805b09621ecc16686530ca216ac2cd8325014617b42c0809481470b3432886530b360c94a5d81ef08760d2428e93f52676128c2d584f909a6560c051833d10060f1c22b8602864b49ac09f834f0bd501ae02d84b10f660b343c58349064a18f4903820703de0a042cd851d105a09bc8ed850f0bbe0ea49e2814901da111421d85b300d63b841b485110c0717c48a3451182a6031c51c8a3f273a28ea1b4cee10c3217c413e80c71cf501ae08b86830d0214440c9806b06d2279460f45df88760a0413784f9069216ac30586550bbe1d6c301460b8b5656e4301c4a309a50c96192805b0876166c9e2813f0bda08b41c086470e6e1444a7d895b270114463418766864b016c26e805b059a10ec1a4822d0e6e016c2cd85ab09462db438a80a329f6200c22b422d864a144204ac4ab045e025411645f5a6261972106c05f041a4e240da4019804e00645bd45f18be2090c11f8fda8be33e3c125908289432b3c0c343c78346128452583c7186d128e020804902510c1613785e500b61374ab5937f0b420c1221fc43f0bae470a0d7c05b094606ba2f7d3ff189d0cb61968af08bb3176493d8c5e8bd717b405345e9a4b229622ecc5b324b2547a23ad2591b2d0e3e1ce838f18a5068e0d1805b17ce176423a41a3834617a22ecc5d90bd5068e2f585b302be2f9c15d85ef0f161ecc5fb8bf317ea1c7c34080c517d64b2c5f484df0bea191c5f68ceb034517be93d85eb8bd62fc22f6c14f009212522f5c1610bd34964518420b837a082a199c1cb066509ce35f82728bcf) (ReplayFast.packedGroup 6 0xba40138479019206e407b8057011e035483f848f20fa00e621b83b100721e6207bd39b01020fb4174802708f203240f181b900b60f543eb84e7200640241d8830b0e6e4da2047c05b07aa188402b832128de023c3fc8309061621343eb83b11e8a110c84440c983c607e40fd81b900b60f541fb80db01ee424483a900520d60c8408080c906b60a0c14288251de2424c4268115211611f43eb908682030c2c273909481ef016c1ea80f7222e40b4190805704ee0654064804b0ff21ff442688270fae1094273836122a217cc8b380390e0e102a07bc05b07aa090c899904504ee032418584e72361036e7628ea1048639e2068c2770193015c190835b02d6065205dc3d506b502e63eb805a811f0c840688332804f4e6c17481f907da04a417481e303f20fb401392370ad5009e040805b004e10fc1c0402780b6110c01382e903c6020400791df011e1ecc28990630c6633f467d8705189d023e02d804f02da023c28f8364811f016c00782e9004e07e41f6808f06962ffc027814d029649dc92589d92b7212d2047c05b05d2013c0fc83ed0a3e2dec04780b90b5649dcadc89d9081902e602d8081001e02e44db92768173004456c907f22fe090c8a1402780b6012c013851f2675009e2d98081079a012c02d82e916f6009c2d981e303f207ec040800f07da139c93b87d70bae0bbc2a790ef01721b34278918281730cf42d983c70a9e43bc31986cd09e2064c87a813c8153145428b4081801e016c137806d8baa49da008c4bf02021144366400f802212fc00780a900da020426684d909be0872040c011097e003c0548101099a13844e982ae80db01b4008800f00b61a0404040a981764f2c0ad85850231020699d846501760404157817324d6097414e906280db003c00884bf036d003e00884bf2496004416383ed001e00a4036813309be025a036c4e109b22cca007c0db00da004400782c707da016c1e480810d821a0405c80c902ee0d3405440c989c23232054c5a305223f0a040c0811f823f6c7c180a9064202e62708cd081031e0c0bb807b097e075411f80b90b460a441478081097204cc01740b982ee01ec0de9007010212bc148813306524f0c01740a99f9e3f047ed8f83073e0c842708c4080db003c1e4805b0876143414e8011097e0fb4099806d091a0ca401082ed100600bc04ac42b017212da036c56300b500be01784c709b631fa017cc6b0996319a00ec6710c390046163801d00b610b41f68029087604cc007849324960f2424c892b06520084286802f2a7e004417688030d2e3f84896903d0416441a033c42d002100be39d80f70251007606d802f012a0074147829102e20b1c1f6805b013e4cec033806d0266197403f945b0192039c054865f2aa63f84125919c8153058459d944f0f39025e5938161140d01b6017828f012a027c0468171001e0fb4036800f005e05c4147808d012a027c08b801d00b60fb404b85a106a60d740548091095a162208bc5350a6213ec2e540a9813e02340b885e701ca00c4036c3af0a5614bc03640978a520eba048c13f2a1e1622033c095005e003c16383ed012e019c18f831d2b7a1e02033c3ed058e003c0178291012a025c02d80670122092c89790232b7a07047b640919f7a3f0c7e095bd0d7a0242033c3ed058e003c0178095012e016c033824b03ae06f47b695bd207d019e1f682c7001e00bc148801d012a05c4033832928b64f54277865d1fc1025e0b8805b03c204cc32e4095805e0fb4040c4a32ad500760178081058e00740734081805e0a4400782c707da016c04085f52aa6083c187818504961a0496580971fc1020602d800f07da0b1c01785b7012a07842dc87b3051e05c415680811eda0c74020824b0d02023400e83b71fb23b7c0a98aba812b1974ae092cb0bda04fc44e40919eda0c741258fbe810305c431e864b0c920784046818500824b2c43583b70cbe0cc46a582691a75019e0e581d71f061af47c2402f801e0b1c1f6805b0b4603b407e8067005e024425795bd015a4cec11681530c92072c0eb8abb0d023e0a017c3ed09461ecc2dc805b0b460b1c073802f259621ac32e822d0662191c4948b2d16460f0c11a80a90cbd019e02d83ed001e03b404a80ad01fa054c2d182c72676045c033824304961a047ba8a130102072c0c4406780b60fb400785a301da045c3c582c700ce123c04a80ad01fa054c99d82ad05561a5437388bd112a04dc040806f10ba22cc41c8487125600a419493d509de1ac40ac8a950c960626ade822c82b34c6c5598a932592152c325855f13b504de507892b2636283208bc3ed001e025499d805b015a03f40a985a3058e045c7e7902f037a0c841e48a00822f003c16383ed00b61a0450986c3063e56f418e40fd8be2170a056cee107d2092c07e409580b60b1c04484af094604a407d802906ee0ee48fa84ee812302442d1406787da016c276849f0512019a048c6c30103075408d832b0392090c7c1406780b60fb42d1800f058e098c2518b7b0102019c048809520de09047e44095a676025476d8153022d02561208eef2002054c0de8683141102463018ee11f9e40bc0a981bd06420164421819480cf0fb402d85a3001e098c1ea85f100ce0c1c11f824b200e06f4262406780b617c41f684a316f6020499d85a3001e098c1ea80fd02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f843608fec832f065c36986c71fe5065e7f186bd1fc9065609f85a105b1064e10282d283231e9c1ec418ba42612120c4c05d00be0a842a382a882ef044c1a3416b918a3cea094c16d02e200b208bc129022d056e671816114e1022e0458593049209147f14103899a137c68340158b3e0054081815881e7546449580f32b550566128814e8237189408d824b047e39ea0a3c3fd1b72092c71941439efe092c81f413d839a3dd209bc24b1fd23b940658e5c826b05bc0d5838682670e6407b4131826240140df8e78826307640e08e5e825304a481a81bf1d5d04a60ec85cc822f045c7ec411982be058c50741179efa073472a411594be0584657410f9fe23e1c0e68e5c8203458c181915281fb02343c291e50959021e1b5808681ef0e7c9c340f5806e1c2a068c6770cd600b2064c05d0061030e12c87c113b209640fb856f0b02130c0a7407780ee1f5c03b84f500a7028402940a3814638ca05dc099006101de16d85310a6a149c03b807d026a07fc2314077809605b42988527030e538c04c807706b1028e1248dfc8123296c3cd8a5481031ccc0408ffb0e723fba040c7370e6a3fc2035c57d22e9019e54b85bf0dba511a031c02f07e5007e3138544801b003438a801e801b000c02d800d003e08e46cf80630c1e10749ad92290a41018e001805b001a007c11c8d9f0aea161c11b806309321302031c60f0842016a011c6e10d8e008a017c00307dd007e001801f07dd008e32690b9047e3ea200fc05b001a007c17d84930f9a003417d836b0006016c00684930b7e027c04d848d0932019ca23807b003e08e46cf809106ce0ca40c8802107160cc434b82fd073e0484011862b012d009e2a88cfc8047016ca2382391b3e09d4a1d82dd0b75007e24d843a801f027c011400d805a000e001800f07da016c035800d003e009c040802f2676473c297853f00c603b4051851f0d9a010466640a3a39e14fc09c85a108de1c6c3bd85b080c7557414e82ae805f16b401780a32aba0a742d0846f013e12e425b877b0a6210ac11b835c805f0b342d68089029233cc31d80630a3a10ac10885a108de1c6c314818d0efa13e41d2849c804f01ac3da802700b6003c166801f001a16b4035800307da00bc05d80c30d56032404d955d09e213e4206934a8193016c16680c9092613e42b3814b027601ec1da40c989462dea061c7890a7a47b499f84bd0dfe2dea05dccf3022a4a7c3c4402fa676473c08a85410f11009e2b98587029e03842c1800f004e007c006806b00060fb43da877b005e022404d9520805f1d442c38573029e012402d8b7b092656dc02d80fd0b4600bc056c587251a1c52017c77515ba0f1a013c01f00d60f32011c09b0061007e007805b09ba4a5c02d808d001e10c400685ad0956137409f81f500d60fb400f814919e627641f1401f86725482006c05b001e0204166801f03ea137400684a50a5a15040a683e6803f016c007802326760204166806b00060fb400f80fd015a054c27e802f013615240678681004e2d3c014402780f6009c07f84ef0e2a469a017c4ed0261007e02d8023059a557421684930136027c1a0805b0a1a0a74acc933b083a142c0d180bb2b6e009c56e802f078e007c7eb823f20fd02ee1ae8021076902e62668c7e8147028c0764023804612ea051c0cf015902063da806b8006003c3d9808100b602e4166859b297602ec28e806b01460c9452780fd029202b40a98a43018e09f41418e7b03da401a05dc4e511060b7c17840b9aaba10b4928888281031ecc001800f07da0202011c0c300460aba040c05b059a0ab4251855900ea4fd499d808101720ecc0879389034a050c19e80e50062023401480f481734fd499d82ad00520c1407a402980520ca2047cf3104963b8a040d55d0b32124c2de4027a7aa0d62006c7891d1e08ba001c3ed00b6020417481f92736023c00185a91d21000e02d800f01020ba40fc83ed004e11e49cd80c9011e078c05c80031cf639cc73880bb03461b4c35e8283001a39f408a85ce81770c2c2738e7e800711e4064805b03f2078c05c86210372000c7518e9b064209dc0cb804b0ffa209c05d927709ce175c753831105f2391c74686bd2b6e03941768ea5028e26da001c05b017218841ea82431d620c8413b8373032e1ff441e83cf02a2054c72280c30b4211bc3eb832106e609dc31081970ffa20f41e781531c8a0f443b788270ff2213475c84791d6e12742fc847b1d9a199c1108003080e191c1b040b99cd6398c1218e5e811f0fb404082e9004e11e49cd80c903c607ec0dc816d001e016c04780f70486045c06880b9207600e4063805502023baa068c05b048611e402b80b9023209dc06883030616139c8cc4119807245ea068c3d501a1045e12184792046448c13b87d70b8903de04783ed01020ba40138479273603240f1805b01ee4464888901d04ee1f4c889848f0da6445207bd39b01020fb4174802708f203240f181b902da003c07b80b9205200e406380551dd20406157814881ef11e402d805700721f5c02d83d522820c8419987fd09ce209c8aa873706c1023e1f6808105d2009c23c939b0192078c02d808f20ca4004837805706661fe43eb884d076241c2047d39b01020fb4174802708f203240f181b9011e3ffc02b847901aa41a4247803920cd023e9cd808107da) (ReplayFast.packedGroup 6 0x4c7af807b0076010c8e980d7166a06048b6860522a648340238507017a042409640d787e23a8c00c8fcf1ebe00ec0bd87f10fba024406e8f5e80873f3c0098f5f00760fc475186952aa600b40ab81a7040e1fac169814a802700641f88ea300ba3f3c021819b22c6035c3f581af005a055c103807f05a6114c00941af87e23a8c00c915b035e1b3c85b41af82ae0a3c2c540d78336458c1f88ea3003244647e79221034e035c81782e7228d069e9209221003241dc0168157106e081c81782d30721066e363915a82f73f3c2d3830d00f63d7c0728090829744647e7817f242e05ec8a9916312da0c34229814a82eb093c83b41258f9205fc8b1882f22a501d60f89118803300640c190b680333c547e78e111c2601bc75180410032093c83b8489100e48ac3e2807522b604940cd902f02ea549c0f89163089e44642fd915303ae00fc8e04125837207b4092419b850e020e0e095bd22c501d60378ea30032093c83b8f1509121b1c8b18207100e48ac0ab80411f9e384470982d100ea18bc6d895270892116c229833522a61c344b685e280eb1a5415540198d2a01bc751815705a600641039552803301bc7518f151f9e059424082d3033e458c0dc81ed223217ec30f902f050e1fe475c8075030a006483b86010cce020c8a9836f07f600fc442870b0dda0bbc2d3407583723c54817911900823f3c04d848f22a600fc385896d061a169c03d8f5f01ca4ac4018923700e901be0378f15018e3a8a0cbd27b078106261698157800602941e0414b80a23d7a09ac4530a450496143902e823711cc12940fd83be07448b184731f9d03de7f49161047e423a07ac0070f7903c607680e781aa046a068c8fb0496043a065c82906ce470a064cff9049646ea05ccb070b6a4792048c04101120322027c11128c1002e027800a811f42cc56990b880b30a4402c80910172023c02d800309d6032c35f916104963fa2047c28d051e0a4404740cba2ba092c7f240b98522016404886c10dae02e4146828f011f023c169824e8173016c00184eb22e6092c7fc4091851a0a3c148808f049e024416980a5002212e427080b88123093c146828f0522023c169824f051e3c8c148917f014a000c8d480fd02a611940484059849e0a341478291011e034402c80e7234a1b1406591a881cf1b1c36e80cb23750166148955300b2092c0c3819680b30a44369828f0d7a3c94146904100b21884131824d032e07049f3943e81a30a44aa9828d051e023c068824f030e039a068c28d051e0a44047824f235e467436591b30197000c169408f8372081410181f70586554c04780d101ce46740658f2a811f065c12585fb011e3af40a191a501ea3c8a047c24b0d8e023c0658ecc81cf092c0cd40d19d8a00143608ec68153183c00e40a5800e49ea043d13f062e3d6a03cc0f718920e5c631403980723ab48bb843722f900e601c8eab087245e201cc43502ad00ce00387b8805f00fc594400d9b6a165c078400780b6000c00681bb000e02340c280871b6a165c07883ef0b42016c0908029278a0622003c1cb037600340018087011a016c2c88007025200bc01c83c300660124026807905fa052c05492970a4a1984ae080d105e6039c4918aeb0bee191c31f80d309fe1bf4a768683110d01e6001802f0376021c003800d011a00e409483c300924b7c001802f0376021c003800d011a00e4094805b27d6149405293748073016c0d7843127d500be0dd800d0006021c046805b000e00bc28d8079095a1d5c0db84310cf2161c2b985971b6a16440948367015a4f142f6809f024a047407d835908f2015406980d50116123ca7681a7069e04d431682f3109600e20d3c5d30c361cc49d0865c80f300bc02d800d0006021c2c881bb0252069c03c81cd07fe1c520e6c00300b636d42cb83672872001c0a58829077e152429282fd01a20f1457141a7801a000c02d8007034e052c2cb8db5077e54642a782fd1291069e0dd800700b620a40d340d1856e0344ae082f303b23e9c35e8fa8810f021c01741cb86d600ba0e4c05d0651071682a8243216506ee00183ef00060034043802c835705241f5824904861b4c82a414982921b6c1d34149a2b21b5485940d981b242da015d0b722c61b248b5400d85f61574015939b001900ae92282fb0926126c0159213012f1f343da40878096021c02d406580ca0522015d39b000f001c001802b000e1bcc90a88af029d00ae8769380804349141bf9228800f001c17d85a1000e06ac01582fb02e6000c02d8499092606ec922937d011a4b941bf81c5245247ec2d78da91c1e43b4194814f013e0fbc44f8021238604841c588631b02025c2648214838b000c87692ce837706ac972800c8357016c07181390019038e2c3857b0b0215d4071402b800e00ac17d40e386fa038a0a5c1ab2b5d001e02d802f000600b404681bb0356001c03c81b7029616842cf851324b20f2a0ddc05b000600bc016808d000e06ec0a581b78eaa12b20a5c05b1b6a00b40db814b278906ee2b985a100320614a5f82bb0f12117c1514007800e00ba0dbc43d04261492003c003005a167402d814b0f6a166c0a793c5000e14920a5c5971b6a01240a5814d024212d42c880d5011506c618b83191f9d06ae165824b048e42ea0d3c21f0a4906962b885a115b1067e10182d28337)) (q (ReplayFast.packedGroup 6 0x10e01481f5014a000c09f806300b6010c2f680271609010e014806300b606941b581b28053018c16a80a50005005e00b802900a23f52014c0431e5d005e00b804321c1009e001822906fe15e42d0857f0eaa11543ab8759027e011c02d93c507ea07d40c7828d271a00a424984a709a212e47db812106c621fc107802712a500a62d08003278a1d5422a802900b6011c09080ad00123edc068887e8053168400193c50cba048408e94e5005101b676e824b1e45011e02382e880cb028c1fe40579bfe38841248e34809f02340368230808f0dac0314027899a13846b493b71acd000e02d8027008e15f4001804f000e3f5454b8017248a01461238012809f016c25080038006009c02d8009008f17bc1cf839319f9009e003802700b6011c1cb8008808f009c02d816124b2292c1cf8008804f011c92c8026808f001c0b085e90822016a022c6810025010e1248140807b0d44845403ba2b2422c11f8fe0806f026c04f80ae806b124c016402181c60082015c35901d5006600387b68027006485b8183002645ac015803d003212cc9eb84ef08f210bc01a8fcf005a23841bd809308be123c14d803a806b004c8b5925d0056004c8b5803d27ae006424788e1205e022485b914720ee099c2598479025200d40808ea3009e024201ac02b002645ac00c90b7006a00da01ec019216e060c00c8129075200ac009916b0966006485b808928c200da015c047003300ac00c403b9212454a017c13b00610066009916b03ea41dc00c902f02ce0ab401782d3037200ec78a80cf018e09e475184810082067c0fc82cf22c644647e786210bf6451c90c815307be0c843fc87fd107a0f3c1e9821720c60de43b781730786241c4428723007a1e2c37392a30ee100f60b5916e807700bc009815522d500be00c902f002645ac0178ea30076456c0678f150086458c31082591f9e17ec14b803d05a2080c88c817b287e1fd4444804522a6137c8b1915b0c9e13841fc916d0c2a1d4c03e87cd18d5011626c827e80870a5c2c5403d83720b4201dc2591f9e004c8b581f520ee00ec78a803d008625748a980830d19010e22c844f22c61a948a9403d9f9e06e4101838d0b8e44643f5896d061a05fc7af9153089e014201dc05d052e12cc9fa402f802645ac7088e1301aa031c8ad8f1501424f5c3e78d8b25c10066009916b12023a8c00c88e100dd0066009916b12020fc475140138026456c00c803d01aa3a8a00cd0b704ca004e0098ea30032034c85b402b800e065a009c01300321a540178201005500be017805d00321a544ee802a805f00640228013216e00bc81781e9007500be78a90b720ee199c01780130c46010c94240458026094c0098019216e010e241803b8d92458a00cc0130032093401d8ea303f2062201dc1570026006401d828f00dd00ee167824c803341dc00980190026012c01e8ea303f6078c817827b018e3c54044825916f600ec23c8100807b004c0fc8018805f00bc0dc8019002500be0dc8013216e00bc75181df01fa458c12984f6805f004c0dc88a5007a446409381b9023e42dc01786951c22384c83b804322c6071c81782a71275010e01e911902423d7c09381b90026012c08f954522da00bc78a8e111c26183423983010912217c32d880722a610bc20c403d802642dc01781b90d2a07740ed81c322c63a8c817811b0c5e0a9ca40402f802600bc75181b9007a006485b403d8372077c5649162805f004c0dc8019216e02240b68091007a00bc8b1403d83720114084805d00fe156c7088e1303ba071c88c902f1282044419a842328c100be56480128033055c169825880273f3c00c8013005e00f4751805d0372384470989dd22c607040eb8075205d00f60ec81d1037e010a017c02f007a006409490b701a63a8c048811119e500f601e802f005a42dc094801300323f3c34a8299044640bc8a380d31d46024408880570ff21fb40bf9153105e00aa02bd0b707c2034c751862300b61a5405a80f92232015c50282090055015e0b083bd099e338a01ec019005e00b485b8129006e01741948184806f034c751402f806e00bc751801300323f3c34a803d00b6049412787eb20ee0d0c817883700ca458c16881eb066e45bc1eb87bc807b055c16740379f9e00bc7518037002600640b2826305260a3c81790770c4651dc33380890ff21fb4092803b22a60fec302888503021bb403d8157007a25b416991190422169c18686091ebe01248e18509242a044c0d482e2807b3f3c131802f1d460064149902f28ee1fe43f68013024a00ec0ab87ff0fa200f48b786c50326458a01ed15300ae00dc001819322c610dc039403b891e013428f402f80320174009802f22c6081c4ee402f803200ec88c817b02ae004c7e7803d05a607b48a3902f05ce02240208b7b0ff2123c3f6802f22a500f67e785fb003200ec88c817b02ae05f43f5803d05a207b4817834302e900f6149828f205e0d0c83b403b82ae004c00c8fcf0242080c0cf8f5f00760b44149828f205e41dc1a195bd0fd6485c8b1401380321a541f88ea30026011c101803d2aa5011e06c915a807b3f3c0908f5f0076055c0cf8e111c2604d48a9860529c20c04217870d22da06c45cf803c802700647e791190026073c0eb81bd008742dc8b18837205d004e00c83f11d4644640bd805d1f9e) (q (ReplayFast.packedGroup 6 0x3fe00480dd01730e5c0214037822200da027c2e10086011409f85ab01862c143aa81a500de124c24787c1026a07ec340801903110116249804500de0b1400c959901ba013c2ae804280df2314008404f8d0201ba022c045009e05540068291003204fc0068229036e3a3c2998b04808b0374006846500860e5c022404f801a119401ac043006a0222021c05b008500d61cf8044801b049c006804f0096003601a808d0019013e027862700b6004407a8106816700440198106813314e4582400d801a00d2013c079004d01ae58380dc80c70514598815c80930dbc05980af072a02ea01ec5fd00c5009e0088184802b016c01e8049002a0a7c08c40158092009c0df81b301fe04bc00a404980d6012401e811880d702e42ed85d70132013438a8011004e06fc0d9805306ee04ac0e991c301ea064a024c027017206d42ed806a807b004401381c1037e014c0dc803d1096043c0968049091e06b42764049804e07040df8053007a212c0dc812d05360124086828f022e04c41b9957101b904c60988e4d027a3e4a086c027009206f4050832309d900f601381b3037e05bc024803d0255012605080ff021a06e40088027038206fc02987bf274a03d417a8049032504360088027038206fc02980f5021d009e08680270c2a54620acc3150111009e0268026821b013405081c2811f043404786e10d9e4592029d24702da0564029418581ea09b2089c6110c39043604791590d924572084c1130105021689d91370d7a44f201cc0390109018e7928f210d7a3c8a01ec10d0212018a01cc0830072137c0d5803c81b7036c0c781848227137c0cd40fb81f60e741cf811281f703ec1cc8c8083570dcc0add59901b9016602c80328093175c2e98048827701e40d285bc81df11bc09d40dd81de016c06e40ef8b66058c92c815a8007000c0044027814203ba00ac07b01fe15542cf8159251a00540138587083d037606e925914f103760af80dc816f02dc200413b82f612da006c501001901b60368f10805704ec01540c9819245ca010c02104ad065e33e81aa8287050c815401f8ada007a0c0c573030102e60268196803703a405c4015803600520e1c42f082d01a622e80688383113403441bf889e01a20dec44100d106ee2078068836b104c03441b3889601a20d8c55300d106be21380688337066c761410f821e0a2c0ec84f2835318fc34e86e4834b13a403441498292004a081c3eb002642d411e907480ef0aec9554001890614c403b8001139e12dc03481a5057208ec0818e0c834b16042bf8ded1bde10cc2b4418388c201a40d281a903063a120d4c43308723a0a0d2c461034a01a20d3c433086e00120d2d0cb1d0e10d4863419f8b7e511c219813315823e820cdd1a3086e464a0c7c18f0011065e2479264831346cc768843723350616845919d0486456206dc009030a036c0c484350486421a028c1c51a65010ea6a800680530044014804300a105d63c487850a5a14f407a8175167d064e7db8088819b3ca406690d2802f00cc22a8016831f0d4412188f7231d062676284352329061621c84331d6e090c73a40398072020a0b4c16921a9060e86284372195002602d800882ff0dbcadb40f1891e05fc07841818afe15e42c3850482ff126421d401f8aee007a0bad2cb05be334a08cc11902e905f688991150866445a099d0b3216a10cc858408588c202140344003800604cc1c7417b884601a20acc59f01fe15549a7815880f3155c0344003800601e2099c003026505d6001846c8207000c081415b8006056a08ac003022905ce001840482d7000c541416780061bc20b2c0030fb5055e00194da82ab000c3dd414d8006241a0a5c0031205051e00189ac8283000c4d541378006241209ac00305a504b600182d0824f000c16741258006316208fc0031a2904760018ca88237000c68941138006316a082c003195504060018d2281fb000c69240fb8006348207cc0031a5503ae0018d2e81c7000c68b40dd8006338a06cc00318c1035e0018bfa81ab000c60940d180062a2a067c0031511032e0018a86817b000c51b40bb80062a3205ac003151d02be0018a4c815b000c69840a580063192051c0031a5102760018c1681274cdc8d6402d8fae00b2044d27b08ea000c2ec40878cea00b2041c46100d101f603e806880ff1cac1d64075a59601a2039c46f26a601a202cc00300b101ae04c826080d301a402d806a808b0284249804480d3000c02d806924b20584540406f872e004a035c16300d3000c685925902be2a52031c09d0175002600187bd0011016e00184ce80b316642e040519ec60c640354043808600a2024c32f252206d2023c08706160dc2021c31506263dca014cffb1faa0c5c7a1402780060db2008c0030209001ea458003800e00a402d80a500060044013822907ea119c8f28454804f004405280030052016c22a930923ca03a49098727288209aa008c0a5000600a4031805b252e004417d86710a1a16841fa826f278a009c065401180c602940018b130e2a4a5c1b58029008e016c00b8dbb028e07d416681b30086016402485a1029a00442b040498052011c052805b002e01a4031800316261c541b582cd252e36ec0a3804300b23edc2ce81b3011a0d9c09f8171278a0b9402480fb0242470c1c5800905ee0e7c09b83312365) (ReplayFast.packedGroup 6 0x19c433680471c4238749cd8fb71faa485418c803b1ec605fc02b4047872a029a005c013062a0c5c7fb800b1ee1007603d804b0e29005e0238017003a447a000c0010851013600084ec809700040794041800210ea01fc00102d500f600081668077000492b403980024a9a01bc0012ab100d6000956680670004aae40318002514a017c001024900b600085648057000454f40278002047a012c0010239008e000811a80430004071401f821602c405b401d86223d8a006c0cf000700040088003023500260008d5a8007031405140018142000400f813500fa007c00080090006003404181bb0042008c148801d00de01d407a80ab019209cc36391b28047008400f800d000603c40414021801a007c00187d70105007e0008009026a000c00684df003e07e4010828f0522095401e4021800204d400f81f90006003401087d701b500860068001026a007c0fc806f0006126424d81090072025a00fc4df0006003400f8e2722b238a401d8fe100de092c8d1919d00b2008402780b2803f002426f800d003e069c01180ed00de010424d829d01ee025c06f802500860e5c0ad4025801a002400f81a70002137c01180ed053a072409a81ed0406100c13181b900063f2c815817d007e009437487eb2442518c7884025801a143420e82c88047000409a800d0012007c0d381ed0406100c32284df0372000c147829100463f2c8158f112aa645740be803f0e1602a41644023800200240b88135001a007c0d381ed0c82137c13181b900de168401b8329008601541cb839f004a009c01f86e90fd648840cc8dc52086370c0118142804f00240b88037001a010c34085a11fc636ac6d68fe9004700840c58096803f137c00f8023000200241488003001a453c01595528047137c00f8027004500ae3388112804f00040048291051e05c432384df000600340268499078601b48c0815307b60342011c0010012007c146828f04c604d40dc800d1fbe388c7128f1f22ee40e41259463231e1fe433880a90182008491e9191220a0c541939472803f003407684991fbe421411f914e8013049c000c2bb0012137c00680010116012c028808d00060864074847108be018c06190cc80130034001800104320024026801f011a11c422f80e900c6030c00f800d0006000410c808d01d20024026802508be03bc0bc848b092e04a40a482bb1bf243346fb90132182041c2c484cd2146086c1938177198a0e74082401f800200b4004c00d000600040a482bb003e040c02881970dba1334870800902f603ea00fc001001a0aec0018183008202fc10c8129011a117c07480ff003e00c4072835c803f0034001818300c201e4004801121b6438436980cc80030aec001800d085a126424681830002013c9be801f00c202540118069001214b401380650d25008e00682bb000612640c1801f00be0174000937d04c602a412a84df00ee04cc8688fa3218a3bf4411900f062a00fca31925f0dd1007e00682bb000612640c180410002023412a829d006213ec00f84df1c1e0084015401f800219c40278499085a000c006801f00d20024296802700ca117c07786b2803f000c00684fb0002013c338849b085a14dc0bd802101661acc04b813b002209b2000c00d0576000c24c81830082126c14e842d0002019c0cf8d9f047216fca238023001206bc0bd86930ef6472c01792288013000c006807901e9000600682bb000612640c18041091a126c286829d085a0d7c1138613003e0004038808f021a04e405c4005a1ce42f43b190e08007028400180a1000a137c26680330012003401a845f01de03ea01ac00d00e603ea019c033010e04d40fd820701cd00ce303829d085a00d40534005801a028415d80051be237bc01985bf00a205b4306850d085a0432019c0a10066181c00e403381420034002867501150016006813503f6001406e806f01ed00160068127026a081c00281fb00660a3c27180c700d9037609a820703f600340768607085a06340c0817500b101e603c8068801b0034050406380c60372001c36f000504360ca80dc820f146406e401b8036037207fc82901b903ae28180dc814f029c06e40e986de151a060c36f0a4902ce90980dc80ff01fc06e409fa3ca037204dd29701b902661d680dc8123030406e4065a612037202bd40901b9013e1b79244808b03a406e4035869e0372019c22b01b9009609f80dc803355048b44017808e45d2007c2a501b20e54075400d8006016c09f800d001e055c09f800d0022124c0228017160a00cc02b40178022124c022803300c9003e2998098801b011424987550166003402284930136006400b80250eaa1674094800f006a10243aa859d0eae079c0fe833d277a0aa201ac09100ba00aa007c5790afe026c422802b001d009609192de802f04fc0228493002d006609f8493008a009400bcdb50b2e2c143aa801705c2006401a4025813e01142498129001a0f0c33a8045092604a4248800d030e00940f2804e804b04fc0a78187004a0684194404f89220114249848f001a098c07f81a5009d03fe15d816901871a04021404f802204fc0a7844301ea041a022c00d04c604d4022816d0186078c3e081fb091e1244249806f006e03fc09f804f029e110c083815500661d545824107801211e402186812a820e148cd83032095)))) (q (q (ReplayFast.packedGroup 4 0x1cdc89d40058016004c00080f502c613542ca867f01b203540028019111e201400780eb0e8e03843b286f9002d002e26a80f50016004c0b1801500334c6c14f80fc802b058c15a84d50cfe223c449880511721b9c1dd8695015a027c007c00f2799004e0b180d0801719fc26a8595146a224c45c800b0352223c00080f5056a47cc2d283bb12961a5434c863d0c86004c04f81630cfe005437c89b0802b05040a3880510c2165433f80152a3a11fc3b290e7237a1d2c12d85d10cb2020200ac7050149004e31e859509aa28d444788050a9a19fc3a68345164a1d9437c87030e6e0214856913104b60054040958f2255002e15986490dd500060b98000800b01041cf8012800301bc01680010082004c1cf8088800300b400e8005000200cc0054001800a00b400e80010017004c8de81591fed000600e8005000200dc09080891f6e00a490a88768003002c002801d000242f487381591f5900060008611002a00c4136400185820074084800101a60594769400580160074002825f0031001600e802d04b2014c9cd91bd000a1b84160809302ca0006a09850f000206c2005c00b005b19fc00e8089005a0e541cd809b007e058493d8022805b45d438495190059002e044801d001646f48ba80390ce219b4023400b803a002c01b80390c0e) (ReplayFast.packedGroup 3 0x28c07a829f020200d438191ad009a022400f80168007000400180f501120d540c84003800a000c92c8ab48007057c001400582c2000407a800b000a004c00a80190b2a135451a888f100a19fc3b28747111a20e42a6889111162eb444988b9001e03ac00d87e10345006e04e809f00fe01ac00d804501321aac0ce90430636035a00cc00501ea1c14044401589aa00142a6867f07ca03d404440138b2a13540028a35111e201400980492799004e2ca84d5000a28d444988b91122222c4478805111a20e42a6800b000203d400781630b2a052c0a680bd012202d41128631175a20cc38283a0801f19fc02089592a3a)) (q (ReplayFast.packedGroup 2 0x440009239017500160a880110002001a001c0030042000c02d81630011000e002800300b6057c92c802a800b058c001c05b004613842c78011004e03d42a68a35111a223c4488839100a222c017870505fe106c5d68025008a00f2000c005000203d433f8003001a028c26c800b053e5594080400b801a) (q (ReplayFast.packedGroup 1 0x16c00180050f4e0002002c05b0006004400080f924b2000c2c684d9000a004408a816101a204dc51a804b1122032c4458939015d001600180050006) (ReplayFast.packedGroup 0 0x492c80428003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32883 : (runProg 6 (evenMask 217) (s32883,get4 s32883 0) p32883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h76 h78 h90 h94 h95 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7492 u94 94),(R u1 Z3 1)⟩,⟨Z1031,Z5196,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5532,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3719,(R Z7607 u95 95),Z194⟩,⟨Z1164,Z5268,Z1164,Z1164⟩,⟨(R Z1966 u6 6),(R (R Z5636 u90 90) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2749 56),(R Z6820 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z500 76),Z4212,(R Z7708 u95 95),(R u76 Z500 76)⟩,⟨Z1315,Z5362,Z1315,Z1315⟩,⟨Z2176,(R Z5751 u124 124),Z2176,Z2176⟩,⟨Z2957,Z7114,Z2957,Z2957⟩⟩,⟨⟨Z907,(R Z4504 u124 124),(R Z7805 u95 95),Z907⟩,⟨(R (R Z1513 u94 94) u95 95),Z5444,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),Z5972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7406,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7526,(R u65 Z25 65)⟩,⟨Z1068,Z5213,Z1068,Z1068⟩,⟨(R u43 Z1789 43),(R Z5569 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z6600 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3773,(R Z7635 u95 95),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1195 u95 95),(R Z5289 u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2006,(R Z5660 u124 124),Z2006,Z2006⟩,⟨(R u56 Z2796 56),(R Z6851 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u76 Z605 76),Z4252,(R Z7743 u95 95),(R u76 Z605 76)⟩,⟨Z1365,Z5382,Z1365,Z1365⟩,⟨(R u43 Z2223 43),(R Z5772 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),Z7158,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z968,Z4568,Z7835,Z968⟩,⟨(R Z1540 u14 14),Z5465,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6302,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3276,Z7427,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,Z7554,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1102,Z5230,Z1102,Z1102⟩,⟨Z1864,(R Z5593 u90 90),Z1864,Z1864⟩,⟨(R u56 Z2634 56),Z6742,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z349 u72 72),Z3843,(R Z7663 u95 95),(R Z349 u72 72)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5314 u90 90),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2051,(R Z5685 u126 126),Z2051,Z2051⟩,⟨(R u56 Z2843 56),Z6872,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4370 u90 90),(R (R Z7769 u94 94) u95 95),(R u109 Z657 109)⟩,⟨(R Z1409 u95 95),Z5402,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2240 107),(R Z5805 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3076,Z7200,Z3076,Z3076⟩⟩,⟨⟨Z993,Z4626,Z993,Z993⟩,⟨Z1586,Z5483,Z1586,Z1586⟩,⟨(R Z2485 u80 80),(R Z6368 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3320,Z7449,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z7579 u94 94),(R u65 Z118 65)⟩,⟨(R Z1143 u94 94),Z5249,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,(R (R Z5614 u90 90) u124 124),Z1886,Z1886⟩,⟨Z2681,Z6794,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7684,(R u65 Z434 65)⟩,⟨Z1279,(R Z5340 u90 90),Z1279,Z1279⟩,⟨(R u56 (R u8 Z2069 8) 56),Z5711,(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2859 56),Z7078,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4448 u90 90),(R Z7786 u94 94),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1438 u12 12),Z5424,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2301 45),(R Z5836 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3173,(R Z7263 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z1009,(R Z4688 u126 126),Z1009,Z1009⟩,⟨(R u16 Z1633 16),(R Z5507 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z6446,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7474,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3522,Z7499,(R u1 Z8 1)⟩,⟨Z1035,Z5200,Z1035,Z1035⟩,⟨Z1755,Z5541,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z6562,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3737,Z7616,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1168,Z5272,Z1168,Z1168⟩,⟨Z1975,(R Z5642 u90 90),Z1975,Z1975⟩,⟨(R (R Z2781 u120 120) u126 126),Z6825,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4216,Z7723,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1319,Z5367,Z1319,Z1319⟩,⟨Z2197,Z5755,Z2197,Z2197⟩,⟨Z2965,(R Z7128 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z931 u90 90),Z4520,(R Z7810 u95 95),(R Z931 u90 90)⟩,⟨(R Z1517 u94 94),(R Z5451 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2328 109),Z6006,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3263 u95 95),Z7411,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R Z7532 u94 94),(R u65 Z29 65)⟩,⟨Z1082,Z5217,Z1082,Z1082⟩,⟨(R u107 Z1827 107),(R Z5575 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3800,(R Z7644 u95 95),(R u8 Z309 8)⟩,⟨(R Z1199 u95 95),(R Z5295 u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2021,Z5664,Z2021,Z2021⟩,⟨Z2828,(R Z6855 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4278,Z7752,(R (R u76 Z612 76) u80 80)⟩,⟨Z1377,(R Z5387 u124 124),Z1377,Z1377⟩,⟨(R u107 Z2227 107),(R Z5780 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z7162,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z980,(R Z4584 u126 126),Z7839,Z980⟩,⟨Z1573,(R Z5470 u124 124),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6320 u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3280,Z7431,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,Z7562,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1110,(R Z5235 u90 90),Z1110,Z1110⟩,⟨Z1873,(R Z5598 u90 90),Z1873,Z1873⟩,⟨(R u56 Z2646 56),Z6758,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u8 Z359 8),Z3859,Z7669,(R u8 Z359 8)⟩,⟨Z1238,Z5321,Z1238,Z1238⟩,⟨(R u8 Z2056 8),(R Z5695 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2847 56),Z6876,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4392,(R (R Z7773 u94 94) u95 95),(R u109 Z664 109)⟩,⟨Z1413,Z5407,Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R (R Z5814 u124 124) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3108 45),(R Z7230 u95 95),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z997,(R Z4640 u124 124),Z997,Z997⟩,⟨Z1590,Z5488,Z1590,Z1590⟩,⟨(R u49 Z2492 49),Z6404,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R (R Z7453 u94 94) u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7591,(R u65 Z128 65)⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨Z1890,(R Z5619 u90 90),Z1890,Z1890⟩,⟨(R u49 Z2700 49),Z6801,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R Z7688 u94 94),(R u65 Z449 65)⟩,⟨(R Z1301 u90 90),(R Z5344 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2086,Z5719,Z2086,Z2086⟩,⟨(R u56 Z2865 56),(R Z7086 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4460 u90 90) u124 124),(R Z7790 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u76 Z1447 76),(R Z5429 u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2311 45),(R Z5845 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3181,Z7276,Z3181,Z3181⟩⟩,⟨⟨Z1019,(R Z4700 u124 124),Z1019,Z1019⟩,⟨Z1643,(R Z5512 u90 90),Z1643,Z1643⟩,⟨(R u113 Z2517 113),(R Z6460 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z7478,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3553,Z7507,(R u1 Z16 1)⟩,⟨Z1039,(R Z5205 u124 124),Z1039,Z1039⟩,⟨Z1772,Z5546,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z6586 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,Z7623,(R u65 Z231 65)⟩,⟨Z1178,Z5277,Z1178,Z1178⟩,⟨(R u70 Z1984 70),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2785 u126 126),(R Z6839 u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4228,(R (R Z7733 u94 94) u95 95),(R u107 Z551 107)⟩,⟨Z1323,Z5372,Z1323,Z1323⟩,⟨Z2203,Z5762,Z2203,Z2203⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7139 u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z936,Z4536,Z7821,Z936⟩,⟨Z1523,Z5455,Z1523,Z1523⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,Z7417,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3598,(R Z7536 u94 94),(R u65 Z34 65)⟩,⟨Z1091,(R Z5222 u90 90),Z1091,Z1091⟩,⟨Z1841,(R (R Z5584 u124 124) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2612 113),Z6694,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3825,(R Z7653 u94 94),Z341⟩,⟨(R u8 Z1207 8),(R Z5301 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2029,(R Z5669 u124 124),Z2029,Z2029⟩,⟨Z2833,(R Z6859 u95 95),Z2833,Z2833⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4316,Z7758,(R (R u76 Z616 76) u80 80)⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R Z5787 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3047 u124 124),Z7167,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z984,Z4592,Z7844,Z984⟩,⟨Z1577,Z5474,Z1577,Z1577⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3284 56),(R Z7435 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7570 u95 95),(R u65 Z70 65)⟩,⟨Z1125,(R Z5239 u90 90),Z1125,Z1125⟩,⟨Z1877,(R (R Z5605 u90 90) u124 124),Z1877,Z1877⟩,⟨Z2664,Z6783,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z363 8),Z3863,Z7676,(R u8 Z363 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5326,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u56 Z2061 56),(R Z5700 u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2851 56),Z6880,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z724,(R Z4412 u124 124),(R Z7777 u94 94),Z724⟩,⟨Z1420,(R (R Z5415 u124 124) u126 126),Z1420,Z1420⟩,⟨(R u107 Z2269 107),Z5823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z7238,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1001,Z4652,Z1001,Z1001⟩,⟨Z1594,Z5494,Z1594,Z1594⟩,⟨(R u49 Z2505 49),(R Z6416 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z7458 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3686,(R Z7598 u94 94),(R u8 Z160 8)⟩,⟨Z1155,Z5258,Z1155,Z1155⟩,⟨(R u109 Z1924 109),(R Z5624 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z6809 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3886,Z7695,(R (R Z480 u12 12) u14 14)⟩,⟨Z1306,(R (R Z5350 u90 90) u126 126),Z1306,Z1306⟩,⟨(R (R Z2101 u72 72) u120 120),Z5731,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u113 Z2924 113),Z7102,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R Z7794 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1467,(R Z5433 u90 90),Z1467,Z1467⟩,⟨(R u109 Z2315 109),(R (R Z5860 u124 124) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3232,Z7289,Z3232,Z3232⟩⟩,⟨⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5516 u90 90),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),Z6472,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,Z7482,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7514 u95 95),(R u65 Z21 65)⟩,⟨Z1063,(R Z5209 u90 90),Z1063,Z1063⟩,⟨Z1780,(R Z5556 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z6594 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3764,Z7628,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1186,(R Z5283 u126 126),Z1186,Z1186⟩,⟨(R u70 Z1988 70),Z5655,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2791 56),Z6847,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4244 u124 124),(R Z7737 u94 94),(R u107 Z558 107)⟩,⟨Z1327,Z5376,Z1327,Z1327⟩,⟨(R u43 Z2212 43),Z5767,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7143 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z959,Z4550,Z7828,Z959⟩,⟨Z1530,(R Z5461 u124 124),Z1530,Z1530⟩,⟨(R u109 Z2357 109),(R Z6134 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3271,Z7422,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3608,Z7546,(R u1 Z39 1)⟩,⟨Z1096,Z5226,Z1096,Z1096⟩,⟨Z1856,(R Z5588 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6710,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z345,Z3829,(R Z7657 u94 94),Z345⟩,⟨(R u8 Z1215 8),Z5306,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2046,(R Z5678 u126 126),Z2046,Z2046⟩,⟨(R Z2837 u120 120),Z6866,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4352,Z7764,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1400,Z5396,Z1400,Z1400⟩,⟨(R u107 Z2236 107),(R Z5794 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3070,Z7190,Z3070,Z3070⟩⟩,⟨⟨Z989,(R Z4612 u124 124),Z7848,Z989⟩,⟨Z1582,(R Z5479 u126 126),Z1582,Z1582⟩,⟨Z2478,Z6346,Z2478,Z2478⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7444 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,Z7574,(R u1 Z100 1)⟩,⟨(R u70 Z1133 70),(R (R Z5245 u90 90) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1882,(R Z5609 u90 90),Z1882,Z1882⟩,⟨(R Z2677 u120 120),Z6788,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3874,Z7680,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1258,Z5330,Z1258,Z1258⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z5707 u126 126),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2855 56),Z7070,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z4428 u90 90),(R Z7782 u94 94),(R (R Z774 u80 80) u95 95)⟩,⟨Z1431,Z5419,Z1431,Z1431⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5829 u124 124),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3151 109),Z7255,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1005,(R Z4668 u126 126),Z1005,Z1005⟩,⟨Z1627,(R Z5500 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R Z7463 u95 95),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3712,(R Z7602 u94 94),(R u76 Z181 76)⟩,⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z1943,(R (R Z5630 u90 90) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6813,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4202 u90 90),(R Z7702 u94 94),(R (R Z485 u12 12) u14 14)⟩,⟨Z1311,Z5356,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7109 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z898,Z4488,(R Z7798 u95 95),Z898⟩,⟨Z1481,(R (R Z5440 u90 90) u124 124),Z1481,Z1481⟩,⟨(R u109 Z2320 109),(R Z5867 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3238,Z7401,Z3238,Z3238⟩⟩,⟨⟨Z1027,(R Z4732 u126 126),Z1027,Z1027⟩,⟨(R (R Z1677 u80 80) u94 94),Z5521,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2525 49),Z6480,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,Z7487,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7494,(R u1 Z4 1)⟩,⟨Z1032,Z5197,Z1032,Z1032⟩,⟨Z1731,Z5537,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z6550,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R Z7608 u95 95),(R u1 Z206 1)⟩,⟨Z1165,Z5269,Z1165,Z1165⟩,⟨(R Z1967 u6 6),(R Z5638 u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2750 56),Z6822,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4213,(R Z7710 u95 95),(R u78 Z503 78)⟩,⟨Z1316,Z5363,Z1316,Z1316⟩,⟨Z2177,(R Z5752 u126 126),Z2177,Z2177⟩,⟨Z2958,Z7115,Z2958,Z2958⟩⟩,⟨⟨Z908,(R Z4506 u126 126),(R Z7806 u95 95),Z908⟩,⟨(R (R Z1514 u94 94) u95 95),Z5445,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u95 95),Z7407,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,Z7527,(R u65 Z26 65)⟩,⟨Z1070,Z5214,Z1070,Z1070⟩,⟨(R u107 Z1815 107),(R Z5570 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z6630,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3774,Z7639,(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1196 u95 95),(R Z5290 u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2017,(R Z5661 u126 126),Z2017,Z2017⟩,⟨(R u56 Z2797 56),(R Z6852 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4261 u90 90),(R Z7744 u95 95),(R u76 Z606 76)⟩,⟨Z1368,Z5383,Z1368,Z1368⟩,⟨(R u43 Z2224 43),Z5774,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3011 43),Z7159,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z970,Z4570,Z7836,Z970⟩,⟨Z1541,Z5466,Z1541,Z1541⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6304,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3277,Z7428,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7556,(R u65 Z63 65)⟩,⟨Z1104,(R Z5232 u124 124),Z1104,Z1104⟩,⟨Z1866,(R (R Z5595 u90 90) u124 124),Z1866,Z1866⟩,⟨(R u56 Z2639 56),Z6743,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3847,(R Z7665 u95 95),(R Z350 u72 72)⟩,⟨Z1228,Z5315,Z1228,Z1228⟩,⟨(R u8 Z2053 8),Z5686,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u56 Z2844 56),Z6873,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4378,(R (R Z7770 u94 94) u95 95),(R u109 Z659 109)⟩,⟨Z1410,Z5403,Z1410,Z1410⟩,⟨(R u107 Z2241 107),Z5806,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,Z7201,Z3077,Z3077⟩⟩,⟨⟨Z994,Z4628,Z994,Z994⟩,⟨Z1587,(R Z5485 u124 124),Z1587,Z1587⟩,⟨(R Z2486 u80 80),Z6378,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,Z7450,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,Z7584,(R u65 Z125 65)⟩,⟨Z1148,Z5250,Z1148,Z1148⟩,⟨Z1887,(R (R Z5615 u90 90) u126 126),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z6797 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7685,(R u65 Z437 65)⟩,⟨Z1293,(R Z5341 u90 90),Z1293,Z1293⟩,⟨Z2076,Z5712,Z2076,Z2076⟩,⟨(R u56 Z2860 56),Z7079,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4450 u90 90),(R Z7787 u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1439 u12 12),Z5425,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2306 45),(R Z5837 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3176,(R Z7264 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1016,Z4690,Z1016,Z1016⟩,⟨(R u16 Z1637 16),(R Z5508 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2514 113),Z6450,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7475,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R Z7503 u94 94),(R u1 Z9 1)⟩,⟨Z1036,Z5201,Z1036,Z1036⟩,⟨Z1756,Z5542,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z6572 u94 94) u95 95),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3756,Z7618,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1173,(R Z5274 u124 124),Z1173,Z1173⟩,⟨(R u70 Z1976 70),(R (R Z5644 u90 90) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6827,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4218,Z7725,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1320,Z5368,Z1320,Z1320⟩,⟨Z2200,Z5756,Z2200,Z2200⟩,⟨Z2968,Z7132,Z2968,Z2968⟩⟩,⟨⟨Z932,Z4524,(R Z7813 u95 95),Z932⟩,⟨(R Z1518 u95 95),(R Z5452 u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3264,Z7413,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7533 u94 94),(R u65 Z30 65)⟩,⟨Z1083,(R Z5219 u124 124),Z1083,Z1083⟩,⟨(R u107 Z1828 107),(R Z5578 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3813,Z7650,(R u8 Z310 8)⟩,⟨(R Z1200 u95 95),(R Z5296 u126 126),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2023,Z5665,Z2023,Z2023⟩,⟨Z2830,(R Z6856 u95 95),Z2830,Z2830⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4280,Z7753,(R (R u76 Z613 76) u80 80)⟩,⟨Z1383,(R Z5388 u126 126),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z5781 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z7163,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z981,Z4585,Z7841,Z981⟩,⟨Z1574,(R Z5471 u126 126),Z1574,Z1574⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6326,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u56 Z3281 56),Z7432,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,Z7563,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1113,(R Z5236 u90 90),Z1113,Z1113⟩,⟨Z1874,(R Z5599 u90 90),Z1874,Z1874⟩,⟨(R u56 Z2647 56),Z6779,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z360 8),Z3860,Z7673,(R u8 Z360 8)⟩,⟨(R Z1249 u120 120),Z5322,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2057 56),(R Z5696 u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2848 56),Z6877,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4396,(R (R Z7774 u94 94) u95 95),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1414,(R Z5409 u124 124),Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R Z5815 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3111 45),Z7233,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z998,(R Z4642 u126 126),Z998,Z998⟩,⟨Z1591,(R Z5491 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z6406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,(R Z7455 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7592,(R u65 Z130 65)⟩,⟨Z1152,(R Z5255 u124 124),Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R Z5620 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6802,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3883,(R Z7689 u95 95),Z455⟩,⟨(R Z1302 u90 90),(R Z5346 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z5723 u126 126),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2866 56),Z7091,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4462 u90 90) u126 126),(R Z7791 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u76 Z1456 76),Z5430,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2312 45),(R Z5852 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,Z7282,Z3182,Z3182⟩⟩,⟨⟨Z1020,(R Z4702 u126 126),Z1020,Z1020⟩,⟨Z1647,(R Z5513 u90 90),Z1647,Z1647⟩,⟨(R u113 Z2518 113),(R Z6464 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7479,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z7508,(R u1 Z18 1)⟩,⟨Z1040,(R Z5206 u126 126),Z1040,Z1040⟩,⟨Z1773,(R Z5548 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2555 113),(R Z6588 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7624,(R u65 Z232 65)⟩,⟨Z1180,Z5279,Z1180,Z1180⟩,⟨(R u70 Z1985 70),(R (R Z5651 u90 90) u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6842,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R Z7734 u94 94),(R u107 Z554 107)⟩,⟨Z1324,Z5373,Z1324,Z1324⟩,⟨Z2204,Z5763,Z2204,Z2204⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7140 u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z941,(R Z4544 u124 124),Z7822,Z941⟩,⟨Z1524,Z5456,Z1524,Z1524⟩,⟨(R u45 Z2335 45),Z6122,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3268,Z7418,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3601,(R Z7538 u94 94),Z35⟩,⟨Z1093,Z5223,Z1093,Z1093⟩,⟨Z1849,(R Z5585 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z6698,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z342,Z3826,(R Z7654 u94 94),Z342⟩,⟨(R u56 Z1208 56),Z5302,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R Z5670 u126 126),Z2032,Z2032⟩,⟨(R Z2834 u120 120),(R Z6861 u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4336,Z7759,(R (R u76 Z617 76) u80 80)⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z5789,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3063,Z7168,Z3063,Z3063⟩⟩,⟨⟨Z985,Z4596,Z7845,Z985⟩,⟨Z1578,Z5475,Z1578,Z1578⟩,⟨Z2435,Z6334,Z2435,Z2435⟩,⟨Z3300,Z7441,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7571,(R u65 Z71 65)⟩,⟨(R u70 Z1127 70),(R Z5241 u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1879,(R (R Z5606 u90 90) u126 126),Z1879,Z1879⟩,⟨Z2670,(R Z6784 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3866,Z7677,(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5327 u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u8 Z2062 8),Z5701,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2852 56),Z6883,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4416 u126 126),(R Z7778 u94 94),(R u16 Z732 16)⟩,⟨Z1422,(R Z5416 u124 124),Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R Z5825 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),(R Z7239 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1002,Z4654,Z1002,Z1002⟩,⟨Z1597,(R Z5496 u124 124),Z1597,Z1597⟩,⟨(R u113 Z2506 113),(R Z6418 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7459 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3707,(R Z7599 u94 94),(R Z165 u12 12)⟩,⟨Z1156,Z5260,Z1156,Z1156⟩,⟨(R u109 Z1925 109),(R Z5626 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z6810 u95 95),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4192,(R (R Z7697 u94 94) u95 95),(R (R Z481 u12 12) u14 14)⟩,⟨Z1308,(R Z5351 u90 90),Z1308,Z1308⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5738,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7103,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R Z7795 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1468,(R Z5435 u90 90),Z1468,Z1468⟩,⟨(R u109 Z2316 109),(R Z5861 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3234,Z7292,Z3234,Z3234⟩⟩,⟨⟨Z1024,(R (R Z4722 u124 124) u126 126),Z1024,Z1024⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R Z5518 u90 90) u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨Z2522,Z6474,Z2522,Z2522⟩,⟨Z3495,Z7483,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7520,(R u65 Z22 65)⟩,⟨Z1064,Z5210,Z1064,Z1064⟩,⟨Z1781,Z5560,Z1781,Z1781⟩,⟨Z2574,(R Z6597 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3765,Z7629,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1187,Z5284,Z1187,Z1187⟩,⟨(R u70 Z1989 70),Z5656,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2792 56),(R (R Z6848 u94 94) u95 95),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4246 u126 126),(R Z7738 u94 94),(R u76 Z593 76)⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z5768,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7144 u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z960,Z4556,Z7829,Z960⟩,⟨Z1532,(R Z5462 u126 126),Z1532,Z1532⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6182,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u56 Z3272 56),Z7423,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7548,(R u1 Z43 1)⟩,⟨Z1097,Z5227,Z1097,Z1097⟩,⟨Z1858,(R Z5589 u90 90),Z1858,Z1858⟩,⟨Z2626,Z6735,Z2626,Z2626⟩⟩,⟨⟨Z346,Z3830,(R Z7658 u94 94),Z346⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5310 u124 124) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2047,Z5679,Z2047,Z2047⟩,⟨(R Z2838 u120 120),Z6869,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4360 u124 124),Z7765,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1401,Z5398,Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z5799 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3073,Z7191,Z3073,Z3073⟩⟩,⟨⟨Z990,(R Z4616 u126 126),Z7850,Z990⟩,⟨Z1583,Z5480,Z1583,Z1583⟩,⟨Z2482,Z6348,Z2482,Z2482⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7445 u95 95),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7575,(R u1 Z104 1)⟩,⟨Z1134,(R Z5246 u90 90),Z1134,Z1134⟩,⟨Z1883,(R Z5610 u90 90),Z1883,Z1883⟩,⟨(R Z2678 u124 124),Z6789,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3875,Z7681,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1275,Z5335,Z1275,Z1275⟩,⟨(R u56 Z2066 56),Z5708,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2856 56),(R Z7073 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z4430 u90 90),(R Z7783 u94 94),(R (R Z775 u80 80) u95 95)⟩,⟨(R Z1434 u12 12),Z5420,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5830 u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3153 u126 126),Z7256,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1006,Z4672,Z1006,Z1006⟩,⟨(R u16 Z1628 16),(R Z5501 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R Z7464 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3713,(R Z7604 u94 94),(R u76 Z182 76)⟩,⟨Z1161,(R Z5265 u124 124),Z1161,Z1161⟩,⟨Z1949,(R Z5631 u90 90),Z1949,Z1949⟩,⟨(R u113 Z2726 113),Z6814,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4204 u90 90),(R Z7703 u94 94),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1312,Z5358,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5744 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2947,(R Z7110 u95 95),Z2947,Z2947⟩⟩,⟨⟨Z904,Z4494,(R Z7799 u95 95),Z904⟩,⟨Z1489,(R (R Z5441 u90 90) u126 126),Z1489,Z1489⟩,⟨(R u109 Z2321 109),(R Z5868 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,(R Z7402 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z1028,Z5193,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5522,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,Z7488,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,Z7496,(R u1 Z5 1)⟩,⟨Z1033,Z5198,Z1033,Z1033⟩,⟨Z1742,(R Z5539 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3733,Z7612,(R u1 Z211 1)⟩,⟨Z1166,Z5270,Z1166,Z1166⟩,⟨(R Z1969 u6 6),(R (R Z5640 u90 90) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2754,Z6823,Z2754,Z2754⟩⟩,⟨⟨Z512,Z4214,Z7712,Z512⟩,⟨Z1317,Z5364,Z1317,Z1317⟩,⟨Z2178,Z5753,Z2178,Z2178⟩,⟨Z2959,Z7116,Z2959,Z2959⟩⟩,⟨⟨Z922,(R Z4508 u126 126),(R Z7807 u95 95),Z922⟩,⟨(R (R Z1515 u94 94) u95 95),Z5447,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),Z5982,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u95 95),Z7408,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,Z7529,(R u65 Z27 65)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R u107 Z1818 107),Z5572,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2590 49),Z6632,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3797,Z7641,Z300⟩,⟨Z1197,Z5291,Z1197,Z1197⟩,⟨Z2018,Z5662,Z2018,Z2018⟩,⟨Z2813,(R Z6853 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u76 Z607 76),(R Z4262 u90 90),(R Z7746 u95 95),(R u76 Z607 76)⟩,⟨Z1369,Z5384,Z1369,Z1369⟩,⟨(R u43 Z2225 43),(R Z5776 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7160,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z971,Z4572,Z7837,Z971⟩,⟨(R Z1543 u14 14),Z5467,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u56 Z3278 56),Z7429,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7557,(R u65 Z64 65)⟩,⟨Z1106,(R Z5233 u126 126),Z1106,Z1106⟩,⟨Z1869,(R (R Z5596 u90 90) u126 126),Z1869,Z1869⟩,⟨(R u56 Z2640 56),Z6744,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z351 u72 72),Z3854,Z7667,(R Z351 u72 72)⟩,⟨Z1229,Z5316,Z1229,Z1229⟩,⟨Z2054,(R Z5691 u126 126),Z2054,Z2054⟩,⟨(R u56 Z2845 56),Z6874,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u109 Z660 109),Z4384,(R (R Z7771 u94 94) u95 95),(R u109 Z660 109)⟩,⟨(R Z1411 u95 95),(R Z5405 u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2243 43),(R Z5808 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3078,Z7220,Z3078,Z3078⟩⟩,⟨⟨Z995,Z4630,Z995,Z995⟩,⟨Z1588,(R Z5486 u126 126),Z1588,Z1588⟩,⟨(R u49 Z2490 49),Z6380,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,Z7451,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z7588 u94 94),(R u65 Z126 65)⟩,⟨Z1149,Z5251,Z1149,Z1149⟩,⟨Z1888,(R Z5616 u90 90),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6798 u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7686,(R u65 Z440 65)⟩,⟨Z1296,(R Z5342 u90 90),Z1296,Z1296⟩,⟨Z2077,(R Z5714 u124 124),Z2077,Z2077⟩,⟨(R u56 Z2861 56),Z7081,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4452 u90 90),(R Z7788 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1444,Z5426,Z1444,Z1444⟩,⟨(R u45 Z2307 45),(R Z5841 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3179,(R Z7267 u95 95),Z3179,Z3179⟩⟩,⟨⟨Z1017,Z4692,Z1017,Z1017⟩,⟨(R u16 Z1639 16),(R Z5509 u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),Z6454,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7476,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R Z7504 u95 95),(R u1 Z11 1)⟩,⟨Z1037,Z5202,Z1037,Z1037⟩,⟨Z1768,Z5543,Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R Z6578 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3758,Z7619,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1175,(R Z5275 u126 126),Z1175,Z1175⟩,⟨(R u70 Z1979 70),(R (R Z5645 u90 90) u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2783 u120 120),(R Z6830 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4220,Z7728,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1321,(R Z5370 u124 124),Z1321,Z1321⟩,⟨Z2201,(R Z5758 u124 124),Z2201,Z2201⟩,⟨Z2971,Z7133,Z2971,Z2971⟩⟩,⟨⟨(R Z933 u90 90),Z4528,(R Z7817 u95 95),(R Z933 u90 90)⟩,⟨Z1520,Z5453,Z1520,Z1520⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3265,(R Z7414 u94 94),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7534 u94 94),(R u65 Z31 65)⟩,⟨Z1089,(R Z5220 u126 126),Z1089,Z1089⟩,⟨Z1833,(R Z5579 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6678,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z326,Z3817,Z7651,Z326⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨Z2025,Z5666,Z2025,Z2025⟩,⟨Z2831,(R Z6857 u95 95),Z2831,Z2831⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4288,Z7754,(R (R u76 Z614 76) u80 80)⟩,⟨Z1385,Z5389,Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z5782,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),Z7164,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z982,Z4587,Z7842,Z982⟩,⟨Z1575,Z5472,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6328,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u56 Z3282 56),Z7433,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,Z7566,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1122,(R Z5237 u90 90),Z1122,Z1122⟩,⟨Z1875,(R Z5602 u90 90),Z1875,Z1875⟩,⟨Z2648,Z6780,Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3861,Z7674,(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5324 u124 124),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2059 8) 56),Z5697,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2849 56),Z6878,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4400,(R (R Z7775 u94 94) u95 95),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1415,(R Z5410 u126 126),Z1415,Z1415⟩,⟨(R u43 Z2248 43),Z5818,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3115 45),Z7234,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z999,(R Z4644 u126 126),Z999,Z999⟩,⟨Z1592,(R Z5492 u126 126),Z1592,Z1592⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,(R Z7456 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z7593,Z139⟩,⟨Z1153,(R Z5256 u126 126),Z1153,Z1153⟩,⟨(R u45 Z1899 45),(R (R Z5622 u90 90) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),Z6805,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,Z3884,Z7692,Z459⟩,⟨(R Z1304 u90 90),(R Z5347 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5727,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2893,Z7095,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4464 u90 90) u126 126),(R Z7792 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5431 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2313 109),(R Z5854 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3184,Z7285,Z3184,Z3184⟩⟩,⟨⟨Z1021,(R Z4704 u126 126),Z1021,Z1021⟩,⟨Z1669,(R Z5514 u90 90),Z1669,Z1669⟩,⟨(R u113 Z2519 113),Z6466,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7480,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z7510,(R u65 Z19 65)⟩,⟨Z1041,Z5207,Z1041,Z1041⟩,⟨Z1774,(R Z5549 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z6590 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,Z7625,(R u65 Z237 65)⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z1986,(R (R Z5652 u90 90) u126 126),Z1986,Z1986⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z4234,(R Z7735 u94 94),(R u107 Z556 107)⟩,⟨Z1325,Z5374,Z1325,Z1325⟩,⟨Z2205,(R Z5765 u124 124),Z2205,Z2205⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7141 u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z957,(R Z4546 u126 126),Z7823,Z957⟩,⟨Z1526,Z5457,Z1526,Z1526⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u56 Z3269 56),Z7419,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R Z7541 u95 95),(R u1 Z37 1)⟩,⟨Z1094,Z5224,Z1094,Z1094⟩,⟨Z1850,(R Z5586 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6700,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3827,(R Z7655 u94 94),Z343⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5304 u124 124),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2043,Z5674,Z2043,Z2043⟩,⟨(R Z2835 u120 120),Z6863,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z618,Z4340,Z7761,Z618⟩,⟨Z1394,(R Z5394 u124 124),Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z5791,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3065,Z7170,Z3065,Z3065⟩⟩,⟨⟨Z986,Z4600,Z7846,Z986⟩,⟨Z1579,Z5476,Z1579,Z1579⟩,⟨Z2456,Z6336,Z2456,Z2456⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7442,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z7572,Z88⟩,⟨Z1128,(R Z5242 u90 90),Z1128,Z1128⟩,⟨Z1880,(R Z5607 u90 90),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6785 u95 95),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3868,Z7678,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1254,Z5328,Z1254,Z1254⟩,⟨(R u56 Z2063 56),(R (R Z5705 u124 124) u126 126),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2853 56),Z7041,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,(R Z4422 u90 90),(R Z7780 u94 94),Z750⟩,⟨Z1426,(R Z5417 u126 126),Z1426,Z1426⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5826 u126 126),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 Z3147 109),Z7246,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1625,(R Z5497 u126 126),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6422,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3386,(R Z7460 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3708,(R Z7600 u94 94),(R u76 Z175 76)⟩,⟨Z1158,Z5261,Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R Z5627 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6811,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4194,(R Z7699 u94 94),(R Z483 u12 12)⟩,⟨Z1309,Z5352,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5740 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7107,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4476,(R Z7796 u94 94),Z883⟩,⟨Z1471,(R Z5437 u90 90),Z1471,Z1471⟩,⟨(R u109 Z2317 109),(R Z5862 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3235,Z7398,Z3235,Z3235⟩⟩,⟨⟨Z1025,(R (R Z4724 u124 124) u126 126),Z1025,Z1025⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R Z5519 u90 90) u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2523 49),Z6476,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,Z7484,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7522 u94 94),(R u65 Z23 65)⟩,⟨Z1065,Z5211,Z1065,Z1065⟩,⟨Z1782,Z5561,Z1782,Z1782⟩,⟨Z2575,(R Z6598 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3767,Z7632,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1190,Z5286,Z1190,Z1190⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨(R u56 Z2794 56),(R Z6849 u94 94),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4248 u126 126),(R Z7739 u94 94),(R u76 Z594 76)⟩,⟨Z1361,(R Z5379 u124 124),Z1361,Z1361⟩,⟨(R u43 Z2214 43),Z5769,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7149 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z962,Z4560,Z7833,Z962⟩,⟨Z1534,Z5463,Z1534,Z1534⟩,⟨(R u109 Z2360 109),Z6298,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u56 Z3273 56),(R Z7425 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,Z7552,(R u1 Z44 1)⟩,⟨Z1099,Z5228,Z1099,Z1099⟩,⟨Z1862,(R Z5591 u90 90),Z1862,Z1862⟩,⟨Z2628,Z6736,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u72 72),Z3831,(R Z7659 u94 94),(R Z347 u72 72)⟩,⟨(R u56 Z1219 56),(R Z5311 u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,Z5681,Z2048,Z2048⟩,⟨(R u56 Z2841 56),Z6870,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4366,Z7767,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1407 u95 95),(R Z5400 u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2238 107),(R Z5800 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3074,Z7192,Z3074,Z3074⟩⟩,⟨⟨Z991,Z4620,Z7851,Z991⟩,⟨Z1584,Z5481,Z1584,Z1584⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7447,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,Z7576,(R u65 Z115 65)⟩,⟨(R u70 Z1137 70),Z5247,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1884,(R Z5611 u90 90),Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),Z6792,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z3876,Z7682,Z406⟩,⟨Z1276,(R Z5338 u126 126),Z1276,Z1276⟩,⟨(R u8 Z2067 8),Z5709,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u56 Z2857 56),Z7076,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z776 u95 95),(R Z4432 u90 90),(R Z7784 u94 94),(R Z776 u95 95)⟩,⟨Z1435,Z5422,Z1435,Z1435⟩,⟨(R u45 Z2299 45),Z5831,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,(R (R Z7257 u94 94) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1007,Z4676,Z1007,Z1007⟩,⟨Z1630,Z5502,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R Z7466 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3716,(R Z7605 u95 95),(R u76 Z187 76)⟩,⟨Z1162,(R Z5266 u126 126),Z1162,Z1162⟩,⟨Z1955,(R Z5632 u90 90),Z1955,Z1955⟩,⟨Z2734,Z6815,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4206,(R Z7704 u94 94),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1313,(R Z5360 u124 124),Z1313,Z1313⟩,⟨Z2155,(R Z5745 u126 126),Z2155,Z2155⟩,⟨Z2949,Z7112,Z2949,Z2949⟩⟩,⟨⟨Z905,Z4496,(R Z7803 u95 95),Z905⟩,⟨Z1509,(R Z5442 u90 90),Z1509,Z1509⟩,⟨(R u109 Z2322 109),(R (R Z5872 u124 124) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7403 u95 95),Z3242,Z3242⟩⟩,⟨⟨Z1029,Z5194,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5527,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z6490,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7489,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7497,(R u1 Z7 1)⟩,⟨Z1034,Z5199,Z1034,Z1034⟩,⟨Z1754,(R Z5540 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z6558,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7613,(R u1 Z213 1)⟩,⟨Z1167,Z5271,Z1167,Z1167⟩,⟨(R u70 Z1973 70),(R (R Z5641 u90 90) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2759,Z6824,Z2759,Z2759⟩⟩,⟨⟨(R u43 Z531 43),Z4215,Z7718,(R u43 Z531 43)⟩,⟨Z1318,Z5365,Z1318,Z1318⟩,⟨Z2195,Z5754,Z2195,Z2195⟩,⟨Z2962,Z7126,Z2962,Z2962⟩⟩,⟨⟨(R Z930 u90 90),Z4516,(R Z7808 u95 95),(R Z930 u90 90)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5449,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2327 109),Z5984,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3262 u95 95),Z7410,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7531 u94 94) u95 95),(R u65 Z28 65)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R u107 Z1819 107),(R Z5574 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3799,(R Z7643 u94 94),(R u8 Z308 8)⟩,⟨(R Z1198 u95 95),Z5292,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2020,Z5663,Z2020,Z2020⟩,⟨Z2827,(R Z6854 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z611 76),Z4270,Z7750,(R u76 Z611 76)⟩,⟨Z1371,Z5385,Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R Z5777 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7161,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z979,(R Z4580 u124 124),Z7838,Z979⟩,⟨(R Z1544 u14 14),Z5468,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6316 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u56 Z3279 56),Z7430,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7560,(R u65 Z65 65)⟩,⟨Z1108,Z5234,Z1108,Z1108⟩,⟨Z1870,(R Z5597 u90 90),Z1870,Z1870⟩,⟨(R u56 Z2645 56),(R Z6755 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3858,Z7668,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1232,Z5317,Z1232,Z1232⟩,⟨(R u56 Z2055 56),Z5693,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),Z6875,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4388,(R (R Z7772 u94 94) u95 95),(R u109 Z663 109)⟩,⟨(R Z1412 u95 95),(R Z5406 u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2244 43),(R Z5809 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R Z7229 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z996,Z4632,Z996,Z996⟩,⟨Z1589,Z5487,Z1589,Z1589⟩,⟨(R u49 Z2491 49),Z6402,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z7452,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,Z7590,(R u65 Z127 65)⟩,⟨Z1150,Z5252,Z1150,Z1150⟩,⟨Z1889,(R Z5618 u90 90),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6800,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7687,(R u65 Z446 65)⟩,⟨Z1299,(R Z5343 u90 90),Z1299,Z1299⟩,⟨Z2080,(R Z5715 u126 126),Z2080,Z2080⟩,⟨(R u56 Z2864 56),Z7083,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4458 u90 90) u124 124),(R Z7789 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u76 Z1445 76),(R Z5428 u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2309 45),(R Z5844 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3180,(R Z7270 u95 95),Z3180,Z3180⟩⟩,⟨⟨Z1018,(R Z4698 u124 124),Z1018,Z1018⟩,⟨(R u16 Z1642 16),(R Z5511 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),(R Z6458 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7477,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,Z7506,(R u1 Z12 1)⟩,⟨Z1038,Z5203,Z1038,Z1038⟩,⟨Z1769,Z5545,Z1769,Z1769⟩,⟨(R u113 Z2553 113),(R Z6580 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3759,Z7622,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1177,Z5276,Z1177,Z1177⟩,⟨(R u70 Z1982 70),(R Z5646 u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6833,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4224,Z7732,(R u107 (R u76 Z548 76) 107)⟩,⟨Z1322,(R Z5371 u126 126),Z1322,Z1322⟩,⟨Z2202,(R Z5759 u126 126),Z2202,Z2202⟩,⟨Z2972,(R (R Z7137 u94 94) u95 95),Z2972,Z2972⟩⟩,⟨⟨(R Z934 u90 90),Z4534,Z7819,(R Z934 u90 90)⟩,⟨Z1521,Z5454,Z1521,Z1521⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u56 Z3266 56),(R Z7415 u95 95),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7535 u94 94),(R u65 Z32 65)⟩,⟨Z1090,Z5221,Z1090,Z1090⟩,⟨Z1837,Z5580,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3823,(R (R Z7652 u94 94) u95 95),Z340⟩,⟨(R u8 Z1204 8),(R Z5300 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2028,Z5667,Z2028,Z2028⟩,⟨Z2832,(R Z6858 u95 95),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z615 76),Z4314,Z7755,(R u76 Z615 76)⟩,⟨Z1388,Z5390,Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R (R Z5786 u124 124) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z7165,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z983,Z4588,Z7843,Z983⟩,⟨Z1576,Z5473,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6330,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3283,Z7434,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7569 u94 94),(R u65 Z69 65)⟩,⟨(R u70 Z1124 70),(R Z5238 u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1876,(R Z5603 u90 90),Z1876,Z1876⟩,⟨Z2652,Z6781,Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3862,Z7675,(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5325 u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2060,(R Z5699 u124 124),Z2060,Z2060⟩,⟨(R u56 Z2850 56),Z6879,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4404,(R Z7776 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1417,Z5411,Z1417,Z1417⟩,⟨(R u43 Z2250 43),(R Z5821 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),Z7236,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1000,Z4648,Z1000,Z1000⟩,⟨Z1593,Z5493,Z1593,Z1593⟩,⟨(R u49 Z2499 49),(R Z6414 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,(R Z7457 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R (R Z7597 u94 94) u95 95),Z141⟩,⟨Z1154,Z5257,Z1154,Z1154⟩,⟨(R u109 Z1918 109),(R (R Z5623 u90 90) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z6808,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z469,Z3885,Z7694,Z469⟩,⟨(R Z1305 u90 90),(R (R Z5349 u90 90) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5730 u126 126),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u49 Z2902 49),(R Z7098 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4466 u90 90),(R Z7793 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1466,(R Z5432 u90 90),Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R Z5855 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7288,Z3211,Z3211⟩⟩,⟨⟨Z1022,Z4706,Z1022,Z1022⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R Z5515 u90 90),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2520 113),Z6470,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3491,Z7481,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R Z7513 u94 94),(R u65 Z20 65)⟩,⟨Z1051,Z5208,Z1051,Z1051⟩,⟨Z1779,Z5550,Z1779,Z1779⟩,⟨(R u113 Z2557 113),(R Z6592 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7627,(R u65 Z239 65)⟩,⟨Z1184,(R Z5282 u124 124),Z1184,Z1184⟩,⟨(R u70 Z1987 70),Z5653,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2789 56),Z6844,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4236,(R Z7736 u94 94),(R u107 Z557 107)⟩,⟨Z1326,Z5375,Z1326,Z1326⟩,⟨Z2206,(R Z5766 u126 126),Z2206,Z2206⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7142 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z958,(R Z4548 u126 126),Z7825,Z958⟩,⟨Z1528,Z5459,Z1528,Z1528⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3270,Z7420,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R Z7545 u95 95),(R u1 Z38 1)⟩,⟨Z1095,Z5225,Z1095,Z1095⟩,⟨Z1853,(R Z5587 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6702,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3828,(R Z7656 u94 94),Z344⟩,⟨(R u56 Z1214 56),(R Z5305 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2044,(R Z5677 u124 124),Z2044,Z2044⟩,⟨(R Z2836 u120 120),Z6865,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4344,Z7762,(R u45 Z634 45)⟩,⟨Z1395,(R Z5395 u126 126),Z1395,Z1395⟩,⟨(R u107 Z2235 107),(R Z5793 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,Z7172,Z3067,Z3067⟩⟩,⟨⟨Z988,Z4604,Z7847,Z988⟩,⟨Z1580,(R Z5478 u124 124),Z1580,Z1580⟩,⟨Z2475,Z6342,Z2475,Z2475⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7443,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,Z7573,(R u1 Z91 1)⟩,⟨(R u70 Z1131 70),(R (R Z5244 u90 90) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1881,(R Z5608 u90 90),Z1881,Z1881⟩,⟨(R (R Z2676 u120 120) u124 124),Z6787,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z372 8),Z3873,Z7679,(R u8 Z372 8)⟩,⟨Z1255,Z5329,Z1255,Z1255⟩,⟨(R u8 Z2064 8),(R Z5706 u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2854 56),Z7069,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z4426 u90 90),(R Z7781 u94 94),(R (R Z773 u80 80) u95 95)⟩,⟨Z1428,(R Z5418 u90 90),Z1428,Z1428⟩,⟨(R u107 Z2273 107),Z5827,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z7248 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1004,(R Z4664 u124 124),Z1004,Z1004⟩,⟨Z1626,Z5498,Z1626,Z1626⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R Z7462 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3710,(R Z7601 u94 94),(R u76 Z176 76)⟩,⟨Z1159,Z5262,Z1159,Z1159⟩,⟨Z1939,(R (R Z5629 u90 90) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z484 u14 14),Z4200,(R Z7701 u94 94),(R Z484 u14 14)⟩,⟨Z1310,Z5353,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5741 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z7108,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z894,Z4480,(R Z7797 u95 95),Z894⟩,⟨Z1477,(R Z5438 u90 90),Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3236,Z7399,Z3236,Z3236⟩⟩,⟨⟨Z1026,(R Z4728 u124 124),Z1026,Z1026⟩,⟨(R (R Z1676 u80 80) u95 95),(R Z5520 u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z7485,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z7523 u95 95),(R u65 Z24 65)⟩,⟨Z1067,Z5212,Z1067,Z1067⟩,⟨Z1784,(R Z5564 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z6599 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3769,(R Z7634 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1193,Z5287,Z1193,Z1193⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R u56 Z2795 56),(R Z6850 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u76 Z599 76),Z4250,(R Z7740 u94 94),(R u76 Z599 76)⟩,⟨Z1362,(R Z5380 u126 126),Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R Z5771 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3005 43),Z7152,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z967,Z4564,Z7834,Z967⟩,⟨Z1537,Z5464,Z1537,Z1537⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6300,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u56 Z3275 56),(R Z7426 u95 95),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7553,(R u1 Z45 1)⟩,⟨Z1100,Z5229,Z1100,Z1100⟩,⟨Z1863,(R Z5592 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2633 56),(R Z6739 u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3842,(R Z7662 u95 95),(R Z348 u72 72)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5312 u126 126),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2049,Z5682,Z2049,Z2049⟩,⟨(R u56 Z2842 56),Z6871,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4368,Z7768,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1408 u95 95),(R Z5401 u126 126),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2239 107),Z5802,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3075,(R Z7193 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z992,Z4624,Z7852,Z992⟩,⟨Z1585,Z5482,Z1585,Z1585⟩,⟨(R Z2484 u80 80),Z6354,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,Z7448,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7577,(R u65 Z117 65)⟩,⟨(R u70 Z1140 70),Z5248,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,(R Z5612 u90 90),Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),Z6793,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,Z7683,(R u1 Z414 1)⟩,⟨Z1278,Z5339,Z1278,Z1278⟩,⟨(R u56 (R u8 Z2068 8) 56),Z5710,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2858 56),Z7077,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4444 u90 90),(R Z7785 u94 94),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1437 u12 12),Z5423,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2300 45),(R (R Z5835 u124 124) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3171,(R Z7261 u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1008,(R Z4684 u124 124),Z1008,Z1008⟩,⟨(R u16 Z1631 16),(R (R Z5506 u124 124) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,Z7468,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3718,(R Z7606 u95 95),(R Z190 u72 72)⟩,⟨Z1163,Z5267,Z1163,Z1163⟩,⟨Z1964,(R Z5633 u90 90),Z1964,Z1964⟩,⟨(R u56 Z2748 56),Z6816,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4208,(R Z7707 u95 95),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1314,(R Z5361 u126 126),Z1314,Z1314⟩,⟨Z2175,(R (R Z5750 u124 124) u126 126),Z2175,Z2175⟩,⟨Z2956,Z7113,Z2956,Z2956⟩⟩,⟨⟨Z906,(R Z4502 u124 124),(R Z7804 u95 95),Z906⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z5970,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3248,Z7405,Z3248,Z3248⟩⟩,⟨⟨Z1030,(R Z5195 u90 90),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5531,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z6492,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7491,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32883 ok32883)
