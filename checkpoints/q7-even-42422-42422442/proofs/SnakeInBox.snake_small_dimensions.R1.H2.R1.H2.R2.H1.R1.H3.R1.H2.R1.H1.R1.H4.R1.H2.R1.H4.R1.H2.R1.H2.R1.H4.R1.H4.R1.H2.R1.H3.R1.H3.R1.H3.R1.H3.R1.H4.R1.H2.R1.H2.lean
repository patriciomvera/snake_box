import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s39068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 7231979464182001549372) (lf 57349)) (node (lf 125906229502117) (lf 1135009371618508858) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015642841255) (lf 9371864810638310735902) (lf 105015642841255) (lf 105015642841255)) (node (lf 778271) (lf 1062965523690389572) (lf 778271) (lf 778271))) (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361732267) (lf 6420223621556246741008) (lf 129204361732267) (lf 129204361732267)) (node (lf 139100906021045) (lf 7600878308063751618604) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726059) (lf 6272631652368769122316) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 3473785) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049810447) (lf 927828389891653660) (lf 61026049810447) (lf 61026049810447)) (node (lf 1630403) (lf 9371783757939645825076) (lf 1630403) (lf 1630403)) (node (lf 2007157) (lf 1044942875219492878) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 112163272884252) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 954876376337989660) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 9298113889528636407886) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020088513050138345532) (lf 7010609516003201613862) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1062977068562481220) (lf 1335443)) (node (lf 96218610196615) (lf 1135012667535654947) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576115755) (lf 9371720700947792756776) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925315) (lf 8781280757807751200776) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 6862972500923845558288) (lf 24741897609229) (lf 24741897609229)) (node (lf 69823350956087) (lf 9371873825534146887724) (lf 69823350956087) (lf 69823350956087)) (node (lf 110016824868412175078228012) (lf 7231889365801174908940) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (node (lf 105015105904807) (lf 810742494416699420) (lf 105015105904807) (lf 105015105904807)) (node (lf 647239) (lf 7527109351664846848054) (lf 647239) (lf 647239)) (node (lf 134705544077493) (lf 1044931880505704468) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 8929061901273753084066) (lf 6420241643651337650206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 1098994316951322636) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457101795695841518534718) (lf 8781442906086034505770) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732508196) (lf 1135023667417153620) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7010609527555859234970) (lf 7822257249148155150376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 8707628889501600137224) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3391835) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 7084369458605781860368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 106115691405471) (lf 7822239238048180518958) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449960495) (lf 7231970430594467725324) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 864770297587589136) (lf 3422724115) (lf 3422724115)) (node (lf 3288719405) (lf 1135002771930857500) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 9372080996614564446262) (lf 13758980235) (lf 13758980235)) (node (lf 16577781943) (lf 6567806592340562624548) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421510402190) (lf 918841537910636588) (lf 87421510402190) (lf 87421510402190)) (node (lf 11363716799950764670996) (lf 7822203200455068467230) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023635) (lf 950352991003951142) (lf 2023635) (lf 2023635)) (node (lf 3227907) (lf 9003074050948594499626) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 954842291477118992) (lf 15637749925) (lf 15637749925)) (node (lf 68723570860061) (lf 6862972516317008347180) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 1062977064535949320) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 3342703) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486564) (lf 9298077826646756917264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9371810785588483047582) (lf 9371864819434403758126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144045712696787118) (lf 8707601871202370748430) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14295408787) (lf 107213658325020) (lf 14295408787) (lf 14295408787)) (node (lf 4362477585) (lf 1144014369366392860) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871693) (lf 7600977398250670227520) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980599027) (lf 1044938478649311268) (lf 16980599027) (lf 16980599027))) (node (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 950362887414054962) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162383) (lf 1044942877501194288) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9002866895261339729980) (lf 1106053)) (node (lf 8412490009117514285188) (lf 918839882200645667) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1499317) (lf 9298113863140357341214) (lf 1499317) (lf 1499317)) (node (lf 942147) (lf 130857454690414) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 7822176171160722800656) (lf 129205167055019) (lf 129205167055019)) (node (lf 9298023808194401697964) (lf 7600896322462261133356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846250155) (lf 7010501415318493364236) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 774711497837576220) (lf 61027123585039) (lf 61027123585039)) (node (lf 6778626117) (lf 9298023803242437673012) (lf 6778626117) (lf 6778626117)) (node (lf 8389566565) (lf 9003083042754686468110) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237141) (lf 116559171977244) (lf 1237141) (lf 1237141)) (node (lf 63225878470707) (lf 1144030862041055260) (lf 63225878470707) (lf 63225878470707)) (node (lf 1695949) (lf 950352988990685192) (lf 1695949) (lf 1695949)) (node (lf 16980598973) (lf 9002857875967457067046) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 872488965) (lf 3326247) (lf 1099008067020685420) (lf 872488965)) (node (lf 127005875364007) (lf 1144019866924613667) (lf 127005875364007) (lf 127005875364007)) (node (lf 94905178124558541550665770) (lf 9297942731852075089960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 6936642379230459625480) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3539279) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 7822203192758487072784) (lf 59926403964941) (lf 59926403964941)) (node (lf 34638576148527) (lf 6715425586424339398702) (lf 34638576148527) (lf 34638576148527)) (node (lf 139104127590605) (lf 9002776796880513089548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10035244958226898321416) (lf 89619861569552) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131404458746027) (lf 918828887084204060) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893165191) (lf 9371783759039157452854) (lf 13893165191) (lf 13893165191)) (node (lf 1103514964915290292) (lf 7010564470111323176980) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 33537051025421) (lf 918841536971112478) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 950357387842568212) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783983) (lf 7010609518202224869418) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 1144052854756982908) (lf 11342766245) (lf 11342766245)) (node (lf 9224218816401005428890) (lf 7822284270745919422504) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369543845) (lf 8707655911099364409352) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 9371765723749927010320) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200551866551) (lf 7527109347266800336942) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523735119) (lf 9002857861673805905932) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622097) (lf 864790088797028380) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 9298023806540972556346) (lf 1679437) (lf 1679437)) (node (lf 3080310) (lf 8781415881189735350308) (lf 3080310) (lf 3080310))) (node (node (lf 855771350710796430) (lf 837765192699297838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16443154611) (lf 6862999530218191224862) (lf 16443154611) (lf 16443154611)) (node (lf 2023575) (lf 950362886877184042) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 8781451916583824146480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 68723839311917) (lf 7822203208151649861676) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108541542568) (lf 6272532573176966791180) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723245044590043142) (lf 3457393) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488437388) (lf 9371873810140984098832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4362592305) (lf 9372080992216517935150) (lf 4362592305) (lf 4362592305)) (node (lf 202317522370608) (lf 8707628892800135020558) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14295670933) (lf 98966985670684) (lf 14295670933) (lf 14295670933)) (node (lf 97318524526737) (lf 954865381221548060) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886822541) (lf 7822347334334842257472) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114816747) (lf 1044939578160955428) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528894308389) (lf 1144013272338382900) (lf 55528894308389) (lf 55528894308389)) (node (lf 11437512784544503578662) (lf 7600896314765679738910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056395) (lf 1098994319501459506) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 1071984266475061296) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1062977068025610300) (lf 1597573)) (node (lf 30239724216359) (lf 927847081589604387) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581237) (lf 6641602578033813061672) (lf 1581237) (lf 1581237)) (node (lf 1990885) (lf 6051162634893771505672) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3490121) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 6641602564839673528336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1135012671898681516) (lf 7527136367765052981292) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389501035) (lf 8781388846397831544844) (lf 8389501035) (lf 8389501035))) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 837761893560287260) (lf 97318524510351) (lf 97318524510351)) (node (lf 125908377247941) (lf 9298077846437966217268) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852433461) (lf 7010501419716539875348) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 138546787147804) (lf 1269787) (lf 1269787)) (node (lf 92487031319405306755432466) (lf 6641584558137745408030) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 950349690724188172) (lf 696403) (lf 696403)) (node (lf 16980484285) (lf 1071984265803972646) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 927853686511222860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105016045559979) (lf 7527082322370501181480) (lf 105016045559979) (lf 105016045559979)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 6862999522521609830416) (lf 33538393350157) (lf 33538393350157)) (node (lf 69823216705583) (lf 7600869301964008489006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135037413930598604) (lf 1044931879968833548) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956873) (lf 878288798419763216) (lf 9731956873) (lf 9731956873)) (node (lf 7010555477762724118670) (lf 1144008871808172060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 22012280900) (lf 9298023804341949300790) (lf 22012280900) (lf 22012280900)) (node (lf 1040503) (lf 1044938477575569428) (lf 1040503) (lf 1040503))) (node (node (lf 33537050976269) (lf 1134996726899245086) (lf 33537050976269) (lf 33537050976269)) (node (lf 29140480991253) (lf 9297933719155262193694) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 950352990869733412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148555360443678910) (lf 8781496949281563050026) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 774698303697944592) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738222026797) (lf 9298077839840896450600) (lf 35738222026797) (lf 35738222026797)) (node (lf 6912794663) (lf 7010609499510527197192) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401546) (lf 3260771) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390243469) (lf 7822257235954015617040) (lf 97318390243469) (lf 97318390243469)) (node (lf 105015642808479) (lf 9371783754641110941742) (lf 105015642808479) (lf 105015642808479)) (node (lf 110621361574202983892762670) (lf 8707745985290935238668) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190509587) (lf 1134986279256612880) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941055115281) (lf 1135006070465789980) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249052438445024641036) (lf 9298077849736501100602) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389615731) (lf 1044931881579446308) (lf 8389615731) (lf 8389615731))) (node (node (lf 4362313745) (lf 918829992434565166) (lf 4362313745) (lf 4362313745)) (node (lf 12685058213) (lf 7822230222052832739358) (lf 12685058213) (lf 12685058213)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 3211529) (lf 8707709976285125509168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 6862900443329807499280) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638233256) (lf 8707502790911056789516) (lf 15638233256) (lf 15638233256))) (node (node (lf 96216999387271) (lf 3359091) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189316623) (lf 756691601501437980) (lf 26941189316623) (lf 26941189316623)) (node (lf 1581247) (lf 7822239241346715402292) (lf 1581247) (lf 1581247)) (node (lf 7852679219) (lf 8707655914397899292686) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 107214866432028) (lf 3691175955) (lf 3691175955)) (node (lf 106114751766697) (lf 927847081589604380) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322848423038629232654) (lf 9371900858127027437632) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9372081034555501134010) (lf 1071984265669754916) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88255274414891845003001860) (lf 878307492667850806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292339) (lf 7527136360068471586846) (lf 12819292339) (lf 12819292339)) (node (lf 6241820749) (lf 127555965968444) (lf 6241820749) (lf 6241820749)) (node (lf 3391763) (lf 7010609522600271380530) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 9003074060844199149628) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 954868679756480547) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531963) (lf 7527046293573482151976) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 7010393326728413020168) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 3440973) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350187) (lf 9297933711458680799248) (lf 33538393350187) (lf 33538393350187)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389501005) (lf 6494019602851450667020) (lf 8389501005) (lf 8389501005))) (node (node (lf 26939175854093) (lf 3359103) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221927) (lf 954855485616750620) (lf 131403519221927) (lf 131403519221927)) (node (lf 1026932878448541828) (lf 9298113875234985246772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104664576181) (lf 6936741465019331723284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959660571) (lf 139646432993308) (lf 3959660571) (lf 3959660571)) (node (lf 102816619585683) (lf 7600815249972386922526) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 950362884863918092) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 7010555475006696325162) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 954876383787122766) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911211163) (lf 9371756729744811786280) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443580645) (lf 1044926382142177288) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 3408215) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 7822230214356251344912) (lf 59927477723173) (lf 59927477723173)) (node (lf 69823216672799) (lf 6863008546213539004462) (lf 69823216672799) (lf 69823216672799)) (node (lf 9298226494919463764140) (lf 6936777489418304241676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879456909) (lf 837748699420712976) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 864786790262095900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 7822347328837284118582) (lf 1663051) (lf 1663051)) (node (lf 17114783987) (lf 1099005862360285204) (lf 17114783987) (lf 17114783987))) (node (node (lf 4228112399) (lf 1144021518340046878) (lf 4228112399) (lf 4228112399)) (node (lf 64325524299813) (lf 6862972508620426952734) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 950362886474530852) (lf 581655) (lf 581655)) (node (lf 2072769) (lf 8781505956480817807402) (lf 2072769) (lf 2072769)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 2617368583) (lf 2617368583)) (node (lf 11879653541) (lf 837748699420655632) (lf 11879653541) (lf 11879653541)) (node (lf 33539064504349) (lf 9371873823335123632168) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 8781496930589865377800) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3309933) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 7600923328666862616592) (lf 130304812884133) (lf 130304812884133)) (node (lf 7084410014100092207262) (lf 9298023799943902789678) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140203773255855) (lf 8781713105571002810380) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645083369476) (lf 1144021517400522768) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3288702993) (lf 918834384642424860) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285601103884) (lf 9371873833230728282170) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523833451) (lf 7010564478907416199204) (lf 8523833451) (lf 8523833451))) (node (node (lf 352291) (lf 1144009973803499566) (lf 352291) (lf 352291)) (node (lf 16443154597) (lf 7084369466302363254814) (lf 16443154597) (lf 16443154597)) (node (lf 679963) (lf 127555160662064) (lf 679963) (lf 679963)) (node (lf 3244301) (lf 1044939578966261808) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9731907719) (lf 3506497) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 7822131135164449013776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 95509714816837451367415836) (lf 9371756731943835041836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7449960491) (lf 7231790286609372577804) (lf 7449960491) (lf 7449960491))) (node (node (lf 96217938911371) (lf 3375481) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 819741997224149020) (lf 25841409253391) (lf 25841409253391)) (node (lf 1581233) (lf 7527109350565335220276) (lf 1581233) (lf 1581233)) (node (lf 16443662515) (lf 8707709957593427836942) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 107215269134364) (lf 1237127) (lf 1237127)) (node (lf 864788446912544936) (lf 927853678659469340) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 13893197967) (lf 9371873843126332932172) (lf 13893197967) (lf 13893197967)) (node (lf 68726792364093) (lf 6936768496512700645414) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692598437) (lf 878307492936286266) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292327) (lf 9371810767442782191646) (lf 12819292327) (lf 12819292327)) (node (lf 6241755165) (lf 1098994320172548156) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 9002857882564526833714) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 1044939579771568188) (lf 90117)) (node (lf 125905692565637) (lf 1135014320964337722) (lf 125905692565637) (lf 125905692565637)) (node (lf 9076653868811560468630) (lf 7822347315643144585246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1098994320709419076) (lf 843877) (lf 843877))) (node (node (lf 11342520453) (lf 3260741) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431499) (lf 6641584550441164013584) (lf 102815948431499) (lf 102815948431499)) (node (lf 139100906021037) (lf 9371765739143089799212) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846282987) (lf 6493992581253686394892) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697607) (lf 3506553) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637770711055) (lf 954849988058529820) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 8389566579) (lf 1062977064938602510) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282224791) (lf 113260637044764) (lf 12282224791) (lf 12282224791)) (node (lf 32439284441139) (lf 1135020364117164060) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 9371900865823608832078) (lf 131405532717199) (lf 131405532717199)) (node (lf 14020088509751603462204) (lf 1044938478783528998) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1071984267817238596) (lf 1597587)) (node (lf 127005338443943) (lf 1135012670153392192) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576050203) (lf 6715398561528040243240) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925283) (lf 6493893499862860808200) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7084333429808762830864) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356146207) (lf 9298113870836938735660) (lf 35738356146207) (lf 35738356146207)) (node (lf 139104127639757) (lf 1044928581433901068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175837705) (lf 3506559) (lf 26939175837705) (lf 26939175837705)) (node (lf 96218744414351) (lf 819749693805658140) (lf 96218744414351) (lf 96218744414351)) (node (lf 843847) (lf 7600896327959819272246) (lf 843847) (lf 843847)) (node (lf 1135041812513980628) (lf 8707655917696434176020) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627475) (lf 864780749256523806) (lf 12550627475) (lf 12550627475)) (node (lf 8929043885775664726162) (lf 6641602572536254922782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 950352989393338382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114816759) (lf 9002803834970951778346) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508168) (lf 1144030862041055267) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 9224227824150620029098) (lf 9297996775047603634216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676901) (lf 6936768480020026228744) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3440987) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 7600878292670588829712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 106115691307167) (lf 9297978763947629002798) (lf 106115691307167) (lf 106115691307167)) (node (lf 8523735143) (lf 1044938477038698508) (lf 8523735143) (lf 8523735143))) (node (node (lf 82814444134824463330082835) (lf 864780748316999696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622121) (lf 1144009971319816220) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772278987) (lf 7527136375461634375738) (lf 15772278987) (lf 15772278987)) (node (lf 1144050111280365750) (lf 6936741473815424745508) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 104464276209814) (lf 1135014320024813612) (lf 104464276209814) (lf 104464276209814)) (node (lf 12685058227) (lf 9297942726354516951070) (lf 12685058227) (lf 12685058227)) (node (lf 1728663) (lf 950356289538883622) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 6936777509209513541680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 1134986279256293392) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738221977645) (lf 7084333445201925619756) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 1071984263790706696) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3375473) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 9371864802941729341456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1581121) (lf 7822347324439237607470) (lf 1581121) (lf 1581121)) (node (lf 1144045712428351662) (lf 6494019603950962294798) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136283283) (lf 94568939094044) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 864793387331960860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15906480325) (lf 7822338327135587500096) (lf 15906480325) (lf 15906480325)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019))) (node (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 34638307680295) (lf 9371765731446508404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 950367285460631602) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 8707746005082144538672) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1044942878306500668) (lf 1138821)) (node (lf 8412526037914533249156) (lf 918839888039215168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581239) (lf 9371900839435329765406) (lf 1581239) (lf 1581239)) (node (lf 106994141370981130044981282) (lf 134155989573748) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 9297915697060171284496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1135012671898730676) (lf 7822257251347178405932) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772246187) (lf 7231862344203410636812) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 783718697226534940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167947781) (lf 9371810779537410097204) (lf 5167947781) (lf 5167947781)) (node (lf 8389566549) (lf 6493992585651732906004) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237129) (lf 116561319460892) (lf 1237129) (lf 1237129)) (node (lf 63225610002451) (lf 1144052852273938460) (lf 63225610002451) (lf 63225610002451)) (node (lf 1695889) (lf 950362884595482632) (lf 1695889) (lf 1695889)) (node (lf 139105067245805) (lf 1044939578295173158) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1099009166532313198) (lf 1409359877)) (node (lf 127005338427527) (lf 1144019869408149568) (lf 127005338427527) (lf 127005338427527)) (node (lf 94905178124558541550665754) (lf 9371729708147047514152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1044916486537379848) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350181) (lf 9297942718657935556624) (lf 33538393350181) (lf 33538393350181)) (node (lf 34638576148511) (lf 6862999539014284247086) (lf 34638576148511) (lf 34638576148511)) (node (lf 139104127590573) (lf 6936768482219049484300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 79169333723152) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971407) (lf 927836086473162780) (lf 131403384971407) (lf 131403384971407)) (node (lf 15503777927) (lf 7527136373262611120182) (lf 15503777927) (lf 15503777927)) (node (lf 9298262528114529304756) (lf 9002812830075578630164) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1946329101) (lf 927831144039825438) (lf 1946329101) (lf 1946329101)) (node (lf 33538661834789) (lf 7527046288075924013086) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154714497220) (lf 950362885400789012) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783935) (lf 7231970447087142141994) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 9224227823600260169882) (lf 9298023796645367906344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041038983332) (lf 8781442887394336833544) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 3162467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 7084387473004291375120) (lf 95119232770189) (lf 95119232770189)) (node (lf 105015911243935) (lf 7600896323561772761134) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523735087) (lf 1044939576550342668) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 918833285130780700) (lf 4362477615) (lf 4362477615)) (node (lf 51132458639373) (lf 9371810782835944980538) (lf 51132458639373) (lf 51132458639373)) (node (lf 3080308) (lf 6936768495413189017636) (lf 3080308) (lf 3080308))) (node (node (lf 2080612369) (lf 878304193596047406) (lf 2080612369) (lf 2080612369)) (node (lf 99517816152213) (lf 7084360459103108497438) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254024700054) (lf 950363986388828202) (lf 135254024700054) (lf 135254024700054)) (node (lf 3350935) (lf 7010609521500759752752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 15637749897) (lf 6420178585559972954128) (lf 15637749897) (lf 15637749897)) (node (lf 68723839311901) (lf 9297942734051098345516) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108541542568) (lf 6493893502061884063756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 9298113855443775946768) (lf 1433647) (lf 1433647)) (node (lf 4362575921) (lf 6863008549512073887796) (lf 4362575921) (lf 4362575921)) (node (lf 24696963120) (lf 6936768483318561112078) (lf 24696963120) (lf 24696963120))) (node (node (lf 117110136283269) (lf 100066497314844) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 1135009369000722460) (lf 106114751783081) (lf 106114751783081)) (node (lf 1062962225558880396) (lf 9298086860234290741312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114816699) (lf 8707718976887310499876) (lf 17114816699) (lf 17114816699))) (node (node (lf 88253503491431971867082756) (lf 1144021519816441908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11437512784544503578646) (lf 7822257243650597011486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1663131) (lf 855787288863948860) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 1099005864239333424) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3293473) (lf 1071984267280367676) (lf 1138823)) (node (lf 56628540153895) (lf 927847087293972544) (lf 56628540153895) (lf 56628540153895)) (node (lf 1482921) (lf 6715389554328785485864) (lf 1482921) (lf 1482921)) (node (lf 1876163) (lf 6272523563778688778248) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3539273) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 6715389541134645952528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1564735) (lf 7600923344060025405484) (lf 1564735) (lf 1564735)) (node (lf 7315742797) (lf 9002749775282748817420) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 131403519221931) (lf 864783491727163420) (lf 131403519221931) (lf 131403519221931)) (node (lf 117111747289221) (lf 9371864822732938641460) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727329169461) (lf 1044925283435839508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612379) (lf 138551552344092) (lf 2080612379) (lf 2080612379)) (node (lf 102816619602099) (lf 6715371534432717832222) (lf 102816619602099) (lf 102816619602099)) (node (lf 942163) (lf 950352989259120652) (lf 942163) (lf 942163)) (node (lf 139104664527037) (lf 1099005863568244774) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 1135019269370642508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103916399648939) (lf 7600869298665473605672) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 1044925282630533128) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 3490133) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59927477755949) (lf 7084360451406527102992) (lf 59927477755949) (lf 59927477755949)) (node (lf 69823216705567) (lf 7822230230848925761582) (lf 69823216705567) (lf 69823216705567)) (node (lf 1135037413930598572) (lf 8707655913298387664908) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456911) (lf 878294295977984016) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 810743593928343580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 180324605132808) (lf 9371810780636921724982) (lf 180324605132808) (lf 180324605132808)) (node (lf 974903) (lf 8707709960891962720276) (lf 974903) (lf 974903))) (node (node (lf 85837127663780156267462668) (lf 1135014319085289502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 64324987412517) (lf 9371720695450234617886) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 950356289404665892) (lf 680007) (lf 680007)) (node (lf 2089213) (lf 9002857878166480322602) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 783705503086903312) (lf 11342766217) (lf 11342766217)) (node (lf 35738222026781) (lf 9371864816135868874792) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 7231970428395444469768) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3309923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577765) (lf 9297996761853464100880) (lf 130304007577765) (lf 130304007577765)) (node (lf 140200551833775) (lf 7527136368864564609070) (lf 140200551833775) (lf 140200551833775)) (node (lf 140203773485231) (lf 1062977064804384780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 1144013269854748700) (lf 3288703017) (lf 3288703017)) (node (lf 12249124496039062568972) (lf 9371864826031473524794) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389615723) (lf 8707655926492527198244) (lf 8389615723) (lf 8389615723))) (node (node (lf 158333969596432) (lf 918841538044854318) (lf 158333969596432) (lf 158333969596432)) (node (lf 12685058197) (lf 9297969747952281223198) (lf 12685058197) (lf 12685058197)) (node (lf 761883) (lf 1071972721200316458) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 8781496952580097933360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751537159) (lf 3408193) (lf 2751537159) (lf 2751537159)) (node (lf 90067113590792198824411146) (lf 7084261372214724771856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 68723570745373) (lf 7527082324569524437036) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449976939) (lf 6272559594774731063308) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3277173) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 774706000279355420) (lf 61026184060967) (lf 61026184060967)) (node (lf 12953575601) (lf 9297978767246163886132) (lf 12953575601) (lf 12953575601)) (node (lf 111830139851395719213236274) (lf 8781442890692871716878) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691241495) (lf 105557411520540) (lf 3691241495) (lf 3691241495)) (node (lf 97318390276241) (lf 954868679756480540) (lf 97318390276241) (lf 97318390276241)) (node (lf 12322920488879339945998) (lf 9372081002112122585152) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2072701) (lf 1099005863434027044) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 927848737836482614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12282388647) (lf 7600923336363444011038) (lf 12282388647) (lf 12282388647)) (node (lf 8389369941) (lf 127557510332476) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 1044938479588835378) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1062977068159828030) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 954868685058244672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638710399027) (lf 7600833269868454576168) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892547) (lf 7231754255613330292744) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 9371720687753653223440) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823350956091) (lf 9298077842039919706156) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389500973) (lf 6567806579146423091212) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973577) (lf 3383707) (lf 1140973577) (lf 1140973577)) (node (lf 105015240155279) (lf 1134999473395925020) (lf 105015240155279) (lf 105015240155279)) (node (lf 1026937276495052932) (lf 9371900851529957670964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104664461525) (lf 8707628896098669903892) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959676955) (lf 139651063988252) (lf 3959676955) (lf 3959676955)) (node (lf 133603213631667) (lf 7822176178857304195102) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 950367282910494732) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902398014) (lf 7231916403891613597738) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1135020368882270286) (lf 22542605918217) (lf 22542605918217)) (node (lf 138001528610987) (lf 7084369471799921393704) (lf 138001528610987) (lf 138001528610987)) (node (lf 15638241477) (lf 6494019600652427411464) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136398098436) (lf 3424599) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 9297969740255699828752) (lf 59926403915789) (lf 59926403915789)) (node (lf 69823216607263) (lf 7084369475098456277038) (lf 69823216607263) (lf 69823216607263)) (node (lf 1135037413527748780) (lf 1044932979480477708) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11879456905) (lf 837759150552727568) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959233624260750) (lf 918829986595848220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 9298086854736732602422) (lf 5302231115) (lf 5302231115)) (node (lf 16577880247) (lf 6936723459416915230756) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 837761900606865448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64325524299797) (lf 7084333437505344225310) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 846766896274964516) (lf 974871) (lf 974871)) (node (lf 17047716032) (lf 9002866885365735079978) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 97318121808009) (lf 864770297587531792) (lf 97318121808009) (lf 97318121808009)) (node (lf 68723570860085) (lf 9371900844932887904296) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577847527) (lf 9002857859474782650376) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 3342701) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 7822284257551779889168) (lf 130303739076749) (lf 130303739076749)) (node (lf 9371810785588751548590) (lf 9371810776238875213870) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1144045712696983758) (lf 9003074034455920082956) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371454885892) (lf 89620801110044) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416572945) (lf 927841584031383580) (lf 35737416572945) (lf 35737416572945)) (node (lf 13758980293) (lf 9298113878533520130106) (lf 13758980293) (lf 13758980293)) (node (lf 8523833403) (lf 9002812838871671652388) (lf 8523833403) (lf 8523833403))) (node (node (lf 417827) (lf 1144021519413788718) (lf 417827) (lf 417827)) (node (lf 16443154581) (lf 7527091324072197799966) (lf 16443154581) (lf 16443154581)) (node (lf 1007691) (lf 127557510234160) (lf 1007691) (lf 1007691)) (node (lf 3260685) (lf 8707718983484380266544) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532267569981440010) (lf 9297870661063897497616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115557187757) (lf 6863008545114027376684) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040960235) (lf 1044916486805815308) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 3408249) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049810471) (lf 837756396002066460) (lf 61026049810471) (lf 61026049810471)) (node (lf 565315) (lf 7600896326860307644468) (lf 565315) (lf 565315)) (node (lf 16577880243) (lf 1044939576684560398) (lf 16577880243) (lf 16577880243))) (node (node (lf 1499287) (lf 112155286593564) (lf 1499287) (lf 1499287)) (node (lf 864788446912544912) (lf 954875276826345500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 9298113888429124780108) (lf 16040714439) (lf 16040714439)) (node (lf 14020088513050675347548) (lf 7010555472807673069606) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517145063557) (lf 927843788759089210) (lf 99517145063557) (lf 99517145063557)) (node (lf 16577454263) (lf 7600977379558972555294) (lf 16577454263) (lf 16577454263)) (node (lf 8389369885) (lf 127556100186174) (lf 8389369885) (lf 8389369885)) (node (lf 3326229) (lf 8707718984583891894322) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 8707718990081450033212) (lf 90119)) (node (lf 6641602578041397330052) (lf 1144016570873266234) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953510069) (lf 9298086841542593069086) (lf 12953510069) (lf 12953510069)) (node (lf 876645) (lf 129757942218835) (lf 876645) (lf 876645))) (node (node (lf 11342585993) (lf 3293509) (lf 11342585993) (lf 11342585993)) (node (lf 129205167038635) (lf 6715371526736136437776) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100905971885) (lf 7084387488397454164012) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040943819) (lf 6567779557548658819084) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198828687) (lf 3539321) (lf 113811198828687) (lf 113811198828687)) (node (lf 61027123585063) (lf 1134993975837704220) (lf 61027123585063) (lf 61027123585063)) (node (lf 1613893) (lf 7600923348458071916596) (lf 1613893) (lf 1613893)) (node (lf 7852679253) (lf 1071984264193359886) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159239) (lf 113254932701212) (lf 12282159239) (lf 12282159239)) (node (lf 30240126951443) (lf 1144027563506122780) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532684431) (lf 9372081009808703979598) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980599029) (lf 8707709970787567370278) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 9003074065242245660740) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1135012667535679552) (lf 100616656707719) (lf 100616656707719)) (node (lf 67624193450027) (lf 7084333443002902364200) (lf 67624193450027) (lf 67624193450027)) (node (lf 1990851) (lf 6936615357632695353352) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 7527055287578597376016) (lf 33538124898317) (lf 33538124898317)) (node (lf 69823350956079) (lf 9371900847131911159852) (lf 69823350956079) (lf 69823350956079)) (node (lf 139104127639725) (lf 8707628891700623392780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 131403384971431) (lf 837764092583575580) (lf 131403384971431) (lf 131403384971431)) (node (lf 581639) (lf 7822257256844736544822) (lf 581639) (lf 581639)) (node (lf 1135041812513980596) (lf 9002803822876323872788) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627467) (lf 878307491057238046) (lf 12550627467) (lf 12550627467)) (node (lf 8929061900174174208146) (lf 6715389548831227346974) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544200348022960848916) (lf 950349691261059092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114816751) (lf 6936777505910978658346) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732491784) (lf 1144030862041055299) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 9224227824150620029082) (lf 7527136365566029725736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 7010555456314998652936) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3490139) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 7822239221555506102288) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015911309487) (lf 9371765740242601426990) (lf 105015911309487) (lf 105015911309487)) (node (lf 7449927759) (lf 8707709956493916209164) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 864770297789153296) (lf 10403094675) (lf 10403094675)) (node (lf 26941189333009) (lf 819754091852234780) (lf 26941189333009) (lf 26941189333009)) (node (lf 13893197963) (lf 7600923351756606799930) (lf 13893197963) (lf 13893197963)) (node (lf 25233899636) (lf 1044928583044513828) (lf 25233899636) (lf 25233899636))) (node (node (lf 104464276209806) (lf 810743601377476654) (lf 104464276209806) (lf 104464276209806)) (node (lf 12148170917) (lf 9371729702649489375262) (lf 12148170917) (lf 12148170917)) (node (lf 2023623) (lf 950356289807319082) (lf 2023623) (lf 2023623)) (node (lf 3285391) (lf 1044932981896396848) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 11879653513) (lf 1143993478645252112) (lf 11879653513) (lf 11879653513)) (node (lf 35738221977629) (lf 7527055302971760164908) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 1099005861554978824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81604190059559036492267526) (lf 3408241) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 7822347307946563190800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35738356260913) (lf 9298113871936450363438) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449976881) (lf 6936741461720796839950) (lf 7449976881) (lf 7449976881))) (node (node (lf 12147925125) (lf 95668450738204) (lf 12147925125) (lf 12147925125)) (node (lf 97318524526761) (lf 918836583665713180) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758931085) (lf 9298077853035035983936) (lf 13758931085) (lf 13758931085)) (node (lf 16980598971) (lf 8781496945983028166692) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 927848737702264884) (lf 1351717) (lf 1351717)) (node (lf 34638307680279) (lf 7084387480700872769566) (lf 34638307680279) (lf 34638307680279)) (node (lf 2056403) (lf 127557510250546) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 8781532981377116962864) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 8707746011679214305340) (lf 1204357)) (node (lf 8412526040113556504708) (lf 918839882200670272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1499305) (lf 9372080983420424912926) (lf 1499305) (lf 1499305)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 9371702673355143708688) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1135012671898730668) (lf 9297996777246626889772) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9224444023324234301610) (lf 1044925282898968588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581174410) (lf 3391869) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524510375) (lf 810740295393411100) (lf 97318524510375) (lf 97318524510375)) (node (lf 55531042086981) (lf 7600977391653600460852) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389566517) (lf 6567779561946705330196) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220745) (lf 138546786885660) (lf 1220745) (lf 1220745)) (node (lf 92484965266054652776169490) (lf 6346436652957855711262) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1679505) (lf 127557509906440) (lf 1679505) (lf 1679505)) (node (lf 16980549869) (lf 9002866883166711824422) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1144019866924638272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 94905178124558541550600218) (lf 6862999535715749363752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3391829) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 9371729694952907980816) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216705591) (lf 7084360467899201519662) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307497500845) (lf 7010555458514021908492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015053) (lf 107212047613968) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 954857684640038940) (lf 131403384938639) (lf 131403384938639)) (node (lf 1035941177349128326) (lf 7600923349557583544374) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1135041811574325428) (lf 7010609506107596963860) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4093878293) (lf 927848736225869854) (lf 4093878293) (lf 4093878293)) (node (lf 33538661834773) (lf 7600833264370896437278) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112082825364) (lf 1062965520469164052) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114718399) (lf 1044938479051964458) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548349) (lf 9371810772940340330536) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 6936777487219280986120) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3195235) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125925) (lf 7527109330774125920272) (lf 130303739125925) (lf 130303739125925)) (node (lf 140200551866543) (lf 7822257252446690033710) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449731119) (lf 8707718963693170966540) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 954870333050617872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719377) (lf 927840484519739420) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 7600977394952135344186) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056315) (lf 7010555471708161441828) (lf 2056315) (lf 2056315))) (node (node (lf 4362330141) (lf 864786796906020910) (lf 4362330141) (lf 4362330141)) (node (lf 134702322573477) (lf 7527082316872943042590) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 950367284923760682) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 7231970450385677025328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3162431) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 6641539514444890226704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 33538661785629) (lf 9371729710346070769708) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108541542568) (lf 6936615359831718608908) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349391) (lf 9371900831738748370960) (lf 26941189349391) (lf 26941189349391)) (node (lf 1441187619047702576) (lf 7084369478396991160372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 24696946736) (lf 7010555459613533536270) (lf 24696946736) (lf 24696946736))) (node (node (lf 954862087049461892) (lf 107214597963804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97318524493969) (lf 1144016568389681180) (lf 97318524493969) (lf 97318524493969)) (node (lf 1695823) (lf 9371873836529263165504) (lf 1695823) (lf 1695823)) (node (lf 16846315707) (lf 8707745998485074772004) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414894044227608610) (lf 837769597188259894) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11437512780695877238806) (lf 9297996769550045495326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056347) (lf 855787289669255228) (lf 2056347) (lf 2056347)) (node (lf 3490065) (lf 8781713125362212110384) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1099005865044639804) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 927847081589628992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581225) (lf 6862963506918730334248) (lf 1581225) (lf 1581225)) (node (lf 1876131) (lf 6493884492663606050824) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3375437) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 6862963493724590800912) (lf 1417261) (lf 1417261)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389501029) (lf 6936723446222775697420) (lf 8389501029) (lf 8389501029))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155303) (lf 918826688060915740) (lf 105015240155303) (lf 105015240155303)) (node (lf 1026937276964839618) (lf 9298086853637220974644) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 112434676543674628493180980) (lf 9002749779680795328532) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946378259) (lf 139646432731164) (lf 1946378259) (lf 1946378259)) (node (lf 102816485367955) (lf 7084306415907579953182) (lf 102816485367955) (lf 102816485367955)) (node (lf 679955) (lf 950356287794053132) (lf 679955) (lf 679955)) (node (lf 1139548161054703804) (lf 6567833617236861780010) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103916399648923) (lf 7822230227550390878248) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 7527082309176361648144) (lf 59926672416781) (lf 59926672416781)) (node (lf 34638307647519) (lf 9297969756748374245422) (lf 34638307647519) (lf 34638307647519)) (node (lf 1067481769849749676) (lf 8781442889593360089100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316510998665) (lf 878297594512916496) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 819750793317302300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 22012280840) (lf 7822338321638029361206) (lf 22012280840) (lf 22012280840)) (node (lf 7986896951) (lf 9002857866071852417044) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302559) (lf 1144001175226703902) (lf 1302559) (lf 1302559)) (node (lf 64324987412501) (lf 6641611579735509680158) (lf 64324987412501) (lf 64324987412501)) (node (lf 974931) (lf 950357388916310052) (lf 974931) (lf 974931)) (node (lf 17114833089) (lf 1044939578563608618) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 810727101253779472) (lf 15637749927) (lf 15637749927)) (node (lf 68723839311931) (lf 7822347321140702724136) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 1044938476770263048) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3342691) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 9371783738148436525072) (lf 130304007577741) (lf 130304007577741)) (node (lf 140200551833759) (lf 7600923345159537033262) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407411798191) (lf 1071984264059142156) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10182836931262867980292) (lf 1144003925214478352) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416605713) (lf 837769590141796380) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124504285601153036) (lf 7822347331036307374138) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389615675) (lf 9002803831672416895012) (lf 8389615675) (lf 8389615675))) (node (node (lf 303139) (lf 954870335063883822) (lf 303139) (lf 303139)) (node (lf 16443220149) (lf 9371756724247253647390) (lf 16443220149) (lf 16443220149)) (node (lf 680011) (lf 1098994318964588586) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 9002857881465015205936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751602697) (lf 3440961) (lf 2751602697) (lf 2751602697)) (node (lf 90068884532267570048622626) (lf 7526983229984559317008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 95507501207548606221221916) (lf 7822230229749414133804) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8255283307) (lf 6493920523659648335884) (lf 8255283307) (lf 8255283307))) (node (node (lf 113810124972175) (lf 3309941) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060943) (lf 783713199668314140) (lf 61026184060943) (lf 61026184060943)) (node (lf 1581245) (lf 9371765743541136310324) (lf 1581245) (lf 1581245)) (node (lf 16577896691) (lf 1044932979614695438) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237139) (lf 105564055535644) (lf 1237139) (lf 1237139)) (node (lf 106114751766673) (lf 1135012667535654940) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879339913230) (lf 7822347340931912024140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727732019261) (lf 8781713118765142343716) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282388631) (lf 7822284265248361283614) (lf 12282388631) (lf 12282388631)) (node (lf 6241820701) (lf 1062965523153518652) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8707709977384637136946) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1071984267414585406) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 954868679756505152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638710399019) (lf 7822194198753371848744) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892515) (lf 1044912088490803208) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 6641611572038928285712) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356211759) (lf 9371864818334892130348) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315497005) (lf 6936741460621285212172) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175854089) (lf 3408255) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458762415) (lf 1144006672784883740) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670172895966150788) (lf 9372080995515052818484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104664461493) (lf 6936768486617095995412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671579283) (lf 810737553727979550) (lf 10671579283) (lf 10671579283)) (node (lf 133603213598867) (lf 9297915704756752678942) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 127557509939212) (lf 1728659) (lf 1728659)) (node (lf 14093884496544365527102) (lf 1044931881982099498) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1144027565989544014) (lf 26940786663433) (lf 26940786663433)) (node (lf 102816351084699) (lf 9371765736944066543656) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 6936741458422261956616) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3490135) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723149) (lf 9371756716550672252944) (lf 59927477723149) (lf 59927477723149)) (node (lf 96114251527134608856825886) (lf 7527091332868290822190) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1957999) (lf 8707664920497642422284) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 837748700024881168) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 927837185984806940) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 9298113876334496874550) (lf 13893214411) (lf 13893214411)) (node (lf 17114783975) (lf 1044926384021225508) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 864783498371137576) (lf 87421577519247) (lf 87421577519247)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422855913029654) (lf 127557510135844) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3162371) (lf 1062977066817650730) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 918813493921284112) (lf 128104984289445) (lf 128104984289445)) (node (lf 33539064438813) (lf 9372080988917983051816) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 1044939576281907208) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884109) (lf 9298023783451228373008) (lf 130304812884109) (lf 130304812884109)) (node (lf 9371810785588751548574) (lf 7600977388355065577518) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144045712696983726) (lf 6936714440123032567822) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645553156100) (lf 107212987154460) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362477609) (lf 954863182198259740) (lf 4362477609) (lf 4362477609)) (node (lf 15906480331) (lf 9371900854828492554298) (lf 15906480331) (lf 15906480331)) (node (lf 8255266875) (lf 7010609514903689986084) (lf 8255266875) (lf 8255266875))) (node (node (lf 1351843) (lf 837768497676632116) (lf 1351843) (lf 1351843)) (node (lf 134702322458773) (lf 7600878300367170224158) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 1062965522348212272) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 8781505959779352690736) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342520455) (lf 3547567) (lf 11342520455) (lf 11342520455)) (node (lf 102816082665643) (lf 9371657637358869921808) (lf 102816082665643) (lf 102816082665643)) (node (lf 139101174472891) (lf 7084369473998944649260) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846266603) (lf 8707529812508821061644) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198697611) (lf 3424633) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637770743823) (lf 864777994168942620) (lf 34637770743823) (lf 34637770743823)) (node (lf 581699) (lf 7822257255745224917044) (lf 581699) (lf 581699)) (node (lf 16846315699) (lf 8781505941087655018510) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 112161125400604) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 1135019264605519900) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 13893165199) (lf 9371900864724097204300) (lf 13893165199) (lf 13893165199)) (node (lf 14020088513050675347516) (lf 1044931881713664038) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229469349) (lf 927848738104918074) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282290327) (lf 7822338308443889827870) (lf 12282290327) (lf 12282290327)) (node (lf 778319) (lf 127557510348862) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 1099005864373551154) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 8781505966376422457404) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 1144021520219095098) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12282405033) (lf 9371873817837565493278) (lf 12282405033) (lf 12282405033)) (node (lf 876647) (lf 129757943062636) (lf 876647) (lf 876647))) (node (node (lf 756683911430455428) (lf 3342661) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649227) (lf 7084306408210998558736) (lf 102816082649227) (lf 102816082649227)) (node (lf 864795044787683500) (lf 7527109346167288709164) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16040943787) (lf 6936714439023520940044) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 1144001175226662940) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704884293) (lf 7822284277342989189172) (lf 5704884293) (lf 5704884293)) (node (lf 7852679221) (lf 1099005861957632014) (lf 7852679221) (lf 7852679221))) (node (node (lf 10134659209) (lf 113262784528412) (lf 10134659209) (lf 10134659209)) (node (lf 63225610018867) (lf 1135023662652096540) (lf 63225610018867) (lf 63225610018867)) (node (lf 1071970524325265550) (lf 9372081013107238862932) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980599021) (lf 8781496947082539794470) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1071986469256413292) (lf 1089541)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 94902964506261946789871642) (lf 7822203205952626606120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990819) (lf 1044913188002447368) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3490127) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 7600842263873569800208) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823350956063) (lf 9372080991117006307372) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307900154029) (lf 8781415867995595816972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473609) (lf 79167186239504) (lf 3288473609) (lf 3288473609)) (node (lf 105015105904783) (lf 864785690750451740) (lf 105015105904783) (lf 105015105904783)) (node (lf 15503843527) (lf 9297996782744185028662) (lf 15503843527) (lf 15503843527)) (node (lf 1135041812513849524) (lf 6936777493816350752788) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 837756402512576650) (lf 918821190502998046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8929061901273685835922) (lf 6862963501421172195358) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879316) (lf 950352989795991572) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114816703) (lf 8707664936990316838954) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 1144030866671910996) (lf 97318121824421) (lf 97318121824421)) (node (lf 9224227824150619963546) (lf 7600923341861002149928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547813) (lf 1044931879700398088) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 9297978747454954586128) (lf 97318390292621) (lf 97318390292621)) (node (lf 105015911309471) (lf 7084387489496965791790) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927727) (lf 8781496932788888633356) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 837768490630152220) (lf 3288719401) (lf 3288719401)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 25233899636) (lf 8707628904894762926116) (lf 25233899636) (lf 25233899636))) (node (node (lf 104464276177038) (lf 837765199141748782) (lf 104464276177038) (lf 104464276177038)) (node (lf 12148170901) (lf 6715425577628246376478) (lf 12148170901) (lf 12148170901)) (node (lf 1630359) (lf 950357389318963242) (lf 1630359) (lf 1630359)) (node (lf 3293443) (lf 8707664940288851722288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 6198817656675055681552) (lf 15637815465) (lf 15637815465)) (node (lf 68723839311925) (lf 7600842279266732589100) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638249700) (lf 6051171644292049518604) (lf 15638249700) (lf 15638249700))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 9298086833846011674640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4362592317) (lf 9371900848231422787630) (lf 4362592317) (lf 4362592317)) (node (lf 24696963180) (lf 1044928581568118798) (lf 24696963180) (lf 24696963180))) (node (node (lf 14295408773) (lf 107214061027356) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 927843783054671900) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480269) (lf 9371864829330008408128) (lf 15906480269) (lf 15906480269)) (node (lf 17114816755) (lf 9002857874867945439268) (lf 17114816755) (lf 17114816755))) (node (node (lf 29140078370853) (lf 1135006073083625524) (lf 29140078370853) (lf 29140078370853)) (node (lf 11437260579116744491030) (lf 7527109338470707314718) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728667) (lf 1062965522482430002) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 1062977067220303920) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 8781532987974186729532) (lf 1335429)) (node (lf 1368103) (lf 918841539252813888) (lf 1368103) (lf 1368103)) (node (lf 12953493673) (lf 6420241649148895789096) (lf 12953493673) (lf 12953493673)) (node (lf 1925349) (lf 5239505895649074839560) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1135011022429913260) (lf 9371783753541599313964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 819747494782369820) (lf 105015240155307) (lf 105015240155307)) (node (lf 97926681115943859833552900) (lf 7822338320538517733428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564565) (lf 6936714443421567451156) (lf 7852564565) (lf 7852564565))) (node (node (lf 10067542152) (lf 138549404860444) (lf 10067542152) (lf 10067542152)) (node (lf 92487031301390908245950482) (lf 6420223629252828135454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13826097296) (lf 950340894631034892) (lf 13826097296) (lf 13826097296)) (node (lf 16980549821) (lf 1062977066549215270) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630585349) (lf 3506473) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 1144021520621748288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105016045559987) (lf 7084360464600666636328) (lf 105016045559987) (lf 105016045559987)) (node (lf 7315693605) (lf 6936714436824497684488) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 6715425569931664982032) (lf 59926672416805) (lf 59926672416805)) (node (lf 34638576082975) (lf 7527082325669036064814) (lf 34638576082975) (lf 34638576082975)) (node (lf 139104127393965) (lf 7231916387398939181068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956877) (lf 734173610343907344) (lf 9731956877) (lf 9731956877)) (node (lf 131404458745999) (lf 1135001672419213340) (lf 131404458745999) (lf 131404458745999)) (node (lf 4765294601) (lf 7822284278442500816950) (lf 4765294601) (lf 4765294601)) (node (lf 2023543) (lf 7231970434992514236436) (lf 2023543) (lf 2023543))) (node (node (lf 4093878285) (lf 954870333990141982) (lf 4093878285) (lf 4093878285)) (node (lf 64325524299827) (lf 7822194193255813709854) (lf 64325524299827) (lf 64325524299827)) (node (lf 134154714497172) (lf 1098994317488193556) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204310388927) (lf 8707709972986590625834) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 11879653543) (lf 756683904920027152) (lf 11879653543) (lf 11879653543)) (node (lf 35738222026805) (lf 7822338313941447966760) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 1044932979212042248) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3228003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 7600896307069098344464) (lf 130303739125901) (lf 130303739125901)) (node (lf 140200551866527) (lf 9297996778346138517550) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438094895) (lf 1044942875085275148) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 954862082686615580) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124504285601153092) (lf 7822338323837052616762) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523849851) (lf 7231916400593078714404) (lf 8523849851) (lf 8523849851))) (node (node (lf 4362330129) (lf 878307492130979886) (lf 4362330129) (lf 4362330129)) (node (lf 134702322573461) (lf 7600869293167915466782) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 127557510185002) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 1044938479454617648) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 6715326490739862650896) (lf 1400875) (lf 1400875)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638249640) (lf 1044913188270882828) (lf 15638249640) (lf 15638249640))) (node (node (lf 87420906365063) (lf 3539313) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060971) (lf 9372080975723843518480) (lf 61026184060971) (lf 61026184060971)) (node (lf 12953575601) (lf 7600878312461798129716) (lf 12953575601) (lf 12953575601)) (node (lf 1990771) (lf 1044931880103051278) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 102265520603164) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 918839882200645660) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879339946054) (lf 9298113881832055013440) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846250171) (lf 1062977066414997540) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 864791194952532022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11437512784544503480342) (lf 9371783745845017919518) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 137453047988378) (lf 950367286131720252) (lf 137453047988378) (lf 137453047988378)) (node (lf 3522833) (lf 9003074054247129382960) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 8781713131959281877052) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 927848738507571264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105565331554472) (lf 7084324435803647606824) (lf 105565331554472) (lf 105565331554472)) (node (lf 1925351) (lf 6936606350433440595976) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 7084324422609508073488) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356244527) (lf 9298023798844391161900) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315693645) (lf 1044926382410612748) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 927833887449874460) (lf 97318524477583) (lf 97318524477583)) (node (lf 954875284410613892) (lf 9371873829932193398836) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104664576213) (lf 6494019607249497178132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378251) (lf 139648916504604) (lf 1946378251) (lf 1946378251)) (node (lf 133603213615283) (lf 7527028273677414498334) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 950357387305697292) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 6936768498711723900970) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1144026468625399884) (lf 1384489) (lf 1384489)) (node (lf 105015911276715) (lf 9297969753449839362088) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906709733) (lf 6936723444023752441864) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017453136398098442) (lf 3359063) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538124849165) (lf 7600869285471334072336) (lf 33538124849165) (lf 33538124849165)) (node (lf 69823216672815) (lf 9371756733043346669614) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135037413930401964) (lf 9002803818478277361676) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9731940489) (lf 810737552788455440) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651726) (lf 837765192095219740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 22012264456) (lf 9371864823832450269238) (lf 22012264456) (lf 22012264456)) (node (lf 8523800631) (lf 1071984264596013076) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080563215) (lf 1144001175226966046) (lf 2080563215) (lf 2080563215)) (node (lf 33538661720085) (lf 6715398556030482104350) (lf 33538661720085) (lf 33538661720085)) (node (lf 974919) (lf 846766895469658148) (lf 974919) (lf 974919)) (node (lf 2089153) (lf 8707718980185845383210) (lf 2089153) (lf 2089153)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 819734300642738192) (lf 128104447402121) (lf 128104447402121)) (node (lf 33539064504365) (lf 9298086847040151207976) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257863) (lf 8707709954294892953608) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 7527136352371890192400) (lf 103915460010125) (lf 103915460010125)) (node (lf 140200551768223) (lf 7822284274044454305838) (lf 140200551768223) (lf 140200551768223)) (node (lf 140203773452463) (lf 1099005861823414284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 1143993478645571600) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362477613) (lf 864791188308672540) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 9298086856935755857978) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523833459) (lf 6936777502612443775012) (lf 8523833459) (lf 8523833459))) (node (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 12148056213) (lf 6863008537417445982238) (lf 12148056213) (lf 12148056213)) (node (lf 1007699) (lf 950362887279837232) (lf 1007699) (lf 1007699)) (node (lf 3195149) (lf 7231979457584931782704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884478223274941366282) (lf 7600770206279531741200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 95509714830349899919687724) (lf 9297969755648862617644) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315742763) (lf 6936642381429482881036) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770743847) (lf 810734797835190300) (lf 34637770743847) (lf 34637770743847)) (node (lf 12953559217) (lf 7084387492795500675124) (lf 12953559217) (lf 12953559217)) (node (lf 16846332147) (lf 1044938477172916238) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302679) (lf 105557613084700) (lf 1302679) (lf 1302679)) (node (lf 106114751733905) (lf 1144019866924613660) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893198023) (lf 9298086866831360507980) (lf 13893198023) (lf 13893198023)) (node (lf 68727329366077) (lf 9003074047650059616292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95119098552453) (lf 864793393975787578) (lf 95119098552453) (lf 95119098552453)) (node (lf 16577388723) (lf 9298023791147809767454) (lf 16577388723) (lf 16577388723)) (node (lf 8389369933) (lf 1071972722408276028) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 8781496953679609561138) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3326245) (lf 1099005865178857534) (lf 1597579)) (node (lf 100617059377319) (lf 954870336271843392) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064487979) (lf 9297933724652820332584) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 6715398548333900709904) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738356211743) (lf 9298086849239174463532) (lf 35738356211743) (lf 35738356211743)) (node (lf 68726792233005) (lf 7010528436916257636364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 783720896249823260) (lf 131403519221903) (lf 131403519221903)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 139104664330421) (lf 7010555462912068419604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 6863008549520194945170) (lf 9371702681051725103134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 1062965519932293132) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 8707655929791062081578) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1144027568137027662) (lf 26940786647049) (lf 26940786647049)) (node (lf 138001260109995) (lf 7084387486198430908456) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 1044928581165465608) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3359067) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 6863008529720864587792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 106115691405487) (lf 7600878309163263246382) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449960527) (lf 7010609501709550452748) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 878304191582781456) (lf 1204243) (lf 1204243)) (node (lf 26941189365777) (lf 954858784151683100) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772262603) (lf 9371900852629469298742) (lf 15772262603) (lf 15772262603)) (node (lf 17114783927) (lf 6494019616045590200356) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014032031887) (lf 878307491996762156) (lf 105014032031887) (lf 105014032031887)) (node (lf 11363716799950764785684) (lf 7600842271570151194654) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728711) (lf 1062965521542905892) (lf 1728711) (lf 1728711)) (node (lf 3195139) (lf 1099005863836680234) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 927820693310242832) (lf 11342749833) (lf 11342749833)) (node (lf 68723570860077) (lf 6715398563727063498796) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911015) (lf 9002866866674037407752) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 3285391) (lf 43432789794827) (lf 43432789794827)) (node (lf 6936768500368374268044) (lf 9371810759746200797200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9371810785588751483038) (lf 9298077843139431333934) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1076488969238724782) (lf 1044925283033186318) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147925139) (lf 92369915805724) (lf 12147925139) (lf 12147925139)) (node (lf 3288670225) (lf 1135007169977434140) (lf 3288670225) (lf 3288670225)) (node (lf 13758980237) (lf 9372080998813587701818) (lf 13758980237) (lf 13758980237)) (node (lf 17114833147) (lf 7231970443788607258660) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368227) (lf 878304193998700596) (lf 1368227) (lf 1368227)) (node (lf 9002857884217955877012) (lf 7822239229252087496734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007643) (lf 1098994319367241776) (lf 1007643) (lf 1007643)) (node (lf 3326221) (lf 9002866888664269963312) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907717) (lf 3178821) (lf 9731907717) (lf 9731907717)) (node (lf 96218878664843) (lf 6346436645261274316816) (lf 96218878664843) (lf 96218878664843)) (node (lf 103916399665325) (lf 7527091331768779194412) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906726091) (lf 9002677717688710758412) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585067) (lf 918821190502694940) (lf 61027123585067) (lf 61027123585067)) (node (lf 1614019) (lf 9297996781644673400884) (lf 1614019) (lf 1614019)) (node (lf 9224480056519836713138) (lf 9002866869972572291086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 112155286855708) (lf 12282159251) (lf 12282159251)) (node (lf 864788446778294416) (lf 1144026463994478620) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16040714383) (lf 9372081008709192351820) (lf 16040714383) (lf 16040714383)) (node (lf 14020088513050675216444) (lf 6936777503711955402790) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 954870335869190202) (lf 99517413499013) (lf 99517413499013)) (node (lf 16577388711) (lf 9298077834343338311710) (lf 16577388711) (lf 16577388711)) (node (lf 1040479) (lf 1098994320306765886) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 9003074055346641010738) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p39068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c430517b8e9e44ba8bcc03d019d215e48d8856a2ef42cc42b5175a26e23e28b9c521116f246c45b85bca2e31ce439e862890f721f443d4c1d9242304e47588a4981f2c246098c0f183a2e3281bc733206d30760e68c17183a073460b87b9183e072c53f874f225e246448d88e30b1a162c60c8c1b0d321b24373516f8bf61644385877f035a169a8b6c733182317fc3ad84ad22ce1e6a607cb091826303c6088c1d8f6e3082608c7330bfe1ee460f874f0bf605dc8ad8c15095a11843cd8919123a246c487890b10c21dfc22187010e16307460844438706110a607cb091826305c0e88a7f02ee45b46078c20a2db305c58487b3183e11ac899848d0b1a19bc60c916b8d6e45a634c9010a267133c81c4c0f82ee1ccc2508c0f182a1d6c89991679232459648d88f90e91307660e91478b2e05a42d74c0f8bfe068481c81c10996035c07a8c0f18361b3c3cf892111d622948a351638a0e153a8b0d0310049457e2db8534a2bb18f4103515b898240e2408c87d102145662639038a2af0fac42dc8ff10b5229e290853b114d446688c8918a2ab1da43b38628a2a7166c3b386fea2a31dac26787b0a29f165c2d7514d8c6e1aca8a5c0a5027916ae2cb85aaa293051c1cf51478a4215d2369c6d30dae18a28a2c75508aa1dfa8a1c3831fe145061c98444a27f060c0e1513d833e03ac0e0485d90fa217289dc17502f2009289cc681051d44de48d8918a26b11ac88b51338bfe1cdc250879aa263068481c844502fa060c1d1512f8bfe1cdc25c879aa25b243c486512b9222448c2d348af915e1dfc47f8910a25314dc893c8ad224b243c445512391fe22ba890c4c7030640e288fc5ff0e9e445c3cd911d921a243c48e511b8bbe1dfa407c8c9101d1ffe48787fea233246c43851178e9e1dfa88ac1772071444e0cf81c283df00ec0f748219042241c3e746638cc619842e551118d0e1b7285bc1df0cc642da872c1df082e0ffc2e5866321c9443e30f862302960e92886c04501a5442e1ed8724a2130a043145107812a032a882c0452062032a881c27d0921440642388148b5319142d4872ca1ff196485d50fd8c6e1ad2096c12d019543ee3408095059e0a4287cc09f0bdd41c618786810519035604a907081a3034400580d4a1ef18dc32c82510cd143ae0f190eaa1eb191439250f38cf60b9a878c6790602023c13b50ef862e19641289094a1db01942e5486b91be21aa875c147079e41ca874c08f05f209da873c1e3062a100411750e580da08c286cc09b21b1438e27f804d0a2d438627d854d0a1d437e02290dda062034a86dc1e307921be41d14885918e221286cc311051d435e31b8824a1ab423c40a50d389de093c18a8378a1a3184430f86b4a19f034c2b0c5610bdd433633b86a0a19713bc18d837ca19313bc1be50c78c32184433650c5893212545e350c383aa18cc1dc81eca18313c485fc7ad0f7542f60458119016142ee31b8668a17318e433450b780da08ca85ac1a5034600923ebc9090fad42ce48d88f8a0d720d43e1906a8f7b1ef400350b18646019c1478617046942be0d18444a133194c84c48439042241c42183628f7f1efc00350ad8c861aca855c6890bdd147627f85690a3942a627d86310b42143a853c3d105ad211e4838846a14b1c540ad88f58f9223d2851c6590cd1428609280b0a13f01a42e5509d89fe147284dc06d0b9542663d686dca12f13ec2878715110623ce46f88f285af077402382d7040942560338230a12708b411780130c2e0a4a848c64703ba0f6410348db8c16208c48488cc8f971f2c46d508f920e2082846c1dd009e192410548258ca619a23e1c7c31049422e8428677211320ec46ac60b0f962352843c50100d2161432e852ca10b19dc13a50838d62420633e867f0bdd41fe37c8724a0eb208c419c9091065212e12381dd061a212c104860d0c1e41d2425c009001608c430b828e871b05041c647c58f8a212a83ec83110cd41ee41887d4a0f313fc02786490a311fe627f804f0c92146a3e4c7c90ff120c64838830a0ef1a0435a50758462004c14748d98d4202e446c87dd918e1f72440c8f7110141ce37c83a4a0e30c3c145506f83ba013c3248208a0db011c065481991ee2062467c68b01420a4235dc7c3119e182a16ec2dd0d6f1adc30786baa0d7076402c82f90431202648d8808a0d318ec333410f8c8a1452086c10d0026043a833c6f9079a1ca2789d0671e260eec7b0506787720ef47985065814217ba831c09b0d020a4a830c8fd11fe21d282fc74b0a6e223e480867191d6223a337c6710c1a19ba82ec5970b95416e11c8e32a0b3025416380caa0af0c9482ac6870dbd414e21b83a70c3e0a4a828c689051d413e34186da8edf1dbc3b68628a07f40fc0e4904d833e0092341c6850d0617ba825c90f1159412645788ff1001154629d8550a08f15142c350458b961e8c2f748a78d92248c2b787cd8f9a229a821c76504fa120c22350418eca1e52371c68705251b8637186170dc1110e0cc84590855110622185ed088140fe0be819d039140f631c86668d471a8c3548628a0771a943558628a07306840e1503787060faa81ac383089e0efa819c18f010a105a818c093012e17ba817c6230c1e012c1064e8b828e0e8a718c1d503dd386e7188033005a386a718ce8b005238c2816c0450199) (ReplayFast.packedGroup 6 0x1fc23f6c8c90fd92016464880491232324448400791ee001a3fac8f70fe922fe48488be8f7f24243df48179212205a44dc8eb113520fe475883e8fd723ac3f5482d91d620b22dec8ff0b7920ae47f882a918b23fc47e484f91fe213a45cc90f1171050e4878142912f243c44b484d921e213241ec90f10791bce48d86f29177246c45d485f9236217a437c86f11c1221e43788869027231c40947e7918e1f9a3e9c8c70fa51fde46f87f69187241c46147bd920e1ef2436c90710d91f8648387e08de723c4379460b91a2182a461c8cb0c152306469860a917f233430545e19186178245ec8c50bc122ee45f85e0917323042f045bd917616f23f8c8bd0b791f0645c85bc82871fc40a140078f82001a10dc1d7043547d60bb81c28f3f17fc3cf514983c64522854c039215143c60ec90f0a1b3078486c509583be4252831c1e120c5419e3239066a0e7078c83950578cbe415a828c1e120a11b8e0f086e2841b0774106420b83ba082a28ac4ff0a29146e27f851a8dff166c37f414d8b3a0532103c1dd040d08260ee8208840b0774102423383be08ca11ac1df04690a2e0f0828a8463077c118422f83be08ba116c1df045916b62cb85ac8b63165c2d845478a06151a28bc4ff0a2d146627f85188a5b1404296429383c20a4a146c1e105190a460f08290851f078414743a583c60e921d3c1e3074d0e8e0f183a2873f078c1cf43a183c60e82745c1e31d1546262639188a2a71ce48a950fb83c243ea877c1df21dd233e0f088ce90970b1442551f382ea063a8f8c0f323df068426581c4a3db45d43a3512b8e2644aa8dec35f0dd522368de888ca3d7245444ec8c9113944ae2c885fb08e244aa8f4c8b3122944968928896a3cf18f4335512b8efe054c8955127a24e14c28f2cc0f0e95243607580ef0049043e2d28c9714fe043c2468c8508c2243454b837f06be47863378fce921b169464b810f190a1184246858d19221adc34c85af8cde4042087d1e10b4a325c8ca8ba903962a5c2c6810f1922165c2c58c930a762434380870d23ca16ba486c699121a243c4dfc8fb0e9524362fd8897121a15540d78782821f169464b8c950e16163464886b70d32324464a89bf0cde141c814810f204147960b48c70a3c71ccc3a351e18b4a1eea8efc7310e9e468e2fd84710e1a45be8c7877ea2bb1cc43a7870b0e8e23ec456c90f115a24348b74ca5a0c213b2452c1dd22b916963d985a4913f446427645a5914a07440e6889f08a6468c53f866f23b22ecc54d835d02ee162c2c68ca1193a14842fc91df236e32942c885070a62222c4878897115a15440d585a4a3bf121c7e783790266105c8eec4d1038d47663ad849b190e246648c891b10e242ce1ae84ec990f17fc398879a913f22948d18c8f0bfe074454a858d0b16321c644853b0a421b242b791d92166227a8edc7630ec218a28eccc8f23af1cc43a451d58bda1e528e9c8ff1119201e43e8806a3a31cc48e7c75b093647363a488f9123617fc48c879a909323dc42451cb8eb617fc25687370f35229e3ad84ad088522968d18c85114e2ea430087b319321d6c25987310f36248447588a52386162c2c68c9319221b24290853b0add229e45387b3193147263998748a37701d48c8c5070a6d318e0528554914f05dc8d18c8514fe1cc44538a9706fe0d7c8c889191236238c37586cb0d92318c64981050b1219bc77780d1022e3ac28c8c75b0bfe1e6c3cc849309621b240e3919118c5229e3ad85ff2376162c2c6879b1926229c64840c5818a00928e3c5910b4946ee0bb84930962071c0798c62a347468c0e691baa38b238c37551c383962a5a8ddd1bb2345470637691bf91fa46f647f88e6a37718040e587b3152e16342c58c991922324c39886c90a4214ec2b79165a2ca227a8dcc5070a611f1e00388c70f8d46de38f9146a36b1cbc39985cb02f631f28d9c18f02f6105a8d8c5c7031d468e8d18a7f17520d743d98bb32362074453451b18e62162c5d691af8e921b248d6d197120122ce46488b28fdf21f43f751ab80d2042a8d4c91b113d469e32986daa2831d942409140a34b00f406551a3a346068453f8177222a1ecc0e0849309960d748d281d1234d469689081770262063c20b83d32349469e5478a9b234317fc39891a0a34b05dc0d08765026203ac0c783db078e1e54224913983c244e28d1ca7f224244543d98c7d0926132c64c873318c617fc1a391a18d961bac3cf919fa26e238a8cec59102a61c442fa85a6a33701d48ccc5210a69465e37588e991d623a28cac4cf2229464e10883ee908324844758840a3230414649518f8e8e45ae8b5890ca31b44b4439518b82d6058c01251898306461e0d081c8a30b17ac2b5518382c200928c0c68f0f29305e2f98c16a2d7243c47d515f900a232448a4c178e6216443858c16a2b31d54386914b88b61dfa610d15f0e89307e2c8870b0b4d306e2cb871f0b5d306606b914a982f169c60ac8ad121e23ec3a24c0fa09623ea5c6c07f00f20092457c755115d2c26388874694ff303c5848a7f171a073460b4a7f981e102c5848a7f181e060c8ac8409090d29fe6078c17181e060c8ac8c1503a2114c53f858b0b1a19bc60c8c1b0f6645ac60f4c1b9836303c610849b0d92400c80984d10dc145fe398911e982f102c60b517d87d62166215885910c3)) (q (ReplayFast.packedGroup 6 0x3a1a967c6190e514b367ea8eb7054a3e8a965c04b2593191c10652c7a58e12ec2588bd6a58f2edc2598cb8a58b4b0c25684b917714b0e25a84a9096e2fba960c6570caa172a95fc6db06694af63238728981f17c460785a6a57717c42aa88b10b4d4ae632182db04194ade398873315914ad638885f1248d471e28391c6a5671c4455d52b1897212ec66052af8e1a4ab63a791ed0f354aae39887331a7d4aa63989246a54f11148288440a54b002c14752a3859e44e2950c27d088d4a7e1428628a53b1c2c2f9924690ab215448248539166214a94dd1e322ea472a94cc70b19e54a5e8c79158a2af1ccc8e584ad0706455c48f52958e161d1a949c6cb0f3d4a461a686cb0dd54a3e04d802491a3026c468528d8d321552945c74f22554946461887ea15b1a048565233901a15d28dac75b09621e6a8b2c3970c51452e37c8728a28302541474c998a0617ba64bc227004932562589232992706848a04c91808e0832642c67b0c5131f63aa914a98e3083c1f64ba9801208ca40fc887103d2c9e3208518952f054c89348ab833e03ec0e044918e6214ec2909164821f124445587b319321cc40878b270b4a05a46388597031210343a48c7d11f2217c89b88a724a2321464987650b162a5c0e58ba9034217bc2bc81c0892322ac0878b2702d231c464b84710922325464885f90b2e1a6435b870d0f06406480891b51221325664a87b319321cc459385a50b12324c206874918fa4a2c47c4c95992a325a8dad271236a482a92ac6c90e9e44dc92a879d2513035c24981c6992b22ac0878b2702d231c423885fb0b12324c290858d152e053c386874b11f624043ff912d0ce21dfc29a85df024206ca087c8ab0b5a453c28287010c8a043c59392890f66169464c8519120e1fcc0c7891f081a05dc63e8ba924a23252945d13724a14a260878c9111562c9c2fc85ad229e191438085050b2e325c28c8907031e171c8da874711f6225c896923c821f22ac8a787010b5a14142c48c930a42043c3d98c990e624a1e298927f911e1d12087c8ab0b5a453c322927f164e163454b85890b2e043c0e5926f175205dc39286190dea470e29685ca992b324c2c591c2915732544558b270f663264398927f18e249f63888c15233922ae64b88ab1922325493e814f164e49fc63884710e2617c42d3912312221a643c15285913a248a941cc150b4522ae2c48c930a4222ac3d98c990e624a06364920b1146247c91348ab8b12324c2908c950b1a2a5c64b85f324fa053c93f8c710e26169c45588b52352201c593912b08e2177c2ed81b3022e15c293fcb270826043a93ecc97192a2c9c087841318e2124439389038e26054c2388f348fe31fc4481527b8c7240f493cc6190e4921962158865122d15062a0856aa4ef1bdc39252758122032a939c76b0f6149c632b903ca4df01f40bc818ea4db176c2aa47f3918a474c3f9523d8d3248f42a7526b86564152934c53b1175499e2e4818ea4cb191428d52638a4241c2930c0f901fe009292fd23b0f2949763b284810f29496e03a8c20a4b315d408e86ea8dff0e6c37f52578e6e47f2908d1d3118a484284ec6492139495689b91a90e9e1b243cc85b70ae9494e33d86b4a4a31b2439b91cb0f3e321424984b9222a2ea2927c5050e0216aa926c5c50b0d492e26a81c2a493304c490879ea253141c2f89129238d491e60a85a6a48b1bf474552438ade30743cc52418122033a91fc555247b176c3bd523b8bd215aa91cc73f09aa1ec291bc74f245b1cc4916480d9826203291ad1db0bdd48ce365879ca4631d3c3cc522f8b761d1a916c6c90f3148ae89b8888a453011406552278ade48962ed8798a4470a1c2235221923a44b4849521f8e9e48763988798a43710fc2f752198c7240f490bc6190e45160e34185830a8d48562908570a427010c28b52118e163082907c5b70e89483631f86b282ff06140bf51658d9245942b7520b918a1d22904cc1d0add22c644d88b0a24f17c42839127238d481e45e8922a40b15bc37392038f9a23b260cc57118321552892c531224a153a900c17d004947fe39891fd8e9e1e6a8fdc5eb0b0d47e60e381c10342136a8fbc6990dd144d63228518a203303c2d1472d8a4215d2393c72d0c221c9a874c17d029943863e388c0a1631d6c3cd438fa2020e3a84bc63b0a31424e2fd875508c21dfa842c09501a51fce84287448f7b1ef43f9508b809e192410650858b6e14c2838c53b0add416e2ed8780a0a7013428c491b8d9612dc3cf490f8aba17ba484c6c90add241e01f80430b5923fe0c288fd80c6172a0bfc17f004923de34c854f0ade46a444a48f183b2422a475c631212d23860f1905283df18d40f748df8bf644d2469c1e1212523460f090b081ab0b1c06a48cd83c241c2465c1d721d1232631690e0918f08f482d438d83b60e3243ec1d9210908560eb8214871f076c1c7439183b60e4210cc1d7043108760eb821c842f075c10b427783b209da139c1d904e509e60ec827884eb076413a427b83b209ea287c4fb0a1d07b60ea81ec83e707540f945718bfa15c22d3c5910b4d168e2c885a28f3717fc3cd41bb8c0206ea3cec5ff0f391e662ff87988f4317fc3d045758bfa15d22b7c5fd0add15ce2fe857283e307540f841eb83aa07aa432c87d10c9215643e8854917b232445e47f19192) (q (ReplayFast.packedGroup 6 0x292c27f86210c36184c33385070b1628ec36d86c92045505e4c081cb129150564a981cb1325258627f86250c2650542d649338c26186c3dc86210d62199c00880190b1a1044a0b84f9082a102c1058233118e24cc0e58960a82f004400c8415010d50562d581690e49504e4cd81cb12b1504660b894ca81f1b742c3540584b608224edc6cd0d92276a79ece631f2208ec7b848c7a80a231c79e823f1c7150360f2935b05724daa21cc4390bdd502e40381b2a6134c247ab54098b321404a00c73f2801501e3b285eea80b391c7a8823b1ef9500e12e93e8a80305ec2e553ff85921ad29feca0f0a0e287a9fdca370a0e291a446d199111a1bb2214c47f04fa0b841e68440884f10a42ef84268f070d649fd477d8efa17443c153fb8d361ba29c8c09b0d0e4e429fcc0130195147602486410a394fde624870b18954fd656a84ab15914fce2578bb2a547025495153f183c6078422453ef826e032a9f6c1e10522188401253eb801e034a9b0c04726c14fa631e93e7808e08229f2c3f90cb208ba9f1c6f107214f8631e826327bf010410453c784ae4f1a9eec6170d694f6e134837ea7b32d745b484ad17114f5e32f8232a5b700cc04592db03e508ae30d822b00494f5632c8232a7a7018402e8334992f09fc64b53d18a0e2fd29e7ca7d09322b529e6c1cb15bd4eb69d68bf8a79712cc68f53c98786100a9e3c65900c208ca9e2c67704ed4f0e8e99198a783197c11753bf80ce08b29deccd501b62a8a9ddc06104614ee6030822c97272e4c5cf84b518792e4e25d84b717254e9686a93a4a76f0c9420153b5894e128424d8bd6a5b74b6c05853b3897212b45f253b1837203929d7c05727454eb62558d4aa757197c11853a985fa023c13b53a7822603329d2c059060e4e8e3278218a7432fe40e58b76a73f1a9c314539d812204229cdcc4b08c230fa9ccc05d02112e9e32f909487d312c425d8ba687cf0fa42dd83e6a72f391c73186e51cc14e5604d8323051d4e4e34082c921b14e46195828ea71f1b3c3ce538d8df20e8a9a2c03d02564d129c5c67b0d614e2628f93878d7a161a9c2c63b0086146a04cc1450132009264ac75b192908d60338234a70732fc8e58ccaa4931b24484873724914e0603f8167031d4dfe7558f4b05763f429bec043212d4dee3408643059a1ad29bcc2cb008e034a3a3c7310e8d4dde189828ea6eb3d5415b8eb6a6e7191c1ec8728a6e30034066536fa6da3eb47b082971f9d4db69b6829905563d129b6cf51053e3e727a0c68722813ae675c8f611d860ab47e74eb99d723ac41558e8c9d730adc1588f509d373aec7458e7a9d0b3a1475c8fa5056e3a6a75cc29f05423ae2742cf411eae0a94742535ba6da4d6c74e82a31d0d4d6e154935aa6db3b147b182a11f5d4dae9b582a5056e3d1a9b5cea5053e3a3a9b4c2f704e94d9e9b393691f6e0a947665369854e0af474f5367a00a3ea41548ebe9e9b3e647a6829f1f954d969b293671ed60acc7ae536785560abc80253659e9a3f6c15c8fcaa6c701049b0c64304114d7e9af842108363eb29afd003083e3ed29aec647040d4d6e15d8f42a6b3011c102535788423afa9aac00f01954d4e189868705194d46818920901954d3e2d5816ca69b190c103534b808a05b29a4c5f9015e06ca32ac6550e8542c639890b081f7040407d8024a68f01249a2c09101994d0e04a80cca683077c0ee826ca67f012c02785aca67b194c333933b8c1e1b7a11ac2350e7a197c3d843ed83ae076c1f64c73a6761a6c34c8c72a677344434e8c76a673078c0f0844113b94cb62fb932ca44f1b242909226a66f176c2b753358e624cc2999c1c70bd6171c2c35331a2ce48da997c589156d4cb63a786990a7648dc48e8897225a153c927877aa50b14ec3648555250a1e62995c6f9265318fc392532784fa0b82111c2230cc945d63a787478e8e45d43cc53258cfe151a991c6ef07214c8630b8666a413011402485ac8f431b3c290853b24121e82486d30d121949162239245088141361108330921b24340c0d30d038e07140c0904c81db03b40788024a573011c95c531f8eaa1dfa98ec09102154c6e30883a0a633449c298888b112e06ac2a853178342071298ac00d07454c4e30f8728a623472c605530f8e664a5a986c19d02fa070a985c3af07d543a60ce90e8a6130a5c7e148598336116c3aa88589cbf3f7c0938e5ea60f05f48ad53058e8e45ac3c1530384fa0b92429c711233a054c22c838310a54c0601e80cca5ff14ec2b952fd84fa110297dc1a307454be637e83a2a403060490049098a76148448448a7914e218448e91ca90b30e0c255885925bd45ce0b991729e530eac79452f78e661cc45b052f59b061b3467352f3898603cc0e352f18d961b2467147f18fe21d228f2d1e523394bbe8ce904b11f61c443a552ed8986071a975c5fd22e54ba648091c8a5cf1ccc90552e58eaa4b8e34c8780a5c304140e252df82e64b7a919c0e3246606ea96fc4ab206d22f645e8914822304442c58106a5bb1ccc94e47698ed21ec2429c853077d4b6e40c87d8a5b31a7c3c052d78e661cc46a052978e1a4a5a968d2d125b24b5c7cb82b71d314b6614b82ad05563a7296bc29f05423aaa968d2d11e963a0c1528f3ea5a34b4474082b11e854b5614b82af05563eba969c29f05463f42968c29b0532) (ReplayFast.packedGroup 6 0x1484a12553781561a742aa553599b20d9408745b38b6622e2a99c6e50add54c631b8666aa5f1c2c3bf552d844209b2a95c73d0f611aae38d86ab0f2954a62628338aa4f038c97f480d81c606ec40692feaa4b1d2c8df86e6917714ec8d488bb2a4716cc83855218c2a189c392551f808e52b293cc60d24f121964328c7caa3b198c11954d38c1a534aa8dc61b0c4a1d0ca334fb783be3edaa8cc6130c36199aa8bd2c10ccd54563858d1aa81f186c28086210a06503aa89c0912a19544624990b0aa1f0b2435b550d80ba041aa37c35928dd4276027909caa171cc48e6c75b09664732607cc0f0e9554261eb95078096082aa82c69d0dd9418e1939062a967012ca5955038122041aa80c60f0c221dc2a7fc147074953f63a0873b207553ee39891cca9f3185431186b4a9ef1bd4392860d0e8553d6116822f00d6198aa79d09724f616aaa78d0191fde0aac7bb54efa29e44d42d654ed920e1462a75c69d29d30d640558eb2a9cf02841494f07a03e06e478354e58d020a422acc1dd03c20b7a2a9c5530b9e1562a71c34d23414cd699a8912a9c3089c20154df828e0f1c1d154dd98b60d7c57654db8c6e534c85d54d98af217baa6bc6430415535634086b08cd318e493c8668a9a7185c35854d18b16151aa67c60f0c3e1c92a66c0db0ae1532ea5c9328a7eb4fd425984b9157d252e3a7894aa9931ccc3988c3ca98f183c30f8722a98b191c16893e6a9870b4c35b54c186a63f9aa55d4b92955252e4a591fea97f0b5435b54bd843e0cc2a5dc6f9293152e6308861f0d6152dea159158a96b1a0414654b38c860832a58c095019d52be1418446a95b191c10552af8e624aba638cc71066552ae31f87228c170fac1f783910ca2182aa54c5290b0d529e0a08390a94b09f419b54a384fa0ccaa50c103004933c6385870d19e1527e0ff82e8a93b12cc8584c978672325c19b52d988be4b62a4dc061010d52663238724a92f11041f983328ed318fc9c587690d6152563b59065088d4c4e3079312a9271a3c3808794a923241c0c7548f88ce5236386942b28e5522e1a584970d9a13b4375948991d221daa43c70b288952163889444a82f127c24c8d28a76b4ed4a0b8beea907119c386877ea9031b3497f92030dd151fe36692ff240647da97fc6cd25fd51f6004800b020d0d561ae835514fd51ee8e08748a8f30d741ab8a7ea4db49b43c0547791c6239489b88970f3649b62e8926ca8eb1d04293905ca8e71c34a38c6990ef922fe34b8693117d51be055869d0ab21bb444e88eca8db1d148b5877aa8d714ec290943ea8d33d4c9638f9ea57f1ccc3988d329ff73fec386870b1a0d3fee68487111add3ba677c8ee1053e3ba27dbc61d03c2188c95f4fa79f4e3edc7fd841f20093e9ea348faf08363e9aa34c421083a3fd2a33c5010b32172aa32c6150c3a199c9a05463817a030c01251f382c247caa30c319062a1ec2a2fc39528b551762e1818e9d6f3adc2d08e74a8b705d40a64f4f9f9a3d3c15c8fe2a8b305e40374f1f9e3e13a42738fd79f9a3f542d08f1c9e3f40042758fdf1e3e16847eb50019e5a40042d09008a82f1264a0b545780ba00f40435455a8221d6c227838313172474430842a931326244c58024a8a725b44b58024a35f1cc48d7543b8e6246a4a1d9420a8a31c3c38283910c171f14305544f8d2e14242a7544d8e62512e364879f183a4bfaa22c5f128895126388944786ba46b68d6874aa88b141c880d1010e9526861b48fd8933f267c4d08024a88726c44d98024a50717c42838711250551062659038a87f1cc43ad86c9248550f6300853b0a4214c444491a9116e50ee0db8570a87311441ab84eca86f1cfc39c83a2a86b1a64a19d42b0ef950c634c942f8a761484902542d8bee141c8c7542b922250a6462874aa84f126c24a8b60a3bb060c8ee5425a29e16b438085050e96223c2985419a8322b542508abea847236c10c54218bfe44dc45b85d7190d507e2f891c6a83b18740ef81e10c461b6c1995419892a126c5645417892a126c5f154158a0a16aa8bac73122e94b962fb92e4a7ff1a049ff422b83be08aa9edc13b27b54ece25093b2a82718e441252d38e6e246a0bec17d03814b1e14b92d2a58b4b1c3cb92c4828716540a146f38b261bca9bbc68726ed4de604a9378a497060c9254c93898e324a0f7c1d503dd03560f080d4919b0b2446648c9806a23228adc17722b54b2e1ee92caa8231d6c24d8c86872f0e5c8a954078d924cdc3ce533591d21bb28c7c70b2505160e2f7809d0b05408e398918f222d3c26031852c91ef14ec2fb88f694970684a034a31834207024e1c45525c927064a689c30d3a28ca4a6c6990d3627024a5c91d225a1dea499c7b909fe1894309941d14621ee4310801f0c3600640da8933021250544a6894b0396261c06d87b71496504a4a5c7b9282a253427f85ab125a252c78487b728253c262fd9411246e06b448e912d222d292e36d86c91e1124ce2c48a310f725054a0b8a311266253627f85ab0e1625340e5898a9267184c30d86670d3224cc8144a3192661ee43db858b0b1a292c8118a37266a28c2811c61b0c421b6c309866709fe1a64811941f0b56291ca0c8a38a83f184c27f8625283b1c8c392941b82d216b2a0cc6c9204d408e34c86130c36199c27f85072041292e4b08a331482)))) (q (q (ReplayFast.packedGroup 6 0x10245af849f02e622fc3dd498d8be216440b987330c0251148e4950b0fe223e447d852310ae44dc82583eb190e471c3ac9450917f10245af873308262c6c4c8898d0f2e0d74a118b870b221fc48e488f91202215c47483ef0422084ca22947b0a421bac38288bea847162ca9c8b82a2370174012497f8f2e143627187ba82df07340e7805b2b4a05bc52b87330a1a053c0b4929d14c1143652b8173093e1804286858912fe54e452f450d94ae1ccc493892b075229742fb8699223629842c8870b253a478c8c7946d2ace143288dd14f0e02104c527835d10bb1bb48df874a82df56940e6805b02de053c0b4858d2b52104ca11416f839a569402d841302de163430095ab22361ccc0b9875316f616443f885210b162de23a9c7332ae914363f889050a1a1d4c3a8885d0c1605041f555ab839a16342d6914f0b161414380874b11f6225c896923d2a722de2ad4d11b0e664a74aba8b7aab2b4b9c43a523d8bee48f20b7c58d039a0cf427484eb02de508e88d87332b2a0d74a168b18a237508c5ac416f8b1a16b48a786450e0244d4a9f94ed27021d2c09e816f11f223ec06b8809225a06ec2e9911aab4f17cc38591e322d64512ad2c40900b5568e46d93a2ab4309f416f559f860209eaacecb870a0e2df2a2fc1a328bd566e1a58361155556663859144ab2f184c0125593894632e2ac8c7210a2216c2ac7c4cd24d9562e31a81f2aa67131493654298d361df2a11d48716b949b623f92fca03f48240664dff9006201c44d891724d9307e369953a80b7138c02d87ba836f17cc60f405b80b607340e78a550b1a06dc0e68b4b00b7016c0e681cf036e10ce5be858d14c5016e21981b71bfe07340e7805b0b1a16244bfc60114ae297c530873312f705cc328c5210b221fc202dc1cd08ce1c343008b5912f625fc5bd8733093e05cc2c885f316124c148c788f9120a18b43488857116e21ec1f783eb2b1e13b4328805b070e0d74a114dff886606dc0e681cf203e16342c481cd039e180452b8dff14bd407e52e858b08ce1c345ac8b79093e21e4a994dff8e6605cc29088790fe224442eb85cd290515ee652874a886737fc2bd87270866119c386858d0b1250a438681cf203e2a8477f8aa8a03f05ec39f870d039e134c206866f0e96407c70588f911f612640dc85cb235244b4567851f2b0215c27efc5f322893bfe2f994b69bff15ec39384330e1a138c0da84c90b1a05ec2c4958b05d6128c0868dff1dfe1034872837d1f1a0bc47ef558b89921cfc3b587b10d7a073cac58aa928921034540558b881a19bc80f84e92b2115ee2198467039a073c271858d0b1215ec2458a5914be1264ac5948b14a5562e269840d0cde400aa99c52110ea228c48884ed2b0254cc3be457b8e1a13242bd443388ce1c342199429ab1e50a443a44338e1a119cac584330e4e07340db84e31676134c5b284991f77122c80444338e4e1cfc3b584c90f62564c25190091bfe0bac271817b081a43942e584031f1a421c2198eff05f23eeaac9c727036e1324ac9840d0cde407aacac35d1629564e0e684c90e7e1dac3d884e91676103433795919e0e0c7c7f5558b88ce07340db887910ea562c5b2849909da0d742068b14ab1f128cac6c34b09d9562e26484670e1a15eaac4c5110b5556062ed85cf290555f62328b6aaadb1ccc0b9956ca9c31bac9018574a9a3099c33748ff8e7e538242ac58d29a115ee2cb873f02f615ec939905d0cba14b447f806d031e100c0a78381077e21543a5457b8e7e05ec939857b0b9555ee36c953aaae321e443a41b7836e55f40e781cd16a229545a3858b0bee55c45a641b789c61eecabe81cf039a06dc52c8a6308aa52320dbd57d09c6122c0e6957b0a9218042c5948f16d62e0c24c844f0a76148443c94252916228c0b38b410ae253cc0db90031be21fc4269873316bd43d62d690f5229d55f6abd854909c61804abe9581039e073452a87bb0b161dac5a6853b0a421a6490286bd0d9a2ccc266953b24e62d142e4872f093e05cc9c087f129e637eaac3c897225a5614927877cab0b17dc3c085db0a9d560e4748912ab03523cabe557fa10e172aabed57b0a92138c30081cf039a298c3dd858b170621e429d8521284a228c2b781670ae2549c35e94f3037206dc5a084cd24e637ec39787f090f32314a9e85b70e911f363e68878aaf755ec0e68b4f291e2e1aabdc1cd290e52145a855798e223452abbc4911ad155d634c947a9c0b38143f855738932127c67555718d3255344e153cb89724f2aa28c14128a155be283956aaadb14843f848dd88ce51ca45fc693117e2374368556b8be2168aaacd5590bdd55a639f84c924e5559ea159144aacb190428a5563994a47228c6d18d09d955863999304aabf504488c943890831c7438c862886172104185555d8d1e51eaaadc21f04d9318e17082df0d1e318aaa3d0792a8e1462aacc76b292a111caabc68b0a8d55568e98530aaa7231491755518a424492aa7c8e50dd95536290853b1216245448991a9113a224447485710aaa466437680d7014a01c419e813c87eb0fd42e5554b8e1a1c2c6595549a25a1df2aa3c64105c154563869514a47f225c896923eaa8b14142a955438be2471c893904b0b6e23ec3a455418b562c9c3ca553fa41253baa9ec8c523a61d2c9278530aa771cfc26987b0aa73) (q (ReplayFast.packedGroup 6 0x489a512c05b02f64e04a77814f081a0fb4ac991b72a66162cad981932b6a23e447d890123521ffc3389349021e2894248950b188e35143b295a12a8252b43c6932719aa12eca93c34723414c9e1b4932693430da44d04a2583264d2408785f91ada148429d92632a4e15c48cc86bd19b6035c0388369134228946a580a508b206caadad1d700b605eca9983ed2b264e04a77814f0b1656cc2fc81931ada1d2c3a488790a4214ec380872f1002228c44c85ab20ba4d24a9385050a32043c66d85510c1a0da40528f09144956ce1f68b7709222dc2ad1c5270b954d262369348ab4311342419349021d564e8db8d030f66342c2c584911a0955b668284591a89263625c898caacf1d6ca7d5223a16a488c012555188ba043aaa6c17502be063aa94c6c916e130568ce87110e623052a82c0a51449529683c85b0930b0d4ca8248db805a18bc0f845cd809605b21f6c1cd07d9087e10f952887db261411b805b0f6652942c6840d2866162cab381730e661d2447c885707d60e1c1f68b7f16f21484a1043ed82e61ccc3a488f910ae0fbc1f689010ce223ec44b91370b9a53eca10879f25a617442ed875909fa148e2928523289e568a2e6d1a90c022664aa88b850bb2175c2e685d511764664a93944f0d7e193c46d93aea94b016c4c287b30b1a1034a19858b294a5532ab3cb6116b212445ad554d96a62d145a59249169952962098984a87b32943a4543b893e564a4c2c1cd130a016c2c687b30b162c5458e8dd989222c5a4c2c1cd1309268626294a4930b54cc337943d083216342c589a12866376439894fb0e9217442ed875711f223ec89b943b112e1e7c4c28b79289e1b2c361835d28f62cf434e8b2b1bf723c413e83691f393766a1981b516c22dfcaa8873306ba51ec6fd8dd90d3a553427049a18832268439884a729f61d242e885db0eae23e447d9137112e1e7ca1d898516f20d74a3d91a10d86513c34e8b3d11e22cac262827d1f6950ee290943a93432e145bf835d0a4214ec2048b53290a2e2443c88a311ce15c4a9386ed03722d0c34e84c513422cc2aa8c60116c255b45c2554d86d22cc2a1ec66f2a66016c0da954d09ba28746fd8417236e16342c5955116c22e145bf8b890e66141ca1e554d8b1a54e42c5954d2aa3542c5b3835d235d55365b68b7f06ba10245a9844f290a13b4ab88b88aa7312642538b6caa671ecc02d546d80960812a2fc15f28bd50ce24f84a716c150961b4827d0661505e1b495a0a5b3078c0ef840298e30da409e4a25827a035c2b84a21863e54ea50ec4a7282d0e4e1c995328dff1c5c37f4a19847a4eba506c35d0af523fe0c288fe92ef0d74375481383c6078422042138e3e1e520e9c39309020f7a02dc05b03a6204c698873302e6084c6b785910c021fc4290858b1ad5204e0e9805b042635bc2c68d6510265112109c05b03a6288451286010b1a35942c58d6b16ea148429d85f9042634c40b9873312ee1c043a288f911f624048d488b7112e19c4504d2630ae2164c2ca944f0a621b1435f80df01c254e24bbcd310e6616ac28289738a62230644787488427016c0e9858d1aca2dd42fc81930b1635ac29d87bb0c021024206873f1a1219bc43c88a32a4e498c66c86bd09a649cc3d88d4909161d3422c8df10bc1074e2c6805b0c02074c1098d630b221c2c4608d2b02e61ccc3a288f9116e14842c58d6091831c2c5b7840923ca340a456c8ad1239084ea4388c10bee074c02d8b731a5e1ccc34c82131ff625cc68342138426104c62442138d321ccc0b98a1d14324724a3d88f91202084c19e8353068e215c89b88e91a8e043c66b917b0dce09f46b886bd2b1e13341c08c709183521c0e9805b16e610247fd8d070e9611c447d912d28e521fe3389198902710247fd41e9a3d246720e9c05b0c02162c0e98d610a42204c4608d0303d234ac0b9873323c61fc447d85d70b9a44b43bf847116dd07a64608d031026162c6b08521141228342cf817b081a4e046228b6f29de1d2c0c985fb08e2053c47d89010ffe2134896867111d206cc1e0877d0efe14c429a88c903d208fc348875110fe1bac36288c29183162c6b0852102d25092409c7010e1a453c0b48d0283a7016c3dd858b25b217dc0e9881311821a644bb87330e8a51b447d85db112e561c0d7855492ef1a642fb95b32a9a34b24b9c471260923060b485ad0a0a1fcc44c89112479204e1f0873f0d32204c26492730d7a5492409c6990b16559c6a284612865074e2c592d90bee044c4bb897316e21a6429d85212a9a4814892877b0d8a1afc28487511182204c0e952d98bee1c04386914f0b5614140b48d050d3214ecaa85089866e019c1194709a3e600921c4c173096a464a109c75502e611840c98733095645f41c485fb11f223ec404885710be44b40dd83ef085a424c96c87810422084c33b808f04ee1c2484455b39a5633b4ad8c47128e556be320863f0b5556b638691e2ab57148407195a98d9a5382ad2c0712331559e34c85fb0a761484aa69205224a1af436685050b561c04849877b1a3e331c3a6953aaa73142c870545183ea09f423f82e0a84712bc66d51c78c2e1aca876c1730375264630a86b2917f11bca14443380d243b202dc1cf039a05bc53181cd02de016c45f8169170e053c0e79543086522fe0b781cd039e10cc02d84e30c02) (ReplayFast.packedGroup 6 0x29862909232924b24944c5c5d908162b6a492cab915a2176456d8ac514c2066422c87b90f6e2bac5768755115312b41c1898b239520460d0911e8bb3249453c81cd14c116f630088a3115216f440885d8924b2494562873315121d2288fc4cb20852a264928ac50e6623e489b8a8915da5764a088aa915a2444e2659114951324943d98aeb1512465456845838b061ec2492ca6122422b44229911315d61ecc57694110936249443d911ea3570d2c8d0511f89da0d74b0e511394c2448456884530306138c3b99113155213448ee81c30bda102455c872709161c34804849b09d22bb45108fd4a22729842fd912115a2114c17584971f762bb4398911f0e1a102455c4fbb83061cfc26a924b05fe444c2f385cb0afa46aa544cac5092a11547dd8a8909d93eee43a88c52c412a261ae834b15122aa4b0f8ac5092a115420c877309c605bc53c84d708263eeab10d1c91589587e3b9850c9f772ae43b987270e1a3eea432c7550706116c432561d881a2a223e3c7c71071586e48394eeac3303040648024ac2f12c4ab35615a44a1cfc5d38402aaa3114caa8506ba0d6232ab09c7ad065e1b8284ac3230cb24252b08c63b0a354ea633b93a8a74b0a5435a536b8cee09e2035d0b7046601ac2e54f5b84724e940f84f2b85464daa793c0cb0126070278ac16f14c53c3e009800b010d3c3678696111e4e0ee41d58f2a9e1b3c347878f67076a3d5a787c3ad07763d6a786cf0d1e1e0ebc78a4f27ac223c9c1d98f34ac230ef41db83b11ff14dae31781f3102a20c433b88caa6b74d6c9b582bd054e3a02b07c03911053cbeb07803700763cbab07cf0f00723d7a10cc633077a00dc0f840e7811e43c407387e710710016414883b0432001413b52e189864b82b06c4b92491501e89b91a90d9215d40dc9406ac17247489692e4ac131a641a594809213017498e48a1826206740e045b5820a47720d4c6990a7617ec364874f0bfe14844849243114216d444b912d117215540d4878091eb05e407781c082b305042d086f102b223d438a488382b2220c287560782820552b02c01f0022033a1e7c3cf1d15580e1af835d154557e600595f8ac0330dc61c8c171869502ea0588b4abff0e7c8a48149031d57f60a281a6abf71b242ba55f98136573a5cbcb9d0d322e5aafbc2e10f2a41043b18292abeb11c4a4655f381360a4aa6bd4d705ca0812af8c3471ef557be48888c52529565e0ee9597041557b602095eb8c7a082aaf4c09b0515579e2ce859702d952460b39490ab9b1be41d0550787ba541a9bfd37f2b99556626781a10ed65562af2c5b90a69578e25694fa8d131a2414855e18cde0dfc7ec4575a35244dc2ba55df87b252b205ac08b0169577602c82f104314dfeaee937f05560ab4762537fabba3acc15b937eabbb0ae415d82af1d555736aee95cd1d060af49bf55cd85665732aeecf531d1e0ac47b155db8cc6470a3dec6890519055e3de81568e57165c2cd872aabb31294949553d82ee47e2998c4e307d94cb63998388a44b1cfc3d845758aea15cc2db9224a3db0e641f9802503ee09b22ecc5d903750bfe0bb81c684eb19e417f827498d3003400483a30c3208ca139c08f04e5319e153887c98cb31a46368c650922162c6334c6998d21ecc6354c6998ca17dc34c91ed18d2162c3db8c67021e148429d91250a0a54f42d588e712221c0437684eb0ef947b6a438c6498c3074458f4c5f8d160a3a5d0c7b918d61cc45d085892662319a5d0c7b918d62e84634932d18ca1a6458f86b718ca2a3c05480d11da610543374ba18f7231ac385840b18be47b45d0915b253631828f6c73123da45ea996c58d0b1631949968c66a2ab455460f55d78d92352a9dac0130525287650e93b4ab73068cadc54578256515a0bec19d02f9539e34594e6a6a3165c9a85131902644c24e1c5f71385575629f868caba7128c54f425184a20df2ae8c4cd24e5573e17294d705bd573615a8e86ab9718fc39555c984fa0da417255c78b3a166c1d154078f3e16dca0355c58d361e02ae1c26f066d55ae32181f50d69524eab594930a9d570632d8742895f12bc68f55bf8e2232d264cc599193155e6abc8d80ab7b197436f55bba0323ecc14e8fd4ab730e64a2d55b795ba46dc56d55b58d5e1e52ad9c71123c5564e6788d3d0e2233ca441c7f71105528611094588a27144c2d640fd81fa5282aa0c5c500dd54ce34d928186b21bb2913c35f00ea391a8b9c0750a690fb62c683ec942b0db4508c0ed02792636380925c8a471d7ca9d43ed87da016c29187b31ace162c3988d6112f7148494045238a460fb402d91730f664afc2c5897b2506489a4bdc05b0f66162c1f691730a4625ec2488d69142234b450a898c92f74afc3008d711a6625ec6b651738a460fb402d87b30b1645cca429227aaee35c28b9d1730922102468251738812342a8b0c14f224d28962e1817922c1148e1f6805b144a148c69587b31ace162c25c88791ac2228c48f8a098a42501a291ca2500b60fb48db87b3257e162cad985f9082e08dc91388f911f6240442b9137112e19c45048491142234b450a817309724b4c897942107de1e7c2ed87590eae148a504d1a9257e28b45148d6d22e6148429d8a08a44f1ecc95f8748a2e7180469991731ad9289602d83ed144a1ecc6b3858b0e6221e46b088a3123e))) (q (ReplayFast.packedGroup 6 0x4146444bada9121ba2549cc7715322eb40878c7f152607445914c7f8b1632043d9858d1906124463f4bad8f722a625d2cc9f153231dc5d6933717492eb654c8c9f175a4cde3dc83ec975b1ccc3a488f9226e46a43d98bb32356162c5d64c9f95321ee40878c8daca6073c0e88af298ef2a6463b87b3166232342718c9e991b1ee40874c779532323463b51ab8a421b2499b921c994f1c043479040993721e44514c8d8f72043c64681cf191a044c3dc810f19362bcc89084d1164a103424d94792bc1326e64687b92ca132363dc8c8d1936294464fc40d0b49326e3dc9505081a16945794c8d8f720fb43dc810f039a294263bca99151e1ee4206810f14fe1294a934c6b8e62459cb1a4bb1894a46aa597c1690b612a665978a99176259640874b2f965e31ac0878bb19762104463b4bb1965e599454c83a903962ec40bb915b0f6e32342478ca70eb611643988c9b0b12327c3648ca3a2ce487264dca990752326c06880a9290a3b0c651927b2922425c2d556658b1a326c3db858b194e124464f4c6b8b1a162c64d8c9f18d612446534c6b839a2ec42c58c9f0b1a326c8388c6b2cc7135c901c0f305fd41c6290834b0d9a1bac9019070941344dc8d48a08a8ab1284a2a56618e9e1cc429d92370d9216cc921565f815206ca45ec8bd25c916ce2d9891cacbb04148f755618e165582b2dc70d26091e8639b84b70f41594eb298a50acb3074459756578f6e043ab2ad33f2591576e84d95daaca70734534565183a2043a8bec17322f90f3e37c83ceac9f0244816517d8706066c22d917cac9b06242e5558d82ee4bb4a48951b24c1553600f8023034e3262a20c73324f950160e585d8a28712548a1442f885e0f0c1d053e38aca425a9d5c1390aca03428c0c3192755220e09c837e82b31684316814102b21a7c44150a582824f8a096c091025935e6020940498fb0f6412c934c946b168401c81410de20ed485248eb8b4200e437883b511d50fbe5bf83ef039a30023e6d261207d0fbe5bf964d16fe0fbc6bf8177146e28d489e88a1031e053c63e8d1308ca4bbc6be949110f247cc486802510ea218c40084930f9a23d407784ed1aa6064419e834b027a338405291dd036634dc2e8844298fb0fbc6bf8a35146e05dc450818f227a102420981652a9a0f6c1e98d3718a60094399835d11ea51ec2f6918087df2dfc2fd877307de344c3868d79296e354a1f7c4091a6e0fbc380870b18fa35f26bccd7f0e1a0fbc0b78d37224230021f7c3e107de35e462943ef8ee605bc600846b245e0fbc6a9522fa856424a1f7c73302ee4454a20849319c20d0c10884ed10e221d442b88c5245e0fba6bccd370ee605bc600817708d635e46a991152882124c67091e3120a21ecac64d79892a10ac2098d1298fb35e43b9914f228e053c5bf8d130bf611c4b2788fb0ffe213489683c118fa1df43bf81e51aa61a3c2ef81b3014a0aec64e87bb08f613e4174564f9af21d2ab26c1d115c535e6380870d228e344a3e6cb7f03421d942cb85ef0a72132c6708493151246dc06b8ba11a2635e4232834b0d9a1f34276481f903e07bab25d24b0bda48e2a82c0f323b91546290853b2a0a1542b24c70120814ab638587312559591e3728e089bbf375c3bb8ddeac8b03cc4869209120e04f22c1d133099e1dac2e48583038947ae8f58780a43710f490d52bb8bba4aeab21c0130199457e8af81b2a5db05dc97656418882111c0d1938c914305dc89e88a117191f363e685728d0b1a142a3563f892613b292fc6af24bd4d1e2b29346ac7b15fc370563b8c8e11041e6907eaa0f191ca83563996222c7458584bb096e2bc48908b0eac6f06843b584cf088d58d6398879e9c3700bc70d552b845e4f04a95563389ae04143d885e90bda161c2e381c8ac631dcc0b7562fab8e17bab16c8cf0d0243e4148562b8126033283dc677011a02e483d8276a9b356fca6c56298a0e2f42b13c265031d58962cd83a4ac47223c8cd55a982ee0702aa9c0dd2b5153361a68cd88bab17f4399817323c623e48d488b70baa53322e7c889111646a489685710b9e45622e9cac702de29ba215c7550e1a119c1c187330856174c94b442b8e6610ac8be955310c55886a3c810f06a60d6454354d9a9b22f4ab0eceb50242392aae2c09d021556fe3868711181150eea1d95bf17ae125c5db55bf892a12745dc55bd8236045c70a554b9d62048472354d98e162f42a57c69917cd23f60bc88fca8771264a1d52c785523cfa8e3c60d238d4acea63920c98c331842ec523383be078419a4e239c46048473551e98e161c345e8511faa9656fc67250e5998e2eec2558cba8d07172c34195bc98cb05ec0bb84d885bb159c16e4a2582ea2892630c70b25652c263988b08974306fca6c4a8f98c22e845474c618b1a31925d0cba118c131b606b953c98c331840874ba197421edc6364aed8c82158c35b8aeb964e1454026878d229d2b9657292d5258e3e5a572cf4b1ec60a747a14adb8e16424c8f481b695a3067c0e04ac5804a42d4a5745858b0a043255cc25527a92aa6a7a83fd21c92a260bb8a3094f346a489b90710b6e1e624c5c5fb08e657122ecc5d913162baa2ecc5d90f722b6a4c5c5d915b61edc576874f13162b1439989250e9253ec47c84b9096e44dc53c8aa9246e06849708ae4924b176456d84111249) (q (ReplayFast.packedGroup 6 0x18e439442798c0a09e24eac21520ea21f221dc67905f64ebc83a8276887310ec21c49d39d6e3aba4e7c70b2add259e2838ed0926b24d44e7805b0b12274c3dc89d712c2521c4ea4935a8fe24d40e8896681cf0c0407350e5a8764392a4ac0912bf150861a69420a31f17cc8c751278a42449a8bac32f22e928d63188a34a92701f4a5053fb8c6a4fea8d5c29d235542b616690aca14b0ed4852442f87e210ba70dc0711c354d1e0979346a7cb04aca89476d84aa4f9237fc76d0dfd23fe26988fea81f503c02d547f8b16016a99bc041266d500e1689402a6c30b6c9b040a18142555a62fc0a118bd519e2c4805a867f0d2419f810e8c1716e430552338be2524a64bd233192d11f623e95a0917717f445d5451898a525aa10c0dd28fd502639894208e770694a4a46ff8e761bfa9e5c4a727954fee01d850e8f331e6460ecc1d0e594fbe0bb938112194fb601e9274a78b00f404a93eea3f7012c1eb8204974f13c426d432d865a2e9a8d5c2ed011e4f128bac7ad2c79428607995e8965f07849868a0727da0a2c00c80ff0301285e2f785c30385281e0f0800b003e026c0c049ffabd20a2c0cf81c48c0708e408f8363108a20643e18e310c0657724f9c11701160164058899f81ca1f843ea4933835642823b8c36528a105be36c817709ae0414b1981c90b8a47ea02dc771133e05bc49981cd0396016c4a349cb8e021c2c59785d882df24cc4bc899f0ee205bc4c9499f933e272c3dc897893971dc43dc81cb07da251a4cfc771039a138c1f68a16926724cc3b848ad8d921c2c8ba4771915a05dc3b8899f115a46543b8c8ad02ee1dc4a33872f13e627e44e587b312e2280c4b089ff253a053c933817728ce1eac17f81d1026224fa4e5c771140e186c0bb94670c4a1d0c4f989f912e22ec44e581d12a0a24fa885c8a3123e46aa4f9c17728ce189430d87b708161d0a1eec5ab07ba16b24cfd1212a35261e35e88dfa2a2172489948ad91be26e44ae88ad134a261c0e889310b1a12444d448df91be1ecc4d948df8ee6258445689a5135e257423585f30ee60044011801f0032237c4dc9409133e55840e889f327f5237e38587312bde237a456c8ad0f7226ca456c8ad135e13fc2d585ad0c4a184c3b9910a915b25743dc89b3130e1edc4dc874f115a48daa21c6c90f3d4c0e2419302a7f726a434c89b2a6331d6c91649258e0248ba3b8c9250c4a1ee420c862108161edc3b8951b02ee55327efc2612a11291e385916e93e307442ec49db86e61232492c9f1130e24944ed4a378e1627f6a158fde924b1ecc4b08924917b1d542fe853b117924962808599280210643d980110046007c00c8a3708aa27f44c481cd291626bc4ea84d703a20bfc0798924946f1ecc0088023003e00644c98453039a522ca2189d709ae074417f80f312a527f60088023003e00643aa84550e1617cc8b7872f0e6605bca338177133d276e4f889db23a226e40e783ed12b1276e4f887bb23a2266c22989871336188430d86db2a3213fc4ed878f0b5627f452385f50a42163451b93fb2631276e80989db03a22564a8281772a3559ae48f935b8e62482a92cc0f32b5127c6b3589f102ee519c3d989790e5e4d6a4f8c9f124b2251ab35c9a513e2251cb29c1cb12f127c6b369653130e1eccb3589f10a42472448086710a6216344b093fcacdb261c51796530e621d6c0bb858d141e546c290853b2a0a490c36789ceacd7188430d95050dbe592ab2cc70b143d594e1f689a4a81b16b496585aa94c31b34530535b944e25843aa8461143e1c2c2fd916ea4b3261c517921d8d921d6c90e891f23a6248460988e91f93148492c49e388b2278a51fcfd3083e3f2251dd40d26b528e623092e4942f073c49649fd83a225624f9c58d1261279624d879d8eb61b243ce49ad8eca32624c3c987135a261cb2c89f32cd628e451d8a3f2ca6285c89089fd28222474825919d08122792b35ca3b147e59644f99653142e44844fe9669a822599e43c891eacb305dc51d83e12a3528eeb298a172cb205dc89987b328ce27f451d89610e5e28e4b32d2950e1623ec8968fdeacb3261c4d6d653142e07344d64c9983423262b29d6530f7228eab29c98708221dcc4b086250c261c8c51c870b0022008c4f2816d08e2054c27a8f34abdb098caf656518f1a1ac2af0c5e50b954e563409394aaa302a476954899ada1b3466d541988fa11ec35b533784be577a98dc56501991b4633c86d0a4b349648cc52a79c86488608f8e2499432cec2838b3e993f47fc385922091ab075c32788d499134c6c1054c819c5e08f479d4c7fa54e0a3c30f83a2983323e48e44ba5a5ce247a54ac1af035a39ea53cc6c914f12a4e54c8ba515262a5460c87b30b161ee40878b2b16621b242508c6a9833162c63f87b90b4a043c3d987330b1a3064250874911f253ec8d491370eb646ac6444c19821e323c65083ef092a55443a485210bf241c429d88f911f624044828a8f2352225c338887b06da498c8cc84ed0dca01c460c4c7f8b1647c43d98a8f0f72043c2c68bb1194241c41f74c779242304c9314a95974a31dc54c8c7f0f722a543d9810f22262a3c0e88bb115352a563dc810f03a21ecc54a8a9b2832559a63fca99174a2a4c3d98a5116621ee408784a118fe53ec544875b164931fe1b08bb1235e53ec547875b2226) (ReplayFast.packedGroup 6 0x1674b12481d8d324cd44e147db8d322ca23e9c1cf15e509a6134866e8f9300c40dc81ab13e50fa61f493f3191d1c5661584b9171d12262cd8597091107b617981ec89cb18ec28a44898f1a1c8a1e8c2b51be90e3e6d68e0d0b42380216cc2370cdd07ae9b181ea85af36f411f8d8c842f19ec31f878d0d6507b6327821683d70f446c5412383d636c409181ed1b9e0f44af641ed9b9e07ac6d8812307a2362438a8dc50bc6165c31e88f304c210bc6ea82d7114a4234a8480091b260b646e6856b1b4e37442a685a1189e343c11e83b51b82371c1f98ab8824707ac6d8838f07ae048c1c78dc903d636c42f385e50b2e369c0f6848908d211541e283d9089237543bb8dd105b6147464585a11b9912260f684891b4e048c1c78dc90e2a37140f58db10bce17942cb84e503ea043c159845f1ba214746e683c507b211246ea85a11a8d13960f681eb1b62048c0238dc926c237443bb95df1ba907b60f58db1071e1c546e28dc909ca374415985e507b21e5454c81f51baa0f146e381ed1b4d139609181eb1b624d841308dce8913369c091838f1b9207ac6d885e5078a0f6420a8dc71baa4d843ca81ed835a1c546e28dc9024607ac6d893611ba20acc3bb8a990b2e28d46e6909d018e298c1af8b1a82470e3c6e481eb1b62179c2f285971b261224091818d078a0f646d38dc7089237540d881ed0b2e16845b4841b09e2372a091c489082a36240f58db1071e1c546e28dc91b260ac424484e504020b9409184e31b9e435c8518dd31b82166631982f3047a210a272c7151b8a07ac6d88a7f047a373c6e0863d0cb210145d4820889131c546e28dc91b260ac41c781eb1b62122400481ff008207ec53f810f1b1208f42728dcf1b82372c1fc93d489131c546e28dc91b260ac41c783a903d636c42e184891b4e00c40d883c51b8e581c3fb87db217a368c0c780310e2a37140f58db103ba16642ce805d004a02244994489871e07ac1eb8db0871f179c2f2859b0b3a0e3c223844907e20e8a1c7c7c90b3a07ac6d885970b9a364c6e4859b0b3a0e946e3838f1b96106c6d381b1075a2d1a1c7c59b0b3a0e946e38dc90e2a37140f58db1071e1f246c982b107f237042448041009636246d3823d03620eb459081f7161912260f584891b610e3e1c78d930f9307ac6d880470913373c217c2612bd50e3e38a81eb1b6202941c78d890082097ca6b438f814a166c2ce83a51b8e372438a81eb1b620e3c6e0842f0492122402595cf23f512260f58db104921c546e28dc9056202946d381b11642573c00493d51b9d10be0f58db1049210ba1c7cdc90b3616741d28dc703d636c42cb838f075e4dcc6ea438f8e2a371411e8dcf03d636c42cb863d0f9209841c795091b9a30d42448dd48f9307ac6d8872b8b2e1fe231ac3f1088d10be0f58db1075a0ebc6d395071ba907b63fc8dcc83d7373c0f581ed052a165c13593851b9a00ec31a842f0fa6369c39588f31baa16842ec83bd03e6207444287c921521524787815d01524c046c948f387aa0e3a3e9c18d03d51cae6e481eb0b2e4e146e68635007607b414a83b703e6206c3fb81ad2c0e05746e385a11baa0f241c7442f83d607b40f287d3085e04ec16f442f83ca07b40f5818d1b4e165c9c28dcd0c6a00ec135813b02621cac85d8dc51b4610bc32c86531baa37046e983bd1eb51f4e09b81ea8f27207444290a88e5704ec09b82e283d7362438a8dcf1b8a07ac02a80571b4637043958255065a374a0f5cdc5024e3714016823f03d620743e980768e5700b411f81eb102a423c3198dc104aa196485d86e51ba118ce1798a1883d707b414a8e3103d618cc1d48dd5071e373a0f6c1ed0e2b53446e746058b36165c394442f87aa1caa1c7c59b0b2e18120f6c5971b8a430c0f68dd507aa1e3c39341ed9b8a07b415682af1b2637441c78237047208fc6e78dc11b12077c32c93c72776446c64283f9066d0e3e861842f09ea0e3a244c5a11b4d10be1d483bd0f26369a1c7c5970a3a3734aab86332186166c0f888151036211c479838f0ee61c543c984891b4e10642d090a51a0e371c274842f1b951c561e183d31b8e56846d3438f8b2e14746e6838f07860f4c6e38da70de2168438a438f8b2e14746e687931b4e16843c88d1883db371454986332186165c3868c7503da0f0c1e98239047e371c6d38dcf1b823624378803702824f1c0f983e1071d07b6319859703da20544238c752c660f0c6e356338b2e31d41e98da70ee613d4ad0d0a50832123263ac70b18e9430e6e78dc90556166c2cb95a11b8208e453f826b082a3624087802d09ca372cb198dd305e62864411881703d638c486183a90c561ca46ea56338f5a57e63dd95ef8ee62a4aad0cdc90556179c2f2825514fe08fc6c493c707f20fcc6e584471b8e13941d5841b021e10146374c858b36166431b8c84aaaf165c01d80331b9a14746c94793808a579a395c7930e55180e1788602a23700f42cc859d0122446aaa6c2991d893e5eaa68f971d320a9c7554f97857a0aa47cb554d9d663e7c1528fd09d033a0415682b505363d1a740ce811d1e0a5c7524e81853a0abc7405519a0f2541c2d5551383963022a50c3ef1acd1cae31f872aa92f183430786dca223006400f81068b0316fc2c085eea1e7141c6b750759696340c0e68bcc93af1b7488890f28c0b))))) (q (q (q (ReplayFast.packedGroup 6 0x82a38acb0d03962e4226ccb930e2a308a1bbd1cb08c2582a11ac415081a021411a84132bfe31945d387b3092616341bb84d9199232f4669842b195d13662068235174e1ecc63284d9010a104caff837713b6457c59b49dba90e276c6568cb313862ede43c891093b7116ca464377891616346678cd9196a330c5a0844f0706214c672949129e63fca11ac58d046a0ddc3dc8cde895f12445df4377882608d4206841507da12bc5dc8bbb176e2f0c2158bb4846b0ddc2068085126a05dc8fa82ff082a063c20985e70bda04bca32890d0096276c3dd848b046a09b4960953126fe0ba454749db926a0ddc042946527de104c206858d0f6632fc4ed8cb1010a05dc0c78415081a47ac24d84ad197532fe6648ce1197a2cec4538cae93b71ecc49a8377010a51949f78413081a276c658ccd1198a2d0c65b885319cd276e17f80d7010a104c0bb818f0b1610348f5944d167a32c44538cbe86ef0ddc09982fe86ef0dcc5478377081a1634257933513b6337e3d98dd50b160fb45df84911789276e1bb83730d6e276c9af90050d3a1a6c66f535f88a2117c66c49db86ee276a99accc726622ee28f5c40d19721cdc20a858d1992271c49a814f082632ac1f692b517724fbc666515f8bf2103465c8085138e24d40bb90d7031e331c209814f0e6632ac95a8465199a4fbc8af8ccf0d32596a2eec6990bb9457e3d99143881a2e9a86bc58b19961edc86b513f82ee063a88dc4f123e9439691886e7a33e1b9a86bccd1218b1cc44bd50c38ed6112a7cfce811ea63e7c1508eb2a13b17cc523c74f0e62291a83ac28f18be0a340d285ee895f50ec87284af095212d45f244af895e2f627c0c28d0e760a3a7adc6a90ad53cd62d59053229d3bfe195805d0afe04c47064e31879a52b2706c09b021538062bf858e904301dc41093ae9bdb0a841528db89bd718349ee443b811a08ec150843a9bab334c9988bbc8bbb17742ef91eb0aa9374e390914e9ba30c8c09e4dcf9ca238f42108e4c9b9b077c0f083329b9749d4004931c83871edc0e14db1831a04f25d4c18d0f4708ec72a41c38f462ea46d885fb1916070a6e4c17b2bb6100a0e1c7a3038617b43d391f51796371e0e583ed1565370633184029b632ea43d185fb03861dac3a687b719ee1c34238877f122223146d88be50ed617b492591e31a3d36c60e583ed15951e8e3db8ba903861dac2f68b6316921e9c3d18b5710b236c23d1c1c317521dac5b18b491b821e9c3d1870d08b605ec201840d041e2c4ca46874b16de24042c6882d14b60d7c6e2c075048537060e18b4917521c343b58b630ebe1d9ca7f90f51dfe2dca6d8d1f515f9369e27a90089b271af4a184ba997521d7c0e187b716e92ea65d4875f0386364c3db83ed1b47072c56e4d938ebe1edc5fb4a198c7618e42d545e1801a021a0e1c1c30bc21d7c50c8abb0ed633fc5a884531b46162c68a875f0bda1dac67f948b1b2632d26d1c1c30bc21d7c5a881cd17a528663af81c30bc207445a845e18bda28642f04d9389ae47d26c4c1cf14a917863b585e1038636243d3875f0ed6138c24581c3110a37ac6c985fb039a07445e48a6d0332162c2c68bcf117a41d26c9c1c30bda1e9cb1891f515ed36268629573179117862f6924b0bc11c963858b4e8bc3070c2f0963115ed178639281990bf617843b581c3110a1d7c271848b0ece1d346c48861225a10b4acc81cd0e9a17ec89687810d1e09bc3ff8bd121ea053c0e881b314da0294154858d081a2e8ca8c82e69b131dac0e188850bc221cc206963121662e42392c76b03861c922f0c76b03861c943b581c309322bdc20685e106ba0744536858d103a2f32392d6311791178661684991721070e3d381c30bc2119c3af876b09c6122c3b3870d20121c9431c9002991f2e340c74c8b8e1a52da642c65d0a59070e2f09631038632142f6924b0bc21dac57d870d0bf61d34a159482990b17b40e1924b0bc2119c3af876b09c6122c3b38499190a53fc87a87272b7e3cd42748fd5081a323c64591b2991f3bfc5814c8b83a2054c0d585d9026a3b22642c1c30bc2119c27184e90e1a124c0bd873f081a100c3af876b091617946428ff91faa10847d9830d15513216249817b0e7e1034201875f0ed6122c3b385e50e4a18e45548fcf061a31d69af8ff2893f17ec0cc915f2125070e24985e108ce1d7c3b584e309161d9c2f683a1093e070c8a191f515f227ce38685fb296d070e4f9849f0ece17843af90f509261dac2f6874d0312070c57d88790bf62444a4149f3893e17843b589f315f62fac3a6912a93e7124c2f691f4893f1dac24f8499039a2d522f0cba913e61dac3af85e50bc207345f6849517c231d447d888b2802147c3a585310e025054adf4c7597521dac3af89f30bc207345f6849517c2124c825919d18121cfc3af876b0ece05ec87a94ff08061d7c2f281d114f62a5e2c595da8bc327cc3af876b09c6122c4528ba9039a1d7c3b5874d17da06640e88a7b0f4e162c2c68deb1bda30145ff8521152e14ec2fc8c0910f2178261ac40d15512ea62f68a1982ee1e9c0e149f38ed61d7c45284e309161d9c5b589f307422d7c24a83830f4e3fc24f9c75f09c617b43d3913f160a073c1f68a6292673e047e58239047a3d7480195ed1ca123ce58281cf14c52296227957c910b11ac22a8b469087) (ReplayFast.packedGroup 6 0x34fc2c58b7b08c24b9448a889d121646a434c85f90f6e302c5218a451b0614ec45e9263242a1554a2785930b2a1afc36280df01c202b487055238012590a97ac69d15254bc697892f49173247449088b91826548aa99c61d0c461b7aa6ec04105bd1e8669287a11aa93306230837725ca44746604d39833217fc2fc83772cc234e2a60c19303322faaa52c5e90bd6111297fc0d725fd34fe69f87b7294a456c60585890e6225ec60154a58f721edc2c685d90b1250145c38b89170252943a7873101b61e62a52c6c90b122e02a4fc70d0ba934fe69f87b71aba1624398897b1aa934fe27a8d3ea7874f0c885546b9316560c3c1543f9316244c4749532a62313c417f530b8d921e6288cc39f07063fe269fc58d0f721edc2c4840b1a7e105420884f909e219bc393911920063f3c80a94dd095a564a926c1cb181548de1a695529a7f2e248628b809983330469f520ba6222f7a3aed30d24c2071a1f3c383088640dc21383e70bb61d742dc906b0ae14766311802499833254660516588c2114c6b7511988c2116468c4d8588222d3a6bec0c9293d2e4e2418b929af744649694d758d962f026b1c4a1094a33026a7c67b05c534d62c3805a9a1f1b5c3b8958f0d5a1a9c8b2453d8a7a1b6492695d0989f1a9c14082e4818b02fc0624bfd8aca0ba25bdcd8517fa35d46bd8d7d0f6e358c5bd846b23b2465469a8d4f092a1ccc2158d0f0826313c897d0b31c0b482c43a4d7d96f638146b18d7d1b0a2ff48ec915b1a6a353c45384111a1d38166ba850c9b0b38146b18d850f6e35f26c2ce051ac635d46bd8d85081634d26c2c74f174a44ba6bac7b91ac636143d98d7d0f72358c91b8d350e6e162c4bd8d74a46f48dc8ecd1210816353c6b1930b081a313c8ec8d7b287e587a8ecc7b323b235f248cc919216150fe0bd87b70e7e1354b25924b1ac6071c35e85e7081a035c2bf85cb189e35d428f835d29c14c2e2298b7aa5bf1b24a0391c4a46f2ff4702c1cd16f536162ec81d116f5343661992de98a31a6c34e8c50993b32746868f61057a3a32686c2b905763b0a64eced31ede0adc8084c5985d20b7cad794d4987b028421c4c33a0f20f72611d5db0cc61d0a2a8c4150f6e51fc3dc858d08225714a358c572afa15442c592df09f2102ca418c231a3a344c34c8c3c9847315cabe8c2317a6344468a960d19e5308e96f8c232cce48da611cc331a1a1a646c2487f90fe24022a8cc9d18461544386874f0b1a162c62c85f7176e1dea64ec58d0b16308c2a8869918b31c343a7874b11f244dc91691df16f1308e20587b7082a16341d492df0f72315c2a895c52afa51fc2c5859709ea13e4a359483187a1a646118c9d1a6e300446382e110b253d413e8d52987b361462c94c9187a2e7c29085fd02e638126c2cfe71cc208fc7b74c9d8d361a6464e4d7787fe0ff4aed4c57a4f6286479a485b8e9e1cdc0b984b9225e247448f912d10b61dec98587808aa3162c3db858d0f7215446bf95a11aed154620a858b0f6e1ee42a88c5d0922315a2a8c58d07524b7c33787b90f6e162c2a895bf2afa3614a1f8a930d3a079c7b7543f8cde165c1ba847b05d204dc20594f5118d4b7e99f9519295a52926c2c66f0b1a1ee41b7888b153211ecae493272a3254fa445c69d298115462c687b90832162c3db95570f721edca3f858d0b1656fc1d495c5287e36146bf85f928d630342a887010e9623e442b92df081635022a8c53b0a421ee48a785ab0a0a4494298869d1112222c54c91a9112e0dd40c68550a87f542ca35943eab8b1854a908f34a8d713c49f7543f97fe51ac60245b3a63214ec2d9943eab7f357c6ab95a190f2442aabed4cb2ae756bc79a555797162dac5be946b1705553643c8471122251ca9fdc6cd2861160603485bf0bde1604ae2481f903e4feaa79c1e103c612fc22054d7a9ae25bc500846b13ed535ea6b898f08a6288aa6bc45508c225d29bac88526e952de02395ea914b119c4524885910a2d442298cfea6eb33dc684846116913a4e749937505560ab47645375a6ea3f52749cf671eaa0ac47494f0b9e160eec7aa5483831a586aa34c59724124372a32c6f50e85505611980090026034a96ac76508913d1e7ce8eb1054a3f3a79fc29b05623eb2572cae525aa3cfc14c82b31e8d3cfe7a982a71e7d4b5657292d5057251a2a05c26127d142be1ca90aea78f02549e353f3812a0a429f5c71117114b3600e93ea9d534b347548ec905363eca754c2b105323aa27cbce97047a3872752cf9727e63a9414d954c9d4b4fcc7d782b11d494fce15982b5053a3a729eec01b001a034a9e3c03d01a54eee061813ca70b165c2f75371801e00840b6504982a6467482493489f731b2c7dc5363802a00240b6535fa816467299ad26103013e7e28385529e4f00f49f68f269d033a047cf52f9851657a404f81c0a58f12b425c8bc8a42f422c90b424b8082092c1025217acaa16aa7cfcf9f242e0aec96352179d060a8c74c51eba3d632ac2568ca8a3d712c425b8ceaa19f00340a590cea2bf579c2f7466da58219b26eac01b001a032a648c64719213386020820499bf183490b4cbf95320d6455d46d78dae1cf4ae84cbdac960cb40e347678ece1bd43d84cb180364dc2632c8e30dd1314e22092f9088d308e629869918b92e4e3b295b49723012ca7f89db8c22)) (q (ReplayFast.packedGroup 6 0x49a26aecb8d004a059489f4d5b814a28526aac0f101da518c0ff94169a7f074453e4d3d8bc615aa69cc9d9126a0092697c5810b95349607a8a8899c712941a58ce299fb19748274cf18942126c55f4ce7ac522f32672c6c914123192671cd7b09d933360e68a7a98db0b9c3fc856a8997068426592a098b748ac8cc4c558fce0392620c6ad273d309e489883f0585302684494a298070a3c005820897d7135c0b7930d00b64cd25e8cbd122a12f7e26b833697a3133c2e491868897133c0d0844a978300f478780cc975b157c2f74b9b85c252dc1724b8f802a05d48e14aa985c2547c172485f8c32217a522c34b06ba2e3a369c6d900b61b4a50dc45308d62fb24f8cabf092e2a7a4e1c4e308ca4dd248bc5e7038122e6229846b15a5217e30f86de90b711942358bd28fdb1b64ae8410191560404012472d8e6e512a2ffc53b0bf21b2c2ff8199192a1d6c45c45b38d9a03743964575815a15d42d9885f13e2162c0e687ed0b1a2dec37092f1122e0d2c42d953d0f7604cc098812f227e3ad487181af1fca3f4c2a687911fd9216e2c6885b16f5245e6738ce31782358c636944c8fdb162c3d9858d16f6245c55491950fda0d2c4e18d251ab6355424e8a1a93870d2c24b84ed10e621d489688c513862912554c34b17be3024601849d08d6286e34c86cd175a13b248bc7b30b1a2dec5e08ce5232a08d46668c2706ba207242fc5b30aea02b44f881cd0b1a10345bd885f0cde162c37092f1122e0d2c3758fe911de04cc09c887b1e0a3b540d78e0908122aa47c8830309d9245e673849119c5217e2c5840d0b1a2dec3d98a1b122e217a50dd12108123024afa8bd0922f0d2c3d98b9b0b1a2dec50d890b122e46a443d84ed0926125c5f58d5525fe0bfa5cdc46b0fda44846044a1b8f6616345bd8a1b181233c46ad4a1b947223742048cfc90bf33946138bc106ba448440e8ccc8fdb114c3f645b38aea16cc8898a1b188207345ef8b9b0e660d740e885d90b1a2dec42f858d16f6444c3d995751811310650d85b3222615d40e68bdf0e6607442ec858d16f6217c0e885d90b1a2dec2fc91130f6630242358699082653649824a1b8b66444c2ba80ad13e216341f68b7b08122f44afa8c090f66217e2c5885b9816124460145b38aea216c4f881cd10be16cc5f58c412cc6162c1ae8d5d235e35522d9c58d16f617e40cc84530b66286cb3192032556124ca1e4a1b88a616345bd8bdf1736286c24a90b30f6621cc604912d147116ce2c68b7b06ba2e6cb31858b18b616cc62a485f839a346c5f581cd1a362f7c24a885f1435346e042836d02ee03cc89f81c1027a104c0ce934a94374aac8b3920a90bf598c3d98bdf181210ac2098bd090b715d405689f10b1a0fb4a828b7b29822fac2fc840917a257d460487b30b16302c2d98c028fdb11ac6ad4575815a1fb46b8857519ae216c2ec81cb17ea538c24984b1222a351a42dc58d16f6162cabb4575815a1fb46b8885b17ea444c6a3857522da34ba2bad50523ba10342ec80d7020a31246b4835f0d9215d48e247ed8f6602b43dd80ad10b62fd46b791951a8e06648b287551436335c68d85d9069a3eec69784a91a722dec0548a39280a242c48a8913029e217c3f688e9227e10b48fb8071060204a269cc589196635a268dc755033217ec2c6858b16f635a451c86cd1a35286e056885b17ea46546a3916502ee287c50d816f2cc6135c8fa82ff0eba4c342f5894b1a5e1ccc69c848b0e4e341c7fd91189a7317642098165189244fc1af94570086163caae856a8b671d6c2ff85b29a3722ec4854cf1aa0a162c672948b1b0132ce2909236929713540c1873f2496592c0e385e72afd216e0e585d907da02b6056885b0f722e1a42dc40b015a34fc5bd86990bee216c581915b0f6e2e249ec894b0e1a361242dc7b9015a2e1c69f8b7b0d3217dc205841116ba2d3c42d87b717112ebe27b8eb2948708447c640ad8f7202b48ad840b0f6e10542088a430bb2544c20a841114861764056915b1a7e2dec69c8415082213e405684bf1a7e2dec8ad8a430d322ebc23d827d0882571c13e8b7b0d321c9c3378cf129a652e43a1806b294638041984a43815a456c69f8b7b148630246c38d3d2c1a162c6c04a438cde1c9c8ad8b7b0d324aac6ba8a432bea2f446598d1b2562549a6bad15b097e0dbc678941929721adc13e844107463a2c0068175031e04dcae74cf1a052406ca8a91e9097233c269cc6992556072c6058d7521c933069a182e0975f2dec2ec80a90d6e03440e58eb306b22eba521c69918b6309c36590e48f43053cb2f40ad8f7234fc5bd8a431ab61a6405685f90f6e102c6ae8d250e9e1cdc3d085d901524a146aa8cc10d960d3425b947723ed3306aa98ccc8f431edc6ae840b02ee34fc5bd92f30b161e8486b4a438f7234fc5bd80ad1b0634fc5bd840b14861e5c6608d392aa704149765405833217e42308699249b37fc0d94d838f6e361c2308411291a346a521cd3d114e104468c40ad9b0617645218d3f16f602b4a02924d0f723022a02d4051b071ee46c18d5b015a34fc5bd81a90b1635526c1c0ad1a7e2dec6c18c09249b0ddc2058bde9b0702b469f8b7b0816527448e891f225a231451c8a45a39234f2521c1cb17d502b63dc80ad0f6e361a056d4c1015a1edc6ae40ad815a17643db924c815b) (q (ReplayFast.packedGroup 6 0xd5c3728b991526153c2aa8085090609f428280a523e6318c2d6804b142915c6232830b07ca07440cb83850ee65014537858f0bf21284671887929f629ac43a891f1132176c2769635067a0d5c3728a930aaa120c8b280a50f1a4c0a1c2c58d0b122a5a0cbc3e50f6607448db830b0ee629f45f189b7136a2f542c6858b0e6611941f78c070e9221e42fc85210a7641c464d88fb1202200445188990ae2513c5e286c50d7e213433891990a620154282850b0b5a16ac0a787010f1a1e3c1e083bf03ca0e1c1c2932721c22a4c0cb9348a68312445e7531b97ba12445ed430b87ca1d948db8597135a05dc0d09121222a444c5449195292217bc24980d71742027497f88550a8e16042ad85cb0b5a16ac38083cf0f1e4b54137872f03a24c6c18595a1154d0c2e1a595d90d960c2a98dd187157a11942bd52ff8b2e185c311861f0e86172c0348f090e11488eaaa910a999b226c2a94ba992021d225cbd29f088d2a5ead08a76885716ac79a90790c7609b21f2c4e308560f9420487bb03862a5c2c5858d07da252c6028bff19361b3435e953b17852a5e27187bb08560f940e8894b19990f96b18846b08560f940e884e3081205ec24592230f761cfc97f858d081a4a1454b957d18ae54647c190111ec22ea45cb52ffac6255749178a70a59f103453352238856138c905c94b0f7547b6024931a8ba712ac2e948a98eb622a28ecc60d259d22164528884a2fb17ccacc444b8ed6112a5c8c3cb1721430e09593ec891318fc244505b879a52ea63ec2d318f92dce0568b729bff01249f1460b8b6e182a5ebd34123d9270e4099222924b17dc6ff485b8be655822e9c75522f910ae1f284e310b6174c2c6858b07da286c2158be117fe30145f6873310f2326c24a874910ea218c45186c511f250e48598857173a0f9c2098bd28857216c1f284e30ba60fb450d858d0856270c5eb442b90b60f9427185d307da286c2c5858d0e66416c24a842b218624948a350c3891655f462b91691799416e2fd8be72aae2fa24e1c68517b5174e42d83e503a2174c45c81cd14f629c424a842b14da5574506894f8826299a42dc3e509c625840bb949110b61634a7787bb02d2598c4e195c527de105c249894f046935466ab90711aa1253e1a5905a90b70f940e888b902ee524427187bb10b62b1c4a78ad317d61254acd905baae213b242dc5fb12c2138c3dd94c107ca074445c81772922416c42d8589115653bcae28161020200940c085290f56417282dcabf13e62aba4d3c4950855216e399885b252e24dc55b8beb29162a7242dc93b15622fac386941915420d2c2bd4685976e4b921f2c9a707ca10240bd91210b2e138c2c6858b081a0fb494295192afa315c3dd885b0ed61cfcab484c928022a5c6e4865d0a5a3c2400986850bde10d47b08e5520223e0c11d8b96934f0f9489081d1199a0f9489081d109c658c4aae87bb2ad21af4206944714cd0f9627183e525fe25844d3858d0b160fb43dd8c0513622ffc64d90710d7a2f0c26695d10b921ce4a4894ef02d2537c20b90c306da51da4d3c1d119990f960e885fb2c6211ac97f83e52aee162c4d38bdb17ba21e434c85210a7624448ec9124934f55dc2c581d10bf611ac97f83e50e66269c209914702d219bca9f83d51bf73cc40d58ec2934f58c462b846b0bf621e43a488a3122223ec4d3869920b6482a4d3c46b0bf610644d38bfb179a14843869581234622fc2b793050ea22eac37286cd0d8a1a546fd8bbcaaef07442fd846b25fe0f94b1894050ba61ccc34c955d26090f96b18859f0a9216342c485d314ee1ccc43c87490bfa148443a88fb1202213433885310a0a16ac2d68701029e05a48b7930514da175c34d83c1077e1fc440f83e521655576380870d228e29b2aabc7490a76482c47d52ff89c64bfaaa9c5892bb5544e17482e1012a407aa60c1690b2e05dc89f94910826021c00b88fd00ba1eac0c054b7881a0df2936d031203d3556936847f04fa0e546aa8336a8ef068c85a80ed04420ce22dec5bd191d506624a849d154124be0e6892ea80b073453a53d9a7b2073424e8a6aa7b3574c537539f9432545a9c7cad52b422b3a9a1c6991569326e64d9262a5ff46543dd52fb829e53ba390c7212b114bce23f84caa5e3156c2d545838342160a958c0f31b0e5912881c3d32561430e3b584cd2186440c22245139432199a0b5c16b0a254ac61ea914ea55752443ae52a182c256e2942c40d2c3646ca934c17b09a21d72927c169228e140c1e490e8a4971d04ad14d358afa172a647c53b2429140e0bb913d191d140628085031a6930d661a8402a46f05dc819522b9f1a4772905c699112e44b42a791d9a49e51c28e2c701077d470e26b836d2c89461e1b0834b15592a5e2cb8a96a2cb09f48a785ab02ce1624aa34c0984fa302288cc14f077d28465c68a10a1cb059c28950d788824bec2235089abaa3104b2a50838d9a1baa827c3971fcb1b4cae84fbba0f20b9a7c6c16102ce4982704c4a1249131de3678c77271d34962cb95af210523d60bb913d03421d9469288f50bde47642a34e0188d651c26c3c1df03c20cc26c2cceb195608446164d838ac60ba26aed45f1512068407793f11ab936060778d5c9af711fc6aa4d7580b603b26aec177227a162c02d8d5c9a37541468d84169ad30f4c89f4d638bfa) (ReplayFast.packedGroup 6 0x74456a8abd08a610245648495129e104c546450d89260bfa214c58919663562213c5891966345a185c1650f660c2c8898d3e86170c2c8c3919506c20d2c535430b82ca1d9422184e303a21ecc55e8a7d192605dc0d08a89127616042098aad06fa2a349df82111b863df42e590c70ca908d646a882882cb25fc0e6830b02ca110c2718235084e14345e98bed143610a42048be0885312544a784288a1b598c3dd442783a20594185844315762b4c45c8409158e104c3998495225e2a2a11ac1650886143411a894b084d08d6431858b0b1a0c2c0b2892f08a624fc11a8cc31852255624a894fa3924184859493f8696125c276887510ee2314474874921061ccc69d492f9aa2333a431c1d102ca0c2c5778ad314f62aac45c959b092e252cab18ac6861707340b281d10886218c185911314f630345e989b113662f842c684cd17fe10a439991c906ba2404a3d88e90d3a1bac54986bd121b0da46aa430b888605941858863a242109e2048bd2861705940e8830b0886138c213919514f62f0c5f0858d093a2ffc1a5959509da11ae0d695428853104c5ce442795de30345248d1d10c654f20b2c1cd08d60c2c38581d10bea110c0cb890d0a1a0594213894f0b1a26842c684090b1655a45e68d93179d109e26984e3232a0bfc204964b0e4e122c18f8fd509d240220b2c46b0e1617d422181650b1a598c4aa873310b6463c9239665029e52bc282868f099a1a6434d8bcd17560da423f84291e3d0596235870b088605945378931125e29b4399885b2cca29c434c869b14ea29a4687958f08fe19bc1e4901482cb0bac38584d7232a05bc4fe91f50bd60bfc0bb8abf1562109c399885b082605948c7868f227e163c28294570ad52436185870b03a217d422181970a1a24fc486894b12b216344d0c9a122fa2454459840919ce168a4d0c4091791256618581d10a1a24fc486894b0886253e2048a6c921b11ac385894f0b1a2434a1d895508ca1cccb32834b177124362c6846b0bea162c486870b245e32e46918d210d9a1a64a92490d8b16016c2c6870b0e66216c9239665029e44fc03f890d08ca0d2c34c8cc8921b124c24e890d0d3227424a7c46b0e16110c4a789f1155e28342098a84929f1c2c399941908ca59941a58aa0927f1434235830b0e160744221893f232a1024536858d286a2f3249fc46b0886465449f858d12aa253c4ac8413148925661a58bb492ab1c2c5ed942b1c01253e385885b08ca127434c8bbc927f110c23591950e1629ac53793d914da11941a1894e92772b245f18cf513ea2a24431d45f1b01119665291e28887065c1f3d2ef0ae90f96398927d0ae90c2e2ba819787ca46dc0e883e70616065c22191d108c912be5d88cae88cb2ac467c858b092233ea221d1b70b1a59a455843e7839a0f948db819706160f9c22187b317a9110e0cc845306160f948db84e302ee1ecca4889e913d6074455e858d0b160fbc45094ef1a2e17e48f9814f20e221e465b88012a0a06cc6ad841687cf1ecc680430b839a0c2cb3483e703a20c2c0cb844314e22f9c2c5855488870c2c39884650ae2065c0bb949129de053c0b088630b1651fc2219505199633243648c9a88871cc423285710f2e138c25792030926138c3cb873108ca15c42579259032203cc0bb913d29221e5c43c94fb0ba2110a257c4db095d218e3cb893f12764e3c213887911560404249891f004a0704b1a85290bd64e1a2aac49117d112be4e393ee884f24fc49d875d15410f9e185873103a21e5c0cb91cf0b1a16249c7430b839a0744232819707ca46dc3b9830b07ce1ecc27189b914fa0fbc2c58879180e21d443188a311ce41c464d8c8f178a1af406b842702f610349429491173e05841ae898509da2a4c2498369192d109e5f784e3143a13745f184ed07060cf4ae1842687cf11941f281770f665244a77816107ce162c455895512b2009443c81010a5221d417f849309da0d748c3949315190f9e1f287b307de05dca488465032e163c1f39505081a016c43c8875095e0d2c83884ed092e3562257c9d9185624341ae963e87cf05dc2c7913d292253bc0b0814f07ca1ecc1f785f9032e0f9c92c80f3240606442498879088510ae110842a8887016c2328875100213b40d9833d014a3edc50843e782ee44f402d949109c654f426d80ef27de34e48388a3c861707441f2858d06161ecc53e430b87ca519c872858d08ca065c0bb87b30b122b5457489550a4221e4a45887510c6228c556875d09261344a1c84ed256e2b241ae8749088623e42ed88570ade1b141f3419783a2155418583e5236e065c0e6838594da16342c593411799065e0e685550e6211942b881d1032e05ec18583e50ee60e1425784c5292226842c58a7510f2239c9678773046e0d744c28d0d28f62a4c347848304fa410cb1582e693434a842c7840d00b621e4473910b13562fec5cc80ed12ee261435e89a1152515c61a595d9094a227a257ca6b177a162c257455583a2065c1f2830b039a1ecc3b98a7d0b1a162c20683ef180e34345cf887920e20d744738bc50dda26143478a9309064c9a0cbc1cd06160f948db81d1032e0e142aa8bcd14da162c9a0455588ca0c2c1f281d1032e0e142b8858b2636338c250947f0b161dcc43c94fb10ea247c44c910b0ba2176c27690b32c6a2fec4d58bbf067a)))) (q (q (ReplayFast.packedGroup 6 0x10b63dc81651a160f9c3dc81651a96066466d8177292205942168adf0b1616346b694a10d9a326a216c165145e28ac0bb834d196635b42c488ab294253bc2fc80a9029e05840d980250202200c29481c111d217ac9c386ea83a31ee40b28765222a0684544848322ea0fa40e8857501ae124c0b28731085a1b2c9498df7123a24842f78ba12096304c29c919d0ae63412216c165085349f465641d1a22a2a248ba8483224206843b28c9902ee1ee42cb9491270a2e8404e92ff0a8e21545c981d10e2e195443c901322161b2c66a43e9a2422a240d08765193244540bb87b902ca336c384859729224e145d0809d1ada4bfc42a8cb315bd0dc61b883e9153213dc0b2810f2226102c27c870e87d30dc45478a9912fe10a45d18bb307d224f2214c165021e2a642058429015a10b494591eb193e31ba216c165021e102c2138c8288530594087840b0aa210a463c8a9123d6538a214c165021e102c0bb951b153210a44ac88a7085925660bb949112b231ea214c165021e15442148c8292ff0594087915b09ef2e8c8ef8bb286e313dc1b849338eaa44aa497c177292249a244ed0b518a513de27b889c8bbb1774926489d913a1eec1b3870f934224cc4bf8bc717922f4c9638199239617ec64f870f123a02b438087ff0aa255748a7814f125e06cc2c48125235e2f3a4bfc97f23be2f824d8c731234525fe45391df17d924ce0bb911b2622130c2f3819d020a03fc1cf941d2b1a105427a80ad0e4e54744d88933253233cc9178cea926725fc3858cff186e12b449949b1a5de02b24d5c73724f926864c68bef181a2f8c5ea85fb261d26360bb911b2622130c2f3819d020a03fc1cf941d2b1a105427a80ad0e4e54749778cf51a3a54544bfcda71ff20f8c7c4493989864b840829332924b05944fb89ef114e278245cc1651271227613e87bb06ce12fc23d84412b8e105437d8e8b0746005400681752b9e063c431c137010d1bee13e86190c3e1bec604806b0db615fc19848619d1643d23acc915029e2274aa285ac86e30dc427bc40b0f750dc643187bb06e213dc962886117c21d645e948618e1e47a42a888b9125d1d66453893d17d913de6068be3178a2f545f785fb258606644324371924a05dca8d8371085a33cc6548ceb23d6327c056855129c62aba216c731085a349c66191b50962247482584f7233a02b227bc55129c62b1a216c5fb0e1a408a1b8c75923d60dc42aa8cb486e317ec3a7870f24ae1c04385891d015a1ffc430912d229e16ac3c0814f0d1e25fc0cc842d036609bc052898d09ee0dc484682e6931b13d4172497f9956549c20a8c2c8eb31cc40bb88a724fa02b42a8949112b22b4c667834d096e1d624acc8a702ee17ec386870f222e124c25b890b05fe4c344e392550202332a492c4271a5233d44f98d40884f256468e8d01196e1d540cc85fb02ee1ccc213951522dd109e2fd855129222af42138d130d3202a449292fb03652566399927d015a15442148aef1abe33a41a684a90eb313d4278875888531ccc2fd8429252e354c49fcbb728e510a62fd8733252e2b542148cd0927b1c3438748658e1a219249ccbd917ca2fe44538bca90c71eec23d915b10c616342a880ad12761cc449c927d17a524ee60694871801218e43184f1117224e45f08bc314f612dc1a68758927324bc49c8bb5291a2ef249cc731096e1b2c5e38bdb24624474a3948b98b1222e449c8bb523be2f0a49cc4b714de32cc5ee492f8bf61d3c8ff870f123a1c3489692e3179922e62c488b9180a2f0c6598a7a917347fc387892129b21c34474955d25222ed2431cc0d178a29f45ea8863291a3002431c5891966301a3acc4f91f951c3e2fd917e8e13059495f8d0b24fa35c2382c0a91889182e0c184d50e7e4f222c0c7010e16451c2ba45558e622e94949415990f2239c4bb403980720562257d3810e11110e00e9354870b2c9c174430b900206ca0e8c1770b2e34ba0e6c5fb22b105960e68164832f17d42fc8b7a82cb0c2c2578165032e16342c591d10aaa2f9a0cbc165061612bc0e891d114e105961858443095e07441c28413032e162c1858443095e07441c287310e9223142c0840902c916068858b9882cb065c2c5830b095e0d740b291af17b9065e18584af03a2110c1c2841308860c2c25781d1070a299c0b2840914dd059618584a10886059425781d1070a065c2ba85f50e620d744a7947b035a1a3c4c69246895f065c2ba84af0b0251fc8e8858d0b161cc43a488c5221627ec6a688a12a86053c89f45818886065c2ba84af03a21cc43a488f91202231442b91370ce2442ca088acf127a24e4558858908122b346788abf288a141caa194fb0e0a1c3c29881510eb2182a257c19702ca15d422184e32242444c2c0858d10c648dc0a79543095d16060cb844302ca444c0e88575222a124c3b2873117622a74240874929f623ec46285db112e412c8858aa70b122a94283923288a72314885430b82ca110c0cb830b0aea16343d9858b07de114c5ea8c070a0e14842988671081224048e48be288a7065c0b2858d1052110c2ba87b307de51fc2c587730a0e1604209866f10c622e4229900b0f22121497a90209173162c5028d59114214848b0913e90c71d942408d5c9053484c871913e8b0316341f784e31a36345c8388cb6861705943d9830b0886) (q (ReplayFast.packedGroup 6 0xa5424387890f2244548898a8908620dec24f8ba10246365414e8d9e86e305941b84573861615d42c48165182a1ffa24fc29502ca121c3c8911522262a24218961306f61f346e58ed91d6a0a747534371814e02bc56b430b852a05942cb92170f760dc42c6947f0b160b0c0bb830b227a52443e686e101a653bc0b088f5090e4be4216cf651d8e0a847d843718f760a540b2837101a210b45398bf1014e17e434e849f0a733b143c69572893f29cc3c785ab0a0a51ba216c29501a21eec90b830b06f6109c214d37f25a256bc83b4427852a121c3c8911508623a021b8c7bb052a05942c482c306e20fa41ac830b06f61f343708fd28617444c18543e9a18a2b621b8c597090e1e3c9788a4a858743145f941cd83a2073440087b913421ee416180ad0326072c824842d15de16346bf42c38aa225fc2a887b9039610a457741cd83a207345ea81651a16456c68082950f72123c68e817710c22af405382c3015a1c9ca8a8adb1d92053c793913e85870594685915b13d6102c67a87b902ee27a4a4882c2839b07441f48371039a02b43dc842d1abe102c4298d40839b0fa41b887b912c207346068a4902ee102ca488d41058715cc21341cd852a1ee424785510a722fbc53e870d039a029c34d8359093e244c0a7883f21ea453c16186110c3e1bdcb2a826f0d664d4451d45398f721544205853909f2263229cc5fb0f72109c6948ac9198a1a6c8ac8359014e09c4613442d8e26054c0db9123122222fa1f4c3710f720fa4214c70d285622fa1f4d15b18190f965d78ec486e305945fc83710f7610b421485390ae90dc688983e90f7507460e883710f721dcc54986fb10020f940e581650e620fb48e68aca87cb05946e387731526072c1f2880f02f6524437f816509061d941f68943128e2b5c387858f28ea40ec28987951d86404489a854d2015203e0b2858d17261c043988745118a442c2c48ad88e1f165c93646fb82ca371c40081650df615d40e589ab12b11bee40081650df60fb40e58959114e2b2a37dc80102ca072c4ac84830eca064c0b283ed0e1e1cdc25c81730c021d2443c858f29f623e4405891f0bae215c45b81bb25a61e7c1f5851f01ae2a8c35e83810b0e09f41bbc5eb08910dc63dd837103a20ddc20581cb0df602b43c08abb19e61634688960d288a162cabc4781982a02b237dd15d01590dde0e883771532102c2a881cb15762b1c2ff84b90df62aaca93841515150dde2a881d10e9e0ddc0e589b115210dde205855103961e0437d93f5127a2abc5588377156a16248628ab68f031d3c2fd8193136605cc25c917b123a248c896880f0f0206ec49e8a9d2686038c99749b3955e2a7c25d893c86e307443dd837113433474430897f83962af2430c58d0aa2344ca4380ac86e307443dd886112fe102c0568371134216340568153036e412c89188fb122256b4a398d3693434adc93e497f8326154454d840b0aa22bbc564817310b22b5437d8aad096a25fc49f8ae292ff16245308ae890c3072c0e846fb88f6165c25f836704fa105422086fb10c125661f68ac0924b072c56048b982ca368a400c16507da4f323ffd0c51a091f3636586c919a91e86aeb8d448e1f1624ad08ad88e131dbc5cb437195de4b5c93e83708bff2b1c4538ad286e3154405641d183a20dc22b9c4c30eb913deb11874a83a305943dc81d10ae62f2c5fc87310bfe22e427b87b902f652440b28be5033243145f985890b162fc4a778a730bf202a40a781b310f2200232ac7312616442c29091af23a6047429a45ff82ca1ee43988bcb09ee1dcc54981650f72120c13e90c510f22fcc40085890b162fc453985f9015217fc0d9814f229e16b4a9f878d1f7517fe0c885df2086124ca7d45738f721dcc5498811061615d468d8773152620443dc81650a721cc42b991dd020a103493e8c2f156634141af91ae8ae71cc43dc8165182a33dc6088cec8a7305949778d0a86171ee421481772922059486285ff0616162c29c430b82ca17fc1858ced19ee341455991cb0332162448e8d0329de1ffc2b9430b82ca17fc1858acb114e2b022ffc4d123ba4c3408280ff00b6284c3e6430b8e62546c492875d09260c2c8b390b0861705946a281050b1207046a194ef10f206442fc80a9029e0c2a214c177292205946858a2b145e352c497875d1a664afc24983830e9223e447d890110ae213433890370b72579429880710a0a44fc2d5814f238907463dc8773152605940e88bbb17962fe42148be5117212c42069527172910a63dc816517f21cc421484f7a4fa2fd2214c1650f72120c5fc8731134626945dd842917e6162c53994e3252212dc4738bd9118a05ec37f94750e8a40ecb244429a18a2fe20e8c7731526074421684f70aea1ee40b2873108521cc43dc81650bfe19542588c95123a412c8ce8d050b161c3a2ffc1650e1212c464a85ff123a412c8ce8d030b1a1c3ea718ab28e131cc432ac16524fa33da2b9c5f90f4113de3b98a9303a210b40bb94910f72059427b8935139a331c0cc857319aa162c2c48aa319a653bc2fc80a9029e05840d981010ffa0bfc89b95108ae74c6448f892123a6304c47486c909223f24669858d154513de3dc816502ee524427b858929de0584b0b858b02ee27e44fb8acb02021434a7145399a0a34b44538d4489ef21e4b0b910b1a89) (ReplayFast.packedGroup 6 0xd524e7c9cf16dd320e2538af499032dd463dc1cb17ed31ce2ba8b72987b17cca974c2b83962e521ffc165152658c457943fd87fa0ffa5f7d03b17dd30a634082cd0c86300a613cee505423b7260acc151c2d24260b28a86825704ac4844c159c7a0a847174c119f5a0a847b04c0d8082082a602c681180a52d21cfc00d073d302e2bc80a0980f02548bc42ad9b72375c1568d98980b1d9483a4c019cee3b042d08ec897ff0a6c7724bfb824637b46cc4bef88861a8c0684ae99ec23b0c1508fac94d3159c5344aa195d22a847bc4be980c2062c205951c97cf1bd4a4c4aa5954a3f3a126c24d0082526a567d5df009e2b3a5f1c00927f12f762e4954097b70254165906c8dc717bc21c809f0dc52ade9538ab702363baa5eac6530afe41525e7caa302ca294a5e6c18b25812f1e02094ac81970a540654bc5a8b62e32574caa115d23d2a5d7cbaf1cda046c70b4bc3840e081430792a4977f38f472b82a91c2d2ef60338e0c85470a8c8084bb98c1a1ca25dbd0131f5a0c0477b4baf822e04847124bab9df239b415d8edc973f0aec75f42a39ec20a8c7d64b999ec2395411d8f82972f0044a3f80cc965f01643e388ca95d308ec7214ae78282001a571c58d16dd26460508c3d13212b8649e8b7486ab58c4526428d852a0a321a8c63d10490cfe1aa833f06a230920e4d201039102ee57a89b514a502de023804f0ad5000e05b800301752b6e04d8ad58212019484f4ad38e1602b2567d5070b5a4dca566c261158718f4851406580ca042255fcdf91bde16846d54ab7824e488255ac2af20212a9e0308862954b3d8411f8e549543320411f82391c6d2a7e17993a28edb0c843b64a97837229ca546c113020d2a161338a7b89f20df253bc3130d0e29d6163914094e3097c9b04a4980ba2922537c06104ae218a535c2610cdd29a609c82d501a1299e14a825904110ffe1ff85ca90c700f44314a618c860b4c6bc4a498262021a523ca73069a2eea522d04b2add28f62bf926a945f082c1704a1b89361b245b34a11aa522dda4fdc9fb284e2db42508b5493fb0a541bf49fb96c62ddc2568b5693eb03745b849eb93ea27ac59b8495166927d65b18b3909522d5a4bfc97f13e327c424b84a516d927c659b849b168527ae24b849d16a927664ec8b3906c2294a4ecc34d0696296a4d5c9ab0d921b2c59e49d182d2586a4dcc9b9277a03640718ad8937329cc5f980dd177526de9568b1a936b036406d8b3c93672bfc2838b0293632bec8e88b0693572d0c3668b849343141c5bf4991a1f20a4a4c6d10f0bdd262ea9c8b6309662dda4bfcb3916c612c45bb493d8e162dca49dca63039e2dd2492c70b2855248e49d8c0a91eb126c53848bf97e21a645fb4499917e359c24c8d52917f129c2598d42916b29943658a528fb71f6c549869d16f91f6e34d87da914f539c85548618ac616aa42ac6110c3e1aca41fca0729c920a6a82818325f1203e0b285f90bf63592403c3ed17ed1e063ad91cb245a34b237dd3d117e117766a28359235d06de2fa81b7116a448c40389110366177ca9745738bf61a6405485dc89e71fcc488448f82ca24945ec447d82ca2f940e58aca8853351c3858d4887cb059453980a917e10c2e14a90410f2a1a2457241d195be072c5fc41cd852a10a20cbc1cd03a20c2c3dc83e508fa123c27980ad032e15cc5238d110922162c68a4573852a31cc35b81cb052a03443938ab518c202bc76d44f3852a154406886b703962aec55a869b015e15ca247c47d0b1a162424790c51a29123e3a7898b121644dc0e5922d156d11f63c0847d052a154406886b70396477c57080af0d3a15ca23ec5890b1a477c0e590c515cd0f963dc83e508fa13cc0568727091e2f4ca438bcc891f0a5435b8c7322b6123c205901925321c2c67f84ad09e24012279c3e50f0111f61f282950b1a16243c0880f0e9e262c48586fb226e05dc8ad840b24aa33ec8e58cee87cb0a542a8921708fa034435b84f3105229b463983e490530a5490b855108fa034435b84f323be29ec5ff869d07cb029c1ac83e489e70a540bb915b2922123c9bf8a3b09e62cba2b9c4f51d8911f62a882950b1215cc23e880f997e46bc68a447d8ae6154423e86fb8df629b223ec74f1316242c2c48551052a05dc8ad9255091e11f455b45738b1215cc40790c51809203e2c4915b0816431469d88a71aad15ce2a885890e9e262c48591370ae61bec9168a768df71d3ca1f45738e9e262c48585890aa20a540bb915b08164954247847d1586229c567447d8e9e262c485817724aa2584205915b226e1a6c87285890aa20a54053946b0d96446c9889383033e067493a92ff24c22644762430b839a074418587bb0ae611f40cb857507da05946e383710326054c9af447d87da11f229cce8f07663af223ec371052a03440b2847d03962b5c34e853888fb0dc414a819302ca121c3c7914f0b56053c28281cb15ae11f434e8ccd100515ce1f681650b12072c1f4449f8d361a746b2430b839a07440b2830b0aea15cc24f8bcb17e2054c38880af20921a7495d449f83a207342b9830b0f7615d40b2849f0b16346c41487cd0dc2203c37d900e901f05dc89e8295090e1e248908a89034240cc099812f1003109c817804b10aa457a24fc575052a03441b8849f02ca20a476086fb982a1bde2838d02893f))) (q (ReplayFast.packedGroup 6 0x2c4c2068b5688a713d416e83c3089a065c3d9845309161134287c1970b1a465440383ed179652345f8445385ba13d422681970f66122c1e1919507a60b7427a844d0786114c559870d0bf64bbc2ba850f127e2b5a287c945128215242c48ad910f214843a588a3122224043be877f0ce21a5434885db0ea24664298856f005e143c362925088a711341e182dd09ea065c3d9848b0bf646540e58bcb0e1a4bbc2ba845317e20f9445f85730eb251ca229c58917e621e43a588a3122224043bf86710bb633e48cc43d398f62b7216ec3c309ea0b741e98b750f66120422945fd8cde391a229cb6316ee35a4a858afc87a70b7427a83d308a60f4c16e84f5078635a41f6840917ee1ecc30543d389ea0f4c24085fd1ad211f22fec3c309ea0f4c3d98d69081217f4305cbf922da2f622fec1cb2a162b7a232d391262d114e1e184650f6612046a587310b161d242298d4488cb0f0c3dd88071a92162c2c691f10342133c23f8d6b1aca33640e2810f0d3a11921eac5fd0ca10f4e16e84f507861c9456e42dd89ea0f0c16e83d507a6453c30583d507a6453c2ba83ed0b1a2dfa305c3c309ea0b743b987bb089a2dcc42d8b570c1632f61f68afc90b7216c34c8ae29973521c6a14b7f8ee611346b4840917b222fc42d42dd89ea0f0c1ea83d3229e0b745b9893d0be611345bf847f16c650ac98f4b7f889a043c34d885b08122d5a16ec2dd07aa0f4c8a7857519722dfa16ec3d507a6453c2ba82dd021e32e623f8d6908fa22ce385922e85bb453c2ba870b0bf61dcc226869b10b61df448a88b30b460b7464cc40915810b761ac80a71fde0b7475b4b7f889a043c1bf869b080e216c5608d6903962f6248cd30d266905ae0b5858e8e4b35a463d4685a7662f62232c0d706825202215c37f1d650f0e1e1858d0e490f0e215872507861194246cb7f2c620594a478af688cb11943b9847f02ca1f6c271840907da05942268aff15f217dc42d8b030e66113464c930488cb113420484e307da05946768cef15f10f0e392858d08561dcc27187bb0e4a0f0c215877309c61eec65f848a87871dcc271860b0786162c02d877302ca138c226848d08ca0cf41a589190e66121c59d8b372cca1a12243c4d701e6121c6c380c303011a1659b8685167d24664b58cb9166911962718773091a059422689190e6632f45b284952cca119464c8b7a997b1ccc0b284e30d32216c70284ed092a27ac4b78b69090e48245f5491982ca2d6440e8b548c17162c02d91212a0a182c0c184d52c9612340ef865f197a089482b930d0dbe0dcc0fa94631a9d1c9621581650e4a246467a963115ee29342c4870d0e96331447c88fb120214848d4912d0ce2560429a8cf98236485267ac42b0ee6138c3dd8919232a122a48cc42b02ca11346b496310812293457c83610e664724a3d89050d3621ec57984ed08fe125457d472588561dcc27187bb02ca113448c848b232a58c457b8aff0e1a1c944df4b7f82ca58c457f4725a25a0594a39947116fe1c9248cc42b0ee6138c3dd8165123211fc3ed86b701a2338c1e183ff2c62293457f80ab1d6633c6209837e878711fc26788df07864c5a48cc165089a10246b49631149a2be457d8ced06c22462677d2e7122133b657f92e515f5338e0b2835706c22942662c16514be073c5804c7182ca0d741b08a4e981f33245834b7f8d32561a50dc4952ac523d625388f4923312548c64801912e44b4ac2475d909a0f02243c0f318e110ae0b2844d198a1e3c3c887b31232200421584832242445454992f709260d5ca1e442b82ca35a45a9899b132e44fc0bb84e3089a121c3ae8a1b14ca16342c5913d16fe2e14838948516862e24a828369095e10ac20b475d82ca2d4c4cd8997029e05dc271849313e227ec8fa930d0eba24bc2f5934b009a2e242b58711181e2dfa50dc16506c22d4c2768cd110e920066628919227e05dc6b487b30f12138c2268a1b0b1a44f4671848303422a24549910d02662002671c44d1ad244fc50d858b02ca329639891cf1985286e0b284e31436444c88a89d9092626c250dc17702ca138c50d89b106ba0d844ec8a4f14b229544968929081a504452b891f28aa23140c88ca51f1a070250dc16509c6124c4f889fb09360bfc206896f12e22d1c7c6810516222da450d9448923333143d98165123212042428a9319c633ae5838ca915f5338e27183ed198a12040b287b3090a2a4c6648165039e33366548a58923333143d9878902ca113448c8483152633345838af70e620d5c671858d19cf2bfc34e947a99c705941ab84e3149a338c27684a115f205ec0c7840d23f62bc41bf81e71b6638b488281211d05338e3988e04999b138c1f68cc50f6605946668cc899a3231443c93eb0e9533366628483152611341ab8ccb894e26c6398943c923333143d98165089a26c427183ed02ca2464664c1cf14c9246627181651316332c664840d02ca073c52c8919149d332e0b28173039e29648ab8a54999305940e78a56998b059427187bb198a465464b4cc582ca138c2458d69192d330e5b690c516cd32fe89985c30b050f0e9c883c3089532e65f5836901e64eea65bc8e70dd932be1ab8165195246bc5b34ca98936557a652ca551612176264fc4b9255d326e2598aca99331c041e9914e992f2c141f6893a991f17dc5bd435582ca) (q (ReplayFast.packedGroup 6 0x4654080816505ba01c40db8af70e1a11f42c48b00836f58c4080c1d109ea113408081b70f66065c2868b76836f04042c681d109ea1134245850f16ea17545a4410183a213d416e844d036e1e3c3c887b3032e296c0f48b6f0202120c08780d107a753ac132837e82031ecc5bb8b6316de2d24a42950b16e62bf48a78161020107a60db87b309ea074422681970e4a2dda0dbc1d109ea0b74226848b0f7646541e9847f00e206dc5a48b6f0e1a51cc48a89111122231461041b78f7646540db94830ae906de0db8ad7156607a4a3941b783962f2c1f28153036d0f4e0e884f509161eec8ca847f03a213d424587bb232a0f4c5a48afd0e1a15ba1e9c1d109ea1eec24582dd00e216241e98ab315b21c3423ec5210a6a19c4480874a87a716248ca807103962f2c5f9870d09ee14845ca8535081a19c45ec89012b59074627a82dd08fa07440b283d3010a16341f6866f09021e443d9848528fe51e4549813b0b163f9c215869d12fa2282240c98f1326228458243d383a2059423e84f505ba0f4c3c887b3090212148db8a930b4a05dc793878108261ff46668a648ffb05941bf94eb16ca32a41f7478180e216243c08165170a148429a84090ce24bdc5d447818b1232ba2d2c7b305ba1694038878102ca176452e8a6514b22934a4e891f23a646423c0c165039e33aa2d2cce30f6605942c4842b039e29948d78a5e88572c1c8d78b0087a707440b2847d14c60d8427a87bb089a0f4c582919512962dac50d8b5e87a707440b2847d09ea24ea0e8c47d09ea0b740e883ed07a625d44bc88a115f90f4e16e808509ea0f4c3c887b3090a1694a3f813b026e162c16188a103ba078474042c385862fe21e9ca271446228440341d188fa13d416e81d116ea296c3c887b3090212148db810f16e60f4c5b780d101561a74909896687a72d8c5bb875b14b616241e9922d16e10f4e49088e91826247c8e9858914223f245b841d188fa13d40e887b315ba0b741e991030aea10ac6b280a92426104c3378d65178217762838ece885701c44a585891a6233bc6b543d389ea1ecc1e941d189ea0b74038844d0f761e3c3c88481090a46dc087857503a205dc79385dd06e2484c3c08ad70d3a104c2154781821e17d42ee837102ee0d643fe814f10fe1e0440194a090ff043c6a1880388261a741bf94e88f0306643c081b28ffb33c44e947818ffa200c89b87eb21624a2409445dd8b1217741f48ade8bbb16242ee8d6d2332102433892bf175117762c487310bba459c204878083a31eec43f81d1021e0dc48db8575115e114c56b8b0921621a7448e88971f3d22be08791b70aea17d40e586fb28de2fc243fc58903a20fa40e582c288ff320456e447d89ea0b74038844d0ee61eec23e80850b1a303c1f6847f02ca21fc2c5894b232a598c4f58cf502ca1c2c51b8a0d162121fe581948715fd11fe1f68c0f0b1a11fc8ca8c730be61c2c65f8cb9115e273a23fc92517e111f622682dd08fa11fc27a87730f76465449f887f00e2326c8a381690b5a1c042828c8d0d361df448a89d1122121fe038870b191a1a6c43f442bac4210aa49fc47d08fe13d4087869b05ba113449f8c3d16e6451c0b485ad0e021414279877c987b1a6c16e8071089a16042ba877d02d216b448a89110a0a274644888c5241e14ca49fc10f0d3601c4385887f927e1df223ec2dd08fa059463d887f220627445b2948716d1274651b89d116f633b42ec487f82ca13d43b987bb05ba01c44a58589220633d43858c3d16aa2d9c43f91e299eb05945ae8b8119df21fc8e44ced86c2207263dc47d02ca0b740388c7b228e05a42d687010a0a33b429b86711202478c2048af899db58c423e4c7b98f611f427a8c9b8bb2073c5814c7b88fa0b7403881652c622bec61ec93f22f911f627a847d16c60b740388c3d228e05a42d687010a0a417a61ec75505ba01c42268b73127e30f223ec4f508fa326c63d8cbf916632e264dc4f50ee61eec16e80711296162463d88b31a3e35143999199111e4a5263dd1030ae911f62c084f518f615d40b485ad0a0a1fcc23e4c7b8b0213d416e8071242211f6488909308f9303e2c689d094170594607498182ca26024beca0b02ca25f2581cbf502ca2c0a5bfc16515f52c26565816514b125065398165149924fe9088910924b521c5fa48bf87da2e5242dcbeb1a5a32cc65d47cd924a30f23c4c7892b7a388a3c4c127023e04947074759896612c45dd46918c1e4c82342c7cd291119463288125024e3862328cead02423912305c13906f514e61f68bf087870f0c9d68d3288a72b7c21acc9b14e50f0e9e5868485bb0f0c27a82dd08a6182c3c787910f121ecc5bb8b490a1a296c3288b730b56453c8f987250a0a2dbc38786910906043c90b80ab0d3a387c2a98edb0236225429c95fb1ce210d45b8857927091a465bb850d16c604043488afc8ca32ddc3988b490e222c2432888f911f617442ed875b112e491c5b1814f090646cc89f810f081a2bf4a9b8b5716de12e42c48a0916e114362c5869482032d245bb8b630eb619445b9816702ee25d44bc858f02021434a7d47258b121a568628b708d23599ca4e465196ee1cc43888747142216249418b6e8c17114c1e184f50f760b74245919515fa2d245ba844d0e1a15bc2ead48d16dd15be1f68a5b0b122dc429084f70baa) (ReplayFast.packedGroup 6 0x22be23d892509b21c54980950d015a1c9c330891d211a010410590010c22525c4578151010e0e8c03194a50b0d2476393815113b522be48e8b0b16362c5ca108b148e2b069438a489d845e11ec20a8a7d28ba53d444e8b8f0b5a31646ff88c6913b11ec20a8a7d031e05e4545945d29ea1edc44e8789115d22760c7817502f25174a7a8b83102619bc46382cb008e2272545d495020d29b63938c6114da2a745218aae94fb08bcb0d841503164ee4117847b0f6e02b43938f0f178254345ea815113b6010410595970c1a18440318743074623f4af085e70889276e1748f0d29720e8a48ec47103962a9a457c72718c21c940cb8ac9035a39fa392c8af14f91c5600d891c845f11ec20a87b70b12043411784d9124a1c940c68ab713b62a0c5ce871508e22a2c5874b9d9636072c5ce4a8bacce495a541cc0f1639276e0a780ad0e4e58043888e5e8e4b10543db847b045e249426c8589021a2e0c409872528ba46c40c7865129ea51640ba9618924b293c5458bf715051c9620a8725124a453ca7b8be8924b11ec0568727187a1982392cf0f08f603248f6855f0ace021c2d68015015a1c9c4ed8661961a30e48ae8c36845f105433785890f6e304c0c4818d0e4a231c117822d216e198482e93628e4b2494a84860d0c221d0c3924c13882a11ec6098c5d171e360c2d64c5d982610542c4810d0cde1edc0568c5d28ba1e24a7a85d514fa2b24457c8af14ad2b260d7819694fb29f45644c5d8e4e10542c4810d08f64ee45ea8c3d987a5374ae74c3d987a5294786908d059a15aa61ec43f087a571c2f7855d05d20104043820b002a308630883a298271edc23d8b831026032406091ed0b5a02b4609913b031d304e20a80c123da16b439385670abe03242c4810d08f64ee4043801517aa276e609844105c2276c1d14c1385963c3421f843d2c5d2f56393866f18263c1c88f8bd52531304e393866f29b22f845da4abd845e08b430c801507452ab625b92ac948712d45214a7d94fa2af455685d9265a45dcad948af94a60d1c4574c0f987211c462e4bf788e2065a5cbc01f17ed2e3e5cb8b8e97ef004c005801b15892fa6872859711fa021a5f0c3471fd503b607880ed28c6080ca0b4bd5896a0844af84bd39eba0ec47f84bbd8bee1dea5d4d01f18b12e5e84695070b592e3e84685aa960709f42208b03079e1be49c69499155216b40d182df0ad23492581c5ab229e4234026924505be2c0c1704b83a222503a582c47328512c0e2b4962a958b204c56245e185d20b94100910882a300542f0414382a2050a50dc34504223712081c10314352bbe08090ae954f2f4ca208be0943b0d7c1a68c2481a30a5406844c7898e204a50dc5292925283603a853693e3104c54349d1a2422b024e7c1011af91ebe29485cb0f5e161a4d8ccc105d1130e2618918927f5244056493b92762aec2308ab0927711c42ff4917a77e245ca7a4925aa0e4234025934e8bff17fc57749218e7243d248ec28318a523d622c8d4891e731fc62948bd82ca4e6a1c2d0790709133e267846491730594239845d1a9122be10884b71ef5119646f84652c6d10d647a8434914310545f4489f803e2e5a43fc253154d00e61da8038905353b4909432b86562f5219fc295067d201e890882890070594a1947fd815a2c0a3e4c32317791e468db92168427040410943df82020f7a3c7c61721111e0600d90ce8eb3040463647258b3a2e3a0f5c1eb269917567cb8eb086070c0c3e445a5a5a253949bf4555896e15522b8c89f282115be583816517f1143e24d87588a1b35cc0b28b8a89eb3c8c7f185a11fdd12362558b628897078c0f0844b13ed122e8e48075120220b412144858e021c2c8a380ac890717dc45e43d58e6605cc1ea44819696521c5a8447dac622d420dbc773036d11363dc8b7c8863072c5e5442b91720f4a213c74f0eb62daa1f7ce0916bd0f965c181651ad50f4e5fb816516090f0e38585f3252a45ac98f42dd943a0f0a0f4c74f0ca907462f98c8e836f120c549410189ea0b7422681d1020205940db87730f221ecc0f483e50856120c54983d307de2c1c34e91131512430c0988a6506f653a21e9c101036e1dcc22682dd09ea07443d981e907ca10ac2418a9306ae1e440b2873107a615c4218808519c204ec09b842719cd10c64a09113179d0f4e3988165022603442b8843122260f4c57f4431822603441bd94eb167510ae0b2842b16a605941f7948529062e22215c165085610c42c58ca488631cc40b291cf14b110ae0b283611362120424989f115f60bfc0828cc287cb06dc3d9810102ca13d422683ed07ca120c67181cf199629921f2c4f507da06dc3d9810102ca073c532950b14b107a622681d1020206dc3d981e902ca0b743c8858d00e213d4a3383e5090616246718773152610ac0bb9113222a2a24793837b086201740858e8104be3c3a1f2c58d02ca162423e83e514c911f61b0816508fa12146618481170912161b081650856330c240899719a232cc8cc8875168619c42768901284e1d2c49793ea8903126c4d8447d969a46bc5a941e98b1a06dc3d9810102ca07a4532858907cb431452f41e9839e04020dbc10102ca074427a848b0f76465464b81b703a213d424587bb232a123408041b783a213d424587bb232a04040b2858d11e6074427a848b0f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16aa299c5330b1a37aa299c0c5020246dc5c7860d115a1dcc549858d1e6a04e43c288af14750a465ca816515e1031608080c4845f30940b28b0a818b05ec2cb8663081a08bc3c88741115a05ec2cb92c10b96147c29580c50e02234c148937f14fe231c038818d0b5a14143a5888f0a650a46456822f081a165c0bd92c10e82172c29580c50f0a234c456822f0b2e05ec3a085cb0a561e4430e861b0c2e1dcc818802525420a445728a9291a722b4117840d0b2e05ec96087410b9614ac3c680c58f2218348a785ab02c2063482988c714fe218430e861b26fe03143a3422f915a165c0bd87410b9614ac117861d0c36234c17482e1012a00940b094ef018e103404391b0921b05940cb8c2f08b230fa469d1b70f1508be8db822f0f1710345c7422f8d5e22b411782cf0f16551c2d5478b845e1abc3a0861d0c3622b40bd85970f1640c42e594ef0a560584a31902c845f1abc45682df045e1e2c457422f8d5e453c11785aa915f165c0bd924b01421d0430e861b0b9617bca77852b013e460a456c17b292122a659c8b7709762bf2453c8a71cce0af477048a785720adc73848a1853239cc2d08ea0913b0ac41528f170b423e6a42cc2a51f311dbe38483368e8f4dfc8838ae48e2b41bc1ee450186260c4428041a5834a0a0c96a471398b61e72384c0f71ae919a60c990ec817702ec4da80dd160119862f292c123b517fe99f920905d1171e1ba91bc89b3045c71344bfaa8a16aa259c7b7032d12b64538292873b1dbc85a8025088a0e74384448194aa2d4c23dd4e3166507260e485c70a5240fa0e4d0470b0e17ac0e4444d8d964a448cf9230880b1dac85a844680cb10540324151a90e2c52032c411080a05442a880ad00ca102c3dc858d0e4e11343dc840b0f6e136496b927d19e645b468e444d8cde12040808711202a11ec22d91e3089a291447d4405882205442a880ad095a019420587b90f6e10148ae8d2928823402256c065168e01940a88551015a102c2c68b5516ca1ccc941439f873e32220a8c4150f7212b40a884b30f6e10440cb846108b230da259c4ad02a201943db8c4308222fdc61644ad882a0544256815100ca2c4420887b9161a2c6c3db8661163912b62058b0e82a31ee427c8150880b17d467f8d5f0e22168a0a8c40b02a10e5622c819682a3104403281510f6e0e5411b840509e2065c25984591a3a33cc256835f0e2512ce67f8d271402280c6af9441015a12cc0e58bed02ee4aaa259cd27199e12dc25944058bfe2aea1cac06502a21edc1ca8411080a1364278819708e2277c68089dd03962f24976817712320414a488cfb115a02b2202c4d917ee2ac21cac1510f6e01941ca8405097e13662308196897f065c2388cab1a021d3c39886cb19450e563db815100ca10441ca44b3846e13621cac23709e2065c49d846108e234046c28cab23d60d7c25f415189f205421c2cb4304222d820a8c41108161edc032815116d62e2c5af84272bc505463db84f100ca05441c284b30cd2116c38a835f0729198625692ae872b295c33083948e2b0d7c532466986be2952259c7b709e2040438a8fcb0cd212cc2568af912da25ac0bb84c3213a24fa38ac2370f6e13c4032847b08b62d4c25687138cde3f621c2cb6d16aa2d1c213870d0e9623e489b921f22f648b435e8afb12722d9a0a8c7b702a22dac5c59617168105460a88101046e0e148f04669846e2d4c3868fd50cd23f3a1c2c713070a116cb0b8b528e272db459b8b47084e1b2c38687468cc322a40c891f489b30d1410884bf9ef6234c9e093bf1f323f741808eec88f72d7c5aa845b16890e565318a4d14b2216452a4385966e2d0422d8b3286cf0844245422f809a0e120a8c34706be294a032c7b900c903b60c6878880d705448f9406588f608bc25f827d08820d9ca7980650f6e51fc0358395078a35ec48682e1284a19ec32f858b0db501ae23d822f06ce12fc13e947f088253cc035945107320fcc19880f101da518cae4858d271501ae11784bf08f609f42a8844106ce1054ae3858d00d604bcae495cf29724c52032d15b08f608bc25f827d08820d9c20a841108161c54ae38b0300d601942c4857f1812528c30694d318d228ba032c10900ca4e649b1818e80d7102c20883370662197c45093d700d64d8c933422fa2b608ba1bad1bf0e9108be20a8419045e1edc1ba8551015a13642a880ad0cc2104420594c924fa30da330c551015a10445fb866089b358e426c437588160dd22d1c15325510dd611787b70b461544056837508221634491915d154d0dd620a822f0f6e168c2a880ad0e2610442a883750e4e19bc44e92d724fa32d467984b52a4d227668e8ce90e222f82389c22f0f6e168c2a880ad082211ec3db8551082a1c9c2c6866f0e264574a438d128e2711c438990148b47102c2a880ad08221634240889d0b462c1c57c8aad15e92276a42844c8b471c4c2f9889d11f6412c2d189a1194212ec956422f881608ba44ed2f725291c962b18bfc845f13c411744d9936e2c72117c41109f211ec38a84150f6e08bc48e80ad115e13649b1822d151640b43c4892518c21c9c3928a6d032e11c45538aab14862b1a26cc8af08f61054117891d015a1edc44e818f09b224940bc8a8b156e2a0c9568b9c915f11ec20a822f123a1edc0c6889d115d247638a8b8f1751) (ReplayFast.packedGroup 6 0x25ba17bc0f703c207740f188af0202079c17082f70f1a3c3217bc2e1020209c40ee81e103ce188c007861526e2159c46986b485c3040413881dd03c2079c31186150ace1ac2138c1e103ba156496880dc83cf0b8457280dc820f189c30a872881ef040407b84f900ca037431181e103ba18543598ae481ef03dc277806501ba07840ee92d106de2b9207bc1e103c6110407b806501ba09c4083846d12dd041e0f081e308821ed450286230c3a041c36e89c705ee1b2c7d8410783c21ed40ef8107283a0cc42bf8dcc820f041c0f081e30882019406e81dd03be0dac4dd81e71eba3cec1f1840b13d90bde0f081e30882281431181df0c3a1b744e386cb200e0bdc7c3410783c2078c220806501ba07740ef8ff11f4a3dfc7ab82f7020e079c4e3836b137509c627c827086df159ca7c427181ee019406e845703c207740f18ae504e23e947a183b30f1a3eca138c1e103ba041c2108f4d052e3d72083c1dd03c64c2207bc06501ba07840ef810709e24ce422187b504e20dbca0e80f7066109c64f4862303c218744e286dd04e212c47dc444389e24ce403280dd0c46078430a81e313ce1acc34d8fa6820f041c4e294f313ba24dc03280dd03c207740f184f112d2110c309845d014e4d5c7424107820e186c4ee84c12671041e1758937003a005c4ce810701b21ee403280dd0c4607840ee861513ce1acc34d8ee88c37019406e82710c2724dc03280dd03c225a4221845d014e3a722eecb9301b9160e306933a8aaf02942ab45018022078494744ff966605946564491a69a081402382e488cb1d943de43ffa1d653fc37e8794819f1af419d405b856e3d12011c7b90f6616342c5874102ca2d4c5a684911695006600c8d0902ca2d4200cc415186e019406e81010b1a154468886b71a3219bc34e85071116408409c908b1939004600c87b90021007e23681968023004400c84ff003e008c0b289a5135a27e42d687b302d2278c0cb40238032007c4ae89ad0f66140200fc3ed08ca073cb29401992c20046a3380cf00b605940088023003e00642c194451311033e4c0805b80b613fc3108613019e289c520806501ba519c35c8a33138251fc4a996050156259a067c0cf15a65964067c5dd02021894309805b0e460044310947f28ce283c358894900ca03740678359129a58147f783ff06d608222eec54902021894309805b0e46004431086b10c36177403280dd129a4064a3f96051db60ffc158820906d63fba30dc5490bba033e309805b0c421ac408086250e46004400f806501ba253414790191f820a9476d947f019d1776a438a1e8b07016c0088023003e00644c9870b1311016e02d85dd0b061ee40e789788b07160c2eed47f0f7211922c1c1cb00b7184c30d805b0cce162444f947f0b0613fc4ae89af126226a405485dc8d9f129464345838f72016c2c58465135a1ecc27f8011003e186c30986670a0205942c480cd141e4ff40548ece8a03016c2c58465133625e44b8849b29c624d40bb810523ba546a232c92d02ca251a1ffc0dd0c42007c0f4937f0a020a3a172cea505ca0372173c2cf210907a61738a3b01b9043e384813c81bb037408795ef153207a40cb8bf718f20ffc0d68c1683d303740b29656821f03740b28411021d037606e858d15260ffc38594451651037606e8a9307fe521c2c48b2881bb29440f4810f0fa607a40878a930202037458f95f909ae11945928a3707fd07a65498b2b14a21edc0f48b30898705dca4840dd81ba2cc454984c30f6e46544a5810f164a2c8cad383fe898703745988a5115e6073cb2b40dd96562a4c3a78a510d9e0374398879887ff257c1ff8a930ee6165c261858b0b1a154402d810f0f7605942c18b2b1652258c5929071103a2a3c8e194788987130c4b6810f02ca29424b6c4c312da2a4a1ffc95f09862a4c1ff810f0aa225b63db8a5115361d3c39891a308222a42261c96d09862bcc261896d1526059408787b717661d3c39891a308222e8a261c113152604042cb81772922130c3db9195021e05944b18b2517d60d8422a837b273e3f3a261c17729222a4c3b989611342043c205915b098610440cb846117ee31ba261ca9312c62cc497b84c3089a2a3a4d0d61f152525b64d0896d0816043a4d0c96d021e2a4c4d081cb16462cc464f841116412686b2b896dac622a4a4afc95f02ca2cb24afc0ad021d24ee3d9873f02f64b6426a893b12ea268c49fc1cb07da250a49dc165131e58c44ad493982ca2de2491c73f02f6165c61a464b8e362864288864a915f27840b289688fff2c5c8d78b1c87f70fec1fb84408e831ffc6854533937a05944af437f83c24a7a062c8af088d01ae30c91b70a661034491806b06fe0404205840d0a660314456817b0b2e4a843a084c506f91d063b287410c362b1429585ca86ff102c206853306fe0312035c06b0749248e0bd87411246165c6e049238816103429980c506fe04041fc840d0a6603143a0861d0c3618344568923063a0c3c33786650a56021c8f988d3004a46dc5c7859705ce40c4b0c85190f0a16aa492cf8f04763982491c40b081a14cc1be80c48a67103445685330b1a53ba48ec46d08ae118c5b148af87e24b52299c1610a661634456860d11a604048db8b8f0e82187430d817b0b2e14642d58785115e172c173852b28c5234e3c686af0a32)) (q (ReplayFast.packedGroup 6 0x1d663ac80dc8dfb1bf406e44cb89960372529c2952271294614a8c02948b2e6c06e4a4395520372520c29521b928ee14a8ce0946f0a549ee4a33989e0372517c2952599289e14a940a944b0a546f54a1f852a437a50bc2952209285614a940c941f0a546484a09852a41b2502c29520e9280e14a90c294030a546ea49ff852a3e024fcc29513fd27b614a962c93d30a548a649e7852a3c9a0f5c29503d5275e4eb80dc842f0a5410b49e3852a58824f0c2952141277e14a94e493bb4c0c06e49db852a47ea4e9c2952789271e14a9394938b0a5487e412d852a04b24e1c29524a5220e14a888293830a549d549bd98c603724ddd25f01b926de14a8aec936b0a549ae49af852a4aca408c81101b91a2614a86888f7b0a543de46278c4e03724d6c2952bd126a6afb80dc934b0a5462f49a1852a4b224cec2952419266eac780dc8ee31dc406e4393872603724c9c2952965263614a90d093130a54a7c4981852a52c230ec61d01b9186e30d80dc92f30a549f04971852a4f6a4b6c29527d125a614a8f4092cf0a549a94965852a4dda4b1c2952721258614a927492bf0a549a6495d852a4b2a468c29511a1256e14a90d892a70a54886494d852a434a4a4c29520dd233e14a88ce928f0a54828493fa08603720a8c15101b91a9e35380dc8d4b1a9406e42db85b60372169c2d301b907de0fb80dc83ff07fc06e420d852a0832165c2cb01b90b4616880dc85ab0b5406e42cf859e0372064c0c901b90b3616680dc858b0b1406e42c985920372163c2c701b90a0614080dc850b0a1406e427f84fe0372060c0c101b907d60fa80dc840f0a541034209852a0822102c29504090de614a837885170a54145437b852a0dea1b4c36901b91ade14a86b681a70a54069428f852a0a3a174c2e901b90b8e17180dc8d5b1ab406e41f983f20372101c20301b9080610080dc85bf0b7c06e46b3852a1aca1b9c37301b90d961b280dc84fb09f406e40bd817a0372061c0c301b90a0e14180dc927756d406e46af8d5e03722a9c8990aa507360e68c5901b9031e06380dc8bc3178406e4937a47213540bb91212a0a4c340e380f510be0e942069614926b2b440124297824624d414c82971b7124d66eb829f1b6524c6185809503cd24be23785671d7124b609a91a48ebb56b4386875d11f524a61598ed292330a5490b48d391a60ac414c8e1291a738541528e3a914322844698fe691430a641598fbc913f02b427ac89f09ea0ac41598ed11db6168473e489d9d5222747eb8c0105363c642d08faa89eb13d415e89d2913b227445089d291a70a9c7ce48af94ae0e0c52c489f9fae300415a8f33201a168480c46618d0e041a008c0110cc10dfe008837e873b00441ce45e18022178207ec01101f9072600881c891170044b0c40fb802203ea438c01122a9121e00884869083004448c47d380222fba257c011095d1ed6008892e8f1f00443c745038022140a3ccc01123851e0600892b08e83004491547238022493a37ec01118811b7600893ee8d73004442046b580224802351c011144918a600889c28c4f00445eb46258022307a310c0111429187600894fc8c370044a31417f802205fa309c0112469026600880988bab004485a4181802206022b8c01123b51246008918a887f00448b8441180221a8a0a8c0112075041e0088628804b00440124019882a041c3dc858d0aa202b400c81511635006620887b90aa21c9c05680650b1a1adc3378101020e03742488019087e30c2248c46d0e22314480c443f88e645a2205c40b1ede0a7c7de440b85720a9c7a2410789f2041a202c0110809041e08082d90922104411b806501ba102c6708205269a2f0c02381070baa156415882b52021102e03280dd087e102c237c46f1ec22ad47e7446f88de0aac15c8fe688df3dbc1598f50887f019475c80dc881700442488411003a102c03290fb012a15c403c807f171a42d42ce846f087e1e022b8c23700ca231c2b38deb2829124603280dd046e1044248866f26dd15667f38fcf057a3ac2287c2a71f3513be3b5952b0dae08ca263cf671eee0acc7aa44c19e163d2a237c011031a2f1200fc3a9003d115e237846316e9112e69886991a5510865f8816515fd0dae287942317f106f698b8a17037a40e217bc8431319092e7a482b71d4d041e1258dd081ef05ec20140cd82ca256a010c16512c9007607b88af020200840b2801d03c21ecc4c796311276256c4b59637134e25ba010c01d01ee00844a180f712ea04044f081e30f66288ca9084710e1a3fe40e5893b134627bc1c1844a8043007407b89e10b1a1eccae28106803b03dc00e89e1020207840f189750042268c0cb847108b2288c4fb81a125a9008607b801d127e25d200ec42106d60bdc00e816512b603dc0b283ed039e24a200ec0f7115e0594080833d0042003c00e8017019a514c263896f0887113c2b840cd82ca110c080833d0c4607840ee800f003a1854083859708ae260c2c480cd1e6a59440f4445782ca07840ee800f003a3394504868f10e207a427680cd08ce113c2af898f149625ba221c0f70b16260c2c6924912f9041e08081dd0042003c0f1816d020e3c32210c0f708410dae07b836b084328ac1b7c165132d0dae0f081e30202124c22080f706d627844fb839512e90dae0f081e30202124c22081650936) (q (ReplayFast.packedGroup 6 0x2c2f385e51852277c187844480e7190c10480270bce165c3fc85e503b209bc2248b691bde2afc6cc8de11b5607ac27d8b19011a0504039815696d3165c1528d9b1b1e36846cb85a116d106c62f385970ff217942f1856b0f2a1a7c03282c5024611245f681b117ae2f846fc8bb51bd2107c5b241b18b2e37d40d88de7071e2da620f8b6897db165c3fc8bef02ca35946b78d4921e62fb25f7c5970ff22e1cace8b6b17db2afc20f8de297d3566ca668adc97c705945be43d187a236646cf82b31b290f465f183d11bad2f8e15882bd1bb90bb617691ab023a015462a883897c3165c5eb8777157e2dea0d8cd9f1bea06c46d64bd797ae153470187771bdd2f5e6cc87771b411a7e2f2879517ae1a7c55f838f17c20af46d0469f8b2e2dec5c38b730d3e11a46fa4bd78bca1e542cb8bb517c202b45eb8b7a97c32afc1c782bd1b1e16846cd4bd78b2e05940578d6f08e636625dacdaf1b4206c46fc4bab86ba0d1c59c429b82460a6c6cc82991b290a6e152829b1bad2d3e0808df2853f0a7c6c8442d885a0ab242ccb4f10b12e767588ea305323b0a5a9cad3169e3ab2216cd9505563642125c42d04960a9414f8e90878f0f1ca7f4b5180ca1ee435b4b4f85620a6474f4a07a61a03ec0c049f99ed63b3415b9004934b26944fc8a07128e06f25a6ce611caa0a9c71f483f86224c5c41f4b4b80ca1ee455690ba968b170c2df859d1739192e613864a9667190c025820895d32ba475182bd1f792ba615382a51da51e8e3d18f608817040402dcae900b60a942054af79db2405c15b8f748f7b37d46cf82b71b7d192e7348e67053e39b2205c29f1d190a2e4d2843905150a8e20582a2881f019448c840f0c950a2e4d287bd21f20a2a54ec0f5169129560568d0680b7016c75148a7914e2eaa49bc205040e00346104921812a2aaa479c56701a122ee5e581cb169122c65a49375032d22a604d8a528dd3028499281e689c71ce4745892088fb11f454e801909fd1206a0f88b11f3d11f623e806509fd11f659984ff08fa32ac22e84b288fb11f40e58bb488fb04040d084ff09e2448498388f3140e314a07ac16501ea2bdc23e816501ea2bdc0118d8888f71314a5e40f582ca138c0bb848116660d2c07a8a550046162c2c68b51169a2d2cb0486990d9a17dc06b86e915120704471847903221d5445d40f582ca1204599834b01ea2d1424e84e308f62d4c8ca87b308f22d444428cb3169a16245a5918d25c911ee0b28b33093a11ea240c16501ea2d14271911308f21254240956716a51206271911308f205dc0b280f5168a007426b87b310822d44a4887332cca2d3a07ac1651152060c2719121038e11e406b80f5020a2d344a58b5309361e743648c1c81eb059407a894b16a503d6271912108f20594599849701ea1e5c24040f59152060c0b284e3126e2d4c8908479093654140e38b3301ea0d2c36586e102663f7249bc1c3126d22a60b284d509a22ccc0b28bb116a508d611a821c8c27183c309448786d2121a062c765018902ee08980ba8e2b2d1c454445788da115a221c49b0885192e38a89188aa31aa432541958aa20fb20a1c19502852f5600c83ec965700ecac541df83be2caa330c1e10cc106de080879481bb06dc06e42e39d020b8a16fd2d105bd29660f186f9020d1e3e311878e9353040452c430b861626a2371c3290dc52f2600c92369367073c4d942e9a6fe0ba25e2d6310ff927d64fa8b389787048c5e18299054e37725e1cdd7053a37d25d9c57516d12de60648b7897530594239846d1a112e2e0b28b8a97470ea45fb4b9d80de00921e5c3cb13252e6e2388c4a972f2c6c2338b1297272e4c6d98dbf056636e25c9cb9305560ae46ee4b939bea0abc6eb4b8d96de11c46b24b8b97ee2f2a5c1c16514c658c44a04b4782ca2d1c6418b4296f307dc1744b4789c6128c252856e96772d1c5bc8b3b1c592de615782b31c5d2d1e7248e350556395a59dc2b91c85124624885ac96630194a9a8c4a965b19e4047959e965702440338024965317542244b2582ca2cea591cddb0bdd198632986609643097c51d4451923a11e422e845116912af62008abc963f17642838ad68cc706243314b0b882e0634136433387e60fc4199433796160cda58bc16700a1100e39f8402961b10fcae84b0b87f20cd2581c161004911e65a3816519ed11de23c816508ed2b2632186b2917322e45644aff8c5a4332579c25f15252bb6321820895cb1ad40e046138c2e14fc3094ac995922d8c22f8b7495a73f2c75f829b1f512b4601283d7078a43a2564c46908a22daa563c4d1108124b619c833b13da0b2214ac29512592b1614a909095770a549f94465852a1192305c2950c15133e14a84ce834b0a549ac40dd834a0372355c6ab01b9169614a85a48e2b0a5438a45ff8bfe03721bfc37f01b91d1e14a8746873b0e7406e4ab5a5fa0372445c88b01b9273e4e780dc936326c406e47258e4a0372558cb9701b9019603280dc955f0a5492048f3852a23ca556c295238d2aae14a91a4890f121c06e4aa9852a4f1a553c29517c52a6e14a8c0495330a546034a93852a4f7a548c29527cd215614a8854951f0a54a364791852a1e42545c2952451201e14a8806907f0a5441f47db852a1f6a541c29528d129fe14a935094fb4bcc06e4a6d9812037252cd51301b9) (ReplayFast.packedGroup 6 0x17fe4a085cd095f059478a44038f660f6c0e187270b2e040400e89d704fe09f487584af080654ec20b836502c2059c1748beb034e2eb44d8440384fa43ac13f87b307b61c9c080801d06260ca419285ff080649ec585440382fe100a257c27d04fe070c00e836905d217fc06384af0e7e54ec269817f276d12be2cb81c3003a105c0c6818902c2598c25781a702061ba42f749d78f660f6c0e187270202275c507953b082e0db44f84a0f87b6070c4eb87b30e4e040418989f185d2163454149d787b6070c3d98101003a1c9c2cb8a7f05d20c44187831313fa1ec42e2816102ce524c01289d1813e41924a1c4d30c4a05fc37c840280d71c6c38b806b020d246e1249506904f209c3f393b0915b1b0c478480b86b20d5c1bb43ffa0820ffa3d7c1dd03c2079a3aec66314451cde5078f688dff159c35b443b9ece3ecc7c48e5b08763b222f9c5f3220119a624f81650fb5173656085cd15ba296c1bb8471075219a4a2085d921ea16b430c86ff0b5a04048348dfa8dff15942164669829e173456e8a5b0e1a2b0439983a908e217eca208417046e19a456b858915b214843ae9305250e1a6c40f4669aa9a17622e6c7b306ed0fa607e94a900490dde56f87bb07d20ddc2e6866915811b9e373879e8cd30e545398adf0972167c56b8101239223eca7d88972096176c3a68b1f246517361bb8adf0e62275c93e8a5a86ef2b7c3dd83e90ee6040452d89430bb256dc5598197003e116456587650d561c3c1bb86ff115a01ac0a8837f208207a4172825929590fa62c483e886ef1eec3b995b715822acc52d819708b22b2c3b2801f0bb204041ca8a7315be12e40b9873114b6163c43c87491016247c47c866925a61e7c42b940901ae2a8c35e83eb0a3e09f41c083770b0d0e5639b8adf0b9a2b2c8b6873715be296c2e68acb19320e522e6c9d114b617342ec873728822acc56f91152226124c551952713e117362e68adf0e6f46543d984f28b9b173448d91211595173652d8ac10b9a2b2c8e58395123e23143d791468b9b1e5c39b85cd0f751ebe38091e28e6f2b0439b879714b62acc0cb801f08e21ebc56e491b94b610241ca45cd8e3e246a279ca5b15ba17ec2e68acb174a13cc6458ab2974b0f0c5608a5b15ba2b2c2ec87552256275e2048ab287872b2c56e8a5b0b9a1ccc4eb83c30bb1275e5658add14b617343998a5b0bf613cc94b8ab289e7296c2fd914728361c0428284f3263d246e8a78a5b0202246c8208acb02d20e563cb83951565246e8a785ab009a218459348b18bea491a3d7cba510224484551891b15811b8e00c845381ea008a218d1af1a150fb60e6878d05d10dc61f68ab303962a72011c3711a0a1484080843100461ecc5598d0b0e62442c3648655118a176c3ad8745240a329c23c443186e234142908a9d1a1217ec218858d1a0614ec34c8c57224a1414229443186e2341454e8ab30b1e4394218801d0f7632cc5f5847c86e32a742c58ab306e210c227fc70f03d10dc62c5801d153a165c08081770b1252444558d0329de281c816816101f6009454495a90a5217ac2f685cb0b0e1ebc371865b032e22c4228837113ae0c7416f4371804615242c78919171e07e499f801d00462acc3d98d0b0e620404a778f3502c21c043c687850e8a1c3c48088e9252211f4081836506e20092229cd090ee61eec2d5845309fe340a229c5891a0a16b40b3845289ff1dcc3dd85490d32532c2a485ad02ce2a7427f858b085a554455949878f661c9c6848a9d0c2218fc31c90f502ce13fc2c58589085a2acc68180a90d323b4a27fc7b31a12040468284531a06163c5ea916928622f2c4c3937488a72a7400e858d156632cc27f8beb08610dc613f82e481570dc40554435886a4f3c2294be180d61ca2344c7650d112f5e70f82b91c212ed615c8e908157296c0558b6e973f24245274abf82ee070418d91f481f3067c07c81c094eb07841448b0c93f313744fc4a238a565162507cf8b04763972492c2b9141e0c344924a0f83ca0a8a4fcc2dd26cd1e4e4fc8793057a0ae47444793973e3d7207bc0f7082d08667b0900b202a3cc43c9821892af1054337846e92a33c0c77b82a71dcd25167358e6d053239a2495c13901a118d631a892b1b520edc6da492b875a0eac6d245cd82ca1732216c1c30e1d0ab621682ad05620adc6d947f98d0e19ec0f34795953a03d42188ab28d3f263c0b28a228c6b37846dc83b11b551736584846115b9116e22d847116c512ce02e80248337066c3ad920729391216242894502ca24aa242c7b7090a1cc44ab44859256019427d84fd0f72254423984b3090a4a1a22ec07d00490e3e123831906f906c650782d0834b41f423b407380e6096485382d1034a0f1402382090c1e06c49b085e5298a1e544ed85970ff211746fa838f015a22e222ec07305a2096402382090c1e429c0d283c503622aec0919403054e37ca0d8c5e70bca1124222830f14e901ce08080730b2e167422e85cd036111762cd8597257906c62f185970ff2096403981eb0ad6179c2f2859b0b3a06c434f884307460b1431a41eb92be0b4a039c2590b2e1fe42f385e5075204041eb83c507b206c416981eb024611240398bb508ba37bc55f8d991bc236ac31880af0282583a22ec1650b2e0a9422e8d9b1b1e16845b4c0ad1a8d07ae32182d30412)))) (q (q (ReplayFast.packedGroup 6 0x59427f894118e2171c52e87a314ca1a4e3d984ae8b8f13fc6388165124e293c4a0848517061dcc3d98a650e62129ca938bcf115a261437686eb0d261a5c361874929f619bca8589050eae2c2443d86bb11e209f427688691f3a08d423b44ff82ca073c1488c7109fe2c1c3d983d30b8e108434c86ed14432394473912d118a23743a580f50e021c2c8a387fc8b8f073c0b28589198a466c33889010e9647243868af9081203d227fcc7109fe16248d78cc489ff073c14884ff0e62171a27fd66b0202073c0b286cb15ea10846388291115a2614376868f0d320f4c398941100ea1d2457d890104fa1d944168671048a46ec0f284ff0ff922b69ad88e68f47162496f8cc48e0f04042cd829703c21a0408344d380320ea462681c3082e2a1c19e837d09a62884a9d957b0d7a311c29094e101b60bfc14845258f2e0ea429286f300ca0df454382eb23be2cc4486881103960a42379c4f913f9149600c8b12846b13f41b2866f06d214941b283a900ca105c1f0836905d60cf411a84a702ca019417581cf0e6246bc22194fb090a1d24a3d8a5f161217442ed875711f223ec2c4827d098a44dc44b8a5d1f6a58d4a2788ac846b08d44a0452582ca0194664856e89fb01941b483772742040403283650752105c337801d067a13f45ca87312a161d24a3d8c3f12021a3c13e876511d241040628b130dd617ac93e86bd0aea1a3403544fd86d201941bb83650752105c1f082eb046b040403a833d0e621d242e3947b11f2240433986c3105a19c412182450a6a079431784fd0a4a08d43ab87070de60eac1d887a3031a3cc2442d375110a116a5cec1652ad91ef608087bd05720af46c84b53a4121a8a176c08f05d912ce01e8091096523d612f8c0c88b7116c47a8b7496a31864308857112752d2e07a8d04826b04d44fe49818aca01244c04b1f8bb253ac5bd4b1784b227f2586c63f16052c2e0a585ee96071a043594adf82023272125c1010dc2092c342816513552b4e2c68518959314fc05b495796ee2d5c25c8afc913f2aec4b382e8882b381cb238dda881f3f5415a8ec8815b1c5c38d8106803302b400c8956840b52944674019840a02b427c8065020210544a48ac513b60064207889e803300645ed489f913e0192548c687213126c61588e1e933b0acc15e8e148f6f0acc1538f1689e31edc278489d853239023dccf1b05323c8a102c415040913c6add84f11fdd1edeadd82b305323f02278c2a71f45081627c8101015a0b940f3804700ca08143dc8a91178613c41e284410f6e0064a809031141102b627c8065020226c44ce80ad082a2b2416f86432a122524562889c95931ee45a881010d02105427c806516962b244974a0f928a3b8c1528eea933b2d440328a0f0d021ee4359899d2b11283e0328b51136213e408082df0ac628524f8cb9d1e7e3d1a4ebc3df003926c62b38b50930f019ca81485995a621645a944c78f1a0f2499542afa9e2131c15c82af1fa9255e27c80650202255a4a1cfd920361b9480e47cb8f5255fa3d6c7ad27823e2a002c7cb000924de1868dd091ff1034a6f48d982ce2c0a429c26713f921460a2934a8e0b10fc3d846e986ca0cc234fcb73290a2dba310c02b005e39e22ffc0350c5a153446c44578aea2d72201c4f904ce105a1dfc16506962d021b8c705150d0b8e0e18b7502020dc4171858b0b1235bc56e8d6518ae100c054870f1d850dc668483e506e235bc5ba8153077e11fc2c691271ac90efe8ca8d4910a6252c698437187ca342434f810108060efc6a4837102ee52444a58beb1a6233641c186cd19662b7436e8bc90f5a45247fb44039a122dd422c8d49077f46541b8c3d3032a11fa171cd0925de2dd20b0cba908ae2a720acc3f3049224da087c09b01220b8a07bd4650dea2ee2076c0ed07b6070c3d98101003a053c39392790b2e03dc07e80452062043ca83841703ce06340b0957b0e7e54ec4a5833d004a42e4a3086bd11fe04e44a1838102b22504257837114b62a1c56e84711731056693c90b90e0205645cc829106e20efc8cb885082b31c9c201816501ea119c0ac8b1a88071c044c38c8108e22c4c10bc4f716e1043e3d983db0e4e070c2cb810101da03dc07e9031008a007408781e704922f9c0b0802508660cc43d68334821f0db4065836481fb07a4172895d06ca541a07bc7b307b61c9c2cb9279299e070c080801d0c7e4cac21f80f7099a134c26b8417031a06240b081670b96043c3108403042e03f4034852c842f1e245d7845106c9043e81895fd004a17bc2b08103264903de1ed87b3299e007431f843f26564ca439380ed03861d9c10b86b101ee159c08740f786ca518407b410f8b2e040416f950704920cc4843964c81db043c1ed801d0f66070ca6787270b2e2674164827d04fe18fc37480ed13621e042ff49b1864e36c2374c63f21f60b3c10b8b0c81db0f6c0e187b3021e1c9c2cb80ed142e0b3a076c3db0f661c9c2d4801d01da2fac99f803f162d03b61ed81c3021e18fc3d994cf26564ca43938597080603b410b827f04fa17fe35895fd121d03b63b3830f064e03b2201c01d087e070c4a084af15661734abd84d31b91043e3d983db03861c9c2cb801d0806257432382c5266e541c124804b17ce0b2c13f8943031205842e58beb021e00940348789128217fc1b8c0f506e1) (q (ReplayFast.packedGroup 6 0x15411e802920223e1431e86590eda3f7c0ed8209040e002420493d483b70404799823703be3be4762808b0076077435e80e900ca2f3c13e8281020e076c1e283f3073d076e080900501d212147fa81db02821efc3f180e5036a10d43b3915283bf040411b803b03be395c0f682511fa20d041724251820200ec0ef8e5703da08dc19591e7020203a401d801913fa395c8778f8500ae0944762861905e60bac188831b1f5e401433c808d04ee20d43e1821d07c20f8c7fa83c5262a10ba179c1010c2e00ec31e8e5721de3e1402b8ec5005210f47d78679011a0bec1b182f2887b2944162436381d2432a179c1010c3218f47ef8f3321de3e140eb80e905e60f14217800d28fa44541d242f382023ebc7fa84411f4e050413d89c90f8d08fe573883483db040411b80e903da3f440f7c6f305a107b60808237047a40445618f8483bf08dc01d80e9021f0174020808680ef006409a82d0807704047b18077007608dc0878e5700ba077c17485af03d1077e11b8862821f040411f823b087900ee080873905d2079c3d7807701d237d40f6803b1f0a261c08784b303be011489f410f8f9215e44c384ad261900ee08081ed00761ce4174807703de395c08793e483df040439c82e91fa23d8c31990d508fd043e0808739007607b403b87af1fa20ba4087900503ce37d409585790959043e080849309d2043c72b84b3261a4f920f6c10100761ce417481e71fa21ebc03b8f6305d60c8c193827d1f0a4014274810f1cae12cc98681ed1046205c0f741ed820203a47e884e905e6043c72b806503da0d8c5ca826b20210d8e0e5848c85e701941b18a731596211425587c303d9043e09385988077040403b873905d2079c7e88f6301d21b0c806803b021e0c8c7c28a0305e5043e0808f6301d201dc17486c3201a00ec08781e71fa237d44d68947154e540c0d09121175a234454c8f8505e7395c09382f284a3040432782508e73040439c80e9150a4042256c09b037e10e4256473982023d8c17582691cae01dc18b8f85275e208c40b831103d211fc00c901104ce220a361c56500922aba2d7c01901d20c441be443d9fa2094680890ef1f0901de0808ef9087a3f442d78e57023a3d8c11f802d00aa094417980771f0a1f4440b847f020210f47e8901104aa03a4301c01913c511fe08081ef83de11fc80845af8202094401e843d03ce02547e88ef91ec603a42d78f8500b208e454f8823102e180c0f791ed2019180e080843d01d21d1a2d7c10104a229bc80844f990fe3e1221ec10104a23be47b180e909f210f425ec13113f910f608082c71f5e43c441a8819202210f40f7847f9bfe403221ec10105b24042128c1011df23d8c76282e903d20cac23f8e570032040408a80e9087a09447c28307179d10f60808055022a022c175830f061a401421e8f8488ff0404174826984d20caa21ec23b104e4eba178c63d202105661e2815881d310f4074413184ce4042074c1010b5e04040988f6301d2404417490171fa204dc72b802d0226095423f4131820229ac80840e9820203a47c28131159a0caa098c10101d23e140f3858b20ad03a60808fd102623be419580e905e23d8c0f382e9018e12f4301802d0076395c9be900c897b0404274900506530ca454842f1865609841a840e982020cac7e880e9047a08e472b89791ec503a6080832b1fa204c477c80e91cae25e40f382e90ff2227c4b491f10652401400c84e9037209ac5ca40e982020cac0988ef900b2044c038813d1bfe4034017807702020cac0988071027a194c77c8fd105e2016408987cf0fc221b451381e70ff2227c4b484190652401427481b9097a03a43cb856d0db5171631c8a58865704048084131820210f409782e5065604040988e57025e3b14014843d05d23f44089901720222b3423fcf8505e708f402b82f310410cae1959010887b0404a6890108857163483c440f820208fc808896d1ec50d06080823d1f0a42548084289820205943b587b3099e1b0c2e2847f0e720a241a082e9055a1a04502434182020a240b287b3099e1b0c2e2847f0e7242b420783411d8a1a6c215440f820205947558fd1014e1a6c56e4289820211fc2e286c30f66059421e82e9051224647fd8727081e4062144c1010b8a1b0c21e82e902ca1ecc267847f0e720a2436b82710eae041c1cb841315891d5e080816503fa192432389e31faa3aac05389cb15b910f608081650f66133c36185c508fe1ce4144876b215a1adc5868b0313d20ab4ad78e930eae10f4487475782023fec1ef818d08262a949fb4739820209c43b582e505be190c39c84cd10aa111c220862503460f141d1473982020b9439c810d137225145ff8a0e8e73162435b447f899e1ecc0b2847e8b8b27f420985c488ff11cc23f45c582021ecc5d4816505c61d5c3d181e113fa0dec1438313062257442e28739292622b47fd87270d364062456c8d921e91d5e08087a30f660594340875717521adc5868b0313d256247fd90148f4704044fe86c30f661dac58b81e906f62154266840d0826435a3abc41313f91b0e080876b11e61d5c3618bdb14122f0c818475782021dac53f87b302ca27f42098ba91ff61c9c42990148d87040406888f30ed629fc3d981650b8e19bc90c84131ff60aba2e3c101125d133e08084ce8683029c1a08bce89ff) (ReplayFast.packedGroup 6 0x79c03285890256222c00e913f24de12cc20b91dd219108e63ff8165189a46bc62340c5820203142ee83c925aa068435781e903ce077e3d98589018e019408c81de818b04043b2815f0d5e07a4064801d018a00545948399029204040f380652c4e105a062c1010d5e07a400e888b02be08e408080c5020205e42f3818f07f623f211cc1010d5e07a400e888b02be01949378416831701941be823500ca0df419e87ff02ca13f20afc101031608e435781e903ce057c064816d0192579c2af8a4b0182007435a85512a2e16240328453018e08f43a094b6847b1ecc032833d082e0d94370811909b61a1480e89eb032e11645ce91af1a9508e6080818b0d5e079c03287b307b617748ea840923ea2afc26d41ef83da2d8c5bb871316e107b64588574836b1ecc08c418b82021abc0f4815f031617740da83db2695077e0ef80650f660cf4063811906ee0b0c37593a10396238ca038b7083bf0ddc16181cb142106d608086af0316177438b87b303ce01940da836511fe10342708440836b04048db806508a61abc3d981e9018e079c1be811909f9062e0c681010d5e07a40af855f018257f4064818b07b61e149c2816c8317040435781e902be06242b287b300ca079c0c583650cde1624064934f127610242f2876109ba0b74611873702320a4461f950b1899062e08086af03d2057c2b2818b0ec6031c2c4810d019206d40ef801d02da01ac9a741df82021abc03281e9018e079c0edc40706f9062e08086af03d2031c0f38589021a01941be80c12bfa03245d681b5080e579a0afc58902021abc0a2814725aa00540f480c703ce0194095939d031606d41b2815f082d06d608086af0f66019416e84dd03d2031c0f386e102321a144dc8efc8317040435781e903ce031c03294b7018e04ac3d98065067a0d9408c815f06ee0b0c0e587ff046a2a72095c015025504c639e9460825705f498e817d06364c3208cc0c702321624074411982ca0cf4063811914ca46bc2c48a5e8233059419e80c9023216245c2899719662d0c1b28ac70ffe2d8408ed623239104660808165067a03243578589235e2ec44c18b3d22262afc5638b6723aa2d6c380929a81d333148628a0a81cf04047e782391ec102c60808aa080ef0a4c21f91508063517c22e4001820203a400c80310002405c073900502321eec3d287a900ee02c436c810101d2006401883951282296c0009017200a04646fa81b91df213cc56a8289156102c608080e9003200c41ca89410002405c6fa8bcf096a2b040dc8ef902f602c203bc1010032039c03b411982021ecc1bb816514ca129c252849b094225045e78b0914ae20440d087652312258c22340e781ce1ecc249800101d200c400c837702ca31ac53240e78202006400090bf202d02d600c87ba80ef401408080e909d23f4403b813106f901de08084e91fa200c4000901705d60c7c18c83131df23e147d781b900b2023c03b80e50fca1f8c3e18833119609cc3038495043902c63d485850b9501de08080e9097900c608080311fa202c408080311fa2000480b80b50afe01da05ac101016a00c43d78001202e03a40738ef900ba12cc095939d033a0cbc8fa40e7820200c408f8fd0816b04040188fd10002405c76282e502323bfc77c40b1824e395a03bc11f1df100ee12c89fd05a100c6080803104d2395a018c1010002405c08d8ef9063e15fc99e9010800304040188e5700ee3f440938019000203a45cf8101007609848084031803200ec12f81010162017403b803110c60b92058c10100ee00c417284f902023be47e88faf05de19e4000803b0d7a03a4107864f066a41ac12f80b48063040403b8fd1000200ec05882cb1d8a039c7c2864f04be047477c95dd0232022c41187d700610476020825f1491039e080803b01d2093480840b18076097c05840b5867e2a02058c10100ee3f440588125023e3b145018ef8816300040748b9e80ef006401d8077058a03a458b4077820201dc7d740318202000401d80e9150e05940184077820201dc72b803b04b2040400c8001007603a44fe82d11d8a04845cf40778202000401d80e90082096c00c807713fa3b145248ef9022e2424080808d007643c408b88390fba00c60588003006a152483c900c8003040411b80e9006202d400c89fd03be3be401d82c51f5e43c441c87dd060201dc762808b022e2f3c073800100b202c47c28165062a0e5454b900481cf040411b8031016a006407481df1df200ec03b8ec5022e27f41628faf06022f3c87888390fce20d43e1808b01ce039436281b50372401418a8f85043a13fc1bb87b3099a0f0a05ac101006200ec0c580b5058a3eba05ac101007600c411b81df1df204740c58e571d8a00a408a805501d243c407388390ada1f7405a85490b1d062e11b80e90de5047607481ee806304040ef8ef9046e00ec0748fd10062062c72b8055023a103c24290110596291431e8fdf1f5e0f1479981d9011e43c47fa802b047d062e0809011020208dc01d818b1bea18f43364031820200ec0ed8e5703be3be47e88ec5023208dc0f6823d11ea54241d483c51e663fd40d58031217a1f643fa9606847b0404178803a83db040499b8ec51fa208dc0748a9313b625241a78a3b09ea1764ac880ab803202aa0edc10103be3be47e88ec502320b9417a82370076))) (q (ReplayFast.packedGroup 6 0x2c4c22a8b1a935b21ac23b4997a3de43ea4c3c54d0b09261626d854d05e125b601e804105d1094e9a28253066925a600c896902ca2e6a4b4c019172d254619281e6928f00645878165187525160bd8175074524ee0bc909a82c300640b0493185be0ba43c68b0c80b700640ee81e100b524be6de890e924f19bc56f44f5a3b2288c46c423d9292276c56284f4840b057c11e410182020812492c10116a113c608084f081fb040407e491d8202249248cc101177d192e080864a8537040414d490982022542157c101055d240e08089f08f5f04043d74635820218d247fc10117310ab608082ac91eb04045c948f1820227e221dc10108750866080821891a3040463a43ff82020ffa1f6c10107d91fe608087f89177040457b48b182022de2457c101178522b60808b4c914f0404453479382021e4a44fc101182922760808b3a85470404151487f82022ca214bc101052d21b6080893090b3040442c44f5820213d2265c1010995218e0808dce908b04044dd4833820224ea237c10108dd101608084048ab304042ac44c182021302138c10104e11aae08086aa8b4b04042d2439d82020e722f0c1010bc1209e0808ab48e4b0404392482182025902409c1011561202e0808c108fff040455247f582022eda3f5c1011bf51f860808ab68fa304045d747cf82023f5a3e4c10123a91f1e08090d68f7f040452247b98202290a3dbc1011465073608081cc8f4b04044ff47a38202240a172c10105c91e560808a3e8edb0404b1d47678202377a3abc10113791d1e0808f2e8c530404314474182023c3239ec1012ab10c2e080830a8e77040482042e982020ba239cc10110251c6608093f08e27040439d46d98202514236ac1011e9d1b0e0808eb88d7304049b746b582024d9a354c10126c91a560808ea885bf040416f466d820244c232ec1011e2519660808e948c67040479d4607820236da2d7c1011b3116160808ec28af304047c1456d82023d822a8c1011be113f60808dba89f3040480144e982023b0226dc1011ca513460808fcc897b040480544b382023f4a255c1011cb112360809012890b0404763447f8202401a22ec1011ec911260808e86888f04047af444582023d720f4c10103d111060808e2e83cf04040f3443d82023fca21ac1011e3910c60808dd6881f04047e543fb820238a21f1c1011c990f460808d8a87330404223437d820211121b1c1011f850d3e0808e508683040472a433f82023f3a197c10120290cae0808fd48603040472d42f582023de2179c1011e950bc60808e1685df040479842b5820238da158c1011d550a960808e42853f040477b427382023b72134c101089109460808440849b04047d64245820238f211fc1011c4908f60808eea846b0ac415a8000844f040411380011e320a7478e422b84562274724422b854e0acc71d42278f6e1ee20f7c99d1c91077e34d8000836b04041e8415f9de20a9c77140c58032016e02d85670189016e080815f00b600da0afc66f04ce019208cc101018a00dc03285670231031608081e703d204e408080c4803f163400f414d82ea009208cc85300b5031601b80c503cd007e00f80370032019408080c590a60a8a00fc037003201944fe87b3018a007c2c486a90f1a1e1c2b3855d0ac616ac08c890f01d2292c0ce891d020204640bb96272a2e05b40418c15081a45247618e85024222ba074c0e90d2a2dda032c10100c90466080812317f60a9414f40c58b1a162400c8b4b0f6600dc00c880b01ea10c2032c1e70ace0b7a01bc7b302021abc0f381e902be046403280c9006e031442081de818b078c4eb40658202031435781e703d2031c032837c818b040408c893b0ec21abc8ea8037018a057c0f480c700ca104c0a680f5156647d445d414d82023c3420683a08233040435781e903ce057c08c84130f0a032400e86a32c4d04ae080812b17a63cb208cc101006e057c35781e9023244fca2b82fe8233040403286af03d2031c0f38119036a0ddc4d181cb12e9046608081190812031403287190d5e07a406381e706fa1e1401b80c901821a8c0a685e7034e0054a8e81ef2b82172c32e86b90daa32120f7c33b0b124e720a6c1010d5e07a406487850d46046420483c900ca031c0f3837d006e03140af80c1029a07bc18c822b2baa1ae20f7c10100ca07a406381e706fa0324351814d1116162416e80c103de089ca09831f046a37f447e4235968a33f40374227867612cc0c741ef820207a40edc5c11759062e61f8165162104ae0958f11075a3d62095c3b71e51046603284170202019435781e7006e07a4063837d02320c7c17f85890256183430c8be08257019406386db2626062c229411982021abc0f481e702be00dc03280c706fa0464060801d01920cec4208589273246ca08cc01d00ca031c1be82270b12222c2ce8d76806f1ecc0808235025603140af86af03d2032406381e700ca162408c803709a2076a01bc10100ca0e540f481e718360ea4249833d014a136c1b2831b29a208e4ad4913f0bce475403880870e0223f439781ef02021d2c480882d0fd623a4121824502521bac376803714223cac0d68fac846b04ac06280650f66102426e412b8202031435781e703d204ac06380650f66137c3ca8065067a1ecc2c48365046a08e2095c101003a057c35781e9018e) (q (ReplayFast.packedGroup 6 0x645b749478032296a486c01916e9241e00c8b76917f006455948bd803228aa26fc01909bd223e00c8cc690eb006466948658032335a42dc01919751f6e00c8aa28f97006459c47bb80322bf23d6c01917b11e6600c8bf48f0300645f2475380322eea391c01917f11b8e00c8bca89c3006427044dd8032137236ec0191a1516e600c8cda8ae700646a54513918e09b408f44d384fe0b92254c01923f1121e234800088c700644fe82c4889700645b381651a8910b600c82e30f750efe36b84cd2ad229b21a4c46301e9085e206811e81b3006406c87b316e9036600c80d916ae0b8c57e834914b6085c2c48b710a42047408f8413293e2d2210bc01901b22d5c399877316de1a64a438b73042e05a461991472a7e0fb419e947a842f00641a48b570e66296c62b842d2afa3b4c092947a81b300643b9834914b60b8c57e873f02f6085c59c80d919662dc42c48b6f0d32521c5b9859728ea1024abe8d350a263c0a10bc01914b6103408f840903862d24abd870d042d0d2600c8cbd05c70064171816b06922ce43d98b7512962d5c39983bf16e2162c2c489d92aea2dba1dfc01919661b341ca943115c50d2600c87b302d60b8c5ba897502de2dc40bb894b17d62d5ca48873316e61d241a4929c85c700643d9816b03320b8c07f8177129634c41df858b2cc6104c1f28cd9023e19bc48b84a90d9a08443d68f90877f00640b587b30332252c69882e3072a0efc1f2816f17d233641b3822e877f1484209811f2392223c8b94199833215d445980fe8333006407f84610bf61d540cc816b0f6605dc4a59491077e0e542258589003205dca4884530e6627bc42d4453803217ec8b791a30b02114a225c01908c217eca77814f02d215cc229930f1a550efe00c817729221634a778169003a1b8cabe86dd0002124c432844a82d705943d980ff02d60efc22a8755129625ac243858d0b12295c5ad8cb3166a2fac87287cd08ad121e0b2896b08aa2d6434c9487103a00045ae83612afa1c8c52b43bf82d605943d9894b16bd05ae00c81650f6616e40b58b870e6603fc24a8419077e22143a488f91202215c338848714c61d4c1f2816f0b122d042698b7c8ea7466c117448780321ccc2c583e50a4225cc2c6959c877f16e43d980ff02ca263c39984950e92253c482811f10f650e42768361077e298c5f58081090d05ae00c81650f6616e44c780ff092a106443c887502d622144a784ed023e0d841df879914c505ae00c80ff092a16e40b287b310f221d4a1c87330e92240441688e7131e05ac1df8b4121060f942c58a63143608ba0b5c7b309ae05ac1b487808b7303fc2dc811f0e7b269c20980f48b7311544aa45539cba0d0420e8e3e89a71ccc8dc84130b72464c08f4429889e03d207fd195085203fc0b287b316d510a607f919500321ecc6a440ff8032134c8ca8b0901fe2d8c00c85fb0ee610a46a2816f0b12331c4a58d43069a1d4c68f45338e6651ea214c01902ee27dc6598cc709ae2fac8fa82ff0bce17b43e594910f6210a46a3872f0e8a491c1a4c901029e19c4ad2913e81ff252c00c919502ca134c5848b550e6603fc59b834902ca32cca3d8b670d3216245b240ff80324654399816512de134c58484d702de2d9c29091f505fe4c342f580ff0b1e0d84a3d89730d1e1a6c282888b0ad5134e8ca84d28a4b07fc17444d389a600642c58d450b1a598c6a193fb198d134e2c5816516ce14843b985252c962d548e489010ce223a429a807109a61b3459b84870b1a1f6c1ab86ec8a4b162c0b28b670d7a134ea18858d16c9120e17282df0c861ac222fc0191756047a148c701036d08e634c8000845f104c08f418b88be00020b5c0190f7605bc0b58bea823f00641178165023e062c62285890521062e00c8549045e059408f879704721eec0c58d0d236e30bc0cb890d0a4a11b43b289a90d5612063c68f3483170064117816504722a1c054866f023e1cc46249283288a30bc380840918760dc492e81b703161d34af143718a0e15243479565090206b425e4291a18a311a11cc019023e08bc0b287310b1625ec623411f8032047c11c822f02ca3134337829106e2312c2cb8c450b1622fc623873d031622f40cc855109050dc600c822f02ca1ecc626429180320a446224239803208bc0b2811f188a313411c82919892521c3d98c4a8473006408f822f02ca0dc462687b3003208bc0b2811f188a312c34c8239185e55f44b4800084731a64a0d85810a0a1fcc2a9411f803208bc0b28c4d0cde163454387b3189608e461789690e1a134c197833f0e4e049c08f8341053e241c5244239803216341178291051208e2148c019045e05943d98c4b031616049174239803208bc0b2858d150e08e43b58a7d185508e600c822f02ca08e42c68a86847300646128cb30b12311a117c2910a6600641178b151626163463887970b1208e2117c0190522251c5278b1318e21ecc58e823900322c4c5d8822f0e621d240e788f915e244dcb2e94110315251e14887b3163a162c6ec45338f662c72148c019163614cc0c58755117a1f34148453380321eec299919515e114ce00c8b132c622c6a148c01916322c4c58d85330522251c20b91470e0258c43dd8af1232a1c8c0c588bd18e212542bd429180322c4c58d89b92c620a424dcc019241522f600c818b117a) (ReplayFast.packedGroup 6 0xb441c782c51d460b4c76985850b8612721c7c2d105a63b4c2c282c51d46173453d849d106a20dc424839f10d611dc3b987771dae541c1c78e7b1d7605049919498873f0b141688ea305a63b4c24e88350f860bac2c28419083a107c7658ebb073e0f8418d831d1cde3b5402c864f043917361b4847d05f2118e0998e6e871f0b141688ea305a63b4c33b8e310df200341d283a307e210642c28ea31d961db49b4877303490cb637982d10b0a118c75182d31da61734765841d04ea20dc435832d1d7612041c7847703fe1dcc3bb84790eda3b5a240cebb0b0a0ea42408ed7077639ec1f995090c223a6a240c3a91c620fcc634432d9da63a8c2c28ecb083a0e04196825108f20ebc1d68ed7123639ea196c585083e0ea413a883710d6120213ac27527523b541968e6e871f1bcc168858508c63a8c1698ed31c623b5c3bb85cd1d96107423b8867106209d41c78ed48b9b0c5453d44af89521bcc168858508c63a8c1698ed3095e170e25284f3883e133e1e28eba895f1bcc16884631d460b4c769849d14f512a653d86f305a24234767802f09f6082c30884631d4607641698ed30cee161414482eb0952106420e841f1d963aec18d8315074a39bc74b813f011e2cba254c585295a3b5c3bb820b0c223a8c633883710d611dc1dd83af1d763a6c1f983e11d2e015c03a89d4894b20dc43585850752120624084768947161420c841f1d762e447188e7b152a3b5c1e283bb14d9127633b858505d621f4465841d1cde0c6c76544818eee0f6476b41198d5e16241bd833d02320c3c3d9883f07861ecc14481cb01d10f0e2b791af0b1229f2146cbd5144a54c420586c3067a0e6c403868112b60a348f884a90b8628121cdc56f235e0e562c58a7c851b1a0414689ed119a20fc16e8dfc86e31e34479858d144a54c44c680a5229e1a3c51b8395074e1d041ef8370872b0e540b2835725ee51ea1caca290e9223e447d88c5226e225c1ca8f9f18e50e565ea8a3f084227e488592d30b1647c466e437181ea29b452a837113fd0dde16f82ad15350d5613e80fc868f0ba4a6a82de85130d541bb8947072a0f0c4f58481117e11c438684f3051213241a3882707020e6c3a592ef11f61764426911921e90d1e1ca835506ee0f0c4f58947090222fc27995690e1a11c424e89e314f60d1c19f9413065512762068394890310241ca43c386aa1ecc1bb439586aa173445f822f06aa251c24081ad06ee27dc3d983c30512173445f839513de27ac2c087330e9607b447c914710ae4cb43ed83c9133512061aa85cd117e0ddc4a389f7072a27bc3d989eb0b0217ec39981730e9623e447d912d0efe1df42eb869913e2162497589b886ab0d54524816514661ecc25784a512810d56240816506aa1cc45324355890205943998a570f66298c890835489031d24482887b11f244dc45a8165093a176425289410d262994253879b09da510c8fe879f0e9a0d5c52f8a630dca1624355848100011276482887b116a059424e84a314ca133c25384a11499133e482887b11f6225c47c913702ca1e6c27694430f3e17442ed8a5f0dca16248b18a5c8947133c349449d916a059452389d909da12742518a4d94ae44844a048b5894a22d2267c76b099e132a45ac4eb09ce05944a084af0f661d94532873109fe468452392df14be162452e874928f623ec347869d209606dc13e83650e020b94ab7870f0bb10a463a2868f0521129621684a5149205943d98a32894b444c25244878d36121a252c16b148e059453284a5116a31aa349c1650d262932519d1d114c9084610882f4868f0d1c5194a7f8d5e02d253ec9bb02ca2c0229ccb8502ca272200cc0190a7113fe00c84fe8077006401d4135803204d2074c01901d1046600c8118851300641444a7380322e7234fc0190d3d116e00c845a8497006412548538032214a4abc01912ad0e3e00c838e943b006450e4669803219a21e1c019078523c600c88f081db006407645cd80321732279c01909e50e5600c839486ef00641bb40238032008a4fac01913e929be00c8c8094db006454e4a5b80322e32286c0190a19296600c8b8a94a300649d049238032248a228c01908a1108600c8420949f00645704479803211e245cc0191171182e00c860a86d700641b5471580321c522b7c0190add284600c8a1087cb00641f243d380320f4a16ec01905b90b0e00c82c28d0b00643424a4980322c224a0c019128125f600c897c948f00645e74a458032291a407c019101d27ee00c89fa891f006424749d98032276224cc0190931262e00c898a92ff00644bf46fb80321bea37bc0190ded127e00c849e8f4300643d0495980322562521c01929ad221600c8884947f0064a5048838032220a51dc0192a7928ce00c9602945b00648d94a2b80323fea514c019257d25c600c8970882f006420b4a138032284a511c0191459286e00c8a28939b00644e649a38032268a1bcc01906f10dee00c837a941f00646994a0b8032359a504c0191ac127fe00c8d0293fb00645f849f9803234aa4fbc019158127c600c8ad693df006453949eb80322b724f1c019150d275e00c8b709397006468249c9803235b24dec01919a926ee00c8bf29373006456c49a9803234b24d3c0191ae1263e00c8b6292eb006468f496b8032350a4b4c01913ed255600c8b56929f))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc12ac36d0cdd08fe1e88a9a80b3086c1788001130a0d0401682bb0882212c15a821b09b600d412e863d06f21bcc10482eb061e0c44089804b069e08fc1fd8059011606ac0dc899f0165086e12a802d04361bcc4db829704aa00b410d82f585120dec18887d0855f099c2c242558aca034410dc02d027226dc016842b043618ec56f421980021a6c34e858d0431086e0f48adf15a619bc348800b03e30db4147415d890a0aec22e415593560594342413f82420a2202bc70b0ae900b60f8802d00ae01242b486410a3a28bc0698093012e1adc51285712709015e09f8057005a07c409785670dfe2894a988bd5067e12f435c83570f0e4a8c4cb8a830df504fe01681f103ba011c32185670dfe28949d280d30ae21a445a7903081b30d641444057805a23cc0f8402d81b20a243f081f1005a011c06c8960805b0364144889d024e11bc06c889d051201d40168255023d00b60f880d903ce26041798095113a000405882f5067e2a2c08f8435005a16b417e805711b6187c37786f9102a2aec1b188470832529a02bc63908261ca2016c43505e60abc2d887cf077a15d421a805705e600b40f3800111b6205440d908f0fee0574b0381550f9e0d8c09f86390df21984259864f275e086c175830507c2238435442fd8c720bcc1d483b122960d8a14ec571036d036606c858d000207c42379379053a0cfa06cc1f105fa079c2c6812f00021a7404a869115760a3c8f780d885fb289c0f8421997c6127a0f8c219036a0b9400081f10b1a162c05086690d3a04d404d8bd50d1210842f781a113c1086610c8903043229ac16f42e7944a19aa146c58d0d6e4dec3c387b30519086610c81f10b1a4dec361421983e218dc340858d274907c614481f1024e0b9c14441f186b20a92013c513004e0bac30540278a2604e4500892b0abe1524534800113820a8c53b9059004e011447f8341169e15e4246856d05de08649d7862f1046205c0f883a9076210f490d907285f31d7c0db429d853a0932044c08909190bb609382e782420ac214bc25903d109d614587a4845b1bdc52a421585d218fc1a3413d85d2418c16f4135827a04d20a9c937064604d63c48288821f2c9443a40d997aa108206ac2ef097a1684197408f8cde00de08f810f042a035414481cb007a047c1af808f000202945e08f0f2936515c5558579067e00ac2b6829f058e47b401b824d031a16b43a382ef085a1ff40a98f2a81ab043c06c84ff021e0a2408f821506be02940bb89e717820b8ca2b82ff14620cfc01580d50459036608f810f042a047c144835f014a0cfc0158135058e2f0406c822d806e02d210ac28906be0cfc14486f314f60b4447f8317034b0d0408d829e821f047c04780010cde2f5409c813706821ffc19f812f06a60a7c16582ed0499023e08781a5011d043e09c810e81cf039c2bc41ff85ce034c35b82970f0e40c20d2c1370ace2f02087c6f305a9023e9b0808f023e43fc058408fa6c21ffc08f40898dca0cfa029c4d10a1e3f8a01cc17d126900be0e58288805700ac3798139005616140178a8f136a39ec76b83bb152a29b2017c3c5005e3b4c01589491d9e3aec1eb83d91cf600e476b402f805e3a8c01589491d9e190c4af8b331cf62c0c9bd87730a920f641e28ed711d63aea017c02f106a1f9401586f3026639bc2c2826f15d2298470e805512be023c089837905d603940dc8ecb063a3b542798b2c805f00ac3798949026639bc2c2826f15d2298470e80551666188473d895f011e076476784fb000e0504267402b85a20224015813b1c3900ae16282d11d46014c737808f0056423476784fb03b20b4c769858500aa00bc0878ebb083e4dac41a8837000e21ac0a08e7b2a0e3b5c3bb83af08ed043e16880531cde01540448113058a3a8c047802b05a63b4c33b858507020694240810f1d2e52b410582f911963b5c308883907761f9c74d80e507e206e476541a581120da416880531cde00ac1628ea3071e11f474b82fd157a3b2a087c04b1cf616141dd8ed70df22b3a044c2c505a23a8c0298e6f05a63b4c01586770b0a0a241968e9701120be402c88cb106a1f0c0878e1d095200340258e7b07760eb476b8ebb00ea4e341f08214821f0b441968e97011200ac2c28bc71dae0eec0c68e7a80a70b440998053021e3872029c05305a200ac846813314f60c7c76a82c51d460b4c7698677065a3a5c76784fb0c5a127441d88d50dde193c41a87c305d602242548057001a08741d283871d75014e168802b211a04cc53d831f1daa0b1475182d31da619dc1968e971d9e13ec316849d10762354377864f106a1f0c18d82eb04a2043c70e84a900ae003410e83e1074500ae168839f1d2e0cb423182d1073e3a5c196836907520b1475181d905a63b4c2c2808f034a3aec20f936b106a20dc424886b08ee1ddc76b95071cf605041c6839107c218249dc822d1c3a014c0158006834b0b441cf8e97065a0da40ff83a905a63b4c2c282c51d4638c476b877708023b2c20e81a504e910062c290e70802186432f822d1daa005487883a7106e128e20c89ac873f0b141688ea30b0a13cc1d48089058a0b4475182d31da619dc25288cb08c502261c781ff058a0b4475182d31da619dc0ee84af1c3a0e7c25184a511964dac737808900ba2b44a8644a385a20b142518ea2873f) (q (ReplayFast.packedGroup 6 0x7c42f185e90a8a150c0808147148206dc10c86f903ae1bcc56f85c52582104c4a24219879a26820ebc36d03ae38c456f41478b1616240f8898d061e040446785e90de6104c08189450c52051cb134207853e045c2c241f186220c3c186831303c2161c2df8529040e1e1c0f885ee840f07841888313061e0724103858b0b1224ac3c985870de61ecc10c873b081a0b7210cd27115bd081e2c5823e83e3175449641ef847e03120ecc9391411075e337869103e105c62ac8235125216120b5c1ef133a26c20abc157046a0af47f1415d8276096c379415b8c862bca0acc22d08da1a7a0abceaf1da20acc2744151a4fe46620a0c0b505c60f4c0a0814397aa0a220a0c14102ca0b8c5374141921a050414481cf07a605ac05a414182820f4c998890c828316345be890d0b160f940a082e30a1a050c5a0950507dd050e4868b6b092e162c1f2858d16fa14342138c768283162c1f2858d16fa46548909115151214345af849301ae1cb209fc161000d00a6140802881eb14842de40b18ffe2ae4058406d8e720e72014c2df03ce185c311861f0ff203d40368029022a1bf40a8814117be04fa0a0c0f50c2e188c30f81e7022a054437e806d05be03cc09fd53f17aa10843fe948707a5045630b81e72a621ae2014c06d0052187c3118617016a0b7c0f3837102a101b60f3806d0b3a0514840406d80ca183c30b86230c3e1fe40f3867d05be011407a8709066a04fc3b784cd02822f7c33f81150c3602f49e9806d0442069c08f90bb0f56593416b8b2282830b7c0f3815108221c1c50f413f85be01140f3861f0c46185c05a8151082207fa08ac6b703cd03d616f81e701ea0b8c311861f0c2e1f4c05a40f580ca1fe407a82df0c2e548c01481e7022a0cd4129823281eb0b7c032952303ce185c01480f50826047c11990bb118d03d665886230c3e185c3e982890cfa0e8c07a8cb10e1e572c9a5874081eb29b407a813183961b8a014c7f905be079c0148337022b4d1450186a68053185c3fc81e70db20ccc19b8029022a54c4aad411585be079c33e811f027e04541ef81310b3a05142b0812f2c9d04fe30b90bb0ffd00a63fc86d90c3e185c307862310e2079c0148151016900a60f380290f1a22e2098c0450c3e188c30b80910e122a2c37e902c822b187c311861708a2054444240e595f205943d640b388de022e209866e81131b5415986d505563db201dc4e703721d4a018c083006100b60448000804f135c19d4007805a001c0138139007501560b28b54804f001c02a8027005a001c09c8029061a0dea02ccb3d02ca26f2014c02900ab00b40038267110500a6151800714d200b2003c029000e102c016805500b2022c01480b304e604541448255005a0de413380290816001e02a8059011600a40598273022a0a2414680068167022c02a8059005a02cc14486f3022a099c14f40b3800e0a34016805500b2022c014864b022a0a241508007049a18dc133858d05cd02be133811e811701540038029005a4e4c09986f304ce202a02ac02d055e00b40148449000e01642c290f70cb208ec08f4007843600a400080af03d2016470d802d026204fc0a081130266229c02a852f000e099c1bc400781160aec27e86070a9a18b427d82eb061a0c3c1898633088a05740eb81b90ce6193c07287e50fc61f0c44080070d761f5c10e88c902e20e2c39a80b302861f020a0c1e905120dec08a8311114d04fe2d78131000200a40f4802d027e163412a866908ca1a44502413f805207a417a802c826300a456f40af89d20aec22340298052056c2c24029805a01640148159005a04fc099829e8053016401481150116056c0168289043604c402c8055015e09340ec84bd09f609644ed8c7d12be1fac17780d5078a055c0a0843c826302bc321802d0b1a4ffa057c15b015e086c25e40af815e086c0ad8579142a04c40008059005a261c2c282070b1a2dec10c836d13b62b1406a421980b200b42c2820702660a7c2c5858d0002261c334810f0f660c1c370848c840f0a241bd811506220a7a0adc159005904c6016813102b30974337413182b20002057c02d048e212c057800102620024104863d02b309341548584826300b4123884b0de602bc1bc81330262183411991dd0c8e460418a86b50002086c0ac825104321a74291815b247606da0adc499084104c6016824710961bcc057837902660774103815907b2253412882190f9207140ad88f104661d7c098415b84520a72057c159005a212c0ad831504a2091c3218209001a002c004831700e6091451293a5046602bc84042458b1a1bca057d1dd034d016601682f100b2246444f82450c86023405782b5048e2ccc10483fb00124604255867902b60bac18a8159048a0f8c431827b106e1f148528c7d0601056e016824706f102be14b8059048a246444f82f1060a0f8c19180af07f60f5c4c940af86021bc410d84db0c62190c27d803502820ed417e85a10a9202bc0ad89c30ff612ac33c88d48647016444f891918fa00b2182c059113e24640168c7d00b2227c48c83cb07f60a5c32182450436136c178802d0602168417e8549015e270c25582fb0b622cfc1b683c512bd0bf610d84db0602044c04680352152221c3ef81ab01650a5e02c889f005a08fe12c86f280b300b41a0885300b200b41a0868113d2) (ReplayFast.packedGroup 6 0x1b7208cc773016903a63b9842c81c7162c2c682e302ca02fc60c82eb0d0a46a489b92d3147e036693189c881a71c04385814101a300c435782f8817f03443d980be81a3034407280d302ca283c25d81930b1a162c4fc89a9101a038c2dd944a81a7123c068c0bf02ca1ecc50780d105120d348d08493096244544ba40d182ca02fc3d98a0f0b1626a4514897a817f05940a080bf01a2162c4d480d30b1a27e2069c165033206a450740d1817e05040b282890332283c514844c817f03945ea848e8127024cb0e409f85ca140409a409b85da0a9204bc127024a3872049c127024a3882029d4832425012e0d583b725b500ee1fb83f4806300ec049809700a60ba4018864915e500c604b803b00a60b94174809312da1ebc025923b0ad615040db88cf1342191c01882088097024c01d809700a60ba457980970076014c1748791012e00ec02982e9013607f402580970076014c174823d163d026e04b803b00a6024c59082e880a7014c04a809300962aaa029c0970076079c049804b0ee6097c99b8b21078a252430189db09e2453c02982270b4215d451a8fc71f2a0a9c1b140978126056c04d803b012e1b0a04dc03b012e024c31b8979055a0b7c1bb8681274a157404d82870872292c049804b007616243d99399234e0ce412b866e8137025c01d809312f20b7c156863704e227b45e68570812f024c02589210126025c06940938096026c06880930ace026a049c093013600ec43680b30096079c04a80cb00921e1447a8a170b5a02fa04dc03b01260ba416f868101364e9431b809f06ed026e049803b05be012c144809b0246169204dc03b01260ba42ae8589055a012c1448a4b0f66026a049c11901d204b401d809305ca1e1c347800711a60a6c02582890f660d6406c855d121e292c09a95bd037e048442c8e99083a139c22585730f4257ec63241198b120362074c0d900961ecc2c4828901370d6407481cb0785024e06c812d009600ec0a38093023206dc4ae8589036a04d49338ada8127051c02587b301b204b401d864305120d642c481350136258c45489df0212587417583270786002432881cb0412083404984071005051e06c812d0076051c3c3855d026a026c45489df064e06f20a3c119036e257489f4119825a00ec344809b0269036606c812d0076046206cc7b3025a00ec172814701361a240db895d12c6001c0b5804b0512036409094eb1d6a39d451f86c90d9606b483c81d9021e253c0ab8a15020a26ca0a3c12d00960a2401d8788825b012c0688567025a00ec003822b00960a24093812d0076001c115804700960a2408d896102bd04b60258bda8247026c3c440d380960342049c7cb14ea2842044c16b000d012e02580930076022409b812303cd0226049804b012a163401d8aa926f2034c4a980070166012404483490b1a16b40ac4123800e289c45040bfa3b240f4237409794e20312049c04b026e012c04b8093017e4de404a895314a6277c340803b274a18dc31f8513138e0c943d98371043e074c51640bf8ace012a04bc05b145d024e02585670126001c025803b01a62894023953126d9024e025803b001602fc0ff804b017e289401d8093012e001c9b092b90c8655ac2b8908102460a643488b228097012c01d812d14d605c2096c04b0076163408cc64326f64e943488902813f054c289404b80760b7c14682e8807700ec0a3809f028e011c0968119009600ec09c815d051222b408d8908828f0464025803b03d205740a34119809600ec08c81e904ba075a08cd403013f0314495404b813e1634025409f807607bc025c09f009609640f5404b813e262419e8119001a07ec02586f30f662f54281839a8233027c3218a6681571b3453e409f944a00ec05587b3013e163a080c4130dc5027e04f860b0495027e1b690bb14d2102a01dc09f015600ec2c74073839e108201dc1e100760c3c3d9809f0de60a24039868f062209bc055833d0dda239441e811903ca0b0415f80a7020203a20c0ca2902ca4bda04fc07302720a32039c073013e04e45ed409f80e6027c11f4101a62e06040fd8450813f01cc01d836d06220c3c0f0833d02ba001c33787b317aa00ac1cd82bd2a0a47c40c0901b13f6012c54a4073807601cc04f836d124d027e039803b06220a2445381170236027c4b88ade813f2f5c0034073812a1a240db813900760a541448701000e0c44a68874b120223a494082b91dbe046c719403b86f604e4232803b00e6294c005868106f2281420995e728b901ce09d837a80770dec09d837906f6027c003825900e604cc14588a7134a1e4c01d81b909ce0c243dd88bb035e2ed2039c0730f79027e53b89670d0e0c4c3b28a0506f601cc04f87bd0276001a04fc31306f6259c3b28687140a01cc4b2809f0156217c2c1866114ee4ffc09d8007125e0adc6ce40ab8156162c1bd40ab8b1616243798101067a07c418887b329a202ac34784130106001c1a4840d145251ea055c0d10de60a2456f825b03f6001c1a480ab1c3a046c73741f181a21bcc0f8825d0d2227140f441f181a21bcc12c840a8203162408081f10de6034410c81e902ba09740a342198b1204040f880d1144a086410dd531081508662c48101047e07c61b681f1144a42ec5348aed081507c609c81d783d20574337814795d2001a080c589061e))) (q (ReplayFast.packedGroup 6 0x28a418e85870a3e23048b9403d867e391c0d78eb1007a4e9a15fc27d00710af689080388577118401c40a38b3a178c2f380a300490ae69d3827a85030a0434642b78bd206da07ec78d01f90ad63b8803885670e4c01c42af841200e2155c03108e60502154c01900b10a9e13282868543190c11682cc853b10cc08441e1864e06dc38b80ad06fe1a2c0f084de84a3253c00c810e842329b400c847c838355a401c41b5812a4e9a0d5c4550071067e1288038833b0df420d803883272744172410384b20b9203fd031274d01860fd8000807300e403f80610206263a030c03900fe072c030416b89862faa081c1cf00c310b40d5405580c2021a01cc07f0072073c0d58177053a067c0ce85eb06c205943d981930e6205ac8628bb1089608442c485b5036a01544fd91c928f623e447d868f226e412c3e496350e021af4ab7810280731ecc0c9873100fe263c00c81cb042206ac0bb82a100aa4314225810500720bfc0e0811f092617ac8e488f9120244dc338879f271245ca14ec7b3032601fc0e78361035605dc0e0829d235e112a14ec07f039e06ac3d98193020a2ec41084103976652441f44039820a05dc0b58103082600e423c949105390a8e021804d227d0a8600c821102d610243da8479053b49f45d9429b91fa021a14cc52124450a5e0719096852b03cc09a429181e6030c09a40a384fe028a089c1ff000d01fe07181b504e6112c29d8521218a01fc0c981410bee1a649fd9487224a14141088113035658c45b485ab2836532c4428000822705dc0894211966e0594447407f8f66064c8628273089501e603c807f02ee03cc01c41c787c2047c48b83430421044e26b80f3038d021e0898086851b044c2c740cb8226032a084c1130211042e089810a8517044c53d428982260dea086c11302190a1e08986f2818f031c144427b86d20a22139c58b051104be0978288826704cc144413982720a2209dc13b051104de09b82888103020414440f381e60a22137c373051101ee03d828881df03bc14440f181e20a22075c0eb051102f605e82888187030c144407980f20a2203fc07f051109ae2fb923e83c30c9c256407783c201da134c91d000d09760c6875c833718040cd4257855241ea12ac73f09c5094e204892282a70c340a9422b8456001a125c4090f15091e0188668848b188c309423f8e72101211ec03113b908ee01889ae846b00c44924233914a116a116c031160508a61b08a1c844f00c437f421f8062211210ec031127d086601886b2827f00c409f416180620582106c0310bb90826018881083ff00c445c41fb80621ada0f8c0311065037601880dc83df00c435541eb80622ab20ebc03110a9074e01886a4837f00c43574107803a041a0dec9f902ca2d620dac96b02ca2d9202ac05512e906ae5bf8780833326a40b28b5a832b283c0b28b60832715cc0b28b6c8307286c0b28994819b03344d1416b92d205944b7415f942605944c1415d86de22f2010c0211399051e51181651331050e30f878e825b1ebc2f0410184d619ba05fc469000d015e13e8268805f10244ff4019820200640968057028e02fc22c810102ca00bc371405780ae02fc20c82eb0202137c0b2836b032e13e40a1847f292e104c412414380ae0404365815e825b050c53e40578f66050405f922f0246015a05fc0bf0f66050c096402f8b1600ba096c1010ade04b40b2810105d62914365873106ea1baa05fc15d17aa02fa0aec0bf025b040400c8394817f0a240808165017e072c3c040bf828e04b414481410396040405f82eb02ca29143718471032e55a435e819302af51ccac191f6825b0a240808019025904060808147881202fa08cc1650231040600c80bf129644840808a73032d040605f912105d6252c00e81650b160a240cb834d110a1144080849329c6046636e84590ae504062c5828903060bfc8fa8a07081a15f42f3811f14f619bc2e580751c8e18744b6401980321b3429092631146474c8dc88790ae903a639885212216490c90288c50e9a0a4200cc0191966038e2c68288803300640a087b301c6050c21040e382ca282c00c8141017e1cc40718c9312d612c48b3879c81c702fc0b2819713fe1164890896a803302fc08c894b023200640ab8288803305941718018810b021414440bf81d215d405f80e30202051c0a08bd50b1a05720a3cbd50f66051a080c289069a02fc07485752882038c0b28367023e05ac25a810083271624210416ba9c632cc2ba81cb0ade29f43d981410b120576a438420828f15542b740e98b3e038c05f8165028e1ccc07485ab0b5a506c380814f00461d1447c913725a605743d9815f8ade050e0e5814282bb1ccc380874511f644b442688f910ae050493d84712b622c1425e83c108420e2440f40e9828e038c0b280e9051206542c5842114fa1b34161943102b31ecc0a040e9828e141407180bf02b203a40a0415982461fcc44c8911247a055e0e5842081d30d340b280e8828f038c0a340e98f6603a48d08a50828f16341448cb30b1204b60e58a7c824705942c0870d004503a625b84b50add038e0718289069a02fc17580e90282048c3d981771476524406b91b7003a065c0d78cb310f21fa448f812925a601c429c91f301f5048e05f80e30512048c25b94e282470b8c1a68165134e0d9ca20811f0826) (q (ReplayFast.packedGroup 6 0x376014806100b600bc0a08021000e00640b280e30246008c8ca8471065e41fc06cc1cb0ea6133441340a78b2e199c0c492c080c300a4017814100721d54003888500b600740b28061014e038c229873302d6072c3d640a7805e016c01480e3000e00e40a081651296072c4f986e280c3050401c800713e6084202dc0b5005f00bc38d8029000e1ecc0df802100fe029c13e805b003e06bc2d6820b0aca0182053c16f0051016e014802f0f0a1ecc003801d00fe1624071871b0e2e1c040df802102ca0d5402d820904fa03242ea801f16a62e3c0d8807d014e092c43c874b020e28a43e388a3123e239c4808143092619c435e8fc90f3e14e2053c007003a00a4017858901c61c5c0df87b30b2e059430b806b0a56172c96095c1272e049c0e58a51235e26ea03fc0290b12038c00381970072046490e8a7280b7087402b84c5079d00be00380290f66065c0b2820d0b5600e408c85050532162422c89ca8053001c0b28191005227fc128805b005e11640538038805f00bc003819680b700a402d8190805306b400381650052008a017c7b3032100a60148273005206b400381910f66065c22c80390eca07bc06c81910f1a001c3d9819708b200e43b2807f035a00bc2d6805320f228b41f68267152900be0c8876500fe00841aa80dd07c2072c01740dd82ca00640d681910eca165c003801d003623640e581790ea640e45d08a3a81b33cd40d640858f1a03f40f490790b59006e00d938d01b901fe0d68597241201fa014c28d035a001c00e8191004205943d9819708b200a401c827b0eca09f40f78f350f1a1ee411e8085017a2d4c097818f11b211ec1108a2910420cd443c84930d7a228c48f879f01b106460d6800702ca05040c88699004611c4abe80008323059400389ff028209443868a5b101e06b4010801d032e070c0eb80010efa52e4ad78d25122a244487a862503222014427814f03660f0420b80a503ca0d941a341d7800e05944ff8a5b032e050434781d70072059400389f313fd075e0b28251000e06b42cb802104fa133438981af104e08fc0eb8255127610cc3748b8e83af06b40d7802103d20ae40f341afa67e48240f441ad800e06bc0d6877302ca27fc52a8a2b288906be0d68773000e059451591e50ae906b60a08007035a1ecc0cb41ad87ce059400389ff08d629520cdc047274d029e104819a80c30d9411e402f8032059442d91210ea5008603080e300620aac00381410d3600040eb9329027e01c494088e710c248442ba400780420aac01881410d3600040178359000e029c11382a7056106a616382d10189066e0e589fc8153072c3a94021805e072c010802f236e506c8a381410a0a1c04209811f141a1fcc33889111202424c8e481a8804308bc0178165004206bc3cc8075033605043d98723278626ec054858913f902a611b866f00ea02a489481ad006e16120cdc02f00ea059401081af0f32521c908870b13fa244484980390b12066c08e89ba835f072c01741a98072066e010801902ca1d4c1c980e4825b00e413e81e681d7030c29240e98c1a1844356812c800f0aac003402f84e600840b280e9137603ac2fc802f02821ecc8db85390aea5114204870112b212e4077c0ef0bb653ea077c5070b22066c01c873b0d1e153c973889881d300bc0a087b30a4203ac29d802f028200840b280e90ade46dc2ba8591237210244448959145205cc97540e98d9203a2075c02f0282038c02dc27302ca28240b287b301dd00be071806104e605943b9805b04a2282413d80eb02ca00844fe83d513f20ea40b2802e81d703ac5bd405b80b6521c2ba405b81c60184139805b04f61dcc075d41b02d2451c6198dd3042a482428c405b8d3217ec00c8165055214ec290948710ca4494282941a807b133411f4021804200f40d780e304e603ac13d805b017a134a02dc03d004206bc071827301d609ec3d781a917d603cc0b28ae503da17b401e802101c609cc07580f323de00e411481410426016a114c69908c200020d4c27b018625b414a40eb8032059443a82a900521ecc0a094310d321af400088df057500a6154853b003205942dc8155035203a40a04021807a06bc01080eb0052016e2ba91ef007206bc13d827300b61ecc7db827301c6059403c913f029e550c0f6ca0901df4314505402984f6038cad780ef0b560f7438f80290d6103be13d80e30a3220a414840eb807a09cc071868f0032059443a82a90bf214ec29091250a0a141ca0d8864804300f413980e30d1e00640b280f301de03ac0108875055217e429d8521224a1414283849110c906be07180618556091c030405b9166050201ec05b007a10b40b7c589055200640b287b3218a16e201ec1650032102402d885b10ea00f40a091b70aea104c08f91c9020b240433891ba807b059402d801910ea02a42fc8177007a0aa429d928d112a226c92a89130b7228e407f403d882605dc455805b023e0a2c11480750cde00f202dc05b020a104c08f807506be10240b2842d0cde00c48db87b3037e0cfc72389cf145206b404381ed00ba1c043e495a880b7041455f85eb08260a1c02d82a3019215ac0df842c80b72afc02d85eb17d62104187842d14fe46dc06282d10eb1016e02d842c820b104c08f807506be05dc07c840902ca19bc01e8abf0bd60a34082816f05fe) (ReplayFast.packedGroup 6 0xd942c482650fa20266216810c809f41e4071816f03461924027908d0e56146c2c485630aca156c0d4914f01c602d40e185ef013201f40bc939f04b2008a04cc1dd11b2175404c89d1110a1f4412d82e483531924027851b0346040c846872b03ba16a493b8be720b649e42f7866724de14b42ea905d007222140bb817b087a0e0c03781cf01c9068e002907882df07d4027864902dd065e0a08c7301fa17ca0c8ce4f083e38fa0c4cfe7067e1ddc7f5417f86be01d42fe416f8a36577ca84914e82cb10fc05a4161899200e20a5c095019505263ec87d5103220c413c81f2828706e4273803e800f001c96d4131800e17fa093c00704ad048e00389568233001c22f4107800e27d2081c00714d903f60038a4e8177001c05d40f7800e1c5206ec007070903660038a1081a3001c49e40c7800e27ea05cc007131502de003897e8153001c23a40a7800e02e2001c0070005027e0038b34812f001c4eb407f800e2e02037c00712a901b60038b8880d7001c4a74069800e2d0a033c007120d01860038b3e80b7001c57a4057800e1f2a01fc0070f7500be0fc828a805305040b081de8033001c1b0834d0f95004601881a8800b038c00380190e0229b4008811f000a001c2c487b306be00c427b853913ae00a422182be8023006401880110e020cf41b280298f6616240aa91ac80231ecc00380190f0a00bc0df82e90abe29b4008803f0c6a17bc01888b10e4a1c0400e85890b5a1d2c8ec931311f21b6c89b80570c7200b4206802924de175202bc00700321c04008802f037e0ba401888b10182157c3a588f9226e162401f87250b5a4c4c8ec86db14da18d4002801d0e52199c37a802d00ae05fc2e595531e1209b202bc00714da00a4937843900d900fe00c802f037e0ba401888b10abe1e1400e95e70bde21445a9840d031a1ecc9cf826d0cc65194aa9402f81c6006499b800500620b2c16282610047025caa54021a4de063c0ba809e8033001c00c81f10e9a083401c80d1000a004401880e30b1219bc536811f007601d41af844f068200bc19782c5031a197200cc00703e21d34106803901a2004401880e30b1229b401d8361089e110c29c8cb316860d9401f832b06c60ecc1794005800e00440df8031018a001401182b7016e00640fc80210a36087c1688a6d007f07c43a680d10b1200ec1b08261005d00ee00389070caa275a00cc1bf018a008c15b80b703e21d8c106803901a20044018820b211a3d6c0638589003100be19f8feb075e3f12011c0c50046541c5e38a2c8047001c0628647000a00440df801d0042181498991d90ae21ecc2c486670db629b401181b1175a00b4428825f272e00bc09383ad1f8900be71581271e4100a6003803913f6113c8588906800b03140df80050b561594081908c800b06fc0d78597018a00c400e8647295a008c06085650b5a23640bc80292a2e0012014c91b018900160038005018a00c400e81bf035e52b401180c10aca16b446c807d0f0a05e4010870100de13d429480ad02861af443c874b1146239c48086eb0ce20d847e489d6800b0314018801d037e06bca568023018215942d688d902f201a482e80c5003a06fc0d794ad004606c401880c10aca16b446c807d00ce092c38b8785004208dc00280ad0e861ea40a14005837e00c43b985490c9a196c9cb81271fce3f847f48f9d1efa2bfc33982fb0009008e06281bf020500860df8031018e09bc1724019800e29b40df80c5016e00c408f820b2bd642341af860d1eb61b6c168802d089e28443ca8fa0802306fc00e8589003208d410681f1074a052400680150742210c1ff80110c1a0082008c00714da0074008801f081a082a00fc65d065e3ce41db8f728033007400c8597003e5734839814b048a01aa00fc0070032165c380858901c61ecc01880230b5a0f3c8908029003e09f421b86e102aa02ec38a810d1df900a699f840d2959008e01885890f6606fc28285650ab61fcc90d88e7003e0b94846833d06ca055437540198df2006432287288033419c018801f003214fc3b1828505ed0066003801f0df216243d981bf0062476439485c50db600647ad923b0bc6008c13e843702aa19b438a901c804757348398015004314b401d4019837e00c42af82c7082a486c3c28b0b20e5001e0108029004615d4003801900721ecc0a080e3126605942168130804301fc00cc0230052001c00c8165007e05043d9820d0e0215d42fa80210422168c2dc4021804600a401f8141000e08348ec93130f661d940df802f0042007413e882700ae007c26285e70bd6068c07b87590b1206c4445951f0db608842198334807f00bc014802100320594071803f232a036201fc02901c6001c00c8ba308fa444c030402f8052001c071803f00b6444c017814100c3072c52c402f8042016c13e80290046001c017405b805200fc0038197042211c40b78140807f00a4071801902ca465405480290f6605040118575000e1c9c8ca81c301c60084266827d10260e640d194370fda016c23887a326c64d2c0b68109007e1f4202dc007005205948ca813101c500be1069067003d008e01780070046453c2d692790c8a199c06e40238052018402d802f0282167c2a48021000e059405395891432144432385890e02038c011919508e212f42b681cb103e13dc4dd40a7814e)))) (q (q (ReplayFast.packedGroup 6 0x52e0a580e2835700c48564187830e03c62b381eb0c86199c07841a586b2038a0c3c2e5115e06440718113019640c43b5818701c50646071819100ca274c17482ad0d0209d40c3c589030d06464bc80310282038c1ac869b01e2159c7f3418786b200c40a081550dc21e0c25988e308d246a40b7418584fa0612025c04b0a2504ae17482e503ea04aa0c2c03d099a4132078c903054205c2040c285007101ee266876b15de01eca9680f1044207f41ec8bdd209d01ee03d80810c51045631b8219045a04520b1c0b30051054e141803882670174043412b84fa2212088c31912a103ee0c285cb0e7e02d2062c455047102f622a88df007102e602b86cd012d014e3c694ca8097054c16f404387fa53d2007c04f000e003c392805300861ecc00487af05d2079c13980c3052e4d1c05e81110096144c39d830b0f92415c1908ae51286139c024c0b9007d010e027800f0e4a190428c8515009201341f6914e801f001c0078641037e2baa007c007009e14143d9800f008609ec1b2811f00ea14dc3388901009606dc2f2812b0a2e03142c480fb010e23f439787488257010c1b28007001e012c33781b70ec21cec01c82b7023e141413d80750a6e474c473833d0dd61af4027914f0256014c1468519068238cc73286150772040c0b183e904fe0f1c0c8412ba36e0012025c64524ca146438f80048087003c00387b3067a1414021828b009616240aa86eb11da239c44888c50a624724290840d0331012e00387b30a32425c28b86450e7602dc02581330256450c27c413380ae1b2c033412b8072113c039404b8dd621e44734043801e001c3d9804f01c609cc137813902760a5c28c86e102aa047c0f48f3d0c1a183c32282310e764ed2007c0070f660cf402780490086013400780e304e609bc13d81330dc205543378187091a409c7828ed51ee23cdc34b804a801f013c02481e90086001c3d9800f000a162407d8413051503ee186830f06ca0c4c08f866f1e7a1cdc47f807789ce0362007c04f009207a40268043000e003c186830f06220d9408f807500ee145460d8a2c80ef01340218049009e18ec39b8e2b1c4e38741818e38801f013c02481e90016001c007860f0c8a1cec149400f85160a34027804903d20134021800d001e002c00387b3067a141428a8c1b229e1c0438b87f3123e239c37586bd0f0a01dc1bf852704ce093c933866480ef040c2cb8039052602dc1d28617216204ac333806703c2113c0d2400985d2079c02481b4800f0504282800901f6001c071858903561ddc03b811f00ea417a03bc0090282141407d80070ac615940718589009e07a40d587790eee0cf41b285050fe6440445188e70dd61af40aa816f08aa00e414182852ad206bc03f81cf14fa144403b41af8a4232cc9438733013d042e02e810a83570cf437688e311da46a4448853700ea047c1b2816902df015c2d9809682d3119c039c4130205001e07d833d00120504027850502d20124021804d00e609cc13d8133030e1a642fb86ed11ca225c896854f247a14ec3808097229e119c28a84e50c561904003407382d2012407d833d00120504027850500e6047c14580750a6e474c47386ed0d1e1a640f4806b04fa06aa039c169009203ec19e8009009e14140b7870100e607a434787f3196d01ce322870106ca002c19e81410a0a1fcc48f889911ce244437686eb247a1dd435e806b021e1b3c22a8a3f00720a1403b807282df05a4026804f229e1394209801f020505a600481410a32145c322914f02de119c0b48102800f3b4c7b780071e0505be07d814100d61a640b7827304f6025c02b86cd285d05be0a0806b0d32013c28c864102de07a432285170c2a03ec004828d229e165c19e9147110a0a0c46c85292c9a06b6397947a82df146432285170b2e03ec09c93a72062451c0e180b481f700240a0804f0e4a05bc320863b0c8a0ba40f380a50092025428b93a70b2e09cc09b80a10a26415c07d845509ce06a601c8439128503ee0358699097e21e444c40098282013c07d80090e4a01ac34c80010c8205be28c8049068d00260b780fb028206a42c4806b0d320004320938b29a60b2428c8043035a0d9402b800b00120a8c54682670fe906b608f866b00ea0d020d4c16f01f6013c14685630aca07a40d18365062219bc10341a3812e32cc02b416f81f60504027850501c609cc035816f012e146428a85210092073447b827b0d9a015a07dc141009e141407d80e304e605bc28c85150092010c02681cd067a09ec0c386991002553a0c3c1d9021e56ac89f842082df013c320863b00021a640ec811104f6160c08786cd0919044617481e7005a04dc82b851281f7013c0a0816f051a068c07d80432426146430a86410c8a00048a7869900fa061c46c88ab00e503ee027814102de0a340d1811100021a644be807302ee0a8c4558517274e47cc07d87d08223013c32085190012002c024804d068e1f441b2913f0221068e1b08505023e01d429b91d311ce1bb4375868f0d321af40d1866f0681068e4be937d008600b4043828b006e073c02e81e908420c3c0e4416f809e14142b185650ab6162439281e902de047c145807506220c3c13f827d0a6e00e444491370fa2010c04382ff002a069c021808700c605e40e78a7d13ca15bc822866f169d05be02785650e4a) (q (ReplayFast.packedGroup 6 0x32400780e3016a2fac02583610029012e04b803f081a01bc1ea8c730b5603b42d6401581c6002c0098567005e047c2c4814101921ebc05a8beb0182010421887e1053a04242e49267002a104c9cf934a8083119c22a82b5020500be017803b846e05fc071402f846e002c00980c90ace030400780e30a9201c40178141000a0ea42c487b3010e19bc1af801500be018c02e8ddb067e3f847f385cb0c5a1cbc020803b0e9a19d40ed86a1034e128c46b403b8076073c27394fb0add01063d98a8905fe56a401c84930f921c040a895670a7100be005802f00ca09f40098071046e0324071805505b20102024c7671bb9010601c800b0ee6003c073888508aa1024a0d80d100de1ccc0a88589012d00be11b802f0016004c06480e30596015419a83310ee64302017c0130016032409980e280570d141ad80568027002c009800f0d5a48ec8c2802b0092012c071802f008207c403f404181c6002c00986ad0056003c91d91850092012c017804100ff02d42c488df0219012e35680e300960c4413e80e905d2001431e88850059012e17281e906ca0c6c31e8203023e0e6403a80390266154a024c60d0afe160c51e831f05c900be30795f305ca00bc0f440418e3a0012015c00b001e004c356858900560ba48c280e30082047c1b285830092012c03b95a902aa02ec782404b801600ac00986ad009216241748041023e0d942c180e3020e02e478240498016004c356802b05d202bc020c00b00261ab401581e905d2003c8c280e3046e0a2c18781c50cde002c00986ad005607a417480e3046e0a2c13e8039061e01d42c4800f1a7a1844306804b053e389c77d80411e12139c20d800d00923bd4a0083a68097045c2c281431d95010600580130d5a00ac0f482e901c608dc145827d00720c3c03a8589001e34f4308860d053e389c77d80871e12106c025801501f60e9c77a402b8016003c00986ad01c615240fc863d00fe0b1414582eb0056045c7808f0300823b9a03fc00b00260804002814103f2047c323863d0d5a038c1af8188808300d40934017851625b404340138026005c2c4800b01c6010403f836505da008c04487b30cce1b5c20988848113038c09a87b7234e024c06c84e70ca20c9c53f82e480ff038c2c481a300ee05540d180190dd6239c46291c900fe32cc5d8853880ff103404f407781c61ecc0a09631008e32cc216805a808f10b453e40418026005c2c4800b01c6010402387b30282199c329807704ce006409a8093054a043405e80b880ef0d9436b81350072035c03b80970a42466433885cf1202040c20391c900dd01de1b084550549011e2c4800b008e469c37083650f6d011e071800b0b12011c1b2826114fe0ba2023c01902aa099c72540418026005c2c4800b01c601043d98e1d0046045c1b280991c4d010600b80130b12002c071802306ca05543708e628027005c2c480e3023e01d400987b30cde387426c811f00ea0d04913828b06360c7c72e80771cc5004e08f80e300ea005c2c4800b001e19bc6c68e1d011210b42b58541022e14fc0098e26802f002c02086a7037e011c03f8017012a020c1b2827114fe104c0df81410d1e040c0e1870d121e1d2c2ea88fb0466552204ac0710112047a00bc01702ca23f2044c68f01c60d7c37688e7118a23b44488589001629fc29a919b2392147ca00819880ff0104023868f00e2162400580e30b2e29fc2448089023e19bc1af8e0b111a034c03f40898bca166c2e086a701c601f4041836504e21bf47f286d301461c140448263027902262df85c10cca088c02a40478082038c080804704ca0a2a023c58901c600640df8eb1022e026477740418b12002c00780e30a82011c08f835f0cde0104145810b1d62045c777404181c6002c007856b0bc6011c337853f0a82461491d85890082012e005800f230a01c42c480e3000a087c3d9870100962afc204818102a2025c0e78a7c8097087c174896d2bbd0106020827112da059414d4041957e004c10380410e32290a020c16511fa021c02081e9061e0c4c38280b4808f002c007856b0a8246142c480e3008e0d9412f82e8808f020c03e85e3021656a402386e12a661ea40a68682808f02ec08580470172073c055805a808f00641328ef28027042414e801702c9002e00980f1008e158c0058a15126216aa005c047002603c40058089012a045402540958062050404480bf008e004c078864301fa08b411d86948113011c0ad804701e204542e3404781e2004c174804712f205c2023c01301e20222009c0f101c6159c009809513a6032c09f80470165004e2b380f101c601940238013019608ac04881a502360812009c0e301e2159c4b680cb0026274c032825f010d03c6071828704b2052c0f5856701e2086a0a5c0e300620a1c209802882271a6c0c540f1806203c4089814103fe077a089c0f100160c3c189831101c60a1c19e8031028200a434d8407000211a403781130a7a29d45e880970e4200fc1ea8c728227019c2c48097262e048c67240f1806202d400580f100721a3c189833d035a5742078c0e3050e106413281128017038c14481870296061c023800b01e20b92005c187001606ac564828e830f064403281870ace22a409a4187832202cc09f414b830e052c0d581910113022407183590062050434d81211d65) (ReplayFast.packedGroup 6 0x10c4206844f0035008606c81928027052400982e903f2181439486f500aa097c010405582da05d40a285cb0bde15dc050400980a6008c00480350b5616b420680548013013c0044055801a0d840c68055054a1f841768091029101560388141031a165c0118045011a040c0068053089e006c0a48013020204cc09a842f2c7a139c06781a880470114046810300e2050401b803500a60d84347878d0f0e10340c0802300b6015403ac00f0b55016e38892b506560edc7aa4055808a0604046810300a60d8403684570886128437381cf00ea04343fe402380a6023401a800d085e097c16d8022808b01c40ac400d80e205043d9803500e6016c04d803500a60d940fb800d00e205041b08045081a015415f81e700fa020c1db83b90f1a3c92041c78d098101f61798435077a0ec419590db06c50156063844f00aa103a022c03500a60d940fb808306c2011416f807d057d026e01a805306ca020c1b080e7082644fc081804500fb113c04d405b806a020c01b805b02ee104c89f9491081a040c0a78181256a01845d8806c80b70d845a381cf0ade468402d407580c21b2c0364071806e1a643b9803500a60d8403a8001011a040c02e81570e1a0cac16a807100fa0994127843a811b104c01a407582d200d201bc075006e0d8407380ff021e050c04a8493234100de01a8361006e050c2098443020500de01a87b302821cf4206813c806b0d8401b828b006a043c0e780f702ee023424b80a72ace05043d98142814f043c24b877308aa103c0e380b509aa04f2046c035039e03dc04680ff0285023601b8035021e073c2aa80f7057a04f203ac1cf01ed00d603a81410d320d840e7881d0dda00d447188e511ce44dc89688c523fe23743a581030e021c2c8a387fd01fe01b203ac037023e0d8404687b3014e01d415e80dd09160652053c08d006a00dc14583612342559c049809501a6035ca268059174219bc6ed408d823e00d401b81cf0f66016ca93856e806f047c0538141006a03540e78037019a014c3d9856f001e559c04982bf011a1ff42cb85ab010a2d4ca4880d9a0620522046c73101b100de029836101ce1eccab3800f006e01b40468711020610240c080d9820a1d2206ac141039e1ecc07b81432ace039a053c1cf06c200d40538699103a1bb40738a20814f036407b80e70eaa1154ab387cd028605ac0154075806a047c02983612ace01d4007803680eb0d8404680a702821ecc03a806d0e22040a053c81d0e1600aa03ac7b3028601b403a9191081219c49748194811b1d2c2bd88fb08aa412c0a087b3028655bc03640378b561c04a0d84290af500d602983610926073c27380d5092e126c24a866f0aa20cfc007828b006e12f42c28117006a0a7c18b831f062215e424688d1049a193c33c81e3084a108c0468277107220ec07d87dd10de04c405386d10dda152c6b188e281f720743aa810f01ee04f43e687b50055035627381cf0926014c1b0866f067e003c1458037097a03ec2c28121012a0d0407b818d0a9a16b400087fd098e0352029c031002e0502002c00500a5002600280088297001428c4085800a02120a4c005274d050e0028a3e827f001428a413d800a06f2094c005042904760028346821f00140874109800a120a080c00507d903de002842081cb001454140e3800a07ea06dc00503a10366002897c819f001460540c9800a2642060c005039902ee002876881430014050408f800a536a03ec0052a1d01de00294d280e30014a61406b800a52e202ec0052995012e00294aa808f0014a5f403b800a4e2a017c0050a8d00ae0028b7a804f00140ec401d800a01aa00bc00503f6121a00ac09501ed004e00281e703360b92008c005164d002e0468148800b038c002811f001600bc015858900221ecc33781550dc23fa2008c01301c6001408f800b005e00ec2b3801700ba162401581011dde10b405d400b800a004c00580e3067a004416385890516047c03a8141014a005406b8129011e1fa43f788c523a623bc00e4015823e01d40a080a5011e00541078243105e20ac416889111ce240400ec6ed0eee496a00ac0750282005422a80970a4245cc44991d30fde239c09486eb01b61af406c8027007d00560738015012e00fc29092df01b6019ca708063019d005607381cf08ce29f408182b3023a0392002c413020600140a0870d0e96038c00a80190b1223e448091a911d205bc375807702a90056009800b0826040c00281410e1a00742c480c9027a038c1b280b5085a070c3518047002a012a023c01300160014209810302821c340718589016a10343a589010ce210b41b280c9018201c403e8535233204242db80470332174c01c404b831e012c07683611fd500162098004827b002c0074039830a00e203dc07b007104ce1aa80388037006c01c403d807a00e2093c3bf0071046e53a8038822b21fc01c410d899600e2085c4ef0071041e1bf803881f7209c01c40f1902600e2063c419018d02de20c80b681d3106444240e7a22600e2069ca890071032e3138038817f1cec01c40bd8e7200e2057c713007102aea2f803881470e5c01c4099a4e600e204ad1150071024e3b2803881131dac01c4087834200e203fc4370071019620c8ba680c7133401c405f898a00e202ac41909b900562c4802f0016004c08f85670f5e))) (q (ReplayFast.packedGroup 6 0x2140b380d88027001c20492830205002e005800da18a008a005c7970026015c00c91a0800f0074004800302821ecc1398143218a009a001c77300030004a68800a800300340038075002a0024006800b0006050400380db00021a64015870b0e9623ec8969145002e0044087834b0656119c04581028003005400b80b50282000c000845503ce003400480110016006c194801f09ce3f6a00dc003001a05040008455001200440058467020603acb088007003618ac00f8fef1fc63fb47a987030e1613ec0ea8b2b00c2205436386c11185007e1a5810f290e018200dc1410006000422a81c10112119c0818007014600340f380810012004400582e1020e0594382865700fe0f7c0a7801b0696027c96e806080370124b26401794d6002a00ac00d0016000c0a08007003a1a642fb8001002a040c074870d1fde1d2c05a88fb112e412c896877b0bb6005c63985a7076e3ddc31e826106a21efc08d8118802f16ac282804f0aae030200ac0150752000c0a0801d0d3200042fb800d000e31cc06881970e9623ec825912d0b4e00d43bd80a90ea221a440c88491656529c7bb83c51ffd0056021800d8006002c014866f04c2099c059400b80060504003800b0a0a003401480530226065c05a914f01120f5c0728ade801b003c005c007001a002c0018141001a007434c80070b3e03442839024801b000c003800d002a0504385801b0012005c137832f1fd601041a5810e8037521c0a04015801a001c0018141002e002408f835d0e161d2c7f59029120209ec34c88e9021e420c1398026802309ec096400d800e16ac00181410056031405a80ff1789000e0018641000e004409f804d229d000e006800302821c34039400d823e000c0a0870d0006001c2d580fd06ba1a3c0a086ed11ce231438581030812472422b400b8b5631ca001c0150006047c005863704c2099c08e400b8006047c00a800700163b5c0068265024a3faa006c1211cc9002e0058003023e038c137801500d6001c1978feb001a040c074801b0c86097c124803b1cca3e4c2cc902a80370cbc16f8f73003e054c1d58ffd031a537c289822501950036005801d0006047c071826f002a050400381f5080e047403786410b561ccca168c728017000c08f80e304de001c19784eb1fd5000e00a80e30282001c00d800d003a0d740108feb05a60b241978f731dae000c019845508ce002c7df4021846e023a00dc1410bee08dc00a868f00360cf41af835d02320084033874f0ef6242c53c802384e6025a010c23701c605043a588fb225a00d415f81270cf6042200dc68f10b900564df80a5225a1a3c0a0877d004600bc1358141003a119c08180e301860b3c0238077000e54c400e82e11fd602d41ae834b023e043c03d803c800f1c04003863902821d2c47d80150036098409480a50046008403b86668047003434c826a80430054003801b04c2058c09486390186199c0a58cdf283649e200dc66f000d0056a688007802a001c0a0801b00460174081802904de030c097800f04e6008401680b501d2119c01c801d017250c404b4021a99e49e401087268047104c003401b802a001c00d83d9025209bc0718ade8037050400a800700ba1c9c93c94cf020600a41378129009e006c233802d04e600862d686df01da1b6a00dc007002a0174014826f0252191c93b8be7299e042493c87270282007434c800101d204ac2cb8015016a09cc36f80c9013100560038701002a05040068699003601740148001004204ac00c8fe68043003434c833d10b9006e0048141001a1a641ec8407025201bc19e8532802b02943808141001a1a6413589be800f006c08f8701002a008c01b8007082e05ec393810302821d2c48088e9031e2e3c05a80ed04e623fc08c86eb08ce02e2003c70102821d2c47d912d07b60f641e488ff118e008405a802f017a02240cf80ab24ce063c05787b102f2259401280070272014201bc0230e02050408f874b11f644b400a801b016a00dc47f88c70f4e00bc0b08063082e0de41ed945d0086531c0258273027203240f44043801e506a01bc3d92a0e42342d68726804702d4011801b07f2105c1ec83db216e1c040a0811f0e9623ec89687ab28ba010c49d8063062a00bc0584023816a008c20483f300ba1c9c0e18253244a2e3c0884023816a083c3808141023e1d2c480882d11f644b400a801b082e42dc1ed83d9079200840219267017624ec01180b1005e042a01ad31f005f1d5422a801d0d322ef2011c33d048209a413d40218bca179c5a78de5033a37f200dc7010036005608f835f0029006e99b8137027604a200ac141001a1d2c34c91c0801b00dc00e400986c2014c01a807102820234081804500120d9400685ed0126110c0e7856f23ea1034032400d811a040c0388141006a014c0048365008a0d84006844f016e110c276887310ee073c42688e90ade1bb40bb868f2c4e06dc0a78701206a10340ca400d80e2050401a805300120d94022808d001a103413282590806006c89f80152bce074c04080d903d1006e009840d09c203c40a48e5d02423b2a00ad13f1476025404395e7174217bc04e802e8027124c00a4009808a0234081807102820d84004801301261e14227844306561c4403640138012023408180710282008c006803500a60d840db80130042) (q (ReplayFast.packedGroup 4 0x3c139801f218a1af40aa815d04f603cc07c80792b5205f409a818f0bce17ac2f680c3029e0094015825d00da46dc2d580ad000a0a02003c00904e615bc8628a7c80070004016800b0012180413980030a72057c00987310052016413d8007081a06640b991c92ace53ec47c88fb01260afc2ef85d10bae176c4048857116e225c01381bb07d6147c0fb80d70702524c08a4007800200b4004827b0e6219bc08f80191fb251ecab3868f00be02fc00883d9082d000e0168009218a000c034827b003e1b1435f8007081a19bc08f8019067e00342048fd90206005c02f4007828e060c2908601004606540c081730fe2001c4b985930b2a038406f801d0036438200fd0c50042228c8d488c511c6472400f8217032900b60188000800f03d4003402ba24e001a001c00720e2000a014cbb10005009e3ab80068047200c0014021a4c6001a00fc97700050076285800680371424003401986ba000a00bc44f0005005624d80028027129c001400d89ce000a004c0090005002e3d980008007000400187b300cd000e00188f923ad000e00380030eb644dc53c8c952396527404b805700de16d401f4003800e003463985f10006050400580e7007e1e5c398801300de048ca22870101dd00360058003028200c415f80930b2e003400785ab0b5a) (ReplayFast.packedGroup 1 0x1000600240058273000e001429c802900b20abc00a9566800b000401681770012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39068 : (runProg 6 (evenMask 217) (s39068,get4 s39068 0) p39068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h36 h56 h60 h64 h76 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u108 := (R u112 (R u107 (R u76 Z2275 76) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s39068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7769,(R u1 Z3 1)⟩,⟨Z927,Z4546,Z927,Z927⟩,⟨Z1397,Z5291,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6638,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z1072,Z4785,Z1072,Z1072⟩,⟨Z1552,Z5447,Z1552,Z1552⟩,⟨(R u113 Z2714 113),Z6933,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,Z3862,Z344,Z344⟩,⟨Z1164,(R Z5066 u78 78),Z1164,Z1164⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5607,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2946,(R Z7153 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R Z4160 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1254,(R Z5172 u78 78),Z1254,Z1254⟩,⟨Z2035,Z5841,Z2035,Z2035⟩,⟨(R Z3182 u64 64),Z7531,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7823 u52 52),(R u65 Z31 65)⟩,⟨Z968,Z4581,Z968,Z968⟩,⟨Z1477,Z5326,Z1477,Z1477⟩,⟨(R u113 Z2516 113),Z6728,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z4815,Z1101,Z1101⟩,⟨Z1579,Z5493,Z1579,Z1579⟩,⟨Z2759,Z6964,Z2759,Z2759⟩⟩,⟨⟨(R u16 Z364 16),Z3884,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1185,(R Z5089 u78 78),Z1185,Z1185⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5655,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨Z2992,(R Z7233 u52 52),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1302,Z5208,Z1302,Z1302⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨Z3237,Z7575,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1011 u28 28) u52 52),Z4688,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1513,Z5367,Z1513,Z1513⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3735,Z283,Z283⟩,⟨Z1118,Z4839,Z1118,Z1118⟩,⟨Z1601,Z5526,Z1601,Z1601⟩,⟨(R u56 Z2791 56),Z7002,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4009,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1205 56),(R Z5113 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z1925 109),Z5707,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u107 Z3045 107),Z7412,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4340,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1333 u28 28),Z5229,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2233 107),Z6350,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,Z7628,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1030 92),(R Z4762 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1529,Z5420,Z1529,Z1529⟩,⟨(R u113 Z2616 113),(R Z6874 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z3825,Z318,Z318⟩,⟨Z1143,Z4881,Z1143,Z1143⟩,⟨Z1623,Z5565,Z1623,Z1623⟩,⟨(R Z2837 u120 120),Z7078,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4128 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u56 Z1221 56),(R Z5137 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1979,Z5761,Z1979,Z1979⟩,⟨(R u109 Z3137 109),(R Z7456 u52 52),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4430,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6498,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3382,(R Z7668 u52 52),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7774,(R u65 Z19 65)⟩,⟨Z932,Z4557,Z932,Z932⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5301,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u49 Z2502 49),(R Z6678 u52 52),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨Z1083,Z4793,Z1083,Z1083⟩,⟨Z1567,Z5457,Z1567,Z1567⟩,⟨(R u113 Z2725 113),Z6938,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨Z1168,(R Z5073 u78 78),Z1168,Z1168⟩,⟨(R u36 Z1743 36),Z5615,(R u36 Z1743 36),(R u36 Z1743 36)⟩,⟨(R u60 Z2957 60),Z7170,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4166 u78 78),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1267,(R Z5182 u78 78),Z1267,Z1267⟩,⟨(R u112 (R u104 Z2077 104) 112),Z5978,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨(R u128 Z3188 128),Z7537,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R Z7844 u52 52),(R u1 Z36 1)⟩,⟨Z980,Z4585,Z980,Z980⟩,⟨Z1488,Z5338,Z1488,Z1488⟩,⟨(R u113 Z2521 113),Z6755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3688,Z262,Z262⟩,⟨Z1105,Z4820,Z1105,Z1105⟩,⟨Z1583,Z5509,Z1583,Z1583⟩,⟨Z2777,Z6969,Z2777,Z2777⟩⟩,⟨⟨(R Z376 u40 40),(R Z3978 u78 78),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1189,(R Z5094 u78 78),Z1189,Z1189⟩,⟨(R u107 Z1828 107),Z5662,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2996 u124 124),Z7240,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z679,Z4224,Z679,Z679⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨Z2201,Z6190,Z2201,Z2201⟩,⟨(R u128 Z3242 128),Z7597,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1017 92),Z4730,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1517,Z5376,Z1517,Z1517⟩,⟨(R u113 Z2558 113),Z6825,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨Z1125,Z4848,Z1125,Z1125⟩,⟨Z1611,Z5534,Z1611,Z1611⟩,⟨(R u56 Z2795 56),Z7007,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1209,(R Z5117 u78 78),Z1209,Z1209⟩,⟨Z1943,Z5715,Z1943,Z1943⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),Z7420,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z776 u111 111),Z4379,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1337 92),Z5236,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2240 107),Z6414,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3326,Z7640,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z4769,Z1034,Z1034⟩,⟨Z1534,Z5425,Z1534,Z1534⟩,⟨(R (R Z2676 u120 120) u124 124),Z6888,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z325,Z3829,Z325,Z325⟩,⟨Z1147,Z4888,Z1147,Z1147⟩,⟨(R u16 Z1633 16),Z5586,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7103,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4138 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1230,(R Z5142 u78 78),Z1230,Z1230⟩,⟨Z1988,Z5768,Z1988,Z1988⟩,⟨(R u109 Z3145 109),(R Z7463 u52 52),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z898,Z4466,Z898,Z898⟩,⟨(R Z1382 u28 28),Z5261,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2325 109),Z6526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,(R Z7679 u52 52),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7787 u52 52),(R u65 Z23 65)⟩,⟨Z941,Z4561,Z941,Z941⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5314,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u113 Z2508 113),Z6716,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3658,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,Z4800,Z1093,Z1093⟩,⟨(R Z1571 u78 78),Z5465,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u56 Z2736 56),Z6943,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨Z1177,(R Z5077 u78 78),Z1177,Z1177⟩,⟨Z1774,Z5630,Z1774,Z1774⟩,⟨(R u60 Z2962 60),Z7194,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z618,(R Z4183 u78 78),Z618,Z618⟩,⟨Z1279,Z5195,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6042,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3199 128),(R Z7558 u52 52),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z4624,Z985,Z985⟩,⟨Z1494,Z5344,Z1494,Z1494⟩,⟨(R u49 Z2530 49),Z6786,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z268,Z3712,Z268,Z268⟩,⟨Z1109,Z4827,Z1109,Z1109⟩,⟨Z1587,Z5514,Z1587,Z1587⟩,⟨(R Z2781 u120 120),(R Z6977 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u104 Z386 104),Z3984,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1195,(R Z5101 u78 78),Z1195,Z1195⟩,⟨(R (R (R (R u36 Z1858 36) u40 40) u44 44) u52 52),Z5670,(R (R (R (R u36 Z1858 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1858 36) u40 40) u44 44) u52 52)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7260 u52 52),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z688,Z4246,Z688,Z688⟩,⟨Z1315,Z5220,Z1315,Z1315⟩,⟨(R Z2205 u108 108),Z6298,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z3263 u111 111),Z7602,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,⟨Z1022,(R Z4753 u78 78),Z1022,Z1022⟩,⟨Z1521,Z5395,Z1521,Z1521⟩,⟨(R u49 Z2591 49),Z6848,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3771,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1133,Z4853,Z1133,Z1133⟩,⟨Z1615,Z5541,Z1615,Z1615⟩,⟨Z2813,Z7018,Z2813,Z2813⟩⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,⟨Z1213,(R Z5125 u78 78),Z1213,Z1213⟩,⟨(R Z1965 u40 40),Z5730,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u45 Z3111 45),(R Z7429 u52 52),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u16 Z791 16),Z4390,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1344 92),Z5241,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3352,Z7656,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1044,Z4773,Z1044,Z1044⟩,⟨Z1538,Z5433,Z1538,Z1538⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6897,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z332,Z3833,Z332,Z332⟩,⟨Z1154,(R Z5057 u78 78),Z1154,Z1154⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5592,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u49 Z2902 49),Z7114,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4148 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1238,(R Z5150 u78 78),Z1238,Z1238⟩,⟨(R Z2018 u40 40),Z5778,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3153,(R Z7480 u52 52),Z3153,Z3153⟩⟩,⟨⟨Z907,Z4476,Z907,Z907⟩,⟨(R u92 Z1387 92),Z5269,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2334 45),(R Z6581 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3403,Z7697,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z7792,(R u65 Z27 65)⟩,⟨Z959,Z4565,Z959,Z959⟩,⟨Z1466,Z5319,Z1466,Z1466⟩,⟨(R u113 Z2512 113),Z6723,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1097,Z4811,Z1097,Z1097⟩,⟨Z1575,Z5472,Z1575,Z1575⟩,⟨(R u56 Z2748 56),Z6959,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z356,Z3880,Z356,Z356⟩,⟨Z1181,(R Z5082 u78 78),Z1181,Z1181⟩,⟨(R Z1780 u100 100),Z5641,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2979,Z7218,Z2979,Z2979⟩⟩,⟨⟨(R u45 Z628 45),(R Z4187 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1292,Z5201,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6066,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3232 u64 64),Z7570,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4652,Z990,Z990⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u113 Z2550 113),(R Z6801 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z272,Z3718,Z272,Z272⟩,⟨Z1113,Z4832,Z1113,Z1113⟩,⟨Z1591,Z5521,Z1591,Z1591⟩,⟨Z2785,Z6983,Z2785,Z2785⟩⟩,⟨⟨(R u104 Z395 104),Z4005,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1199,(R Z5105 u78 78),Z1199,Z1199⟩,⟨Z1890,Z5687,Z1890,Z1890⟩,⟨(R u107 Z3037 107),(R Z7285 u52 52),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4252,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1325,Z5224,Z1325,Z1325⟩,⟨(R u43 Z2223 43),Z6314,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u112 Z3306 112) 128),Z7609,(R u128 (R u112 Z3306 112) 128),(R u128 (R u112 Z3306 112) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1026 92),(R Z4757 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1525,Z5402,Z1525,Z1525⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3816,Z308,Z308⟩,⟨Z1139,Z4861,Z1139,Z1139⟩,⟨Z1619,Z5549,Z1619,Z1619⟩,⟨Z2833,Z7031,Z2833,Z2833⟩⟩,⟨⟨(R Z483 u12 12),Z4048,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u56 Z1217 56),(R Z5130 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1969 u40 40),Z5737,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u45 Z3119 45),Z7436,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4418,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1348 92),Z5248,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2308 45),(R Z6473 u52 52),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,(R Z7662 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3618,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1067,Z4778,Z1067,Z1067⟩,⟨Z1544,Z5442,Z1544,Z1544⟩,⟨(R u49 Z2694 49),Z6910,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z340,Z3858,Z340,Z340⟩,⟨Z1160,(R Z5061 u78 78),Z1160,Z1160⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5600,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u113 Z2928 113),Z7141,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4152 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1249 u120 120),(R Z5165 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u104 Z2026 104),Z5822,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z3178,Z7503,Z3178,Z3178⟩⟩,⟨⟨Z922,Z4516,Z922,Z922⟩,⟨(R u92 Z1391 92),Z5276,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2338 45),Z6594,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3418,Z7703,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7771 u52 52),(R u1 Z4 1)⟩,⟨Z928,Z4548,Z928,Z928⟩,⟨Z1412,Z5292,Z1412,Z1412⟩,⟨(R u49 Z2490 49),Z6646,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3637,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1076,Z4786,Z1076,Z1076⟩,⟨Z1554,Z5453,Z1554,Z1554⟩,⟨(R u113 Z2718 113),Z6934,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z345,Z3863,Z345,Z345⟩,⟨Z1165,(R Z5067 u78 78),Z1165,Z1165⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5609,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u60 Z2947 60),(R Z7163 u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4162 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1255,(R Z5176 u78 78),Z1255,Z1255⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R Z3184 u64 64),(R Z7534 u52 52),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7824 u52 52),(R u65 Z32 65)⟩,⟨Z969,Z4582,Z969,Z969⟩,⟨Z1480,Z5328,Z1480,Z1480⟩,⟨(R u113 Z2517 113),Z6736,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3683,Z244,Z244⟩,⟨Z1102,Z4816,Z1102,Z1102⟩,⟨Z1580,Z5497,Z1580,Z1580⟩,⟨Z2768,(R Z6966 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z365,Z3885,Z365,Z365⟩,⟨Z1186,(R Z5090 u78 78),Z1186,Z1186⟩,⟨(R u43 (R u36 Z1792 36) 43),Z5656,(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R Z2993 u124 124),Z7234,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4214,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1304,Z5209,Z1304,Z1304⟩,⟨(R Z2176 u44 44),Z6118,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u128 Z3238 128),Z7576,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1014 u28 28) u52 52),Z4689,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1514,Z5371,Z1514,Z1514⟩,⟨(R u113 Z2555 113),Z6820,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3737,Z285,Z285⟩,⟨Z1119,Z4842,Z1119,Z1119⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u56 Z2792 56),(R Z7004 u52 52),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z429,Z4010,Z429,Z429⟩,⟨Z1206,(R Z5114 u78 78),Z1206,Z1206⟩,⟨(R u109 Z1930 109),Z5709,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z3047 u124 124),Z7414,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4364,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1334 92),Z5233,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2234 107),Z6354,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,Z7634,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R Z4766 u78 78),Z1031,Z1031⟩,⟨Z1530,Z5421,Z1530,Z1530⟩,⟨(R u113 Z2617 113),(R Z6875 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3826,Z320,Z320⟩,⟨Z1144,Z4882,Z1144,Z1144⟩,⟨Z1625,Z5566,Z1625,Z1625⟩,⟨(R Z2838 u120 120),Z7095,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z495,(R Z4130 u78 78),Z495,Z495⟩,⟨Z1222,(R Z5138 u78 78),Z1222,Z1222⟩,⟨(R u104 Z1981 104),Z5762,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u109 Z3139 109),Z7457,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1371,Z5257,Z1371,Z1371⟩,⟨(R u109 Z2322 109),Z6506,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,Z7669,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7777 u52 52),(R u65 Z20 65)⟩,⟨Z933,Z4558,Z933,Z933⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5302,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u49 Z2505 49),(R Z6682 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1089,Z4797,Z1089,Z1089⟩,⟨(R Z1568 u78 78),Z5458,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2726 113),Z6939,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨Z1172,(R Z5074 u78 78),Z1172,Z1172⟩,⟨(R u36 Z1744 36),Z5616,(R u36 Z1744 36),(R u36 Z1744 36)⟩,⟨(R u60 Z2958 60),Z7190,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4168 u78 78),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1270,(R Z5192 u78 78),Z1270,Z1270⟩,⟨(R u112 (R u104 Z2084 104) 112),Z5994,(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨Z3189,(R Z7541 u52 52),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R Z7846 u52 52),(R u1 Z37 1)⟩,⟨Z981,Z4586,Z981,Z981⟩,⟨Z1489,Z5339,Z1489,Z1489⟩,⟨Z2522,(R Z6759 u52 52),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨Z1106,Z4824,Z1106,Z1106⟩,⟨Z1584,Z5510,Z1584,Z1584⟩,⟨Z2778,Z6973,Z2778,Z2778⟩⟩,⟨⟨Z380,(R Z3979 u78 78),Z380,Z380⟩,⟨Z1190,(R Z5095 u78 78),Z1190,Z1190⟩,⟨(R u107 Z1830 107),Z5664,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2997,Z7246,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z682 16),Z4226,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1312,Z5214,Z1312,Z1312⟩,⟨(R (R Z2202 u108 108) u110 110),Z6198,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,⟨(R u128 Z3244 128),Z7598,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨Z2574,Z6826,Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨Z1612,Z5535,Z1612,Z1612⟩,⟨(R u56 Z2796 56),(R Z7011 u52 52),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4024,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1210 56),(R Z5119 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1961,Z5716,Z1961,Z1961⟩,⟨(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),Z7425,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 Z779 16),Z4380,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6418,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨Z3328,Z7652,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1035 92),Z4770,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1535,Z5429,Z1535,Z1535⟩,⟨(R (R Z2677 u100 100) u120 120),Z6889,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨Z1148,Z4892,Z1148,Z1148⟩,⟨(R u16 Z1639 16),Z5587,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),Z7109,(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z505,(R Z4142 u78 78),Z505,Z505⟩,⟨Z1232,(R Z5146 u78 78),Z1232,Z1232⟩,⟨(R Z1994 u110 110),Z5772,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u109 Z3147 109),Z7464,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z904,Z4468,Z904,Z904⟩,⟨(R Z1383 u28 28),Z5262,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2326 109),Z6569,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,(R Z7680 u52 52),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3473,(R Z7788 u52 52),(R u65 Z24 65)⟩,⟨Z945,Z4562,Z945,Z945⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5315,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u113 Z2509 113),Z6718,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3660,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,Z4801,Z1094,Z1094⟩,⟨Z1572,Z5466,Z1572,Z1572⟩,⟨(R u56 Z2737 56),Z6944,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1178,(R Z5078 u78 78),Z1178,Z1178⟩,⟨Z1775,Z5631,Z1775,Z1775⟩,⟨Z2965,(R Z7197 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z622 45),(R Z4184 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1281,Z5196,Z1281,Z1281⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6050,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3202,(R Z7559 u52 52),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z4644,Z986,Z986⟩,⟨Z1497,Z5345,Z1497,Z1497⟩,⟨(R u49 Z2531 49),(R Z6788 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z269,Z3713,Z269,Z269⟩,⟨Z1110,Z4828,Z1110,Z1110⟩,⟨Z1588,Z5515,Z1588,Z1588⟩,⟨(R Z2782 u120 120),Z6978,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u104 Z389 104),Z3988,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1196,(R Z5102 u78 78),Z1196,Z1196⟩,⟨(R (R (R u36 Z1861 36) u44 44) u52 52),Z5671,(R (R (R u36 Z1861 36) u44 44) u52 52),(R (R (R u36 Z1861 36) u44 44) u52 52)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7261,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z696,Z4248,Z696,Z696⟩,⟨Z1316,Z5221,Z1316,Z1316⟩,⟨(R u43 Z2216 43),Z6302,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7603,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨(R u92 Z1023 92),(R Z4754 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1522,Z5396,Z1522,Z1522⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1134,Z4857,Z1134,Z1134⟩,⟨Z1616,Z5543,Z1616,Z1616⟩,⟨Z2828,(R Z7027 u52 52),Z2828,Z2828⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨(R u56 Z1214 56),(R Z5126 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1966 u40 40),Z5731,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u45 Z3113 45),Z7430,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u16 (R Z803 u12 12) 16) u48 48),Z4392,(R (R u16 (R Z803 u12 12) 16) u48 48),(R (R u16 (R Z803 u12 12) 16) u48 48)⟩,⟨(R u92 Z1345 92),Z5245,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2301 45),Z6438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7657,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3615,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1063,Z4774,Z1063,Z1063⟩,⟨Z1539,Z5435,Z1539,Z1539⟩,⟨(R u49 Z2682 49),Z6904,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z3847,Z334,Z334⟩,⟨Z1155,(R Z5058 u78 78),Z1155,Z1155⟩,⟨(R u128 Z1660 128),Z5596,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2916,Z7115,Z2916,Z2916⟩⟩,⟨⟨(R u43 Z531 43),(R Z4149 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1239,(R Z5151 u78 78),Z1239,Z1239⟩,⟨(R Z2020 u40 40),Z5788,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z3158,(R Z7481 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4488,Z908,Z908⟩,⟨(R u92 Z1388 92),Z5270,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2335 45),(R Z6582 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3412,(R Z7700 u52 52),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7808 u52 52),(R u65 Z28 65)⟩,⟨Z960,Z4566,Z960,Z960⟩,⟨Z1467,Z5320,Z1467,Z1467⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z4812,Z1098,Z1098⟩,⟨Z1576,Z5486,Z1576,Z1576⟩,⟨(R u56 Z2749 56),Z6960,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u16 Z358 16),Z3881,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1182,(R Z5086 u78 78),Z1182,Z1182⟩,⟨(R Z1781 u100 100),Z5642,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2989,Z7223,Z2989,Z2989⟩⟩,⟨⟨(R u45 Z634 45),(R Z4188 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6074,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3234 u64 64),Z7571,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4668,Z992,Z992⟩,⟨Z1507,Z5353,Z1507,Z1507⟩,⟨(R u113 Z2551 113),Z6806,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z273,Z3719,Z273,Z273⟩,⟨Z1114,Z4836,Z1114,Z1114⟩,⟨Z1592,Z5522,Z1592,Z1592⟩,⟨(R Z2786 u120 120),(R Z6987 u52 52),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u104 Z398 104),Z4006,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1200,(R Z5107 u78 78),Z1200,Z1200⟩,⟨(R u45 Z1892 45),Z5691,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z3041 107),Z7402,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,Z4270,Z750,Z750⟩,⟨Z1326,Z5225,Z1326,Z1326⟩,⟨(R u43 Z2224 43),Z6315,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7610,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1027,(R Z4758 u78 78),Z1027,Z1027⟩,⟨Z1526,Z5407,Z1526,Z1526⟩,⟨(R u113 Z2612 113),Z6854,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,Z3817,Z309,Z309⟩,⟨Z1140,Z4862,Z1140,Z1140⟩,⟨Z1620,Z5550,Z1620,Z1620⟩,⟨(R Z2834 u120 120),Z7032,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z484,(R Z4122 u78 78),Z484,Z484⟩,⟨Z1218,(R Z5131 u78 78),Z1218,Z1218⟩,⟨(R u104 Z1970 104),Z5741,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u45 Z3121 45),Z7442,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4420,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1349 92),Z5250,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2309 45),(R Z6474 u52 52),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3376,Z7663,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z1068,Z4782,Z1068,Z1068⟩,⟨Z1547,Z5443,Z1547,Z1547⟩,⟨(R u113 Z2708 113),(R Z6912 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,Z3859,Z341,Z341⟩,⟨Z1161,(R Z5062 u78 78),Z1161,Z1161⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5601,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2934 113),(R Z7147 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4157 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R Z1251 u120 120),(R Z5166 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 Z2028 104),Z5826,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z3179 u64 64),Z7504,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z923,Z4526,Z923,Z923⟩,⟨(R u92 Z1393 92),Z5285,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2339 45),(R Z6609 u52 52),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3420,Z7708,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z7772,(R u1 Z8 1)⟩,⟨Z930,Z4550,Z930,Z930⟩,⟨(R u92 Z1440 92),Z5296,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2491 49),(R Z6673 u52 52),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3639,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1077,Z4787,Z1077,Z1077⟩,⟨Z1563,Z5454,Z1563,Z1563⟩,⟨(R u113 Z2719 113),Z6935,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z346,Z3864,Z346,Z346⟩,⟨Z1166,(R Z5071 u78 78),Z1166,Z1166⟩,⟨Z1731,Z5610,Z1731,Z1731⟩,⟨(R u60 Z2949 60),(R Z7164 u52 52),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4163 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1257,(R Z5177 u78 78),Z1257,Z1257⟩,⟨Z2041,Z5852,Z2041,Z2041⟩,⟨(R u128 Z3185 128),Z7535,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z7828,(R u65 Z34 65)⟩,⟨Z970,Z4583,Z970,Z970⟩,⟨Z1481,Z5330,Z1481,Z1481⟩,⟨(R u113 Z2518 113),Z6739,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨Z1103,Z4818,Z1103,Z1103⟩,⟨Z1581,Z5498,Z1581,Z1581⟩,⟨Z2769,Z6967,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z367 16),Z3886,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1187,(R Z5091 u78 78),Z1187,Z1187⟩,⟨(R u43 (R u36 Z1793 36) 43),Z5657,(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨(R Z2994 u124 124),Z7236,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4216,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1305,Z5210,Z1305,Z1305⟩,⟨(R Z2177 u44 44),Z6174,(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R u128 Z3239 128),Z7579,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1015 u28 28) u52 52),Z4691,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1515,Z5374,Z1515,Z1515⟩,⟨(R u113 Z2556 113),Z6821,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3739,Z286,Z286⟩,⟨Z1122,Z4843,Z1122,Z1122⟩,⟨Z1609,Z5531,Z1609,Z1609⟩,⟨(R u56 Z2793 56),Z7005,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1207,(R Z5115 u78 78),Z1207,Z1207⟩,⟨(R u109 Z1931 109),Z5710,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R Z7418 u52 52),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4370,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1335 92),Z5234,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2238 107),Z6402,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3324,(R Z7638 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1032 92),(R Z4767 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1531,Z5423,Z1531,Z1531⟩,⟨Z2626,(R Z6876 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z321,Z3827,Z321,Z321⟩,⟨Z1145,Z4883,Z1145,Z1145⟩,⟨Z1627,Z5575,Z1627,Z1627⟩,⟨(R u56 Z2844 56),Z7098,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4134 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1228,(R Z5140 u78 78),Z1228,Z1228⟩,⟨(R u104 Z1982 104),Z5766,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u109 Z3141 109),Z7458,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z883,Z4444,Z883,Z883⟩,⟨Z1372,Z5258,Z1372,Z1372⟩,⟨(R u109 Z2323 109),(R Z6514 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z7670,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7778,(R u65 Z21 65)⟩,⟨Z934,Z4559,Z934,Z934⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5312,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1090,Z4798,Z1090,Z1090⟩,⟨(R Z1569 u78 78),Z5462,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨Z2731,(R Z6941 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z350,Z3874,Z350,Z350⟩,⟨Z1175,(R Z5075 u78 78),Z1175,Z1175⟩,⟨Z1748,Z5625,Z1748,Z1748⟩,⟨(R u60 Z2959 60),Z7191,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4181 u78 78),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1275,Z5193,Z1275,Z1275⟩,⟨(R u112 (R u104 Z2090 104) 112),(R Z6010 u52 52),(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨(R u128 Z3195 128),Z7544,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z4587,Z983,Z983⟩,⟨Z1490,Z5341,Z1490,Z1490⟩,⟨(R u49 Z2528 49),Z6781,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3708,Z265,Z265⟩,⟨Z1107,Z4825,Z1107,Z1107⟩,⟨Z1585,Z5511,Z1585,Z1585⟩,⟨Z2779,Z6974,Z2779,Z2779⟩⟩,⟨⟨Z382,(R Z3980 u78 78),Z382,Z382⟩,⟨Z1193,(R Z5096 u78 78),Z1193,Z1193⟩,⟨(R Z1833 u100 100),Z5665,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R Z2998 u124 124),Z7257,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z683 16),Z4228,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1313,Z5215,Z1313,Z1313⟩,⟨(R (R Z2203 u108 108) u110 110),Z6218,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,⟨(R u128 Z3246 128),(R Z7600 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨Z2575,Z6830,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z3767,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,Z4851,Z1128,Z1128⟩,⟨Z1613,Z5536,Z1613,Z1613⟩,⟨(R u56 Z2797 56),Z7012,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,⟨(R u56 Z1211 56),(R Z5120 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1962,Z5725,Z1962,Z1962⟩,⟨Z3105,Z7426,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z780 16),Z4382,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1342,Z5239,Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z6422,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z7653,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3606,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,Z4771,Z1038,Z1038⟩,⟨Z1536,Z5430,Z1536,Z1536⟩,⟨(R (R Z2678 u100 100) u124 124),Z6892,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z329,Z3831,Z329,Z329⟩,⟨Z1151,Z4893,Z1151,Z1151⟩,⟨(R (R Z1647 u28 28) u64 64),Z5588,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),Z7110,(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4144 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1233,(R Z5147 u78 78),Z1233,Z1233⟩,⟨Z1996,Z5773,Z1996,Z1996⟩,⟨(R u109 Z3150 109),Z7470,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z905,Z4470,Z905,Z905⟩,⟨(R Z1384 u28 28),Z5266,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2327 109),Z6571,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7789 u52 52),(R u65 Z25 65)⟩,⟨Z957,Z4563,Z957,Z957⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5316,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u113 Z2510 113),Z6719,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4802,Z1095,Z1095⟩,⟨Z1573,Z5467,Z1573,Z1573⟩,⟨(R u56 Z2745 56),Z6950,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1179,(R Z5080 u78 78),Z1179,Z1179⟩,⟨(R Z1778 u100 100),Z5636,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨Z2971,Z7200,Z2971,Z2971⟩⟩,⟨⟨(R u45 Z625 45),(R Z4185 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1286,Z5198,Z1286,Z1286⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6054,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3209 u110 110),Z7567,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z4646,Z988,Z988⟩,⟨Z1498,Z5346,Z1498,Z1498⟩,⟨(R u49 Z2532 49),Z6789,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3715,Z270,Z270⟩,⟨Z1111,Z4830,Z1111,Z1111⟩,⟨Z1589,Z5519,Z1589,Z1589⟩,⟨(R Z2783 u120 120),Z6979,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z391,Z3996,Z391,Z391⟩,⟨Z1197,(R Z5103 u78 78),Z1197,Z1197⟩,⟨(R (R (R (R u36 Z1862 36) u40 40) u44 44) u52 52),Z5681,(R (R (R (R u36 Z1862 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1862 36) u40 40) u44 44) u52 52)⟩,⟨(R u43 Z3015 43),Z7263,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z724,Z4249,Z724,Z724⟩,⟨Z1317,Z5222,Z1317,Z1317⟩,⟨(R u43 Z2217 43),Z6306,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z3294 128),(R Z7607 u52 52),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1024 92),(R Z4755 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1523,Z5397,Z1523,Z1523⟩,⟨(R u113 Z2603 113),(R Z6851 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3774,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1137,Z4858,Z1137,Z1137⟩,⟨Z1617,Z5544,Z1617,Z1617⟩,⟨Z2829,(R Z7028 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1215,(R Z5127 u78 78),Z1215,Z1215⟩,⟨(R Z1967 u40 40),Z5732,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u45 Z3115 45),Z7432,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4400,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1346 92),Z5246,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2306 45),Z6442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,Z7658,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3616,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1064,Z4776,Z1064,Z1064⟩,⟨Z1540,Z5437,Z1540,Z1540⟩,⟨(R u49 Z2686 49),Z6905,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z335,Z3848,Z335,Z335⟩,⟨Z1158,(R Z5059 u78 78),Z1158,Z1158⟩,⟨(R u128 (R u92 Z1664 92) 128),Z5597,(R u128 (R u92 Z1664 92) 128),(R u128 (R u92 Z1664 92) 128)⟩,⟨(R u113 Z2921 113),(R Z7123 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4150 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1241,(R Z5155 u78 78),Z1241,Z1241⟩,⟨(R Z2021 u40 40),Z5817,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3167,Z7483,Z3167,Z3167⟩⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨(R u92 Z1389 92),Z5271,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2336 45),Z6586,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7809 u52 52),(R u65 Z29 65)⟩,⟨Z962,Z4567,Z962,Z962⟩,⟨Z1468,Z5321,Z1468,Z1468⟩,⟨(R u113 Z2514 113),(R Z6726 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,Z4813,Z1099,Z1099⟩,⟨Z1577,Z5487,Z1577,Z1577⟩,⟨(R u56 Z2750 56),Z6962,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z359,Z3882,Z359,Z359⟩,⟨Z1183,(R Z5087 u78 78),Z1183,Z1183⟩,⟨Z1782,Z5652,Z1782,Z1782⟩,⟨Z2990,Z7229,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z657 109),Z4202,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6082 u52 52),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7573 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z4670,Z995,Z995⟩,⟨Z1509,Z5362,Z1509,Z1509⟩,⟨(R u113 Z2552 113),Z6809,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3722,Z276,Z276⟩,⟨Z1115,Z4837,Z1115,Z1115⟩,⟨Z1596,Z5524,Z1596,Z1596⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),Z4007,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1201,(R Z5108 u78 78),Z1201,Z1201⟩,⟨(R u109 Z1918 109),Z5696,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z3042 107),(R Z7406 u52 52),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z761,Z4274,Z761,Z761⟩,⟨Z1327,Z5227,Z1327,Z1327⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z6330 u52 52),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z3317,(R Z7623 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R Z4760 u78 78),Z1028,Z1028⟩,⟨Z1527,Z5417,Z1527,Z1527⟩,⟨(R u113 Z2613 113),(R Z6858 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1141,Z4866,Z1141,Z1141⟩,⟨Z1621,Z5559,Z1621,Z1621⟩,⟨(R Z2835 u120 120),Z7073,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4124 u78 78),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u56 Z1219 56),(R Z5132 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u104 Z1972 104),Z5742,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u45 Z3125 45),Z7453,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1353,Z5251,Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z6478,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,Z7664,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3620,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1070,Z4783,Z1070,Z1070⟩,⟨Z1549,Z5444,Z1549,Z1549⟩,⟨(R u113 Z2712 113),Z6913,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z342,Z3860,Z342,Z342⟩,⟨Z1162,(R Z5063 u78 78),Z1162,Z1162⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5602,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2937 113),Z7149,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4158 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1252 u120 120),(R Z5170 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u104 Z2029 104),Z5827,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z3180 u64 64),(R Z7507 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z924,Z4528,Z924,Z924⟩,⟨(R u92 Z1394 92),Z5286,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6610 u52 52),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3451,(R Z7725 u52 52),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7773,(R u1 Z18 1)⟩,⟨Z931,Z4552,Z931,Z931⟩,⟨(R u92 Z1441 92),Z5297,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2495 49),(R Z6674 u52 52),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3641,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1082,Z4789,Z1082,Z1082⟩,⟨(R Z1566 u78 78),Z5456,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u113 Z2720 113),Z6937,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z3866,Z347,Z347⟩,⟨Z1167,(R Z5072 u78 78),Z1167,Z1167⟩,⟨(R u36 Z1742 36),Z5611,(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u60 Z2950 60),(R Z7165 u52 52),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4164 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1258,(R Z5181 u78 78),Z1258,Z1258⟩,⟨(R Z2048 u111 111),Z5862,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u128 Z3186 128),Z7536,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7843 u52 52),Z35⟩,⟨Z979,Z4584,Z979,Z979⟩,⟨Z1487,Z5334,Z1487,Z1487⟩,⟨(R u113 Z2519 113),(R Z6743 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3686,Z261,Z261⟩,⟨Z1104,Z4819,Z1104,Z1104⟩,⟨Z1582,Z5508,Z1582,Z1582⟩,⟨Z2770,Z6968,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z370 16),(R Z3977 u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1188,(R Z5092 u78 78),Z1188,Z1188⟩,⟨(R u107 Z1827 107),Z5661,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2995 u124 124),Z7239,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4223,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1306,Z5211,Z1306,Z1306⟩,⟨(R Z2178 u44 44),Z6182,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u128 Z3241 128),Z7584,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨Z1516,Z5375,Z1516,Z1516⟩,⟨(R u113 Z2557 113),(R Z6824 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1124,Z4847,Z1124,Z1124⟩,⟨Z1610,Z5532,Z1610,Z1610⟩,⟨(R u56 Z2794 56),Z7006,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1208 56),(R Z5116 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1939,Z5711,Z1939,Z1939⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z7419,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4378,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1336 92),Z5235,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2239 107),Z6406,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3325,Z7639,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1033 92),Z4768,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1532,Z5424,Z1532,Z1532⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6886,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,Z3828,Z323,Z323⟩,⟨Z1146,Z4887,Z1146,Z1146⟩,⟨(R u16 Z1628 16),Z5576,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R Z7102 u52 52),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4136 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1229,(R Z5141 u78 78),Z1229,Z1229⟩,⟨(R u104 Z1985 104),Z5767,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u109 Z3143 109),Z7459,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z894,Z4462,Z894,Z894⟩,⟨(R Z1381 u28 28),Z5260,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,(R Z7678 u52 52),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7779,(R u65 Z22 65)⟩,⟨Z936,Z4560,Z936,Z936⟩,⟨(R u92 Z1450 92),Z5313,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2507 113),Z6713,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨(R Z1570 u78 78),Z5463,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨Z2734,Z6942,Z2734,Z2734⟩⟩,⟨⟨Z351,Z3875,Z351,Z351⟩,⟨Z1176,(R Z5076 u78 78),Z1176,Z1176⟩,⟨Z1756,Z5626,Z1756,Z1756⟩,⟨(R u60 Z2960 60),Z7193,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z4182 u78 78),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1278,Z5194,Z1278,Z1278⟩,⟨(R (R u104 (R Z2098 u100 100) 104) u120 120),Z6034,(R (R u104 (R Z2098 u100 100) 104) u120 120),(R (R u104 (R Z2098 u100 100) 104) u120 120)⟩,⟨(R u128 Z3197 128),(R Z7557 u52 52),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z4588,Z984,Z984⟩,⟨Z1493,Z5342,Z1493,Z1493⟩,⟨(R u49 Z2529 49),Z6784,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨Z1108,Z4826,Z1108,Z1108⟩,⟨Z1586,Z5513,Z1586,Z1586⟩,⟨Z2780,Z6975,Z2780,Z2780⟩⟩,⟨⟨(R u104 Z383 104),Z3982,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1194,(R Z5100 u78 78),Z1194,Z1194⟩,⟨(R u36 Z1841 36),Z5666,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2999,Z7258,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z685 16),Z4232,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1314,Z5216,Z1314,Z1314⟩,⟨(R (R Z2204 u108 108) u110 110),Z6226,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,⟨Z3255,Z7601,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1020 92),(R Z4752 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1520,Z5391,Z1520,Z1520⟩,⟨(R u49 Z2588 49),(R Z6834 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3769,Z296,Z296⟩,⟨Z1131,Z4852,Z1131,Z1131⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨Z2807,(R Z7017 u52 52),Z2807,Z2807⟩⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,⟨Z1212,(R Z5121 u78 78),Z1212,Z1212⟩,⟨(R Z1964 u40 40),Z5726,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u45 Z3108 45),Z7427,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z785 16),Z4384,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u45 Z2299 45),(R Z6430 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z7655 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨Z1042,Z4772,Z1042,Z1042⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6896 u52 52),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z331,Z3832,Z331,Z331⟩,⟨Z1152,Z4903,Z1152,Z1152⟩,⟨(R u92 Z1656 92),Z5591,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2893,(R Z7113 u52 52),Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4146 u78 78),Z512,Z512⟩,⟨Z1235,(R Z5149 u78 78),Z1235,Z1235⟩,⟨(R Z2017 u40 40),Z5777,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u109 Z3151 109),(R Z7479 u52 52),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,Z4474,Z906,Z906⟩,⟨(R Z1385 u28 28),Z5267,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6574,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3399,Z7683,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7791,(R u65 Z26 65)⟩,⟨Z958,Z4564,Z958,Z958⟩,⟨(R (R u92 Z1461 92) u124 124),Z5317,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u113 Z2511 113),Z6722,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z4803,Z1096,Z1096⟩,⟨Z1574,Z5471,Z1574,Z1574⟩,⟨(R u56 Z2746 56),(R Z6954 u52 52),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u16 Z355 16),Z3879,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1180,(R Z5081 u78 78),Z1180,Z1180⟩,⟨(R Z1779 u100 100),Z5637,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2978,Z7215,Z2978,Z2978⟩⟩,⟨⟨(R u45 Z627 45),(R Z4186 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1287,Z5200,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6058,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3211,Z7569,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4648,Z989,Z989⟩,⟨Z1503,Z5350,Z1503,Z1503⟩,⟨(R u113 Z2549 113),Z6797,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z271,Z3716,Z271,Z271⟩,⟨Z1112,Z4831,Z1112,Z1112⟩,⟨Z1590,Z5520,Z1590,Z1590⟩,⟨(R Z2784 u120 120),Z6980,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3998,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1198,(R Z5104 u78 78),Z1198,Z1198⟩,⟨(R (R (R (R u36 Z1863 36) u40 40) u44 44) u52 52),Z5686,(R (R (R (R u36 Z1863 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1863 36) u40 40) u44 44) u52 52)⟩,⟨(R u43 Z3018 43),(R Z7284 u52 52),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z729 16),Z4251,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1324,Z5223,Z1324,Z1324⟩,⟨(R u43 Z2222 43),Z6313,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u112 Z3300 112) 128),Z7608,(R u128 (R u112 Z3300 112) 128),(R u128 (R u112 Z3300 112) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z4756 u78 78),Z1025,Z1025⟩,⟨Z1524,Z5401,Z1524,Z1524⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨Z1138,Z4860,Z1138,Z1138⟩,⟨Z1618,Z5545,Z1618,Z1618⟩,⟨Z2831,(R Z7029 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R Z481 u12 12),Z4047,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u56 Z1216 56),(R Z5128 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨(R u45 Z3117 45),Z7435,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1347 92),Z5247,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2307 45),Z6458,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3373,Z7660,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3617,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1065,Z4777,Z1065,Z1065⟩,⟨Z1541,Z5441,Z1541,Z1541⟩,⟨(R u49 Z2688 49),Z6908,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z336,Z3854,Z336,Z336⟩,⟨Z1159,(R Z5060 u78 78),Z1159,Z1159⟩,⟨(R u128 Z1666 128),Z5598,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2924 113),(R Z7140 u52 52),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4151 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1244,(R Z5156 u78 78),Z1244,Z1244⟩,⟨(R u104 Z2023 104),Z5821,(R u104 Z2023 104),(R u104 Z2023 104)⟩,⟨Z3176,Z7484,Z3176,Z3176⟩⟩,⟨⟨Z921,Z4514,Z921,Z921⟩,⟨(R u92 Z1390 92),Z5275,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2337 45),Z6590,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3417,Z7702,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3496,(R Z7810 u52 52),(R u65 Z30 65)⟩,⟨Z967,Z4568,Z967,Z967⟩,⟨Z1471,Z5325,Z1471,Z1471⟩,⟨(R u113 Z2515 113),Z6727,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1100,Z4814,Z1100,Z1100⟩,⟨Z1578,Z5492,Z1578,Z1578⟩,⟨Z2754,Z6963,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z361 16),Z3883,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1184,(R Z5088 u78 78),Z1184,Z1184⟩,⟨Z1784,Z5653,Z1784,Z1784⟩,⟨Z2991,Z7230,Z2991,Z2991⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1301,Z5207,Z1301,Z1301⟩,⟨Z2155,Z6086,Z2155,Z2155⟩,⟨(R Z3236 u64 64),Z7574,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,Z4672,Z1001,Z1001⟩,⟨Z1510,Z5363,Z1510,Z1510⟩,⟨(R u113 Z2553 113),(R Z6813 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨Z1117,Z4838,Z1117,Z1117⟩,⟨Z1600,Z5525,Z1600,Z1600⟩,⟨(R u56 Z2790 56),Z7001,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,⟨Z1204,(R Z5109 u78 78),Z1204,Z1204⟩,⟨(R u109 Z1924 109),Z5697,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u107 Z3044 107),Z7411,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z764,Z4332,Z764,Z764⟩,⟨(R Z1330 u28 28),Z5228,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2232 107),Z6334,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,(R Z7625 u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1029 92),(R Z4761 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1528,Z5419,Z1528,Z1528⟩,⟨(R u113 Z2614 113),Z6861,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,⟨Z1142,Z4867,Z1142,Z1142⟩,⟨Z1622,Z5564,Z1622,Z1622⟩,⟨(R Z2836 u120 120),(R Z7077 u52 52),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4126 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u56 Z1220 56),(R Z5136 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u104 Z1973 104),Z5752,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u109 Z3134 109),Z7454,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4428,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨(R u45 Z2311 45),Z6486,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3632,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1071,Z4784,Z1071,Z1071⟩,⟨Z1550,Z5446,Z1550,Z1550⟩,⟨(R u113 Z2713 113),Z6915,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨Z1163,(R Z5065 u78 78),Z1163,Z1163⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5606,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2942,Z7150,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R Z4159 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1253 u120 120),(R Z5171 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u104 Z2032 104),Z5837,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z3181 u64 64),Z7513,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,Z4532,Z926,Z926⟩,⟨(R u92 Z1395 92),Z5290,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6622,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3452,Z7728,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39068 ok39068)
