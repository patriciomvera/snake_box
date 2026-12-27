import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 4094042125) (lf 102261024309278) (lf 4094042125) (lf 4094042125)) (node (lf 16174948559) (lf 927853679867445324) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 6494019616045590200356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342520453) (lf 131954482479134) (lf 11342520453) (lf 11342520453)) (node (lf 35737953558553) (lf 918834384642424878) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 116009617293350) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 8560226092389193351210) (lf 7986896951) (lf 7986896951))) (node (node (lf 14295408787) (lf 918844286085726280) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 16912449600) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 1153035866970128452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1035920284480454790) (lf 112155286831128) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 900822186498523194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 8707628891700623392780) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770743847) (lf 113256140750878) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632852) (lf 1135043453861691488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 1153022670682914852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624500363) (lf 524323) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 6442975278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 140752455024682) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 1071953475719888944) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988168) (lf 1144046259834699888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670170696942895236) (lf 116562057658446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8707655911099364409352) (lf 16443613413) (lf 16443613413)) (lf 9445881521099733975230)) (node (node (lf 31338833158153) (lf 1080976068271767576) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301381) (lf 1135009369001033786) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 855760899175579660) (lf 7584194637) (lf 7584194637)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 116559507521576) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 950373879980359692) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 8781713118765142343716) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 786499) (lf 13892706439) (lf 13892706439)) (node (lf 35738356244511) (lf 1144030862041055278) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 116011630624828) (lf 16980353229) (lf 16980353229)) (node (lf 141303956054201) (lf 1153051258790969392) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1810573) (lf 116553870065688) (lf 1810573) (lf 1810573)) (node (lf 57729259986953) (lf 138554572243056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8781587002582412951560) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 97318121808009) (lf 92362064068638) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 1117004865827602496) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 138549404860440) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 9298086847040151207976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 950356289404665892) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 8707655929791062081578) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1712265) (lf 900827140340645946) (lf 1712265) (lf 1712265)) (node (lf 69823216607263) (lf 109963645616186) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 6493884492663606050824) (lf 942183) (lf 942183)) (node (lf 16980598971) (lf 1044949469739221052) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 17046683672) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 1144014369366474806) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 738667308729532428) (lf 136904835915977) (lf 136904835915977)) (lf 3244303)) (node (node (lf 128655344099490) (lf 13422362654) (lf 128655344099490) (lf 128655344099490)) (node (lf 44535523156041) (lf 7600977402648716738632) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 140747018305550) (lf 140203773485263) (lf 140203773485263)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 7315365925) (lf 112155286831134) (lf 7315365925) (lf 7315365925)) (node (lf 16174948553) (lf 1144026463994642508) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510795824) (lf 7674611236765148987428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 1335342) (lf 1138699) (lf 1138699)) (node (lf 35737953443865) (lf 1135007169977434158) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 950357389318963242) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 801737494722134064) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910023) (lf 109964249792584) (lf 1677910023) (lf 1677910023)) (node (lf 97926681115941660810297348) (lf 13422559304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 6494019600652427411464) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 8781695128555888640080) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338833174565) (lf 131948912050200) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 9371846811632964010042) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 6789194529629104635916) (lf 16040960235) (lf 16040960235)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 139646433230878) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 122604673794056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1044925280483246116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155211) (lf 13422362659) (lf 1155211) (lf 1155211)) (node (lf 855786745484361882) (lf 1080973869248479278) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 122607358148656) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 7674728336952530599984) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2080595979) (lf 116553869934616) (lf 2080595979) (lf 2080595979)) (node (lf 6912860231) (lf 138552290541646) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 1153022668803866632) (lf 16443547813) (lf 16443547813)) (lf 141304359002361)) (node (node (lf 57728186064937) (lf 1080977167783411736) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301325) (lf 9372080998813587701818) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873101) (lf 1062926485121630220) (lf 132507057873101) (lf 132507057873101)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 13086474264) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357227327522) (lf 138549740404776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777863) (lf 140751649472524) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 792724797909237798) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171593) (lf 16107044931) (lf 1171593) (lf 1171593)) (node (lf 69823350956087) (lf 102266795671606) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 127557509644348) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 140749836877880) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399830) (lf 139646432821272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933166948361) (lf 139654889193596) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 6051171644292049518604) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 128104447385737) (lf 376862) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 1080977167783411776) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 738668408241160206) (lf 62129856700463) (lf 62129856700463)) (lf 3457353))) (node (node (node (lf 7305658333200028598407) (lf 286750) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091763) (lf 524334) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 122606552842276) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 855777391849996330) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 1080971125435793466) (lf 1204243) (lf 1204243)) (node (lf 17047216310) (lf 12483035194) (lf 17047216310) (lf 17047216310)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 16846315707) (lf 1062977062656868412) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026913085091496068) (lf 927841584031383576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560226109437932765320) (lf 918834385984782390) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593)) (lf 3195157)) (node (node (lf 4094042155) (lf 786462) (lf 4094042155) (lf 4094042155)) (node (lf 62127843434569) (lf 9150503904843137646664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 8707800029585975410702) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 34637904994347) (lf 139646432968734) (lf 34637904994347) (lf 34637904994347)) (node (lf 1745107) (lf 9372081009808703979598) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 1153014974101405732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9597722763) (lf 109964249595950) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289750265880) (lf 954865381221548078) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810643) (lf 950367284923760682) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 8707691961886615994416) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 1135019269370642508) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 139651399532616) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 7674611221371986198536) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902398014) (lf 8781713156148537688168) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663433) (lf 954873077803057176) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827885064449117683724) (lf 9298077849736501100602) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 7674638245168773726220) (lf 16846282987) (lf 16846282987)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 3288719401) (lf 92363272077352) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 950349690724188172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 8707718976887310499876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13758472325) (lf 13691543628) (lf 13758472325) (lf 13758472325)) (node (lf 1126002723126591642) (lf 112156629106734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 1071979318672736304) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 8560226095687728234544) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1532059) (lf 92363272028184) (lf 1532059) (lf 1532059)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 1062924286098374664) (lf 7047274535) (lf 7047274535)) (lf 141304291885304)) (node (node (lf 101716168335525) (lf 1135023662652096536) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886822541) (lf 109957605818432) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 8707718963693170966540) (lf 139104396091597) (lf 139104396091597)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 1597464) (lf 1006706695) (lf 1006706695)) (node (lf 133603213631667) (lf 837761896110571560) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 1004399483456716814) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 1062940778772791334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14027202703) (lf 16912769148) (lf 14027202703) (lf 14027202703)) (node (lf 34638576148527) (lf 113261912113206) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089183) (lf 130856044576828) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 1153055657374416952) (lf 8523849851) (lf 8523849851))) (node (node (lf 303139) (lf 13422362648) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 9297996782744185028662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 8707502790911056789516) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211529)) (node (node (lf 8560118009301034123428) (lf 109955994992670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967695) (lf 1135023662652096576) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 8707610878401625505806) (lf 69826438094895) (lf 69826438094895)) (lf 3440975))) (node (node (node (lf 9740061028098481635332) (lf 100066497314846) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7010591510958326464662) (lf 14227767342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 1062965521542905892) (lf 5973286937) (lf 5973286937)) (node (lf 1135043461982863572) (lf 1062942977796046890) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 116559171977280) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047669808) (lf 139650460008506) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347548) (lf 1099008059235991612) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 30239724216359) (lf 900822184887795736) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1116992771199860790) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 747674507984289804) (lf 136905372803241) (lf 136905372803241)) (lf 3424537)) (node (node (lf 2885984269) (lf 17046683678) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192781) (lf 8855365006862502707272) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 738671706776043540) (lf 1974385) (lf 1974385)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 112156629106718) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 8560081973902582349860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403045515) (lf 139651063988270) (lf 10403045515) (lf 10403045515)) (node (lf 16644513960) (lf 109955995140142) (lf 16644513960) (lf 16644513960)) (node (lf 1827019) (lf 1071972721200316458) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 882802288551755824) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 1080980471888609364) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 7010555456314998652936) (lf 15906709733) (lf 15906709733)) (lf 141304358985967)) (node (node (lf 57727112241161) (lf 1135017065582231576) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 8855392020763685584954) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 1153018271025725452) (lf 15772246187) (lf 15772246187)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (node (lf 974931) (lf 950356287794053132) (lf 974931) (lf 974931)) (node (lf 9445818464107209818288) (lf 8560226089090658467876) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 43432789794823) (lf 14228414548) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389140541) (lf 116554675683374) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 122607895019576) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238745) (lf 8781695110963702595632) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 100059182383128) (lf 1269901) (lf 1269901)) (node (lf 1646665) (lf 16643981408) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8707745983091911983112) (lf 15638257863) (lf 15638257863)) (lf 3162371)) (node (node (lf 97318121824393) (lf 138546787385368) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707800064226900869260) (lf 927853678659469376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 8560226075896518934540) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 112163272884248) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 1080956277062369320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 950352989795991572) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 792726996932493354) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1450125) (lf 17046683715) (lf 1450125) (lf 1450125)) (node (lf 69823216705583) (lf 136351656640566) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348696) (lf 950373883738456132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833403) (lf 936856480001851452) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351843) (lf 786456) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 927841584031465526) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 8707529812508821061644) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195149)) (node (node (lf 8560118009301034107016) (lf 139646432821278) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125297806) (lf 138546787385408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 7674638246268285353998) (lf 132507192090831) (lf 132507192090831)) (lf 3375445))) (node (node (node (lf 9740205152083657170948) (lf 109964249595934) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9076653869361651826838) (lf 16912449582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 950352991003951142) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 8707718980185845383210) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074117) (lf 131954482479168) (lf 46730922074117) (lf 46730922074117)) (node (lf 1614019) (lf 14227767360) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 8707800055974254477374) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127005875314855) (lf 1080966172666970136) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 102261024358458) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 7010528436916257636364) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359007)) (node (node (lf 7315218445) (lf 1144014369366392862) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595533) (lf 1135017065582428232) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 8707655917696434176020) (lf 62129856913489) (lf 62129856913489)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 7315365937) (lf 1080966172666970142) (lf 7315365937) (lf 7315365937)) (node (lf 132505178579145) (lf 8855365009061525962828) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 6789167521225479897124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13490004101) (lf 138549404860446) (lf 13490004101) (lf 13490004101)) (node (lf 66524816023607) (lf 927841584031383598) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 1044957720237375526) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 8707800044979138199594) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 918844288233209928) (lf 14295408773) (lf 14295408773)) (node (lf 55531042086981) (lf 17046683712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7010510420318724866056) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975724) (lf 8707908145663846449220) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1035927981061849222) (lf 113254932676632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8855337977568157040698) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 8781415867995595816972) (lf 1925227) (lf 1925227)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 116554675683358) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307415701) (lf 9372081028500401651824) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 855774093315112996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7453250302387237781643) (lf 1335360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015911276715) (lf 131948912050222) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 950360688256548912) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 1098975073886765104) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560971784) (lf 1144052854756982908) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172895966150788) (lf 13825212494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1153018270757289992) (lf 15906676933) (lf 15906676933)) (lf 9445881521099197104318)) (node (node (lf 57728185999397) (lf 1135019264605519896) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 1144016568389992506) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 882782497342455820) (lf 68726792429645) (lf 68726792429645)) (lf 3178809))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446953) (lf 11275075624) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038938879508502) (lf 1004417075508805644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 1153051257985663012) (lf 16846332147) (lf 16846332147))) (node (node (lf 113259295359110) (lf 1597536) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823350956091) (lf 131948912312366) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 122608700391484) (lf 1810637) (lf 1810637)) (node (lf 9445854497302812360920) (lf 1062947375842558002) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14832279693) (lf 6442827800) (lf 14832279693) (lf 14832279693)) (node (lf 57729796874309) (lf 139654083887216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9002947931467330224136) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 128104984289445) (lf 11274616862) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523106831) (lf 1135019264605519936) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574823) (lf 8781713105571002810380) (lf 69826572574823) (lf 69826572574823)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 1080956277062631464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1004399484933111844) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 9002803834970951778346) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14027202697) (lf 918841538850160698) (lf 14027202697) (lf 14027202697)) (node (lf 140200551866551) (lf 112162668904506) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 630578718649188360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114816755) (lf 1062963868517138492) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348921001831055364) (lf 837769590141796376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035209) (lf 7527172402059630149686) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 7010501415318493364236) (lf 136904835915945) (lf 136904835915945)) (lf 3293455)) (node (node (lf 128654337392778) (lf 13690830878) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412365) (lf 7822338331533634011208) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 7674701296663068655630) (lf 140203773452495) (lf 140203773452495)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 7315169293) (lf 6442975262) (lf 7315169293) (lf 7315169293)) (node (lf 1080978823360118984) (lf 9371900865823608832078) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488242360368) (lf 8560054952304818077732) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739467) (lf 1597486) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023593) (lf 1144014369366392878) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 950360687853895722) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 1153019372953288752) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 1144024269602144328) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 131954818023496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 765686707470549000) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609204256988) (lf 8781713142954398154832) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 22542605918217) (lf 138546787123224) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 7600977394952135344186) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 792710504258076684) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 1135039055815114782) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117540287063797563540) (lf 936823494854443016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 1062939679261163556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13758472331) (lf 13423108168) (lf 13758472331) (lf 13758472331)) (node (lf 1126004372998078634) (lf 1117002666804314158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956932425629850) (lf 1044957720908464176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496542763149099064) (lf 8560172052492199690288) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3959676955) (lf 6442696728) (lf 3959676955) (lf 3959676955)) (node (lf 13893181639) (lf 139651802185806) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 882780298319200264) (lf 15369543845) (lf 15369543845)) (lf 141304359002353)) (node (node (lf 57727649128457) (lf 1135020364117164056) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323533) (lf 918844280247222336) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1071933684510588940) (lf 139104127639757) (lf 139104127639757)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 286744) (lf 13221798021) (lf 13221798021)) (node (lf 11289920813158002606098) (lf 139649252048936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023641) (lf 140752454778892) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 8560081975002093977638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879440521) (lf 16107724912) (lf 11879440521) (lf 11879440521)) (node (lf 35738356146207) (lf 12214337590) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 127558314950716) (lf 1040479) (lf 1040479)) (node (lf 9445854497302006923448) (lf 1153035866164822072) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960982613777399822) (lf 12214255640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 837769590544482358) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 6272532573176966791180) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 101716705222793) (lf 100059182383134) (lf 101716705222793) (lf 101716705222793)) (node (lf 100949364644900102929465358) (lf 1135020364117164096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 8707601871202370748430) (lf 69826438324303) (lf 69826438324303)) (lf 3375437))) (node (node (node (lf 1122313) (lf 1335326) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 13422362670) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 950373881590972452) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 882798990016872490) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 109962102112320) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238779568176) (lf 131953878499386) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1152998479547695112) (lf 1876163) (lf 1876163)) (node (lf 16846250171) (lf 1071984262045827132) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026913085091496068) (lf 954863182198259736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262138234951729288) (lf 9298086854736732602422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 8707601870102859120652) (lf 136904835899561) (lf 136904835899561)) (lf 3293461)) (node (node (lf 3288686605) (lf 16107044894) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192783) (lf 9298077857433082495048) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374734) (lf 8781587005880947834894) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 26941189349391) (lf 918844280247222302) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1117009263874277460) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 792723698397610020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403029131) (lf 112163272884270) (lf 10403029131) (lf 10403029131)) (node (lf 136901614297257) (lf 102261024309294) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 950373881993625642) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 8781478938181588418608) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1144026468625399884) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 113263388508236) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 8560054936911655288840) (lf 7852564549) (lf 7852564549)) (lf 14093884496544365527102)) (node (node (lf 57727649128487) (lf 109957605818392) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 927843784262795322) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 8560081960708442816524) (lf 16040943819) (lf 16040943819)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 4362477615) (lf 92365419561000) (lf 4362477615) (lf 4362477615)) (node (lf 729159) (lf 1004392886252634124) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 7674728330355460833316) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1679501) (lf 13691805772) (lf 1679501) (lf 1679501)) (node (lf 4362575931) (lf 1080976068271767598) (lf 4362575931) (lf 4362575931)) (node (lf 8389402717) (lf 140751649767472) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 8707800048277673082928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 954855485616750616) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 138552693194836) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 140746615652360) (lf 7449927719) (lf 7449927719)) (lf 141304291885296)) (node (node (lf 92919941079177) (lf 1144030862041055256) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 1080973869248479296) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 7674728317161321299980) (lf 139104127590605) (lf 139104127590605)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 10939269144) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 918826688061112360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728663) (lf 116008006680590) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 140748628918310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155209) (lf 16913031292) (lf 1155209) (lf 1155209)) (node (lf 34638576148511) (lf 116560447045686) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555800657) (lf 134154579509308) (lf 53332555800657) (lf 53332555800657)) (node (lf 8389615675) (lf 1044939574134423612) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 13690830872) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 9371783759039157452854) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 6272559594774731063308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293449)) (node (node (lf 8560081976655523119240) (lf 116553870065694) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405532717199) (lf 1144030862041055296) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 765690006005432334) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3457359))) (node (node (node (lf 9740205152082650513412) (lf 107214597963806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 786478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 1062972118612672548) (lf 8120901657) (lf 8120901657)) (node (lf 1117027414004498644) (lf 1071950177185005610) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 116561319460928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187618913452080) (lf 13422362688) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892547) (lf 738665109706276872) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347516) (lf 140753326932028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811084653856798556166) (lf 927843783054671896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 900822184887844922) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 6494019602851450667020) (lf 132506789159081) (lf 132506789159081)) (lf 3473689)) (node (node (lf 7315218469) (lf 837769590141796382) (lf 7315218469) (lf 7315218469)) (node (lf 62128917192777) (lf 9298086864632337252424) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 6494019607249497178132) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 1080976068271767582) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 9298276022413756923988) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 8707655926492527198244) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 112155286831150) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 1071979318270083114) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 936845484885508144) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 138551552344160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172896167502018) (lf 136353133035596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 7231916385199915925512) (lf 16443580645) (lf 16443580645)) (lf 141304358887615)) (node (node (lf 31339370061861) (lf 1144024264971190296) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306155323595) (lf 9298113878533520130106) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 828739301277106188) (lf 1941613) (lf 1941613)) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 11274813480) (lf 62126769446959) (lf 62126769446959)) (node (lf 778263) (lf 1004399483322499084) (lf 778263) (lf 778263)) (node (lf 9445818464106941382832) (lf 8707800041680603316260) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 43433863667727) (lf 14228676692) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1080980466318344238) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 950363987328352312) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 1153049059767681072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094669) (lf 102258474074136) (lf 10403094669) (lf 10403094669)) (node (lf 57729259987013) (lf 16912449632) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 8781532959386884407304) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 128104984289447) (lf 1135039055815114776) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132620) (lf 954875276826345536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399416012) (lf 8707800028486463782924) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 13087014936) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930791) (lf 7527172394363048755240) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1004393987374891044) (lf 2023575) (lf 2023575)) (node (lf 13724936101522781798484) (lf 7010555475006696325162) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1712269) (lf 918841538581725238) (lf 1712269) (lf 1712269)) (node (lf 69823216705567) (lf 138550679928886) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 1062965524495695952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114833147) (lf 1044942872669356092) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368227) (lf 16107044888) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 954863182198341686) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 6272631652368769122316) (lf 136905372803303) (lf 136905372803303)) (lf 3244301)) (node (node (lf 3959808043) (lf 12214255646) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125265038) (lf 139646433230912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 8707655914397899292686) (lf 140203907735783) (lf 140203907735783)) (lf 3391829))) (node (node (node (lf 11342520455) (lf 112163272884254) (lf 11342520455) (lf 11342520455)) (node (lf 9076653868811560468630) (lf 17046683694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204616) (lf 1004396186532397094) (lf 136354006204616) (lf 136354006204616)) (node (lf 8523817079) (lf 7674728333653995716650) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243006692703223812) (lf 138549404860480) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1630403) (lf 786496) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283)) (node (lf 141304224768237) (lf 9002947961154144174142) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 127004935774343) (lf 1135009369000722456) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 1080966172667019322) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 7231889365801174908940) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408159)) (node (node (lf 4094042149) (lf 102258876825630) (lf 4094042149) (lf 4094042149)) (node (lf 14027448525) (lf 9298239987019668127816) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 1062930883168141332) (lf 62129856913457) (lf 62129856913457)) (lf 3309923))))) (node (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 7315267597) (lf 1135009369000722462) (lf 7315267597) (lf 7315267597)) (node (lf 14027432137) (lf 1080976068271931468) (lf 14027432137) (lf 14027432137)) (node (lf 62129454063665) (lf 765702100633337892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13490266249) (lf 138551552344094) (lf 13490266249) (lf 13490266249)) (node (lf 31339772715033) (lf 954863182198259758) (lf 31339772715033) (lf 31339772715033)) (node (lf 679963) (lf 950356289807319082) (lf 679963) (lf 679963)) (node (lf 8523800631) (lf 8707908131370195288106) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558232961156) (lf 927851487487967304) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412128261) (lf 113263120072776) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606975708) (lf 1153051260133146692) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1384489) (lf 116553870213144) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 9150485882748046737466) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 9002776796880513089548) (lf 7449976939) (lf 7449976939)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 131948912312350) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771093) (lf 950352988990685192) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347153) (lf 882795691481989156) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 548928) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 139646432968750) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056395) (lf 1004403883784994864) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 140749300006960) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 245784) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7674674271766769500168) (lf 15906676901) (lf 15906676901)) (lf 9445881518900173848766)) (node (node (lf 57727112224777) (lf 954876376337989656) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 9298239979323086733370) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 936825693676208140) (lf 8389501005) (lf 8389501005)) (lf 3211577))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 131952670539816) (lf 16174686377) (lf 16174686377)) (node (lf 1777875) (lf 1062965519932293132) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 765703200144965670) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171597) (lf 16107044899) (lf 1171597) (lf 1171597)) (node (lf 35738356211759) (lf 138546787385390) (lf 35738356211759) (lf 35738356211759)) (node (lf 2072797) (lf 116012436029500) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812360888) (lf 140749434224690) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120956615032972) (lf 131948911902744) (lf 120956615032972) (lf 120956615032972)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959)) (lf 3293443)) (node (node (lf 101716168319113) (lf 92363272028190) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 954876376337989696) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 9003074034455920082956) (lf 69826572574799) (lf 69826572574799)) (lf 3408201))) (node (node (node (lf 11208417415) (lf 139651063988248) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 12214255662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1004403882979688484) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 1153018273038991402) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1712305) (lf 954865386523361338) (lf 1712305) (lf 1712305)) (node (lf 12819316918) (lf 113262180548666) (lf 12819316918) (lf 12819316918)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581)) (node (lf 17114816747) (lf 1071971067906097212) (lf 17114816747) (lf 17114816747))) (node (node (lf 92370051022980) (lf 900819985864507416) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262142083443769540) (lf 900819987475267638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 7231862344203410636812) (lf 128108608430249) (lf 128108608430249)) (lf 3326223)) (node (node (lf 1053944578863022218) (lf 13825064990) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 918844281589432392) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 8707718964792682594318) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 7315365901) (lf 131948912050206) (lf 7315365901) (lf 7315365901)) (node (lf 696403) (lf 1080977167783559246) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 8707628904894762926116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2885787659) (lf 107214866432046) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023577) (lf 102258876825646) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 116009885728810) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 828759092486406192) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080563219) (lf 927853686511222860) (lf 2080563219) (lf 2080563219)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 7010528434717234380808) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 1153051260938453072) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 139646432968728) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 918836585008037946) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 7010555458514021908492) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 1144046255204073502) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 950373879711924232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 1071946878650122276) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13758472331) (lf 13423370312) (lf 13758472331) (lf 13758472331)) (node (lf 1126004372998078618) (lf 1144024264971190318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 1062965522348212272) (lf 1810525) (lf 1810525)) (node (lf 141303956300021) (lf 8707746005082144538672) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269907) (lf 92362064068632) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 14227865684) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 936823494652952584) (lf 7449944167) (lf 7449944167)) (lf 141304358969585)) (node (node (lf 57728185999369) (lf 116554675683352) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629957) (lf 927851479636181056) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1098955282677465100) (lf 139104396091621) (lf 139104396091621)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 1335320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11289920815357025861650) (lf 819747495453573160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777815) (lf 950352989393338382) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 8707655927592038826022) (lf 2007157) (lf 2007157))) (node (node (lf 1450127) (lf 16644333688) (lf 1450127) (lf 1450127)) (node (lf 69823350956079) (lf 109963377180726) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 129756532932668) (lf 778271) (lf 778271)) (node (lf 9445854496202495295672) (lf 1153051259327840312) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960982613777367054) (lf 12482723864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 7379535399074901999670) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 639588116927201292) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 128105521225897) (lf 102258474074142) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929432590) (lf 1144027563506122816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324271) (lf 747675607495917582) (lf 69826438324271) (lf 69826438324271)) (lf 3391821))) (node (node (node (lf 40133852209157) (lf 548894) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015777091751) (lf 13690830894) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 1004417077119418404) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 936842186350624810) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 109964249595968) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702584) (lf 136351925076026) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 7674485120582419595272) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 140753058463804) (lf 2072701) (lf 2072701))) (node (node (lf 125355399856260) (lf 1135007169977434136) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769480) (lf 954863183003811894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 8781388846397831544844) (lf 128108474212521) (lf 128108474212521)) (lf 3375385)) (node (node (lf 7315267627) (lf 16643981342) (lf 7315267627) (lf 7315267627)) (node (lf 53331750395977) (lf 9371864833728054919240) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 8781713106670514438158) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 61026184060971) (lf 1117002666804314142) (lf 61026184060971) (lf 61026184060971)) (node (lf 1990867) (lf 1135023662652194900) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 7231916400593078714404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476770955) (lf 131954482479150) (lf 11476770955) (lf 11476770955)) (node (lf 12416630952) (lf 1135009369000722478) (lf 12416630952) (lf 12416630952)) (node (lf 2056413) (lf 1044951123436044330) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1153022671488221232) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159239) (lf 1144027565989544014) (lf 12282159239) (lf 12282159239)) (node (lf 117111478853765) (lf 116561923440716) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 6789194527430081380360) (lf 7852564517) (lf 7852564517)) (lf 14093884494345342271550)) (node (node (lf 31338833174537) (lf 1080973869248479256) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939107644646129676) (lf 8855364999165921312826) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 8707655913298387664908) (lf 16040943787) (lf 16040943787)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 1080956277062221864) (lf 7583703087) (lf 7583703087)) (node (lf 974937) (lf 950352989259120652) (lf 974937) (lf 974937)) (node (lf 9445818464107210014896) (lf 8560172045895129923620) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 1135019264605519918) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 116010422599730) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283609) (lf 8781587024572645507120) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627467) (lf 92365419511832) (lf 12550627467) (lf 12550627467)) (node (lf 15503777927) (lf 139652204838996) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 7674701293364533772296) (lf 16040927463) (lf 16040927463)) (lf 141304291852528)) (node (node (lf 128104447402149) (lf 131948912312344) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 1135017065582231616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 8707745985290935238668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 13086752792) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376418857106) (lf 927833887450071080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827015) (lf 122605076447246) (lf 1827015) (lf 1827015)) (node (lf 66528306045013) (lf 8781713119864653971494) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11879424137) (lf 17046683683) (lf 11879424137) (lf 11879424137)) (node (lf 69823216705591) (lf 12214599734) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 17181597756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 1062953972912341052) (lf 8523833459) (lf 8523833459))) (node (node (lf 352291) (lf 13825064984) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 900819985864589366) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 6493920523659648335884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326217)) (node (node (lf 8560118005452542083208) (lf 6442827806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297862) (lf 131948912312384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361574202983892762670) (lf 6789194530728616263694) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3490127))) (node (node (node (lf 79791760605869319544422404) (lf 107214866432030) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653869361651925142) (lf 16107044910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 140751649669156) (lf 14564368585) (lf 14564368585)) (node (lf 1135041812513980628) (lf 1098971775351881770) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 13087014976) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 13690830912) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675216444) (lf 140753461166140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120682653817520134) (lf 954865381221548056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 927843783054721082) (lf 13893214411) (lf 13893214411)) (node (lf 136904835670185) (lf 6789167508031340363788) (lf 136904835670185) (lf 136904835670185)) (lf 3490073)) (node (node (lf 4093992973) (lf 100059853537310) (lf 4093992973) (lf 4093992973)) (node (lf 12396716465226540220488) (lf 9371900862525073948744) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 765693304540315668) (lf 62129856946257) (lf 62129856946257)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 1135019264605519902) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632900) (lf 9372081013107238862932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 1153018272636338212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 113254932676654) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 1098994318964588586) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 1044931877553012784) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573011789929414664) (lf 139651063988320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 7674638242969750470664) (lf 15638241477) (lf 15638241477)) (lf 140204310388927)) (node (node (lf 26940786647049) (lf 927853678659469336) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 9371900854828492554298) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 8707691942095406694412) (lf 68727060930637) (lf 68727060930637)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 109962437656616) (lf 4362477609) (lf 4362477609)) (node (lf 974919) (lf 116007872462860) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 1153035864822644772) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9961593105863866925062) (lf 786467) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738356244535) (lf 1117009263874179118) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353237) (lf 1004407182856798264) (lf 16980353237) (lf 16980353237)) (node (lf 141303956185305) (lf 8781713125362212110384) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220749) (lf 4295344152) (lf 1220749) (lf 1220749)) (node (lf 40136939708425) (lf 17046683744) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8560226073697495678984) (lf 16577847527) (lf 16577847527)) (lf 3219847)) (node (node (lf 128105521160359) (lf 1144046255204073496) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 112156629106752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 1153035863212032012) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 131952334995480) (lf 13355786375) (lf 13355786375)) (node (lf 31339772698647) (lf 918826689403387944) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002143725928598) (lf 950352990869733412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250566740) (lf 7231916403891613597738) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14027202701) (lf 1135014320695902262) (lf 14027202701) (lf 14027202701)) (node (lf 34638307647519) (lf 139650191573046) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457315920) (lf 6051162634893771505672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599027) (lf 1062957271447273532) (lf 16980599027) (lf 16980599027))) (node (node (lf 1400995) (lf 16643981336) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 100062001102902) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 6493992581253686394892) (lf 132506789404873) (lf 132506789404873)) (lf 3162383)) (node (node (lf 90068884532267569981440010) (lf 12482723870) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092016033906830) (lf 1135039055815114816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 1062927584633257998) (lf 132507192058063) (lf 132507192058063)) (lf 3424597))) (node (node (node (lf 13490004103) (lf 116561319460894) (lf 13490004103) (lf 13490004103)) (node (lf 1515577) (lf 837769590141796398) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1004399485067329574) (lf 761939) (lf 761939)) (node (lf 8121147447) (lf 8560172049193664806954) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678052057092) (lf 138551552344128) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1663171) (lf 16107044928) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 6272640657369000624136) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 9003074061943710777406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 819747502366670982) (lf 1144016568389681176) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 1144016568389730362) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 7674611223571009454092) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440927)) (node (node (lf 3288637453) (lf 900822184887795742) (lf 3288637453) (lf 3288637453)) (node (lf 132505178595529) (lf 9372026963314640552008) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 140747420958740) (lf 62129856716849) (lf 62129856716849)) (lf 3178857))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093943821) (lf 1144016568389681182) (lf 4093943821) (lf 4093943821)) (node (lf 16174948557) (lf 1135019264605683788) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 7010528450110397169700) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 900812293645844612) (lf 139651063988254) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 66524279136281) (lf 100062001020974) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007691) (lf 1004399485335765034) (lf 1007691) (lf 1007691)) (node (lf 7986798647) (lf 1153051258388316202) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080579607) (lf 954873085252239432) (lf 2080579607) (lf 2080579607)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606910172) (lf 8707908152260916215888) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 26940786663461) (lf 6442975256) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 9298059835337991585850) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1153014972490792972) (lf 7449960491) (lf 7449960491)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 34637770743823) (lf 138546787385374) (lf 34637770743823) (lf 34637770743823)) (node (lf 134704470204565) (lf 116007604027400) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 936838887815741476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1207006482449645572) (lf 1597504) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 138001528610987) (lf 918844280247222318) (lf 138001528610987) (lf 138001528610987)) (node (lf 1663131) (lf 116010288382000) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 8707718983484380266544) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080595987) (lf 4295213080) (lf 2080595987) (lf 2080595987)) (node (lf 5302198343) (lf 136353267253326) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845)) (lf 9408965512754617893054)) (node (node (lf 31339370061833) (lf 113256140750872) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960662733) (lf 9372026955618059157562) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091627) (lf 1044912086343712780) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 16107577512) (lf 136350717116456) (lf 16107577512) (lf 16107577512)) (node (lf 1827033) (lf 1062972117002059788) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 6789194543922755797030) (lf 16577880243) (lf 16577880243))) (node (node (lf 11879440525) (lf 16107462768) (lf 11879440525) (lf 11879440525)) (node (lf 35738356211743) (lf 139646433230894) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 122609505796156) (lf 794719) (lf 794719)) (node (lf 9445854497302812229816) (lf 1062950674377441336) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960965571011592206) (lf 138546786975768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745221) (lf 139654620758136) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 128105521160357) (lf 92365419511838) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465414) (lf 113256140750912) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 1153051256375050252) (lf 69826572574767) (lf 69826572574767)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 13086605342) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 12482723886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 116009483075620) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028053) (lf 828755793951522858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 936845489046913160) (lf 107214866743354) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 17047216314) (lf 116560715481146) (lf 17047216314) (lf 17047216314)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349)) (node (lf 17114816699) (lf 140751447654460) (lf 17114816699) (lf 17114816699))) (node (node (lf 125355601207458) (lf 918834384642424856) (lf 125355601207458) (lf 125355601207458)) (node (lf 7969930299079227113608) (lf 9298059833138968330294) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 7674584201973245181964) (lf 136905372803301) (lf 136905372803301)) (lf 3178773)) (node (node (lf 3288686629) (lf 14227767326) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412361) (lf 8855355999663247949896) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 8560226076996030562318) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 138546787123230) (lf 26941189349415) (lf 26941189349415)) (node (lf 942163) (lf 1135020364117311566) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 8781415881189735350308) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885804043) (lf 13086752814) (lf 2885804043) (lf 2885804043)) (node (lf 66524279021593) (lf 900822184887795758) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827037) (lf 122606955495466) (lf 1827037) (lf 1827037)) (node (lf 16712130743) (lf 8560118009296671146032) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080563207) (lf 1080976073842098252) (lf 2080563207) (lf 2080563207)) (node (lf 125907840344261) (lf 138551887888456) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 7231889363602151653384) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 1153055658985029712) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31339370061863) (lf 918844280247222296) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344237589254090412032012) (lf 8855355991966666555450) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7231916387398939181068) (lf 15906726059) (lf 15906726059)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 837761893560336424) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 936823495659749384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 140748494700580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1155205) (lf 13690830883) (lf 1155205) (lf 1155205)) (node (lf 1126004372998013082) (lf 927853678659469358) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 1062972119417978928) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 1153029268558086192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 11274616856) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 131955623329876) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1044909887320457224) (lf 7047274567) (lf 7047274567)) (lf 141304224751857)) (node (node (lf 97318121824421) (lf 1080980466318344216) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 954873077803057216) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 140746884087820) (lf 132507057823949) (lf 132507057823949)) (lf 3408193))) (node (node (node (lf 1105927) (lf 548888) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 837761893963087912) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728711) (lf 1004396184921784334) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 8560118003799113007142) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1712271) (lf 16644595832) (lf 1712271) (lf 1712271)) (node (lf 69823350956063) (lf 112162400469046) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 129757338239036) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 1153052358839484472) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 524312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877828) (lf 7822257256844736544822) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 7010402336126691033100) (lf 66527500509225) (lf 66527500509225)) (lf 3178761)) (node (node (lf 128104984289417) (lf 4295344158) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644899552838074382) (lf 1080980466318344256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 7674593210272011567118) (lf 69826438291535) (lf 69826438291535)) (lf 3359055))) (node (node (node (lf 40134926082057) (lf 1597470) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642742935) (lf 13825065006) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 1044957720103157796) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982863588) (lf 1044928579018129450) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 112163272884288) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702576) (lf 138550948364346) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351)) (node (lf 68727329366077) (lf 1071986461069115452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 1144014369366392856) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 9298113876334496874550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 1153011673955860492) (lf 136905372803273) (lf 136905372803273)) (lf 3408153)) (node (node (lf 4093992997) (lf 16912449566) (lf 4093992997) (lf 4093992997)) (node (lf 62127843418185) (lf 927851480844189768) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 6272631656766815633428) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 927853678659469342) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 9298239993616737894484) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 7674638258362913259556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 138551552344110) (lf 13624254603) (lf 13624254603)) (node (lf 16644513974) (lf 1144016568389681198) (lf 16644513974) (lf 16644513974)) (node (lf 1810587) (lf 1062965521945559082) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 855780690384879664) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 116561319559252) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377247941) (lf 13690994764) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 792708305234821128) (lf 6778560549) (lf 6778560549)) (lf 115457101795695841518534718)) (node (node (lf 57728185999399) (lf 1117002666804314136) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 954865382027067450) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 9002803818478277361676) (lf 16846250155) (lf 16846250155)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 100066832859176) (lf 35737416622121) (lf 35737416622121)) (node (lf 729111) (lf 1004396184787566604) (lf 729111) (lf 729111)) (node (lf 8892402629997261095088) (lf 8707745998485074772004) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 43432789794827) (lf 13826023502) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107771) (lf 954876376337989678) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 116010825252920) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283577) (lf 8707908134668730171440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269909) (lf 376856) (lf 1269909) (lf 1269909)) (node (lf 8486430125394151096454) (lf 16107044960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375)) (lf 141304157634800)) (node (node (lf 101716705222823) (lf 136347495694360) (lf 101716705222823) (lf 101716705222823)) (node (lf 8117504253868195217548) (lf 1144024264971190336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399416036) (lf 1153029266142167052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 109964249595928) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 92365419708456) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 1071979316391034894) (lf 2023623) (lf 2023623)) (node (lf 68727329300565) (lf 6789194546121779052586) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14026907785) (lf 17046986878) (lf 14026907785) (lf 14026907785)) (node (lf 34638576082975) (lf 131953610063926) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944728738600517712) (lf 17181696060) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833451) (lf 140750239547452) (lf 8523833451) (lf 8523833451))) (node (node (lf 417827) (lf 14227767320) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 918834384642506806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 666609714691473420) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178765)) (node (node (lf 8560118009301034123400) (lf 138546786975774) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8191291231262545068174) (lf 136347495694400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 792711603769704462) (lf 140203907735787) (lf 140203907735787)) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 13086752798) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9076626847213796245654) (lf 16643981358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 140752454975524) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982748884) (lf 140748897353770) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46730922074131) (lf 131952334995520) (lf 46730922074131) (lf 46730922074131)) (node (lf 581699) (lf 13825065024) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 140753863868476) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 102261024309272) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 954865381221597242) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 765688906493804556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522841)) (node (node (lf 7315365931) (lf 100062001020958) (lf 7315365931) (lf 7315365931)) (node (lf 114912858317001) (lf 1080973869248675912) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 792714902304587796) (lf 62129856946225) (lf 62129856946225)) (lf 3162467)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 954876376337989662) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 1135039055815114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 828752495416639524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 116553870213166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 140751649718314) (lf 1728715) (lf 1728715)) (node (lf 66528306077785) (lf 1062946276330930224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10330573028832560988180) (lf 1135039060579942512) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412634141899923931268) (lf 139651667968076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8560081958509419560968) (lf 15638241445) (lf 15638241445)) (lf 9445881521099734106334)) (node (node (lf 57727649128485) (lf 112156629106712) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 1116994970223116346) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389533805) (lf 1153022669072302092) (lf 8389533805) (lf 8389533805)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 112161460944936) (lf 7583703081) (lf 7583703081)) (node (lf 581655) (lf 122604942229516) (lf 581655) (lf 581655)) (node (lf 8255348851) (lf 8707908128071660404772) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706443) (lf 1335392) (lf 13892706443) (lf 13892706443)) (node (lf 35738356244527) (lf 1135023662652096558) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 936849883133509688) (lf 1810645) (lf 1810645)) (node (lf 141303956185273) (lf 9003074054247129382960) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1810581) (lf 109955994992664) (lf 1810581) (lf 1810581)) (node (lf 57729796874311) (lf 136355548954736) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 8707800026287440527368) (lf 16040911047) (lf 16040911047)) (lf 3227907)) (node (node (lf 101716705222821) (lf 1144052852273938456) (lf 101716705222821) (lf 101716705222821)) (node (lf 8707854109071898083468) (lf 1080976068271767616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399366860) (lf 8707908114877520871436) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260741))) (node (node (node (lf 10134610055) (lf 131954482479128) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 8855355982071061905448) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1004396186398179364) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 8560081977201117233194) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1450121) (lf 107214866481210) (lf 1450121) (lf 1450121)) (node (lf 69823216672799) (lf 12482773050) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 6272523563778688778248) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 140750642249788) (lf 16980599019) (lf 16980599019))) (node (node (lf 1466531) (lf 16912449560) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 1135007169977516086) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 6789140486433576091660) (lf 132506789404841) (lf 132506789404841)) (lf 3211535)) (node (node (lf 102266058326154) (lf 524318) (lf 102266058326154) (lf 102266058326154)) (node (lf 1712209) (lf 1144046255204073536) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1071934784022216718) (lf 140203907735759) (lf 140203907735759)) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 13087014942) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737953558569) (lf 100059853537326) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1004403883113906214) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 1153029268155433002) (lf 8523800691) (lf 8523800691))) (node (node (lf 1243039678253408260) (lf 139651063988288) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1613893) (lf 16643981376) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 6494001586253917896712) (lf 1990819) (lf 1990819)) (node (lf 141304224653533) (lf 8707800059272789360708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1035927981128999074) (lf 109955995140120) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772246155) (lf 7600959380553625829434) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579047833768) (lf 8560054939110678544396) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473695)) (node (node (lf 7315267621) (lf 954865381221548062) (lf 7315267621) (lf 7315267621)) (node (lf 14027448521) (lf 9372081006510169096264) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 747687702123823140) (lf 62129722695761) (lf 62129722695761)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dee34584d10ab6140437285d70e3d3de620886690b2214027bbc65f0cca14027bac7f30f013dce1768f718ef220f43d64f6f8da21bd27b6c37f09553da623b86c69ecb11d425f842a9ec312ec186842a9ebf0a3423981209ea702542df478b80e61e2c415874e8a8715142a1845c9ea316542f34f458dce1a5c3904f17904e1fcc3ba4d458a3215e26a1c5190b7135062c7809503c934f604f84aa9a7711e422e4d378c5a091a69ac58b185534962c781e09a0b188c28c853b037615e2677c6270e6d33b629d81bb0e75017e02f845c985f1a3c23c85750d9130b604d81e28f831f9c3e04c2b873e0ecc255481b865a0db240cc2db13bd205e1978020902b11d422e48078c1e15ea366c0491e891b16362844b0d991f462c485b6826704d409980208eb320b43ac473989821c1212dc739000d092612d8a6482db054c12c8248805b14942db4003800634740ac802d09ce149469f820503da339c7b08d10805b000c68e815902da34fc102802c8f47165c255416d82b205b40164797902a20b43ff432385f20ec4191416d800634740ac81eb1a22163c0b681e28f2b056478b478f875a0e74255477790561e5a3b5c1210e9b1d343bb470b894a0eea0b5c1590a3e05aa381c703092a1c2a3a4c5250e8f05640b5474385f20c8a3a0c5350af51cf6403881882cb056402181648e7701840c046ef8a52059e0ac81668b0720ac3c543bf8a6a1acc2bc436f8e821e3a0b6c0031a3a0564005809502da339c29282051a7d0d1e2c5858d0955097608a827884a70564294864502da00341294003800606bc12e4169835e05641a3816909ca139c1df43478012002c0c084ef03c509760ac81671ea605920eec58f03c5000e69681dd1a22000c6a1825d0006350c294830b82b2002c0b6425d82b214a40f1858f04b9097e0ac816c84bb05b469f8043041a339a0eec0031a86056429481f5005b339c021816c800b1e5c41587a2800734140ac80031a5a001469e81c30a3e05a40218f650c46091a002cf511a4a34b40a98531032e001437686ef1a7e351429286270b6e160c2c4858f1a82344411280cd19da023c0aa878d0e7a1e5415b81dc800b3d4469281970a621a842838f5f19de0dbc2aa83391ed21974409873b0f163d4469286a10a0e3d7c67781970a620dbc2aa83391ed2197440d87470ed620643a187bf102e1d043ad855104be097412d864d185e30ac00285d51a6e0bd401a834706760c2c22187e30e921f44420802d0b4234fa2eac2f9009614ac18f402d900a1fdc2f885310a0e054c61785250b72160c2c4858f09c635046888d3b0c7e055438885d506e60f22002cf5f19de0e0c0028d3705ea00d4185400587063d44692825b1a6a3d7c6778c2d05f2012c2958321097610b423b8f6d1a7e0ec4673802d000a03f27b6c5f10be635146a0871b0e693da620c841b1a6e164e17c804b0a560c821b7cf511a4a1a842838f5f19de05643ff873d102a0dbc32e4005800a029a001cf5f19de0564001836f88360dba001cd0502b2000c1b7cd370096164a001cf69038634f42988f511a4a1a84283818502a63d7c67780351eda17c42a887fd0ffe1cec39e878b0ed20dbc00180fc9edb3d7c67780351ed2070c69e85311ea23494350818502a63dbc39d878b1ed93dbe17a85070f721ff4409830b0aa219741c1859d0dda3dc27b4cf5f19de3d446928d0d1a6e0bd4289803508363d9c69e86a10a62065c7b4865d0dda3dbc3c5873b0f721ff41858551070617c42ce8f718b7634fa7b7cd25032e054c7b6c36f00ae03346764f6b8e8e1daa7b4c1970a62205439e87ff0aa217c41234f6782b2147c0b34f6599ce083469f4f638b1e16e27afc159008e3d7c69f852502d91e663c6882d0f313d7e7af813d19cd3d8604a81e29ebf083469643bf830200440f143b9877e124c1dc4f5d85f20c8c01084c306f20eea7adcf4102893d6623a8f57897e10b27aac75b0f7b20743de4f51837e05647a881671ea7010c673800b02b2139c2928d3f03c607e46884f51837e34660ac81649a1b0564025852b02d1340e2cc80a103c916fe2ca81e28b7716ec27385be82ab055402b822302e533fe41e877899fb14d4796422182be04b40988254842f014c29881728423084467e8d09042e3432108c2211a06084467f42218442083c68c4f4f814212aa7a6c9e113da152c4f54d3b9e9a08946a083431a753d3668883431a1d1606315857f8b0213942bf4f39899e3ce27a5c5950bd13d261588f478dd61ba4280436f8a6205d21b4c36f08920da27a2c2f9084e149c1914f4382b2164e295816c8b23164c2c884aa9e8304b409780209e7f1fac2acc8330fb5155e2ac84df0aad3cf641987ea8fab0df41ee474b8e961f5221dc44108761c4279dc4cf06560dd41fb83d69e730cac1ed4f378dc21c2279ac375076917b667f8d15032e347a2f5c5ed09de17aa799c779107a1db2798c7111e5f1e043f988448557077c0f181310b2e166425542a9855612a415445878a5a161c2e94f2d8a3615da795c5ab0b661402794c2f507e60fc41834f27919e23342804f2588e60a1c3534f23858e3c6a790c5f90bea3ba278fc4c708c212bc26c4f1d92ba2bfc1408ad89e3704440a44f1988da1352049c093012e12aa78bc04702d93c5607882529e273c4c017802919c93c4e6b2802519e9) (ReplayFast.packedGroup 6 0x20b43b44785905a1e12221c82308851fde41188208f9b20cc3e6448d907a12323d3c83d0f4d1eae3d588088fcf1eac40147d78f561f5a3e1c7ab0f851d8e3f387628ea71f9c3a944e39056138a12dc82b04b51f9641588048ebb20ac3ae44e38fee138a3f1c7fb09c51cfe3fc84e2891b1f9424644438fc6110a003c73f000d410633d8ff78db204ac7fb417582a605d226ac4c709a940fe0888149899a0522802c46d09af131c26b4fcb88ea12ec7e5471589961c52792c67d1e493c8e2668f22901f12f44074f6588223d92616c15d185930be1498c2e8e77056c39d4f5382ba3d4a67bc5411e951f5626787d486370be418d432185f20c82325c4150c9503ce20b80f28307056c0c141df82ba077a0c0c15b030105fe0ad817e82fb056c0be4431882210c2215c411085510be208842e87030bf41c0431d85f20c7218fc2f9063d0f5e26783d6866f0bec19b41e182ba07820f2c15d03c9078e0ae81e287b3133c1ec43d5899e0f521edc4cf07b50f7626783dc8e4f1344393471f89a21c7a391c4d10e45000e0018cf684ab057c12a4f1582be3c52390c4d10e411c9626887249fbb1b6c8024d4182ba3502676c15b19d9340e0ae8d028d8f1b1c362900b0d123f7281ec4790ade1b2281dc32b07fe0db281cc01302093c66085846d098e04847ec8f18a06f11b43b58f1ea06b0dd41dd476b8ed61fd280cc4790e5e15bc36150078dfa0ee27d8c40506cd20960858266901f104433590068fe719ac3318fb086a7153c1a947c98b4e1a423e2c0a900411dd638686d10e661bd42b7864d0d911dce0b88e5288531f141a74353882201bc239828f104a110421e81210ee61dd440787f30f92209c1a986ab05fe19342144f1788e60a3c037854f2031136626384d8904b1044239828f0a9e3c5c354843f104a209c40787f30f921dd41a9811b05fe03d42154f1788e60a3c037854f02423c5c3545033899a041c0a4503181ea3f32817c7ad05dd40b636f86dd0a011f1e41187c6a0573f6408d50278b5a409a814c4710241406680c8120a04f169c280483b907a132c41d8710a04b1b6426582d50d0a1c427d4cfa9204710dc21a8f30a043105c22e4fc38c0e0f1c2cd8fc2a03f13442ef871f0e461a5c172501d8cfa1aa280dc0b10041107e206841e9fdb13347f6501988821aa21aac32706a9405e07a842d88ee10b280ac72920271a2c3634fff86020d3a7a2c4d10e523d123bcc2cf0cf60a2c266810708e63ffc3bc4745800e1f9c3a24f8f899a3e3a2dfc15d0b7d4046083811e9e37133416f8f1aa01f13447a247cf899a0b7478d41dd907a1f3a091c15d03b9046e0918437023510b6208842c9f9710447e54f6188223d82406c80f1019403626085b10e01402e346855b0d8540262b385ad0c69401e1898428a00b1344394868b0e41400e11b82cd05e110b6333842c9c971eb417845ed9c9606b42f650018e5e3e627ffc83d0f5a207c3b682f10d5206ac0904ffd87fa3ce27fdc5b109821c227b9c4cd1ee53dc6160810705da3dc43ed4ff99f0e1eba7fbc2db1e63132c798427388e609ca7c6c4cb1f193fd61ba84aa9fe70dc42554fe5898e12cc3688fe48ef31de441d814909161c42139c11f1e2e1a9a138c27108b609ca7c0c1071f013cc679881489fe3125424b82ac9fdf103432984209e8b0b8c7a24fed82923dc41784f5988223d623d4c8330f511e7641e879c9fd70c9c3f0c83d0fc2110a348c6910d2a14027d0cfa305e13d5e2088f568f6f122c7c947b58f6e1ed23f8c7f1056a3e827f4c8430fa7203c3e94fe7898602cc2d8840707753f963888f9d09b13ebe26582e11f5d135623483f309a93f8e20a84aa9fc314ec2bd4fdf88020f6a7eec5670a023f6e2d386df0e0110b625e842c9f731eb43d9883d0fe61de43f88fb902913e3e7c781070fea05243c1c7b70f051e7e411879e9fb31fb43b8c8230ee13f5e34686890a013df641e8f7c9fab13147ea4f739ee605227d0cfa105d920c641988310ded3f5637087049fa71eb43d9883d0fe61de43f88149090613627d5c4c70256135c3f4883d020e0b5c7d54fad9f5a1de21e8c3d10bd11b9637286e30a011e063c08fa105dd3f461148ea09f9f104425d842c9f9b10442164fcb861a10a27e4c0b309860fec1ba83b69f8f12cc26387ad0fd220bc17784db0c061bda7e2c5190b6d3f0e1b883bc9f8310442144fbf8fe61fc27dec5890c1e350a799cf33023d3eee08387da9ef7159c7bd48078a6a14644034fb9886e13627d9c23b05e11996396868b09a2197c33286db1f653ede36982b50de93ed626287069f671c7c7d8c5d70bb614027d7c5c70e253ea62658fa89f5b20f43f44f7d89963df27d5c77902913ea626c87e9107a3df63bc883b1ef93e0e2658f829f03119c2068f809f4f3c7c7d2c2ed1f471fc47d0c7f30f653e7e23c856f0d953e763f48f9b907a20ea7ccc4c10b621c1a7cbc4cb0d0a0b243884f958fd23c7a7c9c4cb0d0a0b7c3884f918ade18ea7c7c46d09b13e36388883b107a1eb41764f8b859e13347c1c4b31ede3e0c418843510661fac26c4f899e7a1bd27c3c83310611f6e26682c1025605223e2c7db10661f123eec8230fb93e16206846108423cfc78f4f8389961b447b78711106220cc41f4f818842047c7bfc7db10661dba7bec14908821c4279ecf3d1061)) (q (ReplayFast.packedGroup 6 0x40cc0a684850252049c028844301fa0bdc12d5117896612c458e50318fee1dc48184f6188ea3f2c7b0864d01ea445a8bdc80d0c1145e62cf85a11639449e89387eaa2ef11cc08f503188e63c94818811ea22f19f488b51758a4219ba8b9c4090ae60db28b8c37d004145be23a8f60a2db16341c0516b88ea0db28b4c4ef0aed0106020804508551fce36d87c90fe5459e097812d010201ec01051658086448a8b1c6d30de9458623684d8a1f71b6441d503fa1f640fa060c33301820f5a8afc9e307c627928aec4f70ce544fe042913ea2b73eb480251598d0a3f923e2c0af0f89455e2a9807322ab1d4c400515387c645461b98162a29f1934139514d8216041c4ed4feb89923faa8a5c59d0da61bda8a4c06b06cd451e27b85b8a28b02ec53b5109a212053a799c1111e6640fa8a1c54b12b545062d286f6a27f15cc2048368a27b194c5965137a26e44fc89e8e59040e35ca89fc1e703fa07ec6bb513d83de07c46c55137a26e384c6ae81f51c0144de89b8d5b0402381289dc1e703fe07ec738513983de07cc74f513783d607a46b04e639d46365c0fa8e62a073002481c5135808e44ce294825ea263002c00b81049f0312bc7c0512f820e3ccc819512d80921d0a4b9c5c512e544ae24084d88a6f14e429b845ca25312bc21051278f9a0e4a892c1ef03f6399241dc83b09ad448e292825ea243042c08f511f8602107a88ec4730fee1dc43548441023d446e00581e2a233120c2408f30a22f042c1395115858e044440e82eca1d304c48744f65862a040c7b2483b90761fa2889c6530d4d444623c856f06c9443e20380e6a1f30b842e390f9206544367c3877aa217163c0165109a11a0f2a883c09503c544163db87e8a2070fe41ec510185fa12aa87fc4af09ad43f62ef83d4a1f73eb478f50f99e5e1c5287bc6e50e3d43d62cc80a103c543ce09582db0db23ea2878c04304bd43be33d86a6a1db139c0f1456d8aca15b428050eb8a42162428040ad801602b2874c6e7055902b626180ad1eb5439e2ba86caa1cb04940a250e3898612aa84dc12b213534d61bb84c3076e0ed409c8d34a1c31d1c0048180a1bf15c436250dd8bc6178428050db8a460c7a829c11120a51236369848ca1b313c433750d78a4e0c6a86ac3790779434e7df84d8a1a3190c33750cf8dce1c9a866d09902893cb629c8f2ca1970cac1ea504989763f3c215864d05fe41223e4c5ad0f9143261b9848ca16b101c85a50c78b62101c31e50c5808a0c72861c4a7077543062938320a17f0c9c7e950bd895e11841f6830120b942ee0608020a173012419050b7898602cc7e483750642148c1dd46c78e5e1b1a85ac0b3077542ce03081829e6b0fe479a47a585c61c9a3b4c7690f4942c6396868b0d9542be39486db215b1a2c38f464b84a2192a2b5c56b0a0142ae2b98409048a0da40ec8049215314ac3a150a78fa61fba852c3e31fa5428e169812b207d42862e283cb02c610fc2448146a13f16242dc509d894a1c2284dc2db20654266022831ea0f30dc41c64f7f9efe10821abc4710c9a10c417f835720f20d4284bc4a5077942560bc86990a8d424e23a866906263f02848c1310dc24222829c12b20a5423e3738720a11b1f4c3bf508ba05a12aa844c7070e0a12ac290858d0b71421e22086a6a10b0ddc280508183ba3e6c84050839e560ddc1da5081878e121c3874f1b8916132a3dbccff1f361edc78d507f86f617641ea507d8dce12aa838c0ad20e141ee04d85bea0f310fc3508120a0ef1b6483ac67b099540c6326903087a716441e98380a03b0a1c80e507386560f5a805d00b205a1c12838c379076d41be33d8fe4a0db0c9c1e4473f8aa21cfc3ff506b8a4216da416c115105941a642290679eea0532803cfcb061a401a832c4af0ca63c7c79fcf3f0839418e04290629f3b3e7426c506388f215d481d5061883e15643f584d8a0bf0f2c7f48712a0bb107c2ac87eb09ad10a625a83010852107a3a5c74b1021416e33d90598da2132a82bc46d04954156293831e8cef0dd41ea46718cee13a433850538db20b4c798505186e60f22827c4d71e7e1082826c5910bd1412e3a287e29eff3dfc08e425d82ee0972824d0490d4540263fb9009208e0bfc32684308ecf1cdc807425b84b61d9a7a1c04b1e8541163b89044a09310f41a750478a961aaa822c7ed0495410e67f87e9049540263e387f70a960d3c21e86a89fbf1b6c38f47f38fe61c7a7e9c373078d3f0e024831e9f730dd41eb4fab873612aa7c2c6d11f5d3dee34786c89ef30cac1b24f19850a3c627aec03b007e10aa02ec05d08b9349618b8fc0907b011c2174833861a3f2c1dc864d0b361bc2416c11300411dd63768774905713247e1482380923d72410c6611ef120762638fd29013131c7dc42ab82ba0aaa402c46d1f55200e3968f7a8ff712bc7c247f9899e3f7a38bc72f20111c460ad8d2489bb057469242178332085a0a5c4cd0295092e26384dc82af055c125424d82ae09320b9c15302e50c1e17a830686130bd418443c989920f22210c40d08411076206841c89b7131c26d44cb89961c420a7c4cd029d051e2668146829b13340a6471389961c4a387c4cb0e1d0f3e2658716879b13241e743cb89920f321e3c4c9078d058e26483ca82a305440b14007903a001a39fc82d0e7d1eee41687ba8ed3) (ReplayFast.packedGroup 6 0x496e239828d0d51496670d91391cc1495e33e867b16c14956580865315f1494e17d841308b93aee2d086089d473a8c75d86211d813a8e31586251d6d365e6cb841b1aa927e674c8e1504123ab2442ce991d46106c6fb4873865e01a2355c2cf0586277203cc2c113f101de1b683670a3a1d0a000c077000201e2352c6a5086a1aaa246c12b091921c643888730041220e441888500414576273915ca0e70ffc839511f896a447a4fcc2bd058627e28f6c15b23d9452e25c914a8853118c214504788d2411a16ac2c905a947ee17091fa97e32f845f84be587d62f921dfc51b077d413e257904ea273079c89c506588c2419280ec473203942d626190b4995f149c65752518da23e5a8c8c03d232141c604d81de8c93130c83846478c8e13dc27885e90c921c9a82ec461095e4172407c475101d493e36c82c320e9493636882cf1f51492e3c0814aa2e30f6c1ec833322e12056208881487a70f9c19383c6813b104425f84ab013a0f4a922c3731805490e15a914a923f0be417d84f309d611d49214911a48a24442d0891ea4930be417e84c30166101c1db524788ee4462922c5a50b3e243a920c4c32481490e1b28367010a15e2920c2f905fa02cc1de523f899e48ba784cf071d6217dc7844f2789d613f427c84f31e4d48f620283b6a477179c1ee51a783821d1a8d2d1a7234948e616d9237899648d62208148a46705848ca820923450a9615284aaa4631b84383522f898a0bf4209890d82621b842554905921a0f8c1f68904921b24341f38902a45b12c41f18373224e43fa915c40124530bf417d90fca2230be417d9110a447070c90b5221897e10aa8ffc477085545de1469176a39b02fc1be83d69ef31cb48564cb1a39a16d42c5871e87fb0ff47bc4caf884e0c8237cc6671fa915ae2b1856a8de71bcc24086f898c7167c3044c518902122c7c740918122321c658822918a1317e6318caf191e07ec62f4caf83d2488a631cca918c607bc6434c73a44231cc0fd8209195d31ce631820318e50c8e0228523064543861d185d4994332840f78cd6988f14ec0d7851f21c130ce8ff8c3f18660824623522782be05741584217812a048a0a9c153042d489640e82f0a447079c6345221999e32a40ff8c68a43f12c4879521d80861d2290dc4e70e8d480e9018150a43302540ef52178a3e010c3a352158a7605fa909d213187630fc0fd8c32a427484c631820118d1484e0fe82071951484629d826d02fd483e0959032a41b15c4399520b87ce470a904c51f0392481e01e8746a3ff47fc1058207199d48163c3875300e1480e3a98786a40313bc2dc51ff98d208346394d458c4e091a652c4d10c4e1cca63fc3730da246f263ec61f1a892df65be8a1098cb0b6c5a54c5b98b63294631818918f9316e6328c5b033631fa632c18f030e31928fec54102fd0186030817ca3f70b3c16f8a7e8b0f0f142c351f980b6060262bc05b02f902460488c569957016c641c53b030131be6558c6f18b6067c6414c6f8326061c6374cab98c632ac0c68c7ca3ef014403951f58b06476a829c68520a547ce19c840aa3e312cc87951ef859e0b2416189f2a3db060400a8500a3d71b447d451e9895e43ca16ac2df05aa27ea8f3c2e704e9479602991d896fb0b4c5be51e38372478602d91df8a82060264dc05302e9315e64d821318ad477626784d10bd531ee2fd8c4f8a5a154a048c4cf042a086c10f8c7b189e018404880c2a3b7015c11691d98a6605ca87fc46121fd1cee0b985530fce1e4a131c5410e750986131844104c13d5601883071eaa029a8ebc06700c20f5a8eac58f18590f462c485410c260f428e9c07323a31f0c3aa51cf8ba21c4a601c32707ce0f225f8cbf117ce0f9c6014be187e22f825f2c3e507d22f925f0c3eb07e62f825f8c3e307da2fc28e6c5890b69472e23b84bd0cce3f028e4c5dd06620f528e3c4bb06ea0fe42d783170769422e260908a86bf0d7c28e803f0641471628c85210d85470e234824aa10311a419383e70ba2092c84087e8a38325fc7e58980a37f10cc21f84d71f5a05228dec3eb0b8a46ec3878435087a135c85383c6a377210c42287d31f7e0f1c21984d6a373362c709820b1d3d05b6320816ca36f00fc28e835f063d46d62c785250b7145ee235917b049546ce40687eea2f745ec3f751b18a46149c38151af86862f9a8d6d1ad1d4a38741038d98a35b46b471781fd1b5d46b60fd82011add46ae8d58e291b4e07f474e51aba356364c0fd8d68a357081c1008e18a35313042d98706a337466c7088d87040e39da8cdd19b03ea07bc6b7519ba33638ba8d3d1a71c4e07c46d251a783ea07bc6b351a59cda35f41038e08a32b46948ca8d7703e635828cac1f9232946966d48e2b03e239c28d1d1a303ea081c70651a39b0207bc6b551a183f23b8a8cfc0c701ba0f5a7dac6db1f6946761f983ed121d413e230904ea33736bc8ccc1f11ced465e0ed8e76a32b082c70251938b2a07828c8c1c11a31463e2928794a31b14940b350b38a8242ca3f9c7f30e0d462e0b1847f09ad1c8e07a916e8dcb1c8c39286950dc9462625884d6a30f12c41f884d6a30b011c2185183808e012c215518189e613e42f4517f89ce17a28bec2f712c1446625f8fc0a20b02ec0a64485861a44fa17bc1110cfa11ac16f911904b7441426c40fd804e))) (q (q (ReplayFast.packedGroup 6 0x1f41b35337861a45bc32487a0a66b12dc7db533392be4cc6146912ea65f0a347b8532d81762c4a995cfa3264d4b5609984aa8f433d9496a926284cb19f408882650f423efc7ba932a99df33bc40f882719fe3efc995cf232653120c26c50d1894a125486883170a420ed2993c4b309b1186e807861b0e6d2a2616582c715111d2e305874b07954c960e6857ea6470b2c11d8feca10f10dc8434c638482318a990c2cb15290bce12182f2a5e30b3c978531f92be3eec577531d85064c6e146894aa6330a0c146896ca59f416c967505187c6414298bc5df26214c5616082c71591319616f8c64a6270c045794b6d86022db230dc7310c364c4634b82e3219d4c3e291831aa61b1314982530b964602ec53953099ea60aba175c23d05d5407e395901ea60f1b6c39582e50e4101de19583ff00ed4c160988144a28312e415c9140a60712e47db530186de1d6a97fc2411d754bf632686a292930b3c4a445998dce4a1c15783818b320e0297dcf470955416e167905a92930b2c4a452f9a0b60b8449e52f78b2a37547a981e3082244c40a252f58ca629c240bc2fb102d4bce165823305e14a1615c9284a5e30b2c53d52ef850e2b2a975d2eb16054bb62cd8390a5d73794971c2e114d13e4e33d8f92a553152c579525f8eb21d423d8c7b105e12a5e16782cb152d3d7e7af920ea4b71a5c38f4aa585ae2a9289ec5c9153d3dce7a78ade9ebf0b5c54f4f4f9d2a483a77ec1e71c5d3bee15b8ade9d2b2b7c749c2d714d137567a782aa99df19f414186a6997714642bb4ac3851a1fdc3b8879f203a3c948bb8f5f04ca099c32080eb1975298e5318ac3048628ca531c2370476298a65dc24d0f32054a651c49525b52b1e11e82f28f5f12e415c87ae950f0b3c5634831815202bc416411f894e051204bc959012e4aa434d829725c62bec56a811f1062131437384d1058e19f4083813114e62a1c8bb80f5028a036405480c5197608cc6518e951baa0aac38d8e5704523a4a418ca7316762bec34d8830950f0b1c3b6877119fe1e743d8814d04ce08641784831857216941198ec91d8e33bc74647af85da3dcc3d7848b0b4a20c208fc8bd15f62cf408f92ed16751fce78a82b08f971b84262872b0fe63f523bcc2cb058e2a1a04bc95925c604c42398afb051a025c26286e1023e0b8c34b90cf1bc60abc59b810714e60b2c11d92eb05e1047e97186e1098a2bec146810708e604c41c1869b167a19ec167877924be37945218b2d103e1db43e586a724b63d7c08f864d083603d47ea8709028a1cd42cd8323014a44fc1c8834d1611025e57d88bd020e11cc098869b16764bb459e82e30d2e403c37390cf14e60b2c39b84d1167612e434d86110c36175c2ef8b230176053404b877b0ce22cb489e85591dfa3bec1c2841ca5db0a340838473099a19ec16786d1099637944208845103e1db47ba86a71ebe047c32980fca5d71ec43b8811f01ea3d4c0a252e9866a151a563c2cb158d497e33d84c5020e11cc6f2881f0eda1a9c08f864d01ea43343844de599fe3e6c92f4de38e56403a6a7c66b0b5a1c2204bc383082212fc04e84ab1bca378c1c08389012e353a973cbdb05c22a82971d2e315d14b961ff8f38a5c72bec4ac92e1851a499a934c3e5017649a296fc12f09554b762ef92a0a5b712a40a252d985960b0454952d785ae2a8286cc4e521b14b564168814a5a70a3493652d18a6e15da967c653166948ee27982fb09f20bf491d52cd965a0c0458452cb86022e02964cf9b0e2942a602590a8a58f0c7418d85d5007e14740ec52c58c261c7a961d1b106354afe1438ada997b011c3a34cbb826232ec65e92bea55703c412a50cd897e10c47ac92ab21994b0627684fb0b714afe15582aea57b257c1478a4882fb05f40bf80650a8504ee09d84aa902b0cbc40a514789d2451a1cbc1fb1c850e461c8847f072d4aee2958794a57311947f752b782621b9c15752b58a4616342da52b38b1e16d2958c58f03c94abe02381048cdb139c27b866ca5534aa44ac411384e209e40898254a503074494081d8a55b111c25552ab8a42148c21852a9850e2b52246c4cd09194a9e1b983e30ba246ec38a52a5865e0db290fc3e3231142ae04290aa9e670b7c7994273850e044413950bba43e253205fc0bf21754a8e21f83cca52f14a43a34ba397460b6c1708a9297474a5c5d152a188020f6294fc4bf24ff3d6493f529d9cee39940fd8e10a53712fc2555299a32238ba937c67b24dd4a5e16b8ac6a5230b6c948529584a219ca949c65315a5168e2d186f0a52319ec83a905b24f21b644bd507785b641da947c5df0db61c7c3e48706a51b46fc1a7528b8da220ea896c52322594a2619591cc9e7f0fb41808f3f09ad4a1e26886e71e9e0aba942c5a50de54a0e1439010a503016c0c1527f8baa10c293ec47302421aa4035854903ad49ee0ed82a0a4f3314426552778962458287dc2db21f549d680892739fb24582938c28d12a149be0838ff6a3df0b1c1608b5280f347bc03c8a06a4db0ad47b8526b8b9249a43a58608a4d317248a84ff99ff20bba846d08d0791498667f8f9b24c13e4e1678f7309163e32799c10b023e3ccc3b6848b1f363e4a933c2b31ee1499609582c11fd9498e080810300414986167925fa0ea122c819525d99fe3e6c0a5848b20e92e962d085a51749) (ReplayFast.packedGroup 6 0xbdc05984071fce0ee425281471606403498385272749051e33e85b109864c347cc870901ea26343268272806b00d44af894f0c9e252a01ac0350cfa2b6c01a867d07862dbc07a814725a62b220a3c46b264e1fac33e814706ad00d61e18407016617c4261846b006a4afc5808adb058e4e0407a86a3028a3c7c25387cf269a2cca01ac107070611ac2669327006a1fa43f687f70ee20d04969864f15910d069778acb15f23d841a0435796b62d2c32986f4828f45bc23593270fda1dc43e387f70fd63e1c3f48cff096619f421c84070166041c261925716aa2d2c78b812b0da61234526814706e2091405a90b501ce4b742cd806b16b21bc41f383568d471fa43f68cff0ee21a8c5e491028f9f4c64083846b024a1a8c3be8cff0fee1dc43f486a90242092c1a69267170d1a8e791896d16a10f0e92480b3098611ac09883c30cfa1a8c95f8b5f151232fc9c046a3816604c49a143c38be204c414d84c307861a8c65f87ce8d47130c1c18cbf0d450f0e098846b26864afc9db84d90496120c23e8107223a04c426184cd028a03d4808912f0eda1d3415d8cff0fc220a40af81470d5241fc1e1833f17e54ede0989343098611ac3f68771197e440a9a1c4c316de32fe07a814486831a6c14b92ef15e61aa4090834d068232fc3f04b6f88d64c9c3f68771020e444c8bb92ee8f9f11ac881876d0ee233fc3f684d91e3e120c5e88b6f0f9e4d0a881c10722ee40441438b5e8d47041c23584cd006a444c146828716b50a3e1ba9102806b11ac99387ed0fee1fac2ac87e90ca61a8c353828f006941fe20884cf06ea0fe48e4907ea29f133c7fa47238e462e2288ed16f1f9603d48a7500988d6152c9a483f30fda447480452918b1e085c0f1913126191a764df929112f50cf6261833c8cab3cec2bb433d894e04e41de40558caa1034083846b099a404408e905d051e1a7401587e1067a015419dd1d3060d00d6259846b081a3fbc83287e1006a1424297833b0aa60c1c9dac7bb0ffd181e2cd8606a5ef4bdc15753b3887e0f2a9d8cfad264d4ebe1ba83f721954bee26791c92759058e38f87210b820aec8c5814b0906122426b90a702c541fe8e392fa9e6b0fe41ba91c9099e0cac83f93ad0b5e0c3c79a53ad8a023d1c7f153ab8906135a9d4c4c3061a45bc09e83b6a74f1fa4802518b8efe33fc3e987e9231543f620090fca74b2bd445188a71fce0ddc34846459faa48bc9138707274a16b427884150c8a37547a453a58e0e1c142d68672a7470cc43fc52fd8986107421082ff01ea4a9e08f83b6a27b459498650fb8aba0da25e4c0f521c920ae235867b0e2a43ec2e3893a81e7093c079446f8a962bf21a7c3f317910c9e23784c1179e2f142a58327069e0bfc89e882aa3830fac5d650f989624a9a429c85310aa0e0c4bf91c1210619349c986a6a0834bf43824f998db61cac7cc4bd3817624f25e6cbd3179e19ec87c8a9e96eb2f348208b74a03f1b6c80f53a1a5c62c0a841c4c1080a02147e5830d0cc60da42b290830ad94e7e5db904116e54e765b982d715314e6e92488f897930f9c5e453998a461d0a9cbc131244d2eee80887710fda25f478f8bbaa72b26245ef926f16f54e4e4a7828f147526b618089ac8f4b1a5c3d24caf809232ba9c8c17700d125f693b809690e721cc4be538f8fd233fc9c6c7db15e14e2e159938984820bba9c3c80905dd4d261f9824a904f1a9c40fc81f2692209a9c2cb1f270742f459a517da4c245f29c0d12f2022120c939537f85662bc23c9c7ab0f2510ae21590551f994df619391c30fd2077485250d3a1a61eca9bdc2c1152d4de60238d18a6ef08dc4a150b79e561c22497c3fb216d0a2e145828d125d4dd605a92e4a6e311ac9b8537382220b1c0a653718f5a1ecc9a4cf9b1f7e4d229b7c097162d4db6575935b14cd47be16791eea6d7299c5738aeb1e3e3e8c9ad53698cc6192a9b3c19123c94d969798936a2fb45f44a55363a4c63d62439c7e91f36493c4b042a982ee21ca0afc15f02ba0aa29b0d1b10e854d7e0239296a6bb0c347e453439e464d0c3be535b85963eca806c72b0db6403237ac6d3096e3e1c15b86f4a0fb0de409a907c8267133c1ba91c723923d1c25580c102654be697c898ca6b3148c2908fc08e970fa419380bb0b921d2a9abc5230b6d3ee61fd8fb8a2a30f8c05d9150972b1f3c54d4b8389de16da5bfcb7f07e60f9c5ca4b7f96fe0fac5c1535589f616da9a9cd0d07794d4626184a71e824d3e18c83b6a69b101418683b69ee708e449b40638fd233fc7b9405f80c6017a7c7c4b31f1d49d63168736a22712cc93a446588ca444a9a5c02902a14d26895907490270f144d544e389c6204a90dc043012a486c0f147978cb61e5c2a9496d858204ac791920f12d94d1e20383b88c9f4cfc23593270fea1ed43f687f70fd21e7467f867d05060b1c088826519de3c8c13386a905e20534327812700ae14c40c98219268b09343cc8172a687041c33e82c715854cfe23593270fea1ed43f58f870fd21e9c259812b05820ad499f5341969e45bc5a683f32011447607a911ca67f1b4c15082ef03da1bda026c0b50295010618a8f5d0082460c02647818f02052285fc3e1217d498623582cf0cf6041c9308c5126531fa49948f30a67b11ac99352b9896e4ae299dc44f09554ce61868475102e)) (q (ReplayFast.packedGroup 6 0xf9c297887325a62bc2297c4c30262235c83f8b2a88df1fb43b887f70fd63e1c92484070d3612148b78fcb275203d409b864d21a21264351828b1f6e1a9c4a692270cf24cda1e9c69b0e621fb43f480b300aa130c1e98425026211ba246d26112bd11be3b8814501ea1a8c4af44259f3633fc34e810724c21f6c5d443d380aa101c15c8ee6867f0bdc193cbff24c2266217bc7e91f36416c5884055864e1344235805504960f7c78f9327006a130c34d82f7067e2f4447888f3179e1b6c9a483eb175e2f147e483750182432c188830f1e823f8c86e433f8d2e1344386824b07be4c9c261841107a61b6c210833f26920d3c9cd88f71f920dd406083191e8212aa210c6db082202cc34b84d1200e0c349ae891f0e3e34d499b84f50bd10cfe20880b307be130c47688eb17660fac5d6833f0a5d0f4e12583df264e23f447d8bdd266e1232193c05505ee0c9c23584d909063c7c5e68984864f015417b83d30d361cd4059846b04960f7c01a83c3064e4d249ca43c382621082193c2f708d60154125832726ba0f0c1f593948843130c0a28103020210e420886e11faa489c3318427084a0edc324849905fa00844168f2b0d320cd422e43d388d64c9c58042f7816611ac02a824b1e3e4c9c17b43c39306041c5ba432792fe041c9cf42f787be130c58085b11fce129c0a2843915f109ce29f85e884a31894962406382624c2202ac03508420bdc1288b0104e60154031894e80ab02cc23786db09a21fbc40687ed0ee21f1c3f585590fd207741c18131261a0b8c917922721d203d48989039049e00840248fc9069e0c9c02a894e84e70bdc01a842104a22c0436d84d10fd2077426184111f3209cc56f806313120f0c09b84ab06e20dd44c18bd318050f0e1f9854b02561fb43e387f70fd233fc2359049089224f416b814b016a02ec7dc898284e7104426884c302621e9425585c106e20dd41e9425185ee134421080b30fda1dc401a846b16021b6c139894f020e018c098930d05c61e949179227055e43a407a859504a2093c5799011023a0414202939300d601241e1447d8fd233fc749920e88df1fac2ac846b080e16c48068de30772193456f82ff028e11f2139c2f708422c0436d80350d2e134405984c3082209cc09b84ab05fa0de457988a30f4109ce3f48cff22de4c34139876685ef2c0c21080b30fda1fdc3f48f9b006a130c235907705ee0ce45808adf261a1b8423784070b620ee4657870888df11bc37a42f78fd23e6c83b867b0fda130c34d8b0105ee1cd43cb8adf02621b847ea91a90e0e489c33984f109fa09449488f488f2f02cc3b887f708d6214c3b380f520224e4c45188a721062bca3b3d16f261a2dca17bc0b30fd61564261846b080e16c47f383b9094a0bfc17b87090c9a051c57c42f78166101c2d883b909860c3417b866f88724c32210c7e919fe108414d8f4f129d10863e786ed006a1a6c58184210be21cdc3cb44218f9e2c0c37680b30fd600d434d8767080e108434d80350dda1f3c3378b030ece101c9cd80b30f3e04dc56f900f0dce0b8c0af87a50c220ab42ed85d70772094418b85008ecf1d9c5bd479f896602cc3f58f870fd207742038829106617042ef879f090e0f4a3cfc4b30fd63e1c3f481dd09861e7c1dd837107a70f4c57b48338f4a2b7a414c0b30d9e12943cf90b48f9f11ac33d92e31fc91e7e261859b0dee4c1477d466f8dda00d434d879f0cde17c439b8b030f2f403c56f466f806a1e5c9cd86ed01661a6c579840522de3f2c18693a90c920ee424c85210cde13fc34987a08f3f12cc05987eb1f0e1b44579840510661e5e05987eb15e61014210c44315f1015623584af00aa108237ac69b0e1a19ec39a90408de30fec2b6c37507b111f63f48cff1ebe2612221c4af0ab211ac32992fc867f0dd4060935085ef1fa467f8b7304e725fc9ce920e806b09cc01a8265867e099201ac273006a110c78f8af9006a11ac139844304960fac9a4932705ee130c208847d026e14bc9ae8af68a5f2edc5da8bad09a21b6c7fa4443816611ac3f487ed19fe1fdc3b890a3088615b4378925515be14bc98646f19e4a253a2b6c46b08fa14be07a9283129d11f68b78af28887152c80e894e806b00d457e433f850611ac08882c7103a0904178426588d633bc14182c704ca1904088881d05e2193c33e84cd0ada136478f824b090611f4791877d0fee1e7c22186a904ce0cfc283852f03261e5a2b6c283058e0bc433e81110fd21fb467f879d0fee428c791814d04ce1aa40938057043208f42989344891b4d245da43c38ada0da2139c03504e603d45658ad707861bc43f687710d46252a21cc3b90776109c84e43c3929600d413980f515962b5c98d84c308d6402435193810ee20b2c3f6824b07d62b349ae8a8284e700d4565931b0d360a5c0598ad707861bc421c8273261a2b22139c69b0e6e19c41398ed0878711ac8b783c326921bd4986848c8787106426187ed08724c141e146f5a64e4d245b346f188d6136478f848312d6041c146932315091a8e0839176891b2d34970896488731fd43da82c127150f0e2358963051a4d021abc6d3068312cc9938f3d0ded09ce9498ada828f12bc20e4035898611ac01a85b1028e09cc677864d0e1212947f34273828e00d41398f9915b909ce930894a828f00d42d883831596) (ReplayFast.packedGroup 6 0x3e6409b80f50db6134402a8035098611ac34d841109560dd4391879704960f7c2108b7e8f2f1fb43b886a312991c8e36d84d109860cfe17192f70f49018e02a804d05ee00d40318f99067e1c8c8b7879f1e3e4b844ab47238f2e186e23582b3265e256c9a48950867f1c8c261833e85ef00d4026805508d61a6c17b80f5026e186c212812b05824cfc999461b8166403c30d8736884b11ac4a6828d2702444c99042f7809a015417b933f084a204c78f881522de2cca40ad33f102611ac5a09349161d204e14d87cf8fd233fc98f4425a67e02cc261842502890bde05984c325b60bda391c94d051a4daa19fd16f0e450bde0598035009a1a5c261869b05ee1cdc8078721057643945778f8f12990bde0268055006a02cc34b84c3028a04c417b82bb067d1e863f48cff03ba1f6c21f895512b60fac1e3479f80aa1e5e16087678fd21fd467f87b5241e4e2c4ad472395d62534570828d20111a7659083eb165d018e031930c8ce70de4051461b8d2e1344261900f05c61b9c30d90cf055e18446ea849f077519be261814480c71a5c17186e700c6433a329d1cd004114be16087e919fe483c3fa87b5128a0f0e15983c2891b136478f848312ea2e645488107051a4c8a237c4132201110e0fa8e64884b0b04095846b094e10943bd8cff0f521eb43f484d909020acc15082ed03b60a344a344258256483c0a58947016a02ec96e89aa878708cc177433f824a0cfc2598f8f101224ec1198298867f257c54a8107051a08cc7f642f7894e12a485a87270c221c82156c5df051d0a6615c82ee809b0154235869b01660a6439a82f7055a0cfc02689b31e3e1fac2ac842510e50136235804d07863c7c9a489ae87870b3c05984c30fd21fac3f68f9b0ab21fdc83a924f09021b3c1e1897907e620aa1e1c46b084a1bd42a589ae809b0b3c33d80b308d60f0c26c8f1f0496120c24089af13220fac26589a5108a0dd48398f7500990f0e167867b08d61fa43f58f9b24ba15649278715016a0f0c212897112f23cec4b94425a61a3f5407a864d22510f0e4d789910b8a3cec4d2433f80aa0a6417b82ad24c20a34083846b067e136478f848318324c8c560433f81661a6c39a833f24c2041c9c7433fa4c20a349868fd501ea19347c08b34855b0ab44b0833f0fda1dc43fb87e919fe0ab405984c3020e0a341e187db0d4603d49828425173a2e9c3299046867f11ac9938f1f067d0f0e08382ad01661fa43f58cff0fb60f0c221840517110f0e3f687710d4603d4193c0b309864c12156c46b24c219ec1678fe5067e26ec78f82ad062f4b243f442f78d360a6439a82f7062e258414c869b0e6a0bdc18b805509860a34193900916850c9e01a805501661a6c14c873505ee0c9c1468107062e11ac1e184d90496120c1ef846f26ba4ea448f911d1686126433c83eb122a4cda237c28d020e2ff49918aac8787041c3f487ed19fe1dc43ed87230d450c9e235930d01ea0f0c35183df20890c5e2088055006a11ac930867b059e11bc26c824b090612041ef84cb108a3dd40a580b5064e4d241f3885f10ba26a42678fc906ea030418b831907ae3d04198908a864f0154167867b08d600d423784d90902132c42087f709063cc4125937124c20c9c246935d12b60fac4aa448d932a4e2c4b8446f859e4984261846b0fd21fb467f8f9b0fee41d4927848b0d9e05242378485a2861bd2237c94d064f02cc7ea83c30c9a1014938908685ef0bdc4b082f705320154261846b051a11bc993824b18460fac8048c1126ba0c9a237c055051a041c17b82990166130c3f487ed19fe1dc43ed86a301ea45bc9828ba720122e2217bc29900aa11ac930867b059e3f944dd82ad0e2a21147df824b26920fac193935d13550ab62e38946853302cc02a8035098611ac34d840705ee4c9c78f8299067e3f9c2d884a5094e0dd41dc846f1366302c146920b17ea0c3c156926717390ab698680f50e124e0415d9295055911be23584d90902120c78f9261059e269483a88451eea19bc0a5433f9362498460e4299880e02cc242846b05ee4c9c02a8299091a26fc9708ba8853311ac17b824b264e49242038055006a130c0988299124626fc83f8107051a30441f38327061a45bc7b293a9223a1924931882d093219e440a4299898604c434d873108d60bdc125932724920154930846f07ce0a6419342f78166015426187e90fd61fb467f8f9b0ab21dc417b833f1fce16c425283750ce614bc4398107271919ce235930d01ea1c24351864d225226cc4d282cf24ba19be05d8940867f0bdc3f687710fd23e6c3f5840701660154221869d067e2d247cd92610cf60b3c92e8715016a170414789ab2102251a221cf9b084a416c221866f25a62e7219fc4c300aa02cc203833f05ee1fb43b887e91f361fac92481310ce61a745a48f9b24c219ec167925d10c21c5479a88128d3b04c4261866f197e1a8a339c69b0e623e6c02a86711e1e4b3c2468b488cdf416c22189b285ef101c05982f7090b3f9c2d884a7090914be930924f129912162618439887205121e9c4c30cdd0bde3f4924900aa130c34d873107a60bdc212813105320c9c1f3846f24c2248c83f8c1088df218483f89aa853302cc34d84851f963d9495e8299252e3b246cf82071c410bde1e987e91f36492402a803508d612cc82d846f05ee)))) (q (q (q (ReplayFast.packedGroup 6 0x52434b824f04ba254c49b894d09620b2c095880907850976083828d04ba49dc3f487f519fe1ed43ed936c84bb2b8c58c8a6d02564c8a127c6db08d61cac80f871f0e42170415d824f08562b8c9338952849f12c426c87e919fe0774127861b126d093e083920f029a2b9405d8a66829303f402680310db613442628131067d03f602a8265263600d42358acf096213643fa87b525e6299202ac055006a2b7c57a894f08fa49da02ac0fd049e00d4026803102921b6c262846b15ea253c57c810724ee2eec81b87ed01ea01ac3fb930d01b602bc12e8acb05c6015212ecf25203a19342a4870927320da207ec24f006a0134018814902621b6c26884c508d62bd44a78af915e649dc5dd87eb01ea1f3498680a501b6431407e424f806a0134018814902621b6c91384d1245e131423587cb15fa093c25884d90fda111c12e8475129e2b2c0839030888f134426281310db6104417182af250e0aaa12ec04d098a00d4018814909a248bc09886db244e1f2c57e894f20122bca127c4d10db610442559227130240245d5880f049e2d5c17186970f4a16649b490dc849f40245d58475020e11ac818877d0fda13642418b94829304c436d922709a248bc262846b04fa4e4c57a84b109b21fbc40684211bc60b8c34b87a502922bf4874825d0b82093c3e2930d01ea2be41f8904f0c9a1a84303870888434bbc4a74149882204c436d922709a248bc26282e30d2e43a412e9287049e498c3e2930c806305240188421006a11ac3d08b1f096213643fa87b5088e11ac25884d90fd233fc43981070fb62a5a223d37f05d905260188421006a0522212c4af1629052693090bb12a5043e235881e806301343708421098a00d434d810f0e6a3f54383864d0b3600c43e78b1e821f1084212803508d6043c58f84b109b21fd43da8446821f11ac930867b059e14bc25884d90fd23e6c92e8715016a17047fe867b0f3d00c6235867b059e209c167867b24c211ac215884b109e256c25883f109b220ec3f487eb0fda122c24386d50dae33fc7cd925d0f9a1fdc0a4838d07261c5437a810f021a1424018808b0b86412a223c7a1091910ae1468952884b00d4210842508560134235864f096213643f587cd088e12c437084c5166a2c449c283ed06023cfc07a864d261a1c2405292ec888f11ac25884d90fea1ed49309364885711ac14692710f42255c4a4895307da19ec2578f1f06023cfc41d87ed0d42122c3e3928c884b01343708421098a00d4235869b0e4612c426c87ed0fee1dc421287351faa193424286a50d4e19ec21580f50d46266c2a589bc885710443708131098a4c340579089088e10aa242c28d24e212143d0442588421c8c3b384250f9f1e8423584b109b21fd43da848c8f430a344b04425809a13143708d4f08d612c426c87e91f3604c491392610cf60b3c92e8715016a170433d8851084a1e7e49b90f912a91d9e210826522fa2b72391c0350842193e58f852fa4c2254a210d3a10842253a212c6e108021fe41ec845706620dec9b4850088432c0c628810708d619ec6f29328871f02dc2e7904a81fb12c407e42f787fe4a2207ec3ed06020e3c66c8ff2809b013417b80f5006a2c044af846b020e0a348bb93810ee20b2c3f6879e809b0bdc07a80fd009a4cfc21240fd896611ac17b80f5264e1fac2ac8fef0fda1dc43f48f9b026e04fc01a869b01fa193c82d86a31296255c4b0841109a21b9c80782e30f4a12ac39b85df0b310bde01a846b05ee10842978723134625ec258881309b11c8e58e87cf12f914be21082f7006a257c34d852f0dce1c8c80787a50e6e177c3b3479fa4ee2ad23b3c52f0dce1c8c3d285c1163a25f43f481dd0ecd1e5e165814c8ecf29e48a88b288e47099456d452fa4c22d22266c44d04f5108617b846b264e4cfc3fa87b50842253414692f314cd108623593270fd2077417b864f006a1a6c26686e7084214bc4a58937201e1e9439b85c10bbe186e8a889548a5f00d417b84cd084211ac99387f50f6a193c14692f30dce11ac99387e903ba1a6c532900f0f4a1cdc2e085df0a5e193497a8f5914de42fc535452f851a11ac99387ed0fee1fa40ee86a7087a429453744218dce11ac99387f50f6a193c34d8421201e1e9439b85df12a611ac99387e919fe041c53682cb265a0532266c46b264e1fa47cd905b12c211ac99387e91f36416c3fa87b5051a12369798a7a8843259c540828d25e50bde580804d88d600d402687e919fe03f474a894f241e2b7a07ec2f708d600d402687e903ba33fc3f6869b0dce108457a852f0fee11ac4a78b6f01fa49547928aca81fb1064083877125de048426688a1159619f407e442185ee1b9c2358035009a1fa40ee869b08421234297d00f0f4a1cdc2e085df14d2454457b448d94d20b745654421806a2bd217bc46b006a01343f48f9b25d64be2031c2d716950156373813109a20abc6ea8f5308a2433a026d32709b212c45e1403588d6015403180f5091a04ac1609331006a013478f8956809b015424682c1009a0bdc7cc8766806b11ac02a848d0256018c07a82c12662013417b8f99026e1b6c268803509861a6c20884ab0a5e092c1ef84210c3514be1ba83710a5e1e8449b85c912a9123602682f700c63e6407a8055006a11ac3cf87230f2e1232391c1370e451e7e02682f700c6) (ReplayFast.packedGroup 6 0x21a439c873113607ec0fe8da8913721cc6ca8207237121ce104820b03fe362a237c87308de357410691b888df080c23748739c3635ac1008e2a90c34c7478e485f8d0a099a405c59703c111fe2629230878f202c40881dd1f7e136c125847f08660f1a264c4c90962432242ec2c51f65214e34b8726909f1fa47cd924f0fea1ed43ce87ed051a19ec08582c904ce1c54178821b15850f3e0a6814b087e1104244848b079a3fa41e748438dce1c7a2bec6bb0a3643642be483b86960c1a13ac11504e91916167864490670b947ee482b82561b64811824a8c8b3e6c67f864490531cbc7cf4827829a052c21b93aa87971dfc8c587d308660f2a410c4b309b5207e33484771a492056821920e80f347bc03c414788c2051a325c6930c95185e1ce92b488c7118c88f43bf8c2e0efa409c4c52121203e259924c8fe7119c7bf47e38972490a3e7d357076d1f2e1868f6522de11d432480f50202205c8a4811c8f4b04ac7cd8cff0db248e23d0c2cf0b8a186a3cfc5411ea11e5e19283cc8293177c0a4477580622d1237cc5670d911bc61678f7c8c8b052c0a6848b0875058e05d81628c3733fc7cd87130e2a122c91a45e3859e1eb43d9881d1f363efc895843a8bc30a4c364446f840a358222fc0f1255d10ae7ec811c87a744d48c78708867f148433a42ad85fa0be41de42998da21bda142c57103b103f61568285016604c4261803105321b9c19f895d12b624dc16580fd261a3d1439486f91faa1c1c32f92910fe503f637384d108560f4c07e895487a717241e9442b909a17041e9861b12a90f4e1f580bb08561fa467f81dd2766053219fc4c302621344373846f0166117c3228653067e1b9c56d8a6515b2226c1e9872915a23f5485685e10bc63dda329cb3f16823d1456b4645898604c4059845f08da041c26886e7264e1fa467f86450ca60cfc5328ad105960fec1ba814d095602d4375c44f07ad194e23693270fde203426181310166117c37383eb07a629943d285c118c50f4e236810707a5191637388c714ea2b5c16587a5029a02ec592861b87f60dd42f085e30b8d181e15c93888b8f1344373846f07760edc29193ac85330ab414280b30262130c018829925e2181c4b08851109a257c4ad89370dc24c342e38955099e0fec7e4837501820124255844f082e194a2e3c5c701760fac30d8843108a1f4c7ba90a08c371c4c38a848b088210f48844607a5e202cc09884c3020e11b4628854b103a21143038a7b16862d245a3861b26b61b849868b2b0512133c7e483750c8a292a303c7130b82181c7d785c514f229bc37086ea8c0f29d45a086070dc22c94375c4cf01fb0fec1ba80fc85330ab414284b325e20a644b0895b126e1bac7c28955108a3efc78f84d512ae4d744a84299a5e212cc08391610fd21fd467f8f9b0f6a1dd46288f8f029a122405a86f114f608ec14c46f19f5e1c4c8de85c10de229ba3bac4b322c21fa47cd8cff020e2d0c53a82cf0da21c4c375814d0b822c9405a86f088bf32fc22f476784fe0bc237ac51f036a3f8222fc46d05020b1c9c043d38596186a156c285249204c4261803107a61b9c22f86f51ef21cb48078f9912be1d9c25782ac8ecf176c26888d1166611dc3b346f5806a2d1222fc6f50dce13449248131098612cc156895d109a24dc7bc872d0bb6177c8078955129602ec088814d19fe1fa478f932712ae117c3b3c8210ecd0ab637a8407016604c4261810722c214bc3f48cff029a02d415687230e5a403c65f846d020e404408e8289050201ac51b824501cd1d9e396868b20261b0c2b882948e47451459346f585960b1c53b8a650d4b1cb480745c381761e5a1e9c4070166130c01885c30dc240042d8930d07a61c2407a8b310c9a1fea2e1c2852492101c09884c30b862584426895f129224dc37586a512a91bae36891cf0c0e211421b86d59f7e4c9a2e1d249080e04c426181070b862d244688a79059e314430386a51651181e30391ce8b8711b40839249080e04c426193270fd233fc2e188d714f60b2c0a680bb16561a967e4837504ca4bec29190b48b8711b499387f50f6a1fb43b887e919fe041c20380b3059e19bc07a811d00d6170a327c46d05024452303c8450176419a297c76d0ee233fc3f6852e8b87053405a80e7045e0a621e4c6e120010c9e85383c8851f0cc41eb42858262130c018828f09a21b9c57f894f020e11b4534832701ea170c57e860705760b8c9c08acb050a28ec30d8af71f920dd4322d063009212ac208892e8c370fac05d85c923160532303c68b098604c437384d125ee433a2e1cf990b864ec458045c38d161b9c3968f79211e177c15d910515ed0d3e2e1834f1765170e1f991c0851f00c414786e115fe253c581900115fa29a42ccc2e10b8e314438988450a973efc7ba852fa2c2120c81942df88da041c16f868504b631442418f30851f2c044a78b0309661b4408391610fd233fc7cd8a6905c23e140a68713239e2bf405a85c1051e2bda246cf9f08f21dd2243c4771f9d12162b7836888fb11b4889406d80da03e408e44478ca2195c3f1442b8496136c23684b312bd0fe617091ce84cb1bac2ec814884bb041c0a6424f88da4c9a0a4c4cf06ea0fe407ed33b0ced01563288657209500d609886db244e134491784c50e561f2c322403180aa00c4026803501fa)) (q (ReplayFast.packedGroup 6 0x221a431c6d122811c3645b8851119e104c78989050bde1c347b08f1310c6244c48591c30fd2077479e924490c73cfc445470d9e26238c4708469243e1fa40ee9245017622320b1cf131ed21c34431846926fa3d7c0b148639e263d844858f3f11211c36789870c8bdf3c4c4828851116e17047b485ef0e1b21ec9be88788bdf3c4c431890308d2241445b84f909e6058c38685ee82c7244c34586e711261cb40b148ada3862ecc3f448639e26241445b85c11e263c6c17c91cb0962218c3f481dd217e22b2431d0051042218a78dc5f11eea07743f4921f21fe11a478d4f758b823c4c85f915111213da647188e1117711a485f81dd11753d86345872d10853d7e79f889293371744433470f89620dcc8dd899b0e1e1fa421a84d69e9f11e41b24f4988f20daa79fc0bb0ba20b841e583ce98ff12c463f44138826214444f4413882622dc17c82fd2492490405984c30b360edc07e83df110e21dc44085c5078e3cfc30443178d0a21dc440887d0592171418b90fe9e7f08ec4334f35897647fa209c6e709a20bf4209813121c5214679a88509e7b02ec44c4f3591863cc6018886e9e4f0a0c1784f1781663c5a792c475223121464288f269e4739dc75281ed1de52ed615f8bb49e43118479f4f1b92323c4c4834f1785f20bf4261923c91a7460485748bb8fd2487a453c4b9096a234a320d2330c81214642888a690fb0be4007801f0036005443e91cb1105214645d88509e2710248884f0f8db2171438949178512499a469c2f91236472c48b48bb917621bc160812b1f1e230a45dc2f911a6472c46188bb1e3e1fa467f8fbb10dd3bee39690de9da3130c1da42f385120bca232c28d0cf611925d3c2c1174d3a5634786970e69174e2c285d29d270d1c7e24e7b8b7616242db84e50a463f242f44cbf997e0be48e54e4ba64e10d482c4cbf88ee32fa719c4c1229d2176140885c9c4309142b8863c9c272a0c1584de38cce1c123d8c7b10241367e1b683690622205a6b5c68f0ae20a4c36546a381ea1a8a6b0c221028935765d98f948f6f0b243db82811c951e963d2902e9ab711dc7ab4d4fa30644ca6a1c15b02b2074269dc68f08b91a263468689107718f4875863a8e731b7439c91468d8f12f423b86670d8d1996015883a806b199401a4117802a007c08b92529a6b0b744914d2580de40a2688ce491bae088c72c4cef84da47f266cc03b020932fe8e58667097a46c48054c63817e45c2497cfd9125d308e28c860f0b6d30762c486150b7130664a985a512bd1ff628e90988f571d3c03847658a5a154c3fe8583044a054a2e9c5f50a660f1405e85d30f561d92608c00d04a913862c188010eaa326c2aa828700e903ae07584e0975312ec5d44c0b8a3e43c2601c03d1a311cee0c6853100ae1cea5ffc1bb1fc12ff6268873497eb1f043c3894497e7011418f8f590e852f4e3118d42979f00f48d34bcd804a0e1c41d4bc989ee19d25e2c55522aa01d25ddc5250f2a4a7a5dbd3b50aad0136376804c976b0acc93d4bb3859e186a21dc83f0ef61b6421d87da975f11e4347829321cd2eb6931842c9753012c8c24b9d8d16405436d90af0e52197c36587070b1215aa5ccc5d120bd2e5625784b316652e2611b8a72970f0ad499582ee82130144084811c97071a2c8474b7f8aea2d6a5bac4bd09552dce2cd829896df0b3487c47b18ee21ec25b3c12b1f1d263625883e313192d7e2538497080a0c4405883b696b711e41b6483b8a1220ea5aac1cd0af52d4673d834b1a212d361a58e32969700ac7894ad18062025a319c6e30c652b0e77a8e77044a394a4bec2b512f92ad67b4920d0d910f0e15f83c2955b40ac26c4a979a06163c69e81e4952b27bc15a89dc951b278418089e693e708f451a49cba62a2a344f982bf13952a3615e82c513992a261a58f54950b13945c1466d8cda41aa4e7c5152695164654689cf05a629fa139c45d0b2209ca541c131054e3752540d00f1016464c38f45798af615e43478d3a949b29347908ee10be63b8a526cee51dd617fc77749bf937e44ec89c8e58937f384c71581ed1c0926f677b86a11dd9055e0e18f66800b0a4400281569367009c283834b08360c244d8d3b50aa926be0df8166934b086c2e9499b83ba3e6c7e9843d0e1d26661f884da8dab1b5441b49959e7a46224c8c7c90c2a3f7a4c6c5d106e646ec8e7498988d641ba32cd0d305dd138e271865893030ad415f82ec92ff0a247b8480380ce0602371c8030dc63de24bec23b057e0bba332c6651fa925ee2358f9d249d178e3d685e310123e6c21a8f1a92f319ec1468f8c92e707cc73b482b90561e943f440ed81da04124b8c2cf0c3640ba4b6c5af0a0113261f1918909921fa24b5c68b0e4925961c28345060d0fd62fa83c507e92526277857a928f2bc43558ade8c8346548d1820d03ee356a0abc64102ad2516285815089c30964270493b83120542497c2812241248e05d81110299247e2028f6522de0c3432481012672498a0a5c0bb0596052c8df908c8eef34cc1a58ede89c3160c3bb8c9b09c2055a000c5090696000448ad1d1060d23f602888fb804a01ca47bc5050a620d342ff855291e714240a988f1860e1eec3c648738f0a0542237c87308dd010623a80408b2f165c0f246a788d6092a239c473051a1a9a475c5df0db63de244dc05b0366) (ReplayFast.packedGroup 6 0x16745ea46f79ff21bda377c28914711a8616582bf13b905ae023816a8cdb1f3c2dd4627840a33322a8c411089e11149cc930f007e0db2228c1b323f105d69da855280eb104420b803d020900ce0ba8c3500ea3214646803318ba45941018c9682eb01d46428201191901d60198c5d08a21bbc2a88c2500663174228913518b2009c0c281af037e070c63c8c8b192a014c298862719220d2c03a874f0b0605d412b825904a63222313c0331e863172228c551006631742288445193a189c33681bf0386322c64a86c90d424aec64a8c25089e1114648836b132119b6019937918b9189e0198c5d0c4e322c3368c950a3e26ba336cc59006631743138c8b037e3434648841b089e11142a8854906d63094648834b093e104424880d901ca30d464983b7070e2f8a313c551184a3164013803318ba104408c8627030a06bc0e18c79192a014c29885070d4226cc648859306722f12313c551184a04640198c5d08223434648841b126606540d68c79188e32522a8c033232231720dcc03f2731054610d9366806715446128029037200cc33685150c9a35cc2508411092224ec61a870906460544648878701ba031c3a98c93189a0d148fb45519ae624ec06a8c34837300cc64f866d0c9a35cc2508491030a35143844033837200cc6458d73193e32ac64a8d150cda14543c486270e6e16ec34d8d0707061544648887319260d0c4d8830690e700cc6458d73193e3454336851519321f044008555069621ca64cc66510e7038c6124551993e35cc3138d070b761e240198c8b1a2a19b428a8523074616dc6498589193217e42a888730ffd3456298852d18f232640db861d048d341e6b98cbf830a091a655c6bf24e923861a588e08cdb06e46b98cab193a00cc64581b90822327c35b86fd0cd925162518491028900ce64680331a291e262088037005e32441918c34806700cc24f844f019a03941eb41b99a0e3232019c033193d068e30a85890bd100ce0198c79034632642a08c8d0c3a17a42c48d06834706e464f81a31a6e32520d1c52d0346037c3c441b9806631e40dd8c95030a06e429687898f1217e40728c928f13142c6468411184a00a44a287890fce15442a986a106720d341a58c9d1926324486b83a31a0d32ae3138c9e86bf06e465540338312104401987870ea632fc28b85110a2a142c6488c97193a3254191835f186a3094017805300e601c419c8119195e316265fccbf019a35ce68a8c8c997f24ec61a80d3197d34560fd8c84997f313402b893b186a309465f8d149a7f014c65f4d2780a601ca68ac13d18b100ce01984110a2e14446488c97064630d449dc207191900ce49d8033005e316409e8c349a0f08240f78c969a0311149564cbf831600a408c9205127531fe25d83ba98cb0f148ed87910ec602f2611c1e91b512f265e48c231ae607dc6c54c23841a07e472c4bc99b2a39840fa8e9e948f0a245234b6f89ca139c2f34b4b88224a6a540c6450fd1266e5688bbc8e3b115c38e83d492cb25946db8f0107123c124c8c34b161925964b28f0d070e371a4b2c385071636f2491c4c307750a9e347868b05d10a9615382a48ba7015c116808b0ba5248639a87330d661c2248fcd971b1d24161a58d3e91e748fc0b1430986960c222f1c2cf0bc523a639589908b23272c2c848e1805623ca000c02b000120ae160882a91bb1cbc65f48db8d2e2a02469c50f12c922de78b891e914f12c479040198036006244dc4b1114d22662c48c22912f01ac5a546e9807a226a0dec1bd24211a4e3748692855304541544381a476058a050c0a10701207e25d881e912b48a40b14893a456058a1c7c5cb071d2246395928e911f0f94935406d88ce01b2446c46d270102b609a928680330064056488188d24d2243ec46d202121c604291728d271a4c9b4428b85164e4a154c07f055121be1678c6490cf04ac25982b5270d192e374864a80eb046403a4851898612fc3a1470d808a0c8c1d8916b21b517b62fa8ece832f065c38685ed0352069c683470d832e340472381ab1c9d065e0cb870d0322064c693470d832e34540cc8e8e832f063c0cb81951a3d17be2738bc88b8b171472a821f1ba1171610d82191bd9135e7268ebd045a376a0b1c8c310de00c40b144138ba20b3438a416382c6230a1e5c46d10ba3e8c8c3431787c612c421a843d09ae429c7e941638826233c0b183170b8a224c45b890f07d6214447185c91e7e460448980bb0d164c4486788db05760f2a2e2c8cf0826058c18b8851116e12c41f185ef0b8a136c3f481dd24d222322e2c8cf0826058c2f785c5062e234c34588b707c6460498890cf05761c3444b88dd017617241e5c3cb12451c361f184b109b61fa43fa81dd0f6a49a4303888e8bdf171445b83e309620c5c42888e911f2136c3f48cff2302225498880bb26e62b5a2e2c8b707c60c5c2e289211e7e22522e2c8b7062e0f8c25884db0fd2077493485c50f4222622e2c3e30962136c3f481dd24d2223a18bc01f001e005400d85c510e2220443d88b7062e221c2f785c910cd0c5e44083e318fe0c5a2f7c5c5116e21ec268868b07c64df443c8479022d171627c84f3110222dc43d885110ea21dc2f483e32622221c63f85c510fa43fc3f481dd214a10f45b7886682c7104c4678851116e3c4c48285ef02c61c3443a8f611336))) (q (q (ReplayFast.packedGroup 6 0x4c0c5fc83011829264e4cf89ad132525fe50c897f148528669bb893491b708bc25e88db020e39dc0ed894294032de43f188db143239da3c3c7871c3d26e6144897d1d911e1e50087870fc5266e4f489b9136a266c59c4a2d96d2025c5b84a25977a025c5eb497d84da25f47294a1983b62a823c3c78713a925f60c9818703223bb47828e2e8def25f437b44bd825612f24bec97d1c3d26e65c68097173d266e997899a936b3e244cf497d898a1b6c38387050a421f8c84f925a907307c46d747e380c626923c3c8db232d1e062dd89bb1de51bde37b8787144e28045128a1910721ed44be89d48def1e1c70f87810fc625dc4dc89b505821b4c25c86f712851f8e59b81070fc62e840958f7c8fc7025c2ce8ef30fc62e7c3458cb10a42148c8e28edf248e11e49658b968f032e344cf812b0582041c7c287808fc71f8c8868fba8f0f2f643c385bb1de52836779930f1dbd280e5018b7b174e2f7a501ca0d145a0b0c5014b7b859e0b6c5bd46e99a6638bc3748e529433289c8a58a188f47340c3d149bb9376307c2d08c068f0f1e1c5de4f89812e26da70fc2e71f1113a627484f70b6d2f766cd8e1f03e2399a4ddc59f0b4a30124d1c9a3137616944d049a38b3e16844d14bc397ba167c2d08bc297bb2f742d28bbe9ce74c4c57a4e2d9c5a36ac0f88e729f1b11bc89b93591ec53e2616c8ed69f033c546a24f05a41234ca543d2f11f0227c2514ca871e0a28a27c2cc0504762ac27c1c4011bb52a4e54980bb17252e265c48a42934b0b9476b48e991d21dfa433c2c110cd1c3e1f1870e806b1cac01a41958e5a0652299c5331349376e64e917091ef05646ed43098a120c222c3c5f90b0d23ae0cc88f691a700ac4694019802200623b2d0af0bae176c47581631eed0e3e05c838e8c6706643b24195993a18ca075c19501d51cee285873a8e731ce438145878452161a21dc2db08753dfe14689249c37205c1b648e98fa623a26f6cf2f1bd923a61b98f7e912b23a431488948e030bec17e8e1a8b5b453c82644bd85821e02243c667085a12f43978fdb0dc216b4380442f890e10ba37cc16308023272334c4770cd21be27c0c2cd13913dfe1f0906c92d70b944b54f7d85821e0411d8ac49ef30a249364f758bbe3de27b4c3e31ed2454a55ac68f08ee0a4c55a4ac785122b1a7b4d0a709b53d7e0c88e529e7f0fac5894f3d87ae058a41ecf4310793c861a385b69e370c0476f4f1783da0a6232cc2cb046619623d2c2cf0f493c3e1f68ffe9e0b0b3416789d484ff09fc56a4f018512400a41dc29321bd14fe397856f08f240641b6863b0cbe14fc41d4a8d951a278a401c3b907760c3c842454388ba150c4014efd8a322ffa0a5c37307c6052a3b3c2c5046e1d9a30ec6970dce0b8c30e4e638a460da272ccc371d491c963928e630e4d21c66eb8fd11cb11e5e3cb88709d9f3e249934e8f89e23a3a13fc27f14853a4607183b89d1f13dc2f44e8d869a35da37bc23b0b3a1bda731c6db0e6d305e2d285a1182d398640590ac89c70b0c15a84e29cbf04ac16d8f8e9cab125425283b692db1cbc86345a98b5225b216ec23305b9393e8d68e47842e327a70dc3dd02c5383634587269c0302ac80d450d8cfa0a1c93e44e38da225e4259846d1f064c9c7f287e90fd619fc3418f9b1f0e1c4c14c850d0b0a138a5ccc2e101762e626f6c2db1e1d376e0ae91369ba317749d14d9d886211ea6cbc3ed238536266998e2f034a3bb26c2cdaf1de636060fc8e76955b0a244a54a4788da2ab2145c28b12ba291c57f45ad8b5a16c48e58fd70092406486d4d7780a614c48ab4d738892112c2a34d559ce6087c6e94d4f9aaa338408c8d889a8b1b841584443986e3a942218d98990f0bf46434d379cbe364c0fa8e9c9a2b3a646c781f51cb9341e0f582011cdd30de61b8e770402361a64fd29d193e3bf47524c9fa24a07a470e4c9d85f60bf41ea8162937f26fc64e8c9f03d2080c7064c9f9c3607dc7004c9d937e44ec10492589933071c90b4c97992e32646c482031b39326610682011d21325e7468d9b040a3b1a64ac0951a82165c3834c938dc2202a648d11b0e8d322e26e880b0e0d321e17d8c8b02c532169168b2a974748b44f242d9990a2e8c4ea82d9145130ee7318c3b1b5a07ac73a4c3b840207a46c24c3783d607a46d74c23984632a461d81f5190d308e6118c8f040230da611c1eb03d230fa5e4cbc91922324c0f58c229927324473882011b013246101820503da35da646c2191c892dd62088b74991710041eb4c89807a448a642cba3140131e601e920922661b1262ec1e103be139c1854c599a9e3f02020c4bd0081156e2ad8f76989b14a48784a8b836a3d9a13ac131055d09c6138854102fe060434b82748e431a2c39049fb897611dc7e0442f863e10ba4f9cfdd1515164636d87290e0d0b7612089f285a33e6c7df8e4a826b078c87a81e1026a12aa031c9cb0b22018c16882dd13f5018e03189f4986b30d46268e0703f2358a626c20b03e635e261acdb11c6207c473c40ad83c202b40f14c2582560b0440482ec97c7131479b461d8e4e18743904bc58ea226ce3ac80a6936307c40fa8c66935f1394900499589820eea4c8c477064124ee28f81c30af524ce26083b690e711e41b347cf836a098a3c5c05302a60d34013878a8f130fc44ca914a8f0f) (ReplayFast.packedGroup 6 0x29c039807101120ce495886e10e0a44d46fe81191d92071c35d857e87eb183c29a85890f9e06d440382a79e7617a20cecea51de606741028dae833b3bcc01f8ea51e463d4c77a8f431dbe143c69980390706302c77681ab00c31ddc33293b500c100fe699803907ea46b47528e2f033a00a41c183ab07623b9c76f8517068a0c1c64f87c30eaa47dc46d4039807e00e406c82a6870b480c03942a7a2ca391a06ec613213d00e601f80dd01aa00fc06e803907ea06f47528ef301ae3b9c30192091dda18f41c280851a1a0a9c52f43858baa3b7c1c291ae87eb3a94147cef303fe38ba06ec03f01b203720dec1851a31037601f80dd1e46025460581bd051e036c1adcf4306d10a3e7798eed1d4a180479185d50eee16fc31a8be70b4a2fea0dec4c508fe32520dcc1510f2614ca06ecef3007e38bc06e81ff1d4903767178d331de6335466b81f31cee025406e81851b12062c0d08e531d9214ec0de9219055605fc1358ff081bb3bcc71781f31cee34cc0dc80dd067207cc73b80950b7e3bd4288802919aa335c1ef80c71bc23ce402883c500e61d3c3aa85830fae1f9c8ed83f500c2394c2d28eed0376298426282aa837306e406ec0dd1dcd06e604a85bf03723b7c02290ed063d06e630c8ef51de617d41c28a5b048a2f9a030c5f3189d00fe1478edf0a86154c01f9123051e3b7c2a991b71dda01841ad8ee70a8606e425f803f0a460be419c8daf19aa335c71791ad03e2307473b8ef50b1e47542fc85bd1bc21b8c729822d0e751b8e0ae805b0e223d043708dd48aa70a3c76f8f43051e3b7c2a18061235a36bc29183391c5e34cc0f88c1d1cee3bd42c791d51ec62f4c6f085f11dda3624285852d11fa45542a945439de60a3c76f8daf1e86150a04dc09b05550a3e6d786e3051e00f43bc8ea5040a448c77948138a4a2f3a3bcc28f23221b8a147c28f23591b8e17f80611b5e34cc3bc8ea5235a08147798e59236a1b8c1b4857323191de6147806101ca0bfc0ab8368851f36bc030833919aa335c71785170a863bcc046828f1dce18a40f885bb1cee204c26e428f870e3d52030c0610ef23224147478186860c1a147c28f2359063e0d991e080c30a3c3c080611dce34cc1478ea51b5e0814779818f0dc718843098eed12e23bd20c7cdaf051e3a941028ef3235a46d461b40619b5e34cc147806107be039c4be87810be20f7c7528345070e2eac509898f0062193c5f48b6312fe063c77681ab176e2f320c7c9031202183c2b886e314b62fb40c782cf1dad25fe75286391c42098c7af8a5a92fb3a946d78781068a0e1c5d58aa704762f9a4b8c1ab03d639dc2c7834b0a1231ec400875311fa1f8e6168de08f033b7c2ea91ac8ef336bc1478ea5040a3bca1c5c0e31dcd0ba61a18778851f037c6d78cd519ae34cc14782e91de6188c314808d1dda3b9c1a687791dbe175498790db1c5e12fc1c54779870e1dce2848f548717002c0f882ab1ced0ba669982e91dce18bc77680d11bc2022c3bc83898a0a0e2c54442e987121e041228a5b041607e47178e7702d2394c0cc81571dd90a3e3b98daf051e02343f18eed1a6601841ef8bf112e20e1c1748edf097e148c7e18145094e033484f83d892e30d340128be7014e17e43ad8ef50f7a2f3476f8523213d0236046808b11b639da3f1c5191ec639dc0f889af127638ba147cd331b5e0a3c3b9c0e51dcd0a3e7798389051e3bb42ff834d17cd0a3e0308bf107be3bcc3b9820b03f238bc73b893b20e2340c14747739de60e2423f87730f030d143bccedf04161754717477397ce167c5f546cb8a46426230cc34d068a3bb43fe8ede8a87082c71742ed9a6638bc6c4818b0a322ffc72942a7870a3b7a141cea519aa335c7798f23040a0aac04a8dae84ff3dfc4f6426f8a3a1ff47e18144833707040e186f680c3066c0308780834f25641408ad480c31de44f48061034e0a9c1378baf1ad620ec23b90d71dbe4b3458b426f95f609bc5c48ea484df403c66a8cd704fe3b247cf828305da1dcc25f847715061b2c30c8ac304de150a3b9c0e501b23b9c1748dae85db2974144899e85d30e241c38a0c850728cc144894284ff08bc1368e5314e6033407280d91bc23b9c6d7822d1dea25c430a87731811069e030900f13d228944da81a7167101864f4877905d20a0c1538f610bb6177c030827f048a15c41768ec91f3e1b2c94084770baa256476f82810fc50bb613e877905760bb43d68cff15aa4c2c9b9427f84fe0a54764406185d23d842ef8aa1178e02ec6f08061216609147298ea5041e41ec73b428393d228b451282971d920a0414189b691b747546f047e396d22db45b2478794c6295c5ea823915411e063c0819a8ef33b5c3c38779201e28a497347798ef247ec5128b8317b51e1e4ea8a0b14520b1480789f68f03335466b88130f011dce1c48ef280c32d7455080610ee6295a37bc7771dd91ba65f28bef07de30020cdc19b0ded069e0838097051a3e4c58f419b8f0e387a0c7c68f12fa3b247cf81a7031e066c374478793361e1c50087e325b23b5c46d8b8d12ee25fc75289b914a22ebc1498d6b170211dc9638f1b172d25fe12280cd01be29446f08d3300de2a4c5c085df25c9236e46d8ea512fe15c45d782931ad6437c6a184770c9a1d949638edf13263eec3bd8f87135a2c5499a8c06935b)) (q (ReplayFast.packedGroup 6 0x389a0a9cc171629031e0458388813714d47a8408d811a374c1078dcc811b084c6464089905a09da030cd55042a084c6ef404f83fe3ba201fc21b23b100e619c831e806f050409c84aa80030004030803f006e204c2928d3302ae3bb401c818503321d1c729800923bd00e60008061007e00dc0ab8eed102634cc01c8383011236bc0468025009e394c029809b07463b9c1a680a724be01ca04dc0390706000401f80371026055c776838b0113204c69983830762488c90e8edf1dda06bc0df819b0a1200ac3328e531d921ee43e087c300a614c4270403780c2000401f80391c5e00dc0c2809b1a66478c729818d1dda201c1b18088813738bc2c4861500d6062c6c482ed1ca614d467682a6806f38bc00080371a66031c044cee7011239dc06a8838811300fc03080010072335466b82170246026c6d7808909820eb444c8edf05d23bb2063c03f00c2000401c8cd519ae0eac1d38daf2332026e2c4861509ba04d437086e716de16da01bce2f007e00e403580371ca6026c77380c71cee20e4029802907060ec476f8517068a0cea063c03f00c200e466a8cd702ba475410b812321ea37846d7801b013e0a0c28c85352116226204dc06b1c5e00fc01c83ab1b5e466401f8039075636bc1d380610b12000430a8cd519ae475409184dd026a378404f86e11d260a0a01bce2f005201ac030803f0b12000430a80390a82068c2f383750136475c0c081830376403c77687111cee07c46d78bf5006d026e000803f00c215040d1861500720eac1e883f71b5e378477e8282807f018400080391de605d4776809b075200fc0c2808f0002031c0718d32818f00fc1d480390002018477981751dda026c6d781991ca605a46c0403f875200e400080611de605d4776809b007e34cc0e080e3011f34341dc403f807200040308ef302ea3bb404d8daf0a0a009401f8e53011e3b9c2ff8e8c811f05d4776803f1ca614c401c800100c23bcc04d8daf004a0e0c66a8cd7011e37840458389014e3b7c3ad839907420dbc0a98155045639dc76b82a52325023e000806100723bcc0ba8eed013636bc83d8d80807f00e400080611de605d4776809b1b5e0ea40d7826302d2378473b808f071200fa04dc09b1c5e010c0de809b1c5e031c8c88d32818f026c7178383009e394c06382531dcd031e7a98e7707060e9476f88e10446031a129c8eb0ffe1eec3328f431dbd013e0358541035e0604686804f1dbe1ddc332802b23a505d6000806102ea36bc77982531c5e147c0e18d81060f16546484253800201840ba819d9b5e082c77941759de6488c717809b9ea625ca030c00100720e0c77a80610136204c69983071dda0ebc729819902ea36bc046802504a637848ea8ac3033a4792129c02504a505d62968d3307060eac1d88ee71dbe1ddc2fc850902ea19921d7c3071dda0004030809b102600e41c181af243a34341c5cdaf1dbe1ddc0468772860f00040ab809a806f142c1c183ab07623b9c76f80370f01026e77a809b1dda38bc2858061000200e41c1838b1cee07c46d783ab07623b9c76f803706860c1c3dc87e50b0e031e0638de08717026c030800123aa378410b8daf01be0a0e7768039070634cc6c481b1069a1ddc1d18ee6813738bc0308ef5000200e41c1809b1ca60e2c73b8ac303e236bc1d583b11dce3b7c1418517006e062c029834511e247621c5c03900020184717809b1ca63bd41c191d51bc2015c11683af1b5e023401780a70eb61d5c1b7875d23b602f40c583c5071634ca1d7c21700c1026e28c86231dea0e0c6768bff1bc20ce49d78163013639dc0f88229011e36bc1d583b11dce3b7c1e280370a2e0c1c3dc875d02b60a0e06a8d3282b7014405e409b9a0a14ec0dd815b0a32188c2c787111f8a47b490a8f770c95018600080391de6018404d8e7703e64a6204dd1911de6335466b8e2f04160fd46d740619dea3bcc0008039070634cc1d4809b1cee07e46d7804324463bb428285f3050606f40304283a4463bb468683a5035e3b9c729834d0c65026e6998ef3000200e41c181691ca6137c77685050be6066403083af1b5e0094288809b0505144601281990976164c19c8d768137335466b809a875f335466b83ae89bf055c00043a99c5e3bcc0f98e77041636bc01c8cd719aa0ebc87a83a91da10ebe04a83ae875302541d482aa80c334cc0308ede875f0ebc15543f5812a054626182aa800305440008c891c9d0a0e6f0808b04a7476c0ced301014d054601c84c3050500fe6868ede80033a9401c83831a6600fc0ce83f51dce00046d78c370b1e054477681ab069a1f8c0d8c02501162f1447e41519a6600e4752803f033a0fd47738001186e06c472981511dea41ec0734151807200046d78025070605443c68759014e022409141b18b1e14940da8c9080030e0c1d8921d1dbe0614015834504a63bb430286650a1200046bb87c11ca620040d885571d9226f408c91351bf9094e0158185193206d47648e5300a601cc3a787510b061eec18384df0a26326c77b825704b2094c76243f580720e0c1d183ab1dbe36bc61b802b0b1e144477a861320f63784028808b014e1d6c3ab87bd0eba199477683f50a6a394c10c80bd078217a2288c58f00720eac6d783a31dbe00ac1d3838312e23bb43108fc51516394c029819102a21e343c887590ea6) (ReplayFast.packedGroup 6 0x3c8e5801a801f230c00780770eee005458a8919120e11a412a401b8eee22cc00f80e505f2491c2758777002a13e42da80d105fa0bec0b1801f233e133c27e801b075e259439987190d5a1adc08b871b013a04c411081e5022609c40d7864080ef007c0b182f905fa0bec1ff9073019621ca007c8c3083201dc06885c105fa0bec0b1801f233e08bc3bb8015001e13e400d84f309d612bc14e8903121e467426a87ef101a18240f1888b0bce244439488f311c6097c0ed8480853b118400a8255119501de00f877702c6003c17e807684ab03442e0801f045e461c1f887ef101a3aea068c01f193a0344380407788f241cc0658076803f00541c084eb0eee005427c86870b6a23cc00d81e511161be427e801f0e520954465823b00020a7444f46f9802a1ddc27c84eb0b6a23cc17c91cb11f223d4477887711be0fc4212888b100a2152343c4f90036078c5e480db018a0eba340cd21059b0d2c75640158d0e1a0416680151116321c05a877711ea21dc47782e111360fb48ad825c8d0f005444988fe8d03005442a42cd802a3c4c476401591263c4c00a890910f2242c3408856802b224c00a8865002a0b343bb8858859b005442d86f90b820fb44568848802b222c64380b50df217042388687059a005443f825d0f06211c38986d10db2246c47988e6802b222c16686f90b82003c00f801b002a1a043bb887b113613643f48f9b0e261b4436c888311e621d2343c88b190e02d4449891d110e1ddc165825d122633fc44d83ed274d1a0623682cf0a96314442287130b82327438083df016a2a0412545538412387208bc163099e1ad435681168653201c7918e6503ee3b02133c2c10aa50986373813109a2384c874424d8db61ca46f141738fe24c9a07bc92f1e3d001e02880f7004e1e74206810b000e1d143b0879b02e60864438826682e71e44028879d017a09343f08267065205ca126c79b0f221a04343824d04c205ce0c8817290e30984340824c90df102424248618dc2199c8e58709185e436a41ccd5d0c8a17049ba4825856a14ca40cc2811e65204e25982b518490fe6259928a879f0fe479783ce8fff08bc3ff8802900f3c8c0f482031d0d0abe5bc92d7141509a615782691a8902ae055837913290a1e1438eb11d6e17d475c4287850e17fc2fc8ebc850f0a1c75948039e1217f43018f108fff17ec3028f0a8fcf2d1c14f89ec8fcb28240188bc08fc71f8c6a4820d1b951f8e10482071aa11f5e0f48d53083635ea3e7c20103ea37cc20d8e5c8f83083476047b983ea396a058c411097602c496a47a39e8631623c9cb4713da2b6416f895c8f1719843254781801a007c07880888ef32c3485e8b308eef0be47e481628ee7128424d853720591dae7d6825c800f03e407b80068ebb2d2456d82df13dd1d6e3d181e48eaf17fc74e407f80fe4a9214ece8b053a3992212c4b108491cee4f4936f16711ce65138c07012e308238fd27310f910ae23681070ed64582210c46d020e10ac8b043818702033c21043b5876a085c1db471d913a43745724711840a3a6a332c9dd13b619944f8470f898242da210c4f309f2179c64e42878be63ad20b7c42102de0a1a374cc9f192a46b236ac6e91635155e2ab83f10da9155e4d083eb133914362e8870e8843042c2864287850e155a1fbc86108410f861fb83e089c3105c270470b822a4e4201ac8f300691b2e1d886ca855b0ab4401453fa22214fa344c6af0d11052e258814a8dd312c47b446e383321e2a36ac3e3135119f62608d0309ba07840ef9219013e0ef4273800b16ea0c8214fc2cf053d19967ce90248bc70a64168c82f05a220da241c2c3103112066c3820b1c210a7e3d685e319fe3e6c2418481246d04362a587b305dd001614f8437021a001431946559bf23ab420d8ebe8c7b12cc7674633896618ca0c6c72d2326063231ac4770d8516b626185ac8c671b548b14619890612043d38bb48c27166c85a42d595fa4aa457f407980f20b52307c59f0b4a286a150c6d90541150e4ca83b91a06150a210c4211e39161e68181e5077a139c85c458389ce45a211fc23f14750b5616a8b7d16c10b5643782d48aff37b484d42d585aa27d22bcc64d2509155e33e88248aa70afc4ec45439e8630d2299c107097914b68a082331ff1137e78b82a08347146460e85350caa068a109c21309bd144662f83468a0b374c0f88dc887eb0fd4671430980560c2222bc44908ae47121f0cbf117ee30141f08c0c89c3131409684aa89bf3b84696834b1db10fde5f086e887eb342c0f88cf287ab07ac6d243d189864a9a1d7c2fb05fa3cf21d0c58f074213721d4c4c512190e966338ca703fa30f21d0c6e102690e666ab8da3083636b21c5c3d50e3a0cc487b4389806626c461e436f8cbe1ce21b1ce291b4e07c4737433b9c4639a40f88da085db06d428f825384a64852030c06110e1094e29d8c8300ce094a02ece6d2342369202cc05900b902360468d1085d3014c47d42a782ce3464273911a850712543854277892a425a131c497218505c654d817116ad094e032857883371a2c0cd42158a5621420c4c1891d8d084e1098edb069a34aa109c343068a34ba0aac1551dc507ce7348e2303e63b52107cddd1a9a082c6e441bd841636820cdc71f1086202a0c6cf611cc105d67718e27041636920aace6d03e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab60ae84ef09ee163c15647459792463c89b45a380d2008225cc343069a343c0f78cf4883b43d432041ff83c626fa07cc06d18c231c41018c6680db01b40fd8209195901b666681ff194d015625c80550fbe1f743a6883500da1d1482584470b45015618084710972118c20e80f900a920563ca81448b5f16bc7594809902a20844048cf0904307fc1018cf2902b348467d81fb1a6116be1048e168b3b0dd42d7859c9013082468b455f8abe42523aecdbb04063642266c25f22461d72225c44b09991b1e29a86c6900f0714601480585722b1a401d0f507751ffe8ea80e68fe333fc3f4877f0fa6487c2199050810f0ce40434619874e3eaa13dc69704f50f0e09582c107861eb430c88088e97269c3a5894285df02ec177924b0f5a122467f81dd2546170a04bc0971629178e25982cf0bc51f861a385230b791c863968720877b3d0c1de45438b62150a3ebc46d10291f3e5808b67129d1f2e1498efa8f9311b44ae45438166101c173854282972bb45938b1b14ee04ac0a547c588c211b44ab47b394920a244af47a59602277c4a78e5f15bd1e6e4f78b4912be49845a247838dc209d23bdc51f02ae43c45e447778a4a1f423b9cc49040232ca398c60d2366092a364c445082a1b22143c2870ffe180440146398c6e18e42b887308ebb147c31b471d9d2e36840f58e6882674d642de40c18eba257a058c4bb238e10041ba80c12392133c206813301624d3a296cf1f1629137e4278f1e896f0ae429642c3896e0ad436c82c302563eec299877b0f523e1c26f471586fa13fa387c4ff1ead050e0a180928e030b1479346c989f21a1436446f985661e920f3c0330df207a40f38c668df3329c0f78c608de3080c6df46e58dca195632a820103d2337a372c6f1040207d437246f19a9e07a46ba81191aa51b9672b81191be5195667081f51a11106e37286550402080c6da8dc5083635621cccc3b0de222141cc81eb1bea106c73546558caa083448f46f18f9e1f5c48f46e5910a0e641028dfb1dba106c77842a7854e010a09dc14302751b5e7718e2703fe3a6a2b3c56707291b1e2ca83948d6f13f413c400f801e1dca058c00f01611a46007870e8717003c1c54689801e1b92044c00f0111121e00784868d0f003c700455b801e156a2d4c00f0b511a160078fd68ca7003c3444613801e409a307c00f0d8d17a60078b9c817f003c05f45e7801e2eb22dfc00f26c516d600787c48b3b003c97d457b801e459a2b5c00f10611406007889089ff003c93144fd801e20b227cc00f0ad513ce007908a89d7003c3e444d5801e4372269c00f2059120e0078f768903003c3484431801e3d6a216c00f1e8110360078f46875f003c7954395801e1402010c00f004104ce007840709761044099438189da4d520dcc2171a2505d60dc8174869f3b841068db8837306e4104820d1acd035606a8e90809f0d3c714804f1d390d3e1a781fb04123ada1a7ce3f04063862181ceb71d3a08346c942fd8e362dba04bca23012e304a17dc459089a3ec217cc5bf0c810a7619c857a84e3120c5528a1084ab0d3c5d88bc707d22f52126c4bb1e6a45d421842219c1e081c6c1419d833a38bc6b7820d1c8506760ce8209040e371a0dcce3b040e36ea090c60f0241058e0dd825282bf2e945c7859f1721051e6358c6d0955048651585a11439032e4518121019622741e188888243032c44e886b058222fc3d9854b1099032e09080cb11ad048645f809d11a221ac1679397094a0b4436884b302420ae48a082990c2622c2090c86b028e227406588d702be0aec0b18077117e12cc09084fb02ba056427680fd23d616d445884890c820fc42ce80a5224e20820a3c12110d6051c4264163824223420a3c2c1117e2d9c4684121828e048445f88d700ee21ac41590f307e20fac1f984af116222d4455935d1171051e04e889c824304844358031117d0486466800f09fe13ec27a84ed215e17a41e08121013a1c72090c8890e52057408bc1db02270acc73b40cb8dce4e5a04ec6e1272d01de59b895b13d629d457e809d01960b2c0188aeb16862d9c59f807716810346272917e8197027457580cb001e027457586d905b604ac4638afd0de243cc415876d096212bc26983df16322cbc4ad810724c2152c3e58b3f108a2c2c8e5842d0e260f9c02481010b82318c59240cba3e22d0204ecafd12b611b40658b2f095e02740658b2f1e3e1fac3e687e919fe2314464829b02262b5c0188b3f095e2d043298b4301fa0b3c58c90330912045c3268121111a42f414480d1161504863268be30b3603d420d930d014a0e5208bcf1f0fd233fc1679033024e3e6c93c867f0c8a35743f58559119223143fd88a7028e03e4585830310720e3c59240cb80622cfc08b82c701960a045a090171119045e23681170966027208bcad700622cfc25f8b410ca6472c2168b4301fa012407a82cf10c222341448a4482270a04163846d020e131c78f8015103a0bc4446903f0fd204a467f800726e5027615c809c81a330bc52240cb8572193c4ad409d8cb229d203bcfbb19fe13143f4824d165e3c7c59b4043a31a34640218bc8803f081c705401b88ce12bc26c87f50f6a1fa47cd879d081a042c140868505923e5c42f903705e21c547f586d7037100562368107058e0a042978120801f230c79888cf05f2) (ReplayFast.packedGroup 6 0x203c82984ad09620f7c14582ef0f362c6c0598fe70b62129c21c42ef87be091401a80cb11ba15c44af911715b6152c45b8ab5108a2c3c330871307ce1704594863706ea47242d4428b806a10942a18b9482e7069c01a80cb02e60a2c492896102560b0401886d9101e3ea44ae895f095e0bae46e8956851725640b9c1a7006a032c17782b302e60bac7dd82c11ee2245c67f827d0516290c51e87e90c1e150c6cb852c85d700d41754173834e00d41c589f113861aac0b9832687170e2c1608b67064d0e2e3d9926713dd0c9e52189e91ef22cea177c1a7006a0bbc175c9e913e2270c3558173851211b40b989ef006a27c436c80cb05660bac4bc8fa70fce23744f342ef81963eec67f87e905de22dc48b8a431e3e2902177cfbb19fe1fa416080cb05de00c45b3927722c22c7458d88dd08490bbe7dd8cff0f5a00d45218b3d052b3c0408941a7806a27749bd8ae9129a152c6288837034e2b8c14a914115dd0b8e1448d24852b0a5401a8af115d227749bd894d18a2069c57184b11f5204942a588450e2617040188aed0e5e1c5c26286e921e2205214ac94d13ba00d45788ae9053e4dec11782450dde0bc20d3c9dd006a4dec0d3854315dd069e05984c3006a2bc457489dd26f6253429784b3101e093c09287e9028a191407a80b510fa1084144806b147209148874149829a044a086d0bd15cd00d608680350dce04c40d38b3912b227a439d8107098602cc0a48145164603d48bb876d19fe170c0894035821a069c59c8959051a00d41718b3a834f043406581a7167609463968250834f043414a81a70ae2290c1448958834f0a5413e872d021a42c43628959034e11dc32686a5165a2ba499a882f19fe3eec4f44295821a0a5435282e2852b0434065818d16462b544ac872d0d1627a417182c70262210c2e085d70bb60bbc12e82950efa1dfc58b87710fa6130c05984070b8e05141b880f5079a10cc8084295821a032c0c68b2305de2b544f482c712b20a5427d847916110a5608680cb031a2c8c1b9868b0e5a0b8c42185c115aa27a41638959064e13ec12e8b090efe3e7c3e9879705290c9e08680cb031a2c8c177c10d13d202ec08942e392b227a49368ae8858b0ae41598aee82970a047d040358196131436d872b006a322c7da8705112a1ba46268442822724dc53980cb08da044c536814b139233fc01887e914ee093c1258f1f14f229c445b88dd14d60fcc03b414b94d2272407e814a84a31b6c26287650e0908de2e0859b22f505be0f391650fb901b610b809503c60aac273806d21e23182089c937139249dc3f48cff14d2044c0a5cfbb14cd044e534803101fa29dc536811314f64bc40a5807702de29e40cac2d110c505be07e8a6d01961cbc46e8fd514e219346ae87fb114e170407a8a6b261a0364193414b94d200c453b80fd14da044c53d829f25e212c41f888230b42181c3f487eb14f233fc32287a117661f3405a8a6f0b8224dc972903314d612241c682ff0602472c53841138d160434373807710461fd43f787b5101a20c42e090af0e4e29e415d8606821b052c089816f032a04341288a6f0296044c0b78195021a094402682c5046e1cb42ef896a858b29dc3738f7514dd094602682510dce03f41628a770d161cb47b085c114ca29b445d811114d63e7c13e87ae858b0aec163872115b109464e582370e5a0ae44d24237939601345768b6712b904360ca814b022605bc02682cb021a0b9411b83c315d908de39682b91dad043615c810c83b70b2c05d814d12a61dac127410d83b63d843738f750b820b2c119810d05de25520edc04d09660ae43e48658832b052c089816f009a065415a81db0d4a4c5c98880fd0e462c9c2e086d483b7013411b80cb15da2534083824f0fd233fc2e1818d15c906560a5811302de01340ca81db020e093c3f48cff0fb608de53386a514ed076e0a5811302de24dc0cac04d032a257435283c312990656165804d16ce093c236810d18a21fa411b863d19fe193412e81950d4a4c5c391419595da1f2c51c416f8296044c0b789ed0e5a27240ca86a513ba2a5435089250da611b431e8b870c9a08dc41d89c2832b276c15c89c9058a249412782811f4905be0a58113267a1fac2ac869b032a27240b782e3201e4c4430e92b70c22076c4f386712572419407a82ff1ea6106a0edd2b70dce04c42688411097e37520b7d33d0fea1ed43f687710fee1fa43ce869b13b60b143808767045e270c14b816f124906560a58113267a1fd43da89dd1efe26044e4414b8196131401a8f990db61cac28087070e0a13ac1288765029627748af82b31dcd052e018814a822727bc0898b290eea032c0c6cf75094a1cb42ef840121fa065422b838a82270f8c58e8a7900622d1439680fd15de076c0c6811287c7053453c432788123e420a6c37307c60b2c05d87f1029a209c21f832690630fc497f482da64e392c21b9068904712c44cc482181a64c32403c4691e1d1b2606586c8885f11dc2174781802e1e02134c6e104d11b1e4038c78813b05743634035813a00d2344c42d0955161e95885868c2b032c41145ada3ba16b20d1c61503450e2e1c586888ca71ab432943cf817617441e744fb91d20972206c40d1eda0e52175c2b305d513b6276815909f616f44df47dd80661f740f481f719591f7665381ed1999)) (q (ReplayFast.packedGroup 6 0x1a3c00d892513ce12bc78f87eb0ab23e1c20f82ff006e2a3405983c9268e27bc15c8b72806f40f4437827d00d6291a00dc1730c9602c434787c5002a001c07a80fd059e05bc26c87e90fd633fc7cd8bb30c8a156400d87fb083e0bd417f8513006e212c4a990bd060a254441c901910de25544af8cd90172173c2e580b70ca203a4825403785ea02d42e0868f01962234210903324f209f401581270cfe40f401b84011ba21fe41ec844906f6159c7bd4037806e42f4454838f160900de457838f1625006e00a87c502e602c407e816f09b21fa432280b5176617047cd82cf0d1e001c07a8b1512ae3144446927904fa0a2421e903d14822c1c2b883ed02263dec5cc84490ff22c8200ac00701ea02c40b9803513e2258407e816f163e1c7c13e828105122b745258571185e3dec58884772705001e26380b102e60a6c01a8037003603f40b781491ab61f1412584d911aa23644b08add166a1fa43fa8281058e005481f80910f6a22341788129000d092e00d8037006a05cc05880af01820b3c16886d101fa05bc3e2825b03db45045674149806e00d40b980b1015e030400d80fd0c9a0ae40e8864f1f162b72057c72f261a11fc05480d922ca169c0f18c9e803700dc0588173006a17c406589f1124a276c23682c922b227bc26286e111ba1cbc9868821015e279c38280d90036194c29f89e0806f02c40b980cb006e05240f689ef098a1b8446e872f07924c344f3847f0e0a278c052859b04962e8a0f6c1490b8205cc0588037006a27c4492846d03b61fa47cd86d1150e1c4a0a4c173016200dc01a89f1124a11b40ed87f50f6a1fac7c387e91f36044c0a48f0113ca270c20082450ae218ec31b872f0b3627bc25982b90531076e0658f1f264e279c24389ee829300d44f881130ba22a1c0588173239e104c368831713de0f244f1403782e600d407e80370802076c58f81491655076e1678037080205cc07e80af00da044c0ed8195162501b60b980fd00da044a057c0db261900de0b980b101fa05bc01a80cb006e170405781ed22c21fa45d98b1f1692131437088dd0e5e4c3459a847f0e0a0294125859b1909092e2ee85d9090507b60588035019625844af8d5d05d502be01b85c102e603f401a8113150e07b44b08d5d05a202ba0f6c17301fa02c40b7803522c231443f48bb3096e2c7a0e8c2b90dda258460c85e282df032c2128487222d02be05881730196254c4ab84bf090e11dc7e6857912bd00de0b980fd04ae02c401a80cb02262a1c01b80b501221eb43f48f1f015e20b40b782eb12bd05be01a817301fa02bc058846d1e0231448b09277049628fc1778424815f258493b8b1e812333fc322825d12c100de01a8a87022605cc07e80cb01e600dc25684c5097e1f1426c87eb1f0e01b40ed8955162631448a0406d963a05345944037806a2a1c08981730262051405480af01b2133411981d100da085c048816f00c20ea401b82b90d9e2d241e78b2880db26fc639806c83a302848b689be81e704c43fc83d90666116424980f30b6a0512058c173006a02c44ae89ed168e0b3c59c854b18a21e4c07e884516361c4c93b85c10fd2191405a81d103da124c950872283db02d409880cb028a02bc06d856b01e6376c39141d1806a02c45a389ed167225740b980fd163649dc3f48645016a0b3c628854b108a1c4c2e080cb01ea1c8c2008f390ff20f64199837d09fe1de2058c173026200d405889e912b22cf439d82cf098602cc6f281450eda1a8a058c173026200d4065846b006227c4492827f0cf607b44f38411097e02c44f08409116e11d47b289e3096213643f6884f0fee276c23986a90c9a15247ac8f250c9603d40808313148e01ac1b6810f9c361154196840c816300c413f81ed13ce249401a89f102e602c442789db021e27bc54389888163032c3538d9707ce278c05889e4821f00c40f689e7006a27c433d892508d605cc065869303a2043c23986a90c9a15242a78fd517c6270c30890950c25043e0188035021e27c20e8c03103da279c0b984bf0822249401a89f108d604c4224845506a60ea44e1824503a22f8c32690ef021f2a1c08741d188aa116422486930822032c2d886130f4614dc198854503a2028413441ed8062249401a89f10cf605cc0658419095e3c7c26f87eb0fda1fd44ed87cd0fee1ed4232847313de19343708fd517c6192c7fd86110b36184c4f181ed089e1154196833107522a348af907883db00d44f8855f034f0a544e14173806a05cc59e81a702e600d44b089f11f7633fc3f482c1019600c45b39161168e2d2446e828a82e71aac0b981a7006a032c193895913d204ac937843b20a62ce43d48f8715aa0b0c46e8b3b156a0ad4412864d054207b437942c3834e27a40b9905315aa49bc59c82930ae2041c7fb8679048a2cb41618b3b098a1cbc4b688290dd24b0c159838d16110c9e0d386d90d5605cc1228185006a17c4193886d10d22494236838b13ce12bc78f866512f61fa43f587ed13da3e6c7c387c70d1e0a4c38984cb0b8210f433f8683079a2a544f7863306ae123432b859b0b0a278431c873f080e201c4f143cd82e615c412281a7098a1cbc4b688290dd24b0c15989e1071b1b1c37b438b90d221b436c80cb0832138c4f788dd13da0acc4bc4327834e1b643558173006a04ac01890f31056) (ReplayFast.packedGroup 6 0x381c103822083db07b41d2426599461314986814509462a5a12ec33b03ea088212dc25b03e207d46f8425b9bea081c6f742519a2a07ac1008e6a831b06343dc424b9a2a07a46bd40b79afe02dc6d342458e3a06346c64221867635e40f78d62841f31241d041f398ea31dc25541ed987207ec61841db83f635920ecce6d07aa3a6a0e8ce2d044207d40f78d6c835b0f9458b41a799f207bc689419599aa00cc0f78c74831b08040f48d7882e702cc89b416f82de0d1c79085b90df630aa0b7c6ff076616ea0b6c4f903a902be0578d9a82ab38c46d882071da903de2ff85f901ed053e6a38d2f03ee344a077c41701de1e3a02ad0f500aa0ef20a4c79902d904a609483e907e62c8a094cb0907d62c12093c453089e105c2d1406988921134034406d80da07ca08ec155023a07dc1048e08823b3a0c0f78e3a82373ba469881ad1d8d043e6dd81f51d0503ce28280f282131bec79041038a4a32f2074c0e91afe083474240e983ee07d46df401f86c6007c0fa80e881f7380c6ba82071ccd03de6e18eef040e3902079cd4b1a9207bc6a640e983de35a2060d0f5054a024205cc58f0a4a16f205bc1e91b2502c60fb8dc6815f35d40f78d5e812343d44058d3d03bd020e5428cba803f007c6bf407d8fc6083a01ac035193d01b603681f703de38c2036ce07041239e202ac1230016448a01bcea50f823662003c037000e032c02a8b01098a1b8457d89df01fa00c457a8aff11ba1cbc0578af90e0a11fc07a83d30cbe1b342d390bd1c9e184c2ad8af30c520cb47a74055800e01545818afb096600dc08980cb13be253c018916115fe1fa40c686a519fe2bdc69a8aca80ab044c00386d100aa10042038afb15ee143457a40558da200dc089800701962bec25989df01fa0b8457a898d15ee015457c894f05be458456587e919fe186c12e85c1016a0f6c1ec80f306661c5202ac0070da2044c57d89df05c200dc07e8af5131a2bdc267803115fe032c02a8acb0d1e01b423c856f2076020c17b832b00fa13f4810802080db001c3688afb13be00dc07e8af500620154565846102260b844c68af7114a22842f880cb15e639cc6cb83ed217a229c3f487ed07f203d432b865119fe3e6c3e38441087a1a0c389880706a217042e6802701e61cfc22380b500de3dac0a7812701f5015600382df129d00de0038afb000e2b7c08989df05ae032c0188aff006e2c0c12887ce806f001c02a803715f1015600389df00622bfc06588dd0f4900de0038adf23d2277a01ac32922ca110a00dcb27051a255200ac2330225001e01a8007167a001c4f480b102e604c406582cf002a130c05983c9080e2cec368801b16460f3c089401ba06a09942ce4015800e27a44ac8107059e02c40b980cb162e006c07a8015165a121c0808103167600dc0358055023a1db467f8bb304ba170405a811301c202ec6ed8b2280ab01ac21a847120b22c2442080850ee2290c144811a806f001c05880cb02e60054596848716761b4458b89e9059e00dc21a905900aa20fa01bc007162e006c00a8b2d020604040588477097e104407a89e912b205cc09880cb10322b543c58037081215bc849810f16b500de05880cb02e6001c00a8b2d090e12fc4ac8131161200dc2b8826f1486491c144806f0d6615f46944037800e2c5c00d80f512b227a440c8ad50162032c0b98015165a121c59d86d1006e1dbc02acf87228100de058868f01ea001c4f48959020e4044171827d148619a4122879503b100560038b17003603d44f48959020e0b3c058841908ce00dc00a87d90fbe33fc7cd8bb30e9a097481990110212049c094827d0512290c122848b099642ac33f868316120a1458b83010832230445e90a90226173410f80551d5e1cbc59d4015896a107c23182ff002900de25a800712b2119c20c801b01ea27a408388c1117a0b3c058806b007604743f981050eda1dbc0748cff1f362ecc2ac825d2066107c231848b05fe144c1828b09099611e42b783fd0cfe0e3c591401b8162001c0b980af16761b444f482cf096e044a00ac86f1611001e0b980b1006e03f400380f5002a19343fd80350196006c4b0895312ae0b3c243819512bd006e0b980b1006e03f40b7800701ea005432687fb006a1c7c210827d051201ac00d8b35149612fc23b82450ae21e8c0ec401b82e602c401b80fd02de45843f4800701ea1084035871f051209f400a864d0ff6191405a801b162a2904122857103b2044c626814d01ce1004590401b82e602c401b80fd02de45843f48645016a2ecc2e087eb1f0e001c00a80cb090e0404081801b1f0601b200dc64d003500de00a864d000e03d40588173006a032c4f8892508da076c3fd87eb13ce3e1c24389ef0966006e15c8f6e802b02c40b980350196005400d8487006e24944f7824f0fd21fd47cd87b524a2276c55a81a6806f02c400d924708ee05cc25f8015000e03d409880fd059e00dc3478091111a09f481e826f1ef50246058817301fa032c243803503a2257a01bc173016203f400d80cb090e00d406081d1002a0b3c05880cb02e6006c243803501820b4436880fd05be07b200dc015000e03d405881730f8a006c01b80fd059e05bc26c825b0fd2252c5678ad31f36223485e927904fa2b3433c903c806f1f1449289db01ee279a00dc7c5002a001c07a80b102e6))) (q (q (ReplayFast.packedGroup 6 0x147406a8edd0a06061c6d480d71c5600bc00380d1078202f41158ed505fa3bca05ec38701162acc05e87610f7a3ca4558409d8136147476e81871b5200940718ee3070e0d7c72880d5018a37742e0822d078a2abc97280ff1de5026e0c380d70c8200940628ddd000e333466781631ca203ac0c281cd1d8e046c777809b0a6a027417c91931e960bdc2bb8ef30e361acc76a864b0456092208dc0c51bba061c6d4808b02360092075c02502d203146ee8ccf199a001c01281631ca2035c71581871b52022c0c580eb1dde046e0c9818e81d7035c7158ccf199a001c01281631ca2062c0c38da9018a37743a083391de623f41df87511de21e144e740d782363ba407580c51bba064469880d7030e36a4012852b1dba0d2c47e87510f762f340c740eb81d608ca0c9c057045a3192075c02501d606bc003824681d700940c78e51032234c401280c501ea035c6ee8007048e06fc0e18ec71dd2046437180eb044608b41158e711dde3b5415191928323037c01240d7804a035c0b4c0df1a61035e06b8ee90237055c01240d780d606140628ddd004a15240cc811b1ca205a473880d70225063e0728ee2830f036401240d78452088c1138eef1ca233bc76a4025999a333c0c38025012a26fa053c58303c50096053818501ae0094728418781ae394405381850321035e17780a71d3e063c77785fd060a3b8c0da8244814f03146ee8e9f031e3bbc10f8007014e3ba41828a35033e064c0d581a91c5639446988ec708a213940e240a79d3e07fc72880a71a62035c0c392091c55035e0538d31018a377474f818f1dde087c0038a350bfa3b8c06b8191804a11ba053c0c51bba015c74f818f1dde087c003806b0322479451a878d0f2217f43ac87530ec6029c77141ff800e3334667853b0302094c176801109ce07fa012c0c51bba015c74f818f1dde476c3c687910eb21d4c3b182ef0bfa0c147718219242e038401242199dc60724053c0db004b34c477180c51bba3a7c0c78eef043e001c6d4808b004a23f405e83390782029c205418f800e333466782191ca20e34176838d0432394474f80c51bba001c774818f1a620e3c0738bc90f3e33dc1ff83fb1de6175438d8edd1daa0d2c10e8a9904822aa21c7c0db1dc61814177438d937e3d4c23742338f2a37ea10cce9f018a377410c8112814f0e0c05340c5819e3b8c0628da9071a3b741c383b9019a3a7c00382331566090454d4233818a36a41c683b9019a3a7c11a8ee31dba0e1c0038233177d0e3606680c505eb3d0c237424581b611ba11fccf1040e338209dc13b226a44dc2c7823f20d646b431285210b7a07b490984c321ea07846ea82f50c86109c19f423fa26a04ec37e91ac827704ec37e8244827708fc89a82170b7641ac62f81e7073e162c09d423f847e091689a8e46847f44d429086250dfa085c62f81e7071e16f41c683b109e213d41ca86ad0d6a0914324823e872b1bf489a821718be079c1c7838d09e245d2122c4f509e209140bd8066871f162c2c6813a871b44d437e821703ce317c29085bd073e04ec32182dd81960e5211fc4ff067d08c616e823f154608c452c425989ce1314878858f027203640f3851083c3125c2518131012102c60588e87041a361a015c02b1ecd02c60fa80b08057070c5e481e1038615d41c685930836325c0da8571030a482434d838f00ee2b9c57c82410566392468b8e8904b200aa1dac2bb13a6250455f8a9116ce2ae21d9c4d101210e3e28f8c1104bd0e3628f8477107a10ba1c5c78f273107160e2920686c7002c1b1437f89820152146c19905190dee29082ea86c717bc0f142eb8b1e16da01bc2eb006d043e1008dc080bb0174087820d03ee35f21abcb4d00050d4e56f82b716010d460ae84ec82a331cc07c81508677171426b43318cc619ac1ca4329840233a2193c203041a3382075cec71bf63b0c7288d3101d6009c02987aa862f0c5c3018756862f3b843008e9a860b3a7c77485fb1ddd02de05b8d071a6d0bd626183b4848b187c30892e90b51063638e818d048904a609482ee857f11dc2f041f99a1e07e4672428d8a120a32080c1011ab5078627b81e0852325dc4c382bf128503fe31686bf264900ae74c802b1bee221408c80ff0ed20a42177c00700ed0bae175820504023bca175cdc7040636ba0b8c17114a5025604a814105550a361a58531051a1552171c12f06fe2dd213dc4fd04f50b8635d8c6e85bf036498642d18576214c031417d9daa1804769406780ce019469d817c8443088419d42c982b205744df42c38dae16bc10181fb1c75094625283d8849709441254275994609d2150c4c50e110a66370859684131f945de41bd9c7a081c6de415582aa06f410682091ac506f60de8e22815f02bc5ee429597c644d4986428d869620043a982e8818f345c0638d8a851701545e440c79d3e3a746eb80c71d3107b60f683a50402081c63042858946016421641278386091a051c4a3093e028c093427f8822105c957427d81b2104420b92af128901d67a1807484df09bc61e8c45040630e2137c26f0c4e329a137c201041a32b203ac49104de128c0a2844f088a011c03a836b0a3e097a137c44f088a09bc605836a84df113c222920901ae0d9207dc03301f630f40f48c3881f707d40f58ca6815f02bc0fa80fa84bb07bc618422184ba) (ReplayFast.packedGroup 6 0x9ae14382ee84d30d2c002425784ae44da12ec6e1098a0f4c89e4257a42607b41d0425588de4acc89b42538d660002127c2ef049e1fd43da885d0225093639980008493001c39942458656001211ec0070e6d08762cf821c83f3084c02e80e906860d340fc8d38847718dc83d8bc8846f32bc0a242339e8644da116c65519c6345c115c1eb1a15089e87a8922844b11e44c842218c3e393a10fd17905dd087615c802484331dec4df420f86d200120ffc737088600dc88591ac83e7124c252870683ab0dd48658004839b0fc475d91b31045052e37b8625042504ae2dd82b90399001600282ee822f052c82b400593c20014566895116122bcc1638111047629aa002c00503fe2c42002c117000a27840268b08800b278408b825715e62c240028ae126221bb42f882b90b3e39ec012400590ce0b0409582b50da6204c1218b671f8e33fc3d380050fb506a616087d6822f2c240ea8117161e3d14586411783e62c3c08b8fdd0351045e5878af3161207cc08b85c1215e083a08bcb0f0576045c39481a995e6083c5844117961e2bcc5848117043206a411d89d1151e1f5c49f41a9961e3ed42cd8b090c1220441e38fbf160a415c0d4899684332bcc1f58b050352083e50a8aab07862e1208bcb0f15e62c2436d84d1006227444fe823b041e0fc4509867d022d083e36d8fb5046e496a0ffc11312a20bbc4f08599161107ce58481d5806227820e6c5a500490446088846d050248920ddc61f0c4206ea0e2ce9b1a2e0d1474c41bf8696369a0ddcedf1a660d1477340799596252c56a8a3700f22b6c12787f50f6a201203cc07913b5041e39481a880f32b5456581bb037e28dc03c80fd047a07140e681d508da041c91282bb059627ca0eac96f12ce1ca40d48939029a25a20e6caad146d071651b8acb047a0b3c14f8aad05e101e64b1883300f20a24236810716a620748018a7c83570b3c0d541bf959628dc177894b229a090c1449264837700c456c41ab853e0bc2063c0db018d05fe102820d08de10242ea8ea50c56031e07080cf018d05e60bf8179004900d601a81aa835f130c19e8144835746b489b846f0dfa0dea02ac77319a900d689a8f43006a06ac25d8054835744d47a1803506fe0d8c8994035806a2f2437e84e9049a0cfa0d4d0af0db63ed426287050a42197c06584d4834b032c008800b226210c20cfc40b019e0f720ccce4f02b5064e9ac82ea813f13040c9809f19ad06562738948832700341d0809f19a9056e0c9828f02b60e5a0c9cea502b63b0200dc195003612aa09dc13b08dd064610082050049063e57482b7167500b6016910b0b16163461180fb095506261938d20830f0834786417f82fe1c446d2417f841a1d720bcceb3040236ea0bbc49d03c105ce09e819c82db0a842629135028905a66d382050605056e1018552816302c46c2411b86f24b7a08acee11d0207bc71c40ff8ac2206a075ca4f138a24c452b82550fad028e8e5873480af44dc1d589be806700cc1c481f504b900360b9800700ae003439a80cb045e03ac05986410b561bf437d80a3167a27a44ac87b70df22b5406f8ae90c9604c4348824704d205e40b640a381660bbc05180cd01ca46941f983eb13c23cec4f240a3816603f49bd80a281d700345818afb0166277c07e8adf05b6028e173822080af02cc8cd401b893a32840f9400d801a26fc89b81e709a21b6c09c8c2a801b03647cc800d00363f7439482e506de0b7c0988f8080370fdc14b80ae801b3e64123801b039a072c0db829301b2039406691a5003e00348cd871b00ae0742006c11b003e1b6c7cc80cb10a6028c13d844b001a367c0ad40a38f063e6426080a30c8e4aac6b040a39f320dd4839815a803703fc0758f99048e134406580d901be033432085b3003600240bb81150552075405192d08037039406c91a50c8203340758f990196006c2168b5f025215b40d1801f02b73d3416a81130596466c38d822080370364066811b01fe03948d280af0c82037c0758f990d2e134406584c1028a056c24f839d06ea04a417d82730035056e36d84d109c224cc0248020823704bc33940ff81d63e6412386db0196130422480b3015e037c07280cd0e16046c09b867301fd046e059814508620f445af831908f503fe320844509a2032c09b84ff229e1e3c23d83690346006e0e882ef0226172400d8af681d73e6412386db019613042c887290bd216ac38286b90906038e0bc80d781be0752032c33508ba01942a340c58d761afc38140bd84ea28ba04fd19b0246027c26e90f509821b840f982071896083a04dcdb703ea39fa038c11900a5015e2fc82ee80a708948f287910ea6014c038402f878a056a012c1911a62009404d80571dd2035c71580c51bba01440728ee3030e36a4017850b069a0e1204dc0571dd2035c7158025034a05a202bc18701ae1904715802501361394273851b00ae34c40718e51037605fc0c0801103ca02f40d08ec704da09ac7f88f3719563bca05ec09b004a03140c380d700ae34c428e8edd0a0636a4715802f017a3772071c025018a37740c38da901ae38ac017809b0a06147476e80571a62062c05ec18f013b0d141c3891511f9015e06b8e2b018a37740c38da901160094071835f1dc6394402b8eef032602740c44057818a3774012835f1ca2015c0718ee30136)) (q (ReplayFast.packedGroup 6 0xec4291800700bd003e01f800f00820c8c20885230d960ec4022805f00fe0d4404a80a10e1a187c2b9921703310286007803f0082102436540958a46214422a832f085a1f8203fc00f007e01041d8852300be1b2c19184750822032c8b28e4f0c3e025431286fb0dfa1c3403f8bf308aa050c2df408d86d60012020c03f001e01040418519051d020e059805e808300fc007814b000a102487d8485008244fc1098c7d0331017e2dc82590b75010e07c8c73055626fa01fc00700ee003c01f802504f60c5c7a982188083084c89f9216807f036c007c00f004a08ec01f8041000a017c01b8043268e05fc31581bf1b45010e007803700be0104002803f004a08ec2378bc911ee018420580a101062f0c021851f01461acc150808d26f2158c26940a38412168457e40a1897e1e8c22484770e6e1cd409c82950a52198c0678d030281020e020805f001e00fc01b806108160014012823b08de2f2404180cf011a010c35987371e5a33f42c1829501331f540f24043804a05a4063834b00850236651841b0542054a041c00f006e11bc012804100be00fc030840b099e0f7c1378bc908be020c14a84c50121020e01b826f13761ccc4d1813f024209840d4815e80c309bc2378bc904ee00d426181af02720a8486a89fb0e66161c22f826080bf0104002803f001e009411d8179038a0d14021c2051b450106007846f007e0104109851f008615cc0b34043801e01040738bc9004a41ec13d80768083102403b800f08de0a9c1ff8409001e11bc5e480250082071c13a859503c603441854041801e00942d08409000210145e483ff014200fc020827519ee075a020c26f08de2f2428f85750f2a097c5fe87370016010458a841b22ba0ea40f2403f85ea003e01f9137026a010c8708043000a00fc00780b7037607ac1a5822a808700fc09a91370a4a03ec611840508120ffc06e85b90b7600042c682870dfa0d1c02f80611776097489b90a9026e0e6402190af0105017e0678134801f04d406781350c42003c000805f007e44dc1ac8361080a16ec14387a31846028c07d83470dfa16240308405008704dc1cc8abd0086025a02fc135001e0d6401f913706c2188420285bb050e1e8c05180fb00021bf42c6858907fe15d485781030732033c030825d0105003e09a80cf026a188401f913700be0a1c29280fb1846003c00086fd0df61af42c185b90746186409b8d9c801f00fc09a862100be0a1c89b86f5011a149407d8c23001e160c2dc83a3006a00043d186fb0c3204dc1cc8abd1572010e01889d2801f00fc02f8287226e149447b804308b61ac4357800f0e09010e01f9137008604d4310803f226e1bd402f82870a4a03ec47b81c70ac617a404c80c30b7216340cf845904ba0b9c13c80ac818700fc09a8621226e1bd4292856300be23dc0e382870bd2023407d8c2307f60e8c1cd84f3006a1e8c12e81370732020a04cc5890bca0fec84f408395762b044a089d3156e15fc548405f826a188401f913701f6308c2dd88991f8a020c1d383fb0746162c0ca8347000200d439981b50d621af44fd8e0d00be0234098813707320ed202fc09900be030a09ac03f226e3d0c09a803f226e463c1e84135829200fc89b852511ee08cc09a81e70546162c26980050aba16e2119c149007e08cc2dd42a385460762115c22b19c5079e01f81d9026a079c00282a3838a08b41a281eb9b4607ac73541e7807e44dc0f380428467187c22141e783ce04d40a48fbd007e076489b852501f6308c47b8575227e16e42c690cb050e000437e8233008e0e6493f869d012d0a1e37f80008467131434441e7807e44dc292800904bd04ce24a858b09a604ca0a4c213026b00fc11940ad80c60b940c6403f8ffe04d401f8149074e0e8c2028005015a442c0f383a11996330c1a58c2883cf309c660834b199102b609a800102920e940f387330b1e0e9c90980ac83cf0e9c12b4149826a00042dd91b50dfe095a09ac03f026a05242048287000a06642ea814a8293039c83d863a826b00fc31281e6807f00fc09a861f1a6504d62c78fc5007e309c61485190b7213041d0403f8b1e00fc00287ff0147146431084050b7100fe28c858f11ee0ce48ea80e70c423f142dc84c10736000401a81350146134424087290b0215dc0c285350a761c9426e829b05460a9412b8cb518a6334c6688c81038e014401f8149196d028e2c786211f8a14642dc839b07461cd405186bf0552079400b800b020a0062154c58f0a3216e401a8fc5261a09741d286c9020504d62c786211f8a1bec28c85b9098232a4653813484bb0ea412e9212853f130414c8708850f0e8c310862508061bdc002427584ea3a843008eea8377345c0dd8e9c8477345c1028ce283cf039c8ea823a82df343423740ad818202b20a0c4d507b904e639b87350db60a8204ac0d301b205bc04a829f137e317c0f3813902820d1c0658286853f3434147c0db0425025606c816f051e486c04a428f82ba163c6a08131050f02cc09e80db0282084c38686cb0646112419690cd066204ca0b7d21702de485c0598287012b31cc07c8094850f187c28c8f6282df26fc62f81e70272187c28c816e84f709ec30185f51d4109ee74d85f71dc9062e0c58c8083770d2c74c414b8376052a13ac5f70be63a72109c36904260012136c2c506a5) (ReplayFast.packedGroup 6 0x6a451840538a9a090c11c83551539014601a8131025e4ac400f83a3004600bc2038405000a0fec1ef80b300a201dc029805500de3dca02ac2bb048203aa029c00500ee0aec2cd805300aa03ac49a8a51138e0acc299405580de15343a5892a80a711a4398834b1a29014601a8131025e4ac400f83a30b36008c0178407080a00141ef800f016601440048231049606341a4834b05b21cc45014051806a04c4097802f003e12a40598405080e008c2cd800507be014442985c100a608c402a806f00ee0a442a684690e61015603b860910223efc44082af25b2271a029d2b103190146098812f256200bc05980ac806b02cc01184c302060512011c02f0166007c2038035001e00240148405000a130c7a180610736448c8c78ba9028a128c24e8131004619541258399069602dc0e380418dca26141598974807f2bec4a787d713bd00f63408eb6805f039400f4029803e039400f8407098602cc01b844300aa0e6c885825d1915007e0598f43003d009e754834b1d61007e1e8804722460ee2007c159007a003c2bd874902b2003c2bd84a7098602cc9a9400f807a056426180b3028a038489183b9077634341bc808500f613fc2c9400ba26e11bc54b8d030b1e1bec3364009801e0364004800b0052225c01f804100a2017c00f8e251b92009c70280950426469428c807d1bfe088c02981d1070e022c01789b30ebd01f60148009003e025402082130a32319c634803f02c6003a013c00f01ca01042c78029003e319c6348009007e084c0138fc480e7290c07e89c2803f0024007801f00e6010400790f50b1e00fc0048fc517a603944994073807e003c65f80510016017c01480f303e200247358517112e003c04e807181ca469202fc0cd001d01460078051019a3532029d09f001a1f42028c00f01ca002c01480091b46010401f8897001e084c6d28345000a146402880b5187a30fc1238163030a15d46b8807303461d3c8fa8daa808300fc00580090052225c007802500a60254109817511a60d143e187550082017c03e8051197e01ca02fcced048e35c40c28d268083009446987c30eaa0d14105804100fa33b41238dff030a0ba2020c50f197e027201fc029001e00fc02086310339014e6d1820b1c490106014803f001e0024109862d033900fe0048041001d00a6004800f005200fc020c6290c46084a01fc009001e014c00f4029801200fc02080250052003c28f81c3060e014c317862d1b5e394c77a8ee70ba603346f04053824e003a020c00f0082070c123862d01610106004803f803e003a014c00f01ca003c0048c470425002e00583f50012003c07281570425002e007800b0b1e00fc31180291f8900fe005800f0012084c3148c29184e048c26e80290b7609341d3907c805330a46138027850e0e82011c52522160284038400b801e338c0128d330012002c00fc0e50425002e007820b19e618b40934009800e0024007801f00160114024804b05f219040728023004e4c340ef402780021cdc3598a4d00ed008e6518025001e0a84011401f8012003c00f8027005200fc85487430a4e0a8406c8c930c8100fe262840501660eec131828302da43d400640298b260c74860800d053e03940554027803e0024012800f049a3d0c01380230c8213440829131082e04fc15540278166087a011c0e5043e098c337401f803e0024012800f01b203947a18641044e087a00fc009001e007c06c80e5019a000401385d50c82008c0ba4027897e098c21c4023863e41541f084e5054204e40838f5104a1007e004800f000203647a1830d062612fc3208c3301ca007c09c86cd03c2051200fc0cb08ea199c15080ff09a500260078523007e001c01184110082009c1438029135e4b042dc84d31e860fd403f834705c6002486d80010dfa04dc7ac400980120c542f3800501ca160c00f4029804e010401185230632017a013c0410046001c01f8523001e16ec542861707021f442db83a3061a0c642c58005004e00a449d807f234a03bc09480bf07b100a60518028804f008c00385bb0632148c020803f004e00a612f83f4804f008c00385bb061a001418c83ad0746148c30b8a85008200fc00780a31276014c01380291be1028e12f801fa34a0d3400f40418046148c0038f63061a0e8c02082ea80e30ea454b4041850e10441d084cf0252331a011c007007e148c020859306420c6c005802300920e8c1d6839d0246014e002800f234a00341fa834d150a19b43e8801f16aa160c0ca81d11dfa02bc0c280710146014c08c825b1aad028e72281f11ae1014e0298df51a7e14541298e7480e337c470280711bfd0106020809581ca003a03fcc3f191e07c4634405f84be0032020c04100fe017c0978131256204b400380010622003c006809480bf148c00383ad0002028401f800f1e86028c1758ca500bd028e1d6839d1a0200041c18339001a05748ea80c30f1e113c20a8c2718ce30f4629836d075e028c0d840c3867211546148c3f17fa3154634836d0d7e06c40d08cb8814714ec0c540a18942126c2548108812b0e0440b873716fe091a03fc3110a46097a02fcf4307121e3a020c007007e148c0078c1d0b7616e47b1912d215216340e891a5219601dc117930d019a03cc1e28041178e28845c98533134d01061f885571772285c2998b8a807f)))) (q (q (q (ReplayFast.packedGroup 6 0x24e2b2800481230c3c002408f8ac20012041c569000901e61ae800480eb11d40024073865e0012038c32d0009019e23c800480ab000c790404f800619b2021c0031d25010615c8008806b17c439b402b8aea0012013c0670301007e24e8144801b134434a845c8007001c262801f004e003412b801f231a007c013800d009e009c00f80030a3200342629209038e00d40048f43236a16e4611844301f616341a386fd04ba04dc5dd83990081009e00f91650006007c00685190442020a001c01f0006036c06980270d960ec419180450a461c342a8845506560cb40658475098a04cc0498e1b22da1382013c00301a6002400680db004e07a41b48005003e00ac0218055068a085c7404055842e39f2021c0d3001207a40dc402b81a600240f480db06d200140158343069a085c687402b81a6036c10b8b50804f0da4002802b0086009c68e404386860d3468d402b86d200ac002402f805e0d2c021823e809f131412b4043801207ec1008cdc805f00bc04a81db1b1d00be6d18e2503fa3a62001c00d0006131412b801e8007007c2928003005e000c00f800d009e110c0218405081246d2027c003009e10241ad404f803e1bf4004800300ea149400684c50dda010c20283ff236a16e461180b70caa30ec1a381251e860154125813707320c243df873d162a141c32e865b0d362b4434f840f0c7e025c2648a1e8087000c1b482ff008500ae7588d1f068a3aaa001c01f0006322400f8035001a02dc8da859b001200ac7518625021d000e00f8035000a0584006804f06860d2c0388073000619548da86251a46080467540739912007a038c01f0a4a003447b84c5001203849038cc7198a3b9c0ec857b0df63752027c01f1912010e00f80351e860034004824b236a00ac3128db70402026a015c01f001a1ffa00fc00d00860014015801f08de02f47a18071015d007e0158043000a003406d80d30152002402781611e86007c0018027040601ca00fc00d000a013c7a184c5003e0a646268708809f0b0c404834d009d00ae0218005001a00ac06d80d3016600243fe808f058601e4404408f981600ae0218005001a0b24262846f17920a5401b800f1e86482405c8179019e18ac205808f0b221acc062892100561b7c36e84f926f1023e09c85831e5a33f404c4043801a0b24262808f008609bc2378bc9052a00dc28f809108120ecc49087350ac2134a048c00d008611bc0479209052a2f2483880e68087023c00684c5181602a4021408f801a131404780db01a602a41b48f430085023e006846f17920a5462e407186860d2c0bc80e1016a002202ac4750f4500be0429206801b003406c802f00e200bc06c800d000e091c0e181c11e8603941b48055000900be87a8c93005d014e0de8ee6805f036400684c5005e014c13e829502da1274048405381ca05d2017c0d9001a039406f8009005e014c621820718d900be003802f2369014e06c800d098a05d413281370956014c662408b801204541b4800516a207bc1ab407780ba488c08e405f869e3c1a02ac00900aa02b40fa8b5080ab3b846dc81f51d01003600680070116001403b83ef07e62c5a028c00900a201541a28e3503de39f202ac1a70011014625c8008803f002402a814f00be0d140fb8e7c801b022c1ef84c5003e02ac006829f0166098c11b83b8801b023c1ef801f0116003402881c101b200340028f4303f101460068d0d02ca0354028408f87be007c055808b013e00340e19223011d027e00384c5053e0a6438386b3014d007e05984c50b66001c05880a107be007c04f40bf85660022058c08b07be02c400f800d23aa04a471983750dd502c6097802f02460032045c08b07be007c00680b3098a057445b81a501160f7c00f800d0166131415681e2811703641ef80df0116055c1ad408b81be0334058864121ea033404540b1800e0f7c058858d011502c62dc8bd31cc5022e83980b105de022c0d640b181162c8a057c0af0162064474c40bd860606443788da6817300240588345016b06241938328816302bc0c8820d1d59026e04d8eaf0c5246d2057cd8f1b6a080c6d140ad9b66339c6dc836904d1028e6e7821b1bb1027674a86b6808f0b4402340958402081c70a408b85de0fc479f4089833202e401b407f8e6e056a03cc34513f2080c03c407d937e441c237407993f207ec71b40739e0e01864828efe80bf351c1a28f0280ab0d341a18d3903ee343a029cc41040e051a023c04704e2251a028c36903f20012023c6ab04ce251a014cf490009008e2579060801f02cc2618023006a01440178029003e101c202800507f6003c0ac8d0d21aa06bc13b804704fe4d7c0b5874702720a84272881f0e66117c07690390d160cdc22e86c1030202240cb807900be01dc51c805500a606ec172817c80bf00bc01180b3006a34340d7816b003e101c014935f0272130c028827705421ccc345827f008e1d1c40f80ed09ca0fec2029039066e1174360800f0302065c03940559472014c07582b51491014e15e82d31389014624c9352806b007c1d1802f080e101400780b3006a04bc09892b100a208b4004824b000a1bd41a580b680a300d4098812f256204dc00f8023005e101c1fd840507be003c059805100a6195468b40538f0e01dc00291c30fda1f1c234805300aa084405e89c1125a) (ReplayFast.packedGroup 6 0x26c00580df023203d4008809906f2098c141810501e201ec158401180220ee200bc0070166130c00b83b70037127c24c84a700a9005e1ce809b0132000c00580070166130c00b8131018602d42c58f430066006c652838a802f002c06f801d000600040ea82ef0166005c07a8ca3008e008c020898b141e2f645e583eb0fad010605f801c8047002c00e809b0b3608bc369802300820d0421b846108da24a425e898480830adc00e40238016037c00e8009056a2bea00bc09b00230bfc001801d001202fc06382b700462f42000c00700d2001c05984c3000240d41ba8589009d00060038e8f0bd6034405984c30022000438c8041028a01141ce80168083001c06880b300f1000600580df000e03440598001008236f405c81868083000c17783e907e6303c0208bc68023001c06880b301720ee2005c0b30016001c03e858900ca00443244065817a03f489b401f806e02f48d6400b8166130c005801f026e00dc8d680070059007e261814507a2098c032800700d9002e05984c300fe05144a2801f07a204c40038f43001501fe059807d0e8a02cc261858f21ea001c027407d85ea0ee203dc1231005006614d801880db030c2214045826e0124003806923ba0112034c0970166130c03483d1076e0ee472a8137093e02ac2d6406980d202cc04b84c307760a0c131849f00d901e605c826280db00342d64069812202e2032c5230a3a09aa031cbf3028901165a580a68043036c072846f0a46095200cca9513bd005e00683bb06ee0b72009c0ad02e9004629180b4801b13c42728003001a19d425d80b304c60ee42138144801b003405983b8801b3d0c00685350a7219dc043809305de00440e784ef001201ec1f4811d220e05d2008c0b308dd00367a184c3001a011402482630289003600384e50006032c00680a7082201e400987370e6608946ad810109a2005c03284ff0d0e004200bc4e5001a029c04380070006004c39b80dd09e2356c78a873309a2104427787190e36039c87481e300c601b2009c003000e139400680a700f2021c31a80170a8201fc06b84e5014e0a5c2a08087000e13bc06581cb00fa00647e7801300420334034407d8822130c0658423027a04dc1dd90350022126427e8272802f000c00384e5001a029c03c86350822021c17780cb04d601f414b81b7212a35cc22a8f57002e04f4008407d84d601f407183f680f30bbc27784e501961a1429e86990e6e022a006c00d00f1022e14b83f700fb3b342f68eca80f3006404384ef0196022c03c8013004205ec03480cd03a5004e26180cb002610c406c807c811701c40428004801b026c038800709ca000c045868d044a041436180ed082e0034399408b800e000c39b8172810f001c0598086802f0124272854700ca005a043c247010d005e03884ff014d00461dc8011002e0de463f8614810f05bc1dc40819bd6379c2f98de880a3022c028820e80f701ec15c8af680f7000c594405b800e02cc0564059800e02b2026d311003b2b7c57480591e3e1fd43da894d003a013402d8a071e022732037c245012a027a02dc04d15d2007403d806f15e10136177804d15d2016478f87f50f6a01ec4a6801d04860bcc17882bb1fba2a5457480591e3e1fd43da807b26b6044a02cc07b129a2ba4236805916ee27fc02d842509b21fd43da811f05dd01be0d5824305dd007e247801e80b7013402c80f9169e1a3c4ff88e500f62ba402d801d129a130c040806f00ce025c0018b9b08fa03d44a2814500320f4424e810a8103253402c89ff00f62ba421584b300062e6a03dc01d129a0a2456f405980b2016e069810880b304240268477097e3d74065801d030a044407080df226e11bc2c793590d0a03ec0a28059248e016c043809b000e3e3202dc04d003a061423b811101be11bc89b801125610166065868508ee10440c28661084e0b74047808700b601641708c5a803b013451c80cb0212020403d801d097e03cc08684ff0152037c25f84770f4604ea00ec10901be28e4084807b0102032c075810d01a60072086c0d3086103ae00184c315be2b8c00380eb15dd007651c81090102032c03d842d009a0454149868f01ea44c4082810d09fa105c00e80f123ce06cc268875b226d03ce51c810900f6013408a80cb097e11dc7e680dd09fe15c40e481cf015244dc079846e821b28e4574811b097e130c0868ae2823f4d6c548411b810a0422050c3f105dd023e04780a08233124c08f4115959203e607c8ade809b2ba4001804c82233434910935f223100ce0618032821704b404c802109fa042a026caed13ba0134577410f848a02541ed410b80e61172084c0b1001103e657480f91299028603880a0820f09141ed40f985de11b4140810b0006090407c824f140a0af415987b100d60022081c067048a001207fc24507ad02260018088805b000c01640fd8246054207dc49d050903e6163811081e7000c0c940ef800607fa011c461004503ae1c1812a81cf130c08d40dd8d1e0afa06ac0030241007600e8780818f000c0c740c58006087a061c00305d502f600187768173000c3e840b780062f0a05ac0030b6d02c6001826c815b000c2dd40ab80062a12053c339064100161b6800481430d94002409f86ce001204dc30d000902661888004812f1014002409587fe0012042c0850009)) (q (ReplayFast.packedGroup 5 0x2343f7880d00ae152404985c100621a6c033802d008e011407280db195a34845e4846f1b2a030425f807f015e00a4020828d00e2060c72640459d66011406c8f430025011e02880a100d6037c06480e1010a315c023402d812a043c0648102801b014400b8003000e09240078043011a1fac3e680a109620034018819100f20e4c1c8837106e62d2c54f8301005a2a74015808500c5015602880a11a420b3402b40458a920112003c0510142005c02a8f0d01ca036c003404580c2083a018c04515fe00c44ef40558006015412480e501b6013a02ac00300b2005c1248f0c80a3000c02a801f00a1022602780e51e19006600c808880c70254081403b809200ec107400b80160bba021c04305dd00d601a82ee800f001c17740018002018a010c00100420bba01cc001007100ce17780010065004e17780010025020604082ee805f00bc1774093839a0bba048c001018900b601682ee811f00049b0408d90460bba02cc00100b10076000801d05dd022e00087388037006c177401785de000400b40898f120bba043c3cb05dd004600882ee80ff0004854407d911e0bba03dc0010d9901e611a82ee80e71684177406d87ca0bba034c3ef05dd019630582ee80af1834177405580022c7200fc00105de007c10e405180022bd2027c0010112110a022c0451415011e000804702e2282454d8bb90176373a023c4b109b61fa467f81dd008e013c52a89c51a6a28c2027c4db0fd233fc78c8927130634d449e404793ea29fc5ac80bb0146454a022c0011449002e38d800a8087134400540358d7a00d2020c0730119001e2f88006804317c401040338be247ca009c5f1002500be2f8809c805b17c41184023853602c200fc5f1015900762f880d4803717c417640178be202da008c5f11241003e373801c801b04c400e400b8be21cca004c2d70225000600080e501c2036c00580970012003c23791ab074600ba005c001080e000c005800d00ae066439984d1098602cc0bb81ed008611ba006d2090012002c0008407098602cc006802d026202c2006c4c30515002e0728000800f03bc00f819b0885000617780b30002005c0038a4d09860eec1dc90f501d201747a180f6800f02cc261801707760ee4008800b000e1474006829d0386107200bc017000e130c00d8023002e0044000800b000e02cc26183b700060bbc26180c3016a00242c58033028a04c400e8047018e02fc15b83f313161f5c50740338006012409b80a71e862d2c652919a8047037c0054017801602cc26185230a4a14641db90f501be0142008c00b0166004404883b90a32037c10740118166005c26183bb0772) (ReplayFast.packedGroup 4 0x46001800900a2003c06683d901b2046407a80050a92000403483db064a10a41be83330892004c93a86b301961c3c5994001801e000406681068003003c06680050a6a005c009800f01fe124c24f84a5094e0df4008871b000649d403380830d6601bc000800900a2001c2679275195600d40158027019601bc024802f15b6257c08980871675004e0288009001e004c03480a1019a03fc02c81f31675004e02880191b7a004c02c89648033014402d80188027014400480a5002600142a4800f045e033408780ff0b82124c252811900ca01ec40887051f7e023459d4013800a147401c804b00a500160288013000a01a40288059003301cc78640058012014400b820f05fe091400280750206004c0078ad1019a036407f811901ea00ec047808b1836028482e40138026005c08180030479005e06f800e8027003c06c80df00a201a402c807300be004c7a18060801f001c02880090006016400a80731d66028459d4009803e001e0018afb000e003c0048051000e283c493846d0031003e02880a1007e001a006c051017601f2003cafb00b2014400180a1006202343f7880d000e0924021800f002e003404980570b8238340268029005a038407280db05ea0152016ceb319b6036406f801300ba0184060804b042900a602880a1002e))) (q (q (ReplayFast.packedGroup 3 0x1440a68006804f2594028400980122daa00fc06d00a1007603480508033028402840178012303a00ac0091355004e0048b28801f0b2c003400580122cea000c00f019a014400480050002000c513800f045e043c2e08092801f000c02880090002289c050800e800b01440008069000a003a008c00913dd003e0038059002a007475940058012014400285c1045e00040018093144d001602c8051019a0f640348001000a02040048003003a43d44eb8e8304523c2a002c051019a0f6403490f500ed000602c8009000e014400780050026004400180010a9208bc03485c100ca20447df8d9700162b1416580731df1) (ReplayFast.packedGroup 2 0x244044401380b2004c01b80e5004d004e0488059004a008c0088079001a003c124804d000e0004004c0050066133c008800f00f2001407280cf01c232b40278ea708de00f4005801b0675001e00c8017002a001c00440058056044c00280110052004a00cc019003e005a015c0950001001e08b80068053)) (q (ReplayFast.packedGroup 1 0x54000800b02aa3be47a18008800f036c06c8eb28003024402c80250046004403c800d001e001400e8013002a0924026800700023d0c010401580b2) (ReplayFast.packedGroup 0 0x3022601640488011001e01e4002801d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26797 : (runProg 6 (evenMask 217) (s26797,get4 s26797 0) p26797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h72 h78 h80 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1109 22),(R (R Z5263 u79 79) u112 112),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u72 Z2085 72),(R Z5818 u112 112),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,Z7411,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z179 72),(R Z4240 u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1419,(R Z5524 u87 87),Z1419,Z1419⟩,⟨(R u45 Z2300 45),(R Z6366 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),Z7618,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4590,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1742,(R (R (R Z5615 u26 26) u90 90) u96 96),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3205,(R Z7822 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5013 u76 76) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1939,(R Z5720 u112 112),Z1939,Z1939⟩,⟨Z2680,Z6967,Z2680,Z2680⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1159,(R (R Z5293 u79 79) u112 112),Z1159,Z1159⟩,⟨Z2178,(R Z5866 u112 112),Z2178,Z2178⟩,⟨Z2878,(R Z7452 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4429 u26 26) u90 90) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1490,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1490,Z1490⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z7657 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z590 u16 16),Z4720,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1781,(R (R Z5632 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6825,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3260⟩,⟨⟨Z1003,(R Z5032 u76 76),Z1003,Z1003⟩,⟨Z1980,(R Z5745 u112 112),Z1980,Z1980⟩,⟨(R u22 Z2750 22),(R Z7001 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1216 22),(R (R Z5346 u26 26) u90 90),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2224 43),Z6078,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7483,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z333 72),(R (R (R Z4451 u26 26) u90 90) u112 112),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1575,(R Z5576 u87 87),Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R Z6574 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3097,(R Z7684 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4973 u76 76) u87 87),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1847,(R (R Z5648 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6871,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3322⟩,⟨⟨Z1027,(R (R Z5194 u79 79) u87 87),Z1027,Z1027⟩,⟨Z1996,(R Z5765 u96 96),Z1996,Z1996⟩,⟨Z2787,(R Z7030 u64 64),Z2787,Z2787⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4114 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨(R u43 Z2243 43),Z6302,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,Z7574,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4520,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1592,(R (R Z5599 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u49 Z2496 49),Z6719,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3141 109),(R Z7782 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z883,(R (R (R Z4990 u26 26) u76 76) u90 90),Z883,Z883⟩,⟨Z1880,(R Z5671 u96 96),Z1880,Z1880⟩,⟨Z2662,(R Z6937 u94 94),Z2662,Z2662⟩,Z3385⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R (R Z5238 u26 26) u79 79) u90 90),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2050,Z5789,Z2050,Z2050⟩,⟨Z2827,(R (R Z7144 u64 64) u94 94),Z2827,Z2827⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1113 22),(R (R Z5269 u79 79) u96 96),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u72 Z2094 72),(R Z5831 u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2864 u64 64),Z7417,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z194,(R (R (R Z4370 u26 26) u87 87) u90 90),Z194,Z194⟩,⟨Z1430,(R Z5530 u87 87),Z1430,Z1430⟩,⟨(R u45 Z2310 45),Z6406,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),(R Z7634 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4604 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1755,(R (R (R Z5620 u26 26) u90 90) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6806,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3209 u94 94),Z7834,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z991,(R (R Z5017 u76 76) u96 96),Z991,Z991⟩,⟨Z1959,Z5724,Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z6972,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R (R Z5306 u79 79) u112 112),Z1164,Z1164⟩,⟨Z2202,(R Z5996 u94 94),Z2202,Z2202⟩,⟨Z2882,(R Z7456 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4433 u26 26) u90 90),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1513 u94 94),(R Z5555 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6460 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),Z7667,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4931 u76 76) u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u43 Z1801 43),(R (R Z5636 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),(R Z6847 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3291⟩,⟨⟨Z1007,(R Z5038 u76 76),Z1007,Z1007⟩,⟨Z1984,Z5752,Z1984,Z1984⟩,⟨Z2763,(R Z7005 u94 94),Z2763,Z2763⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4056 u76 76) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1276 u26 26),(R (R Z5350 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2228 107),(R Z6098 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z7503 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4455 u26 26) u90 90),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1579,(R (R Z5587 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6582 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,(R (R Z7740 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4978 u76 76) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1852,(R (R Z5652 u26 26) u90 90),Z1852,Z1852⟩,⟨Z2628,Z6886,Z2628,Z2628⟩,Z3333⟩,⟨⟨Z1031,(R (R (R (R Z5222 u26 26) u79 79) u87 87) u90 90),Z1031,Z1031⟩,⟨Z2018,(R Z5770 u96 96),Z2018,Z2018⟩,⟨Z2797,(R Z7073 u94 94),Z2797,Z2797⟩,Z3656⟩⟩,⟨⟨⟨Z139,(R (R (R Z4201 u26 26) u79 79) u90 90),Z139,Z139⟩,⟨Z1387,(R (R (R (R Z5511 u26 26) u87 87) u90 90) u96 96),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R Z6316 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7597 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z406,Z4540,Z406,Z406⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z5603 u26 26) u90 90) u112 112),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3150 109),(R Z7787 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4995 u76 76),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1886,(R Z5682 u112 112),Z1886,Z1886⟩,⟨Z2668,Z6941,Z2668,Z2668⟩,Z3413⟩,⟨⟨(R u22 Z1097 22),(R (R (R (R Z5242 u26 26) u79 79) u90 90) u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2055,Z5793,Z2055,Z2055⟩,⟨(R Z2836 u87 87),Z7159,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1150,(R (R Z5276 u79 79) u96 96),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5852,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R Z7422 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z221 65),(R Z4388 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1437 u26 26),(R Z5536 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2314 109),Z6422,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),Z7648,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4644,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1770,(R (R Z5624 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3234 u64 64),Z7843,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z995,(R Z5023 u76 76),Z995,Z995⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u113 Z2718 113),Z6976,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1202 22),(R (R Z5330 u87 87) u96 96),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2206,Z6042,Z2206,Z2206⟩,⟨Z2886,Z7464,Z2886,Z2886⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4438 u26 26) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1517 u94 94),(R (R Z5561 u87 87) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2331 45),Z6484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,Z7673,Z3083,Z3083⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4942 u76 76) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u107 Z1827 107),(R (R Z5640 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6852 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z1017,(R Z5045 u76 76),Z1017,Z1017⟩,⟨Z1988,(R (R Z5756 u96 96) u112 112),Z1988,Z1988⟩,⟨Z2774,Z7012,Z2774,Z2774⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,(R Z5368 u112 112),Z1293,Z1293⟩,⟨(R u107 Z2233 107),Z6124,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,(R Z7535 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4462 u26 26) u90 90),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1583,(R (R Z5591 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6590 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7768 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4982 u26 26) u76 76) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2650,Z6897,Z2650,Z2650⟩,Z3352⟩,⟨⟨Z1037,(R (R Z5226 u79 79) u87 87),Z1037,Z1037⟩,⟨Z2032,(R Z5777 u96 96),Z2032,Z2032⟩,⟨Z2807,Z7091,Z2807,Z2807⟩,Z3683⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4206 u79 79),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1407,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2251 43),Z6334,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2995 u90 90),(R Z7601 u94 94),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4566 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5607 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3179 u64 64),(R Z7792 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z941,(R Z5003 u76 76),Z941,Z941⟩,⟨Z1890,(R Z5699 u112 112),Z1890,Z1890⟩,⟨Z2672,(R Z6950 u94 94),Z2672,Z2672⟩,Z3434⟩,⟨⟨(R u22 Z1101 22),(R (R (R Z5246 u26 26) u79 79) u90 90),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2063,Z5798,Z2063,Z2063⟩,⟨Z2840,(R Z7193 u94 94),Z2840,Z2840⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,(R (R Z5287 u79 79) u112 112),Z1154,Z1154⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨Z2873,Z7429,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z231 65),(R Z4420 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z5542 u87 87) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R Z7653 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨Z1775,(R (R Z5628 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6821,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3239⟩,⟨⟨Z999,(R Z5027 u76 76),Z999,Z999⟩,⟨Z1970,Z5739,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z6981 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1208,(R (R Z5341 u26 26) u90 90),Z1208,Z1208⟩,⟨(R u43 Z2217 43),Z6054,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2890,Z7474,Z2890,Z2890⟩⟩,⟨⟨Z318,(R (R Z4446 u26 26) u90 90),Z318,Z318⟩,⟨(R u22 Z1534 22),(R (R Z5572 u87 87) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2337 45),(R Z6536 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3092,Z7679,Z3092,Z3092⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4967 u76 76) u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1837,(R (R (R Z5644 u26 26) u90 90) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6865,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3317⟩,⟨⟨Z1021,(R (R Z5049 u76 76) u112 112),Z1021,Z1021⟩,⟨Z1992,(R Z5761 u96 96),Z1992,Z1992⟩,⟨(R Z2783 u86 86),Z7022,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1362,(R Z5378 u96 96),Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z6182,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2970 u26 26),(R Z7569 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4467 u26 26) u90 90),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1587,(R (R Z5595 u26 26) u90 90),Z1587,Z1587⟩,⟨(R (R Z2458 u16 16) u64 64),Z6630,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3121 45),(R Z7776 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z4986 u26 26) u76 76) u90 90) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1875,(R Z5665 u96 96),Z1875,Z1875⟩,⟨Z2654,Z6913,Z2654,Z2654⟩,Z3373⟩,⟨⟨Z1041,(R (R Z5234 u79 79) u87 87),Z1041,Z1041⟩,⟨Z2046,(R (R Z5781 u96 96) u112 112),Z2046,Z2046⟩,⟨Z2816,Z7112,Z2816,Z2816⟩,Z3707⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4220 u79 79),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1411,(R (R (R Z5519 u26 26) u87 87) u90 90),Z1411,Z1411⟩,⟨(R u107 Z2276 107),Z6350,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7608,Z2999,Z2999⟩⟩,⟨⟨Z474,(R Z4576 u96 96),Z474,Z474⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5611 u26 26) u90 90) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3184 u64 64),Z7804,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z971,(R Z5008 u76 76),Z971,Z971⟩,⟨(R u109 Z1925 109),(R (R Z5712 u96 96) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2676,Z6963,Z2676,Z2676⟩,Z3460⟩,⟨⟨(R u22 Z1105 22),(R Z5257 u79 79),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2078,(R Z5809 u112 112),Z2078,Z2078⟩,⟨Z2846,Z7234,Z2846,Z2846⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1110 22),(R Z5264 u79 79),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2087,Z5819,Z2087,Z2087⟩,⟨Z2856,Z7413,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z180 72),(R Z4246 u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1420,(R Z5525 u87 87),Z1420,Z1420⟩,⟨(R u45 Z2301 45),Z6384,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),Z7619,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z503 78),Z4592,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1748,(R (R (R Z5616 u26 26) u90 90) u96 96),Z1748,Z1748⟩,⟨Z2522,Z6798,Z2522,Z2522⟩,⟨(R Z3206 u94 94),Z7823,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5014 u76 76) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,Z5721,Z1943,Z1943⟩,⟨Z2681,Z6968,Z2681,Z2681⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z1160,(R (R Z5298 u79 79) u112 112),Z1160,Z1160⟩,⟨Z2196,Z5871,Z2196,Z2196⟩,⟨Z2879,(R Z7453 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z244,(R (R (R Z4430 u26 26) u90 90) u96 96),Z244,Z244⟩,⟨Z1503,(R (R Z5547 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6454,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R Z7658 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4730,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1782,(R (R (R Z5633 u26 26) u90 90) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6828 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3261⟩,⟨⟨Z1004,(R Z5034 u76 76),Z1004,Z1004⟩,⟨Z1981,(R Z5746 u112 112),Z1981,Z1981⟩,⟨Z2751,(R Z7002 u94 94),Z2751,Z2751⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1219,(R (R (R Z5347 u26 26) u90 90) u112 112),Z1219,Z1219⟩,⟨(R u43 Z2225 43),Z6080,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R Z7485 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z4452 u26 26) u90 90) u112 112),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1576,(R (R Z5577 u87 87) u112 112),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6576 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3099,(R Z7701 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4974 u76 76) u87 87) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1849,(R (R Z5649 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3324⟩,⟨⟨Z1028,(R (R (R Z5195 u26 26) u79 79) u90 90),Z1028,Z1028⟩,⟨Z2003,(R Z5766 u96 96),Z2003,Z2003⟩,⟨Z2792,Z7031,Z2792,Z2792⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4116 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,(R Z5408 u112 112),Z1382,Z1382⟩,⟨(R u43 Z2244 43),Z6304,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,Z7576,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z398 72),Z4524,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1611,(R (R Z5600 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u49 Z2505 49),(R Z6722 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3143 109),(R Z7783 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4991 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1882,Z5672,Z1882,Z1882⟩,⟨Z2663,Z6938,Z2663,Z2663⟩,Z3388⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5239 u26 26) u79 79) u90 90),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2051,Z5790,Z2051,Z2051⟩,⟨Z2830,Z7146,Z2830,Z2830⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z2096 u112 112),Z5842,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2865 u64 64),Z7418,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1431,(R Z5531 u87 87),Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z6410,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R Z7642 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4620,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,(R (R Z5621 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6809 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3210 u94 94),Z7837,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z992,(R (R Z5019 u76 76) u96 96),Z992,Z992⟩,⟨Z1962,Z5725,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z6973 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,(R Z5308 u79 79),Z1165,Z1165⟩,⟨Z2203,Z6005,Z2203,Z2203⟩,⟨Z2883,(R Z7457 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4434 u26 26) u90 90),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1514 u94 94),(R Z5556 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2328 109),Z6476,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),Z7668,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1815 107),(R (R Z5637 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R Z6849 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3292⟩,⟨⟨Z1008,(R Z5040 u76 76),Z1008,Z1008⟩,⟨Z1985,(R Z5753 u96 96),Z1985,Z1985⟩,⟨Z2768,(R Z7006 u94 94),Z2768,Z2768⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4069 u26 26) u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1278 u26 26),(R (R Z5351 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2229 107),(R Z6100 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7507,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4456 u26 26) u90 90),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1580,(R (R (R Z5588 u26 26) u90 90) u96 96),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6584 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3103,(R Z7758 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4979 u26 26) u76 76) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,(R Z5653 u96 96),Z1853,Z1853⟩,⟨Z2645,Z6888,Z2645,Z2645⟩,Z3337⟩,⟨⟨Z1032,(R (R Z5223 u79 79) u87 87),Z1032,Z1032⟩,⟨Z2020,(R Z5772 u96 96),Z2020,Z2020⟩,⟨Z2801,Z7078,Z2801,Z2801⟩,Z3671⟩⟩,⟨⟨⟨Z141,(R (R (R Z4202 u26 26) u79 79) u90 90),Z141,Z141⟩,⟨Z1388,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2248 43),Z6326,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R Z7598 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R Z4554 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1647 u64 64),(R (R Z5604 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2509 113),(R Z6730 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3151 109),(R Z7788 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4996 u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1887,Z5691,Z1887,Z1887⟩,⟨Z2669,Z6942,Z2669,Z2669⟩,Z3418⟩,⟨⟨(R u22 Z1098 22),(R (R (R Z5243 u26 26) u79 79) u90 90),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2057,Z5794,Z2057,Z2057⟩,⟨(R Z2837 u87 87),Z7160,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R Z5277 u79 79),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5854 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7425 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z225 65),(R Z4392 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1448,(R (R Z5537 u87 87) u112 112),Z1448,Z1448⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),Z7649,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4648,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1771,(R (R Z5625 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z996,(R (R Z5024 u76 76) u112 112),Z996,Z996⟩,⟨Z1967,(R Z5733 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6977,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1203 22),(R (R Z5335 u87 87) u112 112),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u43 Z2212 43),Z6044,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,Z7468,Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4440 u26 26) u90 90),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u22 Z1521 22),(R Z5562 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2332 45),(R Z6490 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3089,Z7674,Z3089,Z3089⟩⟩,⟨⟨(R u109 Z663 109),(R Z4946 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1828 107),(R (R Z5641 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z1018,(R Z5046 u76 76),Z1018,Z1018⟩,⟨Z1989,(R Z5757 u96 96),Z1989,Z1989⟩,⟨Z2777,Z7016,Z2777,Z2777⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4082 u76 76) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u90 90),(R Z5374 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2234 107),(R Z6134 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R (R Z7538 u64 64) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4464 u26 26) u90 90),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1584,(R (R Z5592 u26 26) u90 90),Z1584,Z1584⟩,⟨Z2446,(R Z6594 u94 94),Z2446,Z2446⟩,⟨(R u45 Z3115 45),(R Z7771 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4983 u26 26) u76 76) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,Z5662,Z1861,Z1861⟩,⟨Z2651,Z6904,Z2651,Z2651⟩,Z3357⟩,⟨⟨Z1038,(R (R Z5229 u79 79) u87 87),Z1038,Z1038⟩,⟨Z2038,(R Z5778 u96 96),Z2038,Z2038⟩,⟨Z2810,(R Z7098 u94 94),Z2810,Z2810⟩,Z3684⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4208 u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1408,(R (R (R (R Z5516 u26 26) u87 87) u90 90) u112 112),Z1408,Z1408⟩,⟨(R u43 Z2252 43),Z6336,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2996 u90 90),(R Z7602 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z455,(R Z4568 u96 96),Z455,Z455⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5608 u26 26) u90 90) u96 96),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6784 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3180 u64 64),(R (R Z7793 u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z959,(R Z5005 u76 76),Z959,Z959⟩,⟨(R u45 Z1892 45),(R Z5708 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,Z6959,Z2673,Z2673⟩,Z3436⟩,⟨⟨(R u22 Z1102 22),(R Z5247 u79 79),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2066,Z5800,Z2066,Z2066⟩,⟨Z2841,Z7215,Z2841,Z2841⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z5288 u79 79),Z1155,Z1155⟩,⟨Z2175,Z5860,Z2175,Z2175⟩,⟨Z2874,Z7430,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4422 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,(R (R Z5543 u87 87) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z7654 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),(R Z4704 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1778,(R (R Z5629 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6822,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3246⟩,⟨⟨Z1000,(R Z5028 u76 76),Z1000,Z1000⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨Z2734,(R Z6992 u94 94),Z2734,Z2734⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1210,Z1210⟩,⟨(R u43 Z2221 43),Z6056,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2891,Z7475,Z2891,Z2891⟩⟩,⟨⟨Z320,(R (R Z4448 u26 26) u90 90),Z320,Z320⟩,⟨Z1572,(R Z5573 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2360 109),Z6538,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,(R Z7681 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4968 u76 76) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1840,(R (R (R Z5645 u26 26) u90 90) u112 112),Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6866,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3318⟩,⟨⟨Z1022,(R Z5052 u76 76),Z1022,Z1022⟩,⟨Z1993,(R Z5762 u96 96),Z1993,Z1993⟩,⟨(R Z2784 u86 86),Z7023,(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4104 u76 76) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1365,Z5382,Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z6296,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2971 u26 26),Z7570,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4484,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1588,(R (R Z5596 u26 26) u90 90),Z1588,Z1588⟩,⟨(R (R Z2459 u16 16) u64 64),Z6658,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),(R Z7777 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4987 u26 26) u76 76) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1876,(R Z5666 u96 96),Z1876,Z1876⟩,⟨Z2659,Z6933,Z2659,Z2659⟩,Z3375⟩,⟨⟨(R u22 Z1044 22),(R (R (R Z5235 u26 26) u79 79) u90 90),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2047,(R (R Z5782 u96 96) u112 112),Z2047,Z2047⟩,⟨Z2818,Z7114,Z2818,Z2818⟩,Z3708⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4224 u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1412,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1412,Z1412⟩,⟨(R (R Z2294 u76 76) u112 112),Z6352,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u43 Z3005 43),Z7612,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4582 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z5612 u26 26) u90 90) u96 96) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6789,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3186,Z7806,Z3186,Z3186⟩⟩,⟨⟨Z972,(R Z5010 u76 76),Z972,Z972⟩,⟨(R u109 Z1930 109),(R Z5713 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z6964,Z2677,Z2677⟩,Z3462⟩,⟨⟨(R u22 Z1106 22),(R (R Z5258 u79 79) u96 96),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u72 Z2079 72),Z5812,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2847,(R Z7261 u94 94),Z2847,Z2847⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1111 22),(R Z5266 u79 79),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u72 Z2088 72),(R Z5828 u112 112),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2859,(R Z7414 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z186 72),(R Z4248 u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1421,(R Z5526 u87 87),Z1421,Z1421⟩,⟨(R u45 Z2308 45),Z6402,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3018 43),Z7623,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4596,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1749,(R (R Z5618 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3207 u94 94),(R Z7829 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z989,(R (R Z5015 u76 76) u96 96),Z989,Z989⟩,⟨Z1955,Z5722,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6969,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z5303 u79 79) u112 112),Z1161,Z1161⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨Z2880,(R Z7454 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z247,(R (R (R Z4431 u26 26) u90 90) u96 96),Z247,Z247⟩,⟨Z1506,(R (R Z5550 u87 87) u96 96),Z1506,Z1506⟩,⟨(R u109 Z2325 109),Z6456,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R Z7659 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,(R (R (R (R Z4924 u26 26) u76 76) u79 79) u90 90),Z618,Z618⟩,⟨Z1784,(R (R Z5634 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6842,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3262⟩,⟨⟨Z1005,(R Z5036 u76 76),Z1005,Z1005⟩,⟨Z1982,Z5748,Z1982,Z1982⟩,⟨(R u22 Z2754 22),(R Z7003 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1246 72),(R (R Z5348 u26 26) u90 90),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2226 107),Z6086,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R Z7492 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4453 u26 26) u90 90),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1577,(R (R Z5579 u87 87) u112 112),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6578 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3100,(R (R Z7704 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4975 u76 76) u87 87),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1850,(R (R Z5650 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6873 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3325⟩,⟨⟨Z1029,(R (R Z5198 u79 79) u96 96),Z1029,Z1029⟩,⟨Z2006,(R Z5768 u96 96),Z2006,Z2006⟩,⟨Z2795,Z7032,Z2795,Z2795⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4120 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1383,Z1383⟩,⟨(R u43 Z2245 43),Z6312,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,(R Z7577 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4530,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R Z5601 u26 26) u90 90),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3145 109),(R Z7784 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4993 u76 76),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1884,(R Z5675 u112 112),Z1884,Z1884⟩,⟨Z2664,Z6939,Z2664,Z2664⟩,Z3390⟩,⟨⟨(R Z1093 u86 86),(R (R (R Z5240 u26 26) u79 79) u90 90),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2052,(R Z5791 u112 112),Z2052,Z2052⟩,⟨Z2834,Z7148,Z2834,Z2834⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1115 22),(R (R Z5273 u79 79) u96 96),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5843 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u64 64),Z7419,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4380 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1432,(R (R Z5532 u87 87) u96 96),Z1432,Z1432⟩,⟨(R u45 Z2312 45),(R Z6414 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R Z7643 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4624,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1768,(R (R Z5622 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z6810,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R Z7839 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z993,(R (R Z5020 u76 76) u96 96),Z993,Z993⟩,⟨Z1964,(R Z5727 u112 112),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6974,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z5309 u79 79),Z1167,Z1167⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨Z2884,(R Z7458 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4436 u26 26) u90 90),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1515 u94 94),(R Z5558 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,Z6478,Z2329,Z2329⟩,⟨Z3079,Z7669,Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4938 u76 76) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1818 107),(R (R (R Z5638 u26 26) u90 90) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6850 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3295⟩,⟨⟨Z1009,(R (R Z5042 u76 76) u112 112),Z1009,Z1009⟩,⟨Z1986,(R Z5754 u96 96),Z1986,Z1986⟩,⟨Z2771,(R Z7007 u94 94),Z2771,Z2771⟩,Z3614⟩⟩,⟨⟨⟨Z87,(R (R (R Z4070 u26 26) u76 76) u90 90),Z87,Z87⟩,⟨(R Z1279 u26 26),(R Z5353 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2230 107),Z6118,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4458 u26 26) u90 90),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1581,(R (R Z5589 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3104,(R Z7765 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4980 u26 26) u76 76) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,Z5654,Z1856,Z1856⟩,⟨Z2647,(R Z6892 u94 94),Z2647,Z2647⟩,Z3339⟩,⟨⟨Z1033,(R (R Z5224 u79 79) u87 87),Z1033,Z1033⟩,⟨Z2021,(R Z5773 u96 96),Z2021,Z2021⟩,⟨Z2802,(R Z7086 u94 94),Z2802,Z2802⟩,Z3672⟩⟩,⟨⟨⟨Z156,(R (R (R Z4203 u26 26) u79 79) u90 90),Z156,Z156⟩,⟨Z1391,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1391,Z1391⟩,⟨(R u43 Z2249 43),Z6328,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,(R Z7599 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z434 65),(R Z4556 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5605 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6742,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R (R Z7790 u64 64) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5000 u76 76),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1888,(R Z5693 u112 112),Z1888,Z1888⟩,⟨Z2670,Z6943,Z2670,Z2670⟩,Z3432⟩,⟨⟨(R u22 Z1099 22),(R (R (R Z5244 u26 26) u79 79) u90 90),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2060,Z5795,Z2060,Z2060⟩,⟨(R Z2838 u87 87),Z7167,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,(R Z5282 u79 79),Z1152,Z1152⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5855 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z7427,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),(R Z4408 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5540 u87 87),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7651 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4670,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1772,(R (R Z5626 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6819,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3236 u64 64)⟩,⟨⟨Z997,(R Z5025 u76 76),Z997,Z997⟩,⟨Z1968,Z5734,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6978,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1205 22),(R Z5336 u87 87),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u43 Z2213 43),Z6050,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2888,Z7469,Z2888,Z2888⟩⟩,⟨⟨Z300,(R (R Z4442 u26 26) u90 90),Z300,Z300⟩,⟨Z1523,(R Z5564 u87 87),Z1523,Z1523⟩,⟨(R u45 Z2334 45),(R Z6498 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3090,Z7675,Z3090,Z3090⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4947 u76 76) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1830 107),(R (R Z5642 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z1019,(R (R Z5047 u76 76) u112 112),Z1019,Z1019⟩,⟨Z1990,(R Z5759 u96 96),Z1990,Z1990⟩,⟨Z2781,Z7018,Z2781,Z2781⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4084 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1305 u90 90),(R Z5375 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2235 107),(R Z6136 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2960,Z7561,Z2960,Z2960⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4465 u26 26) u90 90),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1585,(R (R (R Z5593 u26 26) u90 90) u112 112),Z1585,Z1585⟩,⟨(R Z2456 u64 64),(R (R Z6598 u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3117 45),(R Z7772 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4984 u26 26) u76 76) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5663 u96 96),Z1862,Z1862⟩,⟨Z2652,Z6905,Z2652,Z2652⟩,Z3359⟩,⟨⟨Z1039,(R (R (R Z5230 u79 79) u87 87) u112 112),Z1039,Z1039⟩,⟨Z2043,(R (R Z5779 u96 96) u112 112),Z2043,Z2043⟩,⟨Z2813,Z7108,Z2813,Z2813⟩,Z3686⟩⟩,⟨⟨⟨Z165,(R Z4212 u79 79),Z165,Z165⟩,⟨Z1409,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R Z6346 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2997 u90 90),(R Z7603 u94 94),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z459,(R (R Z4572 u96 96) u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5609 u26 26) u90 90) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6786,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3181 u64 64),(R (R Z7795 u64 64) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z960,(R Z5006 u76 76),Z960,Z960⟩,⟨(R u109 Z1918 109),(R Z5710 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2674,Z6961,Z2674,Z2674⟩,Z3437⟩,⟨⟨(R u22 Z1103 22),(R (R Z5248 u79 79) u96 96),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2072 u8 8),Z5806,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,(R Z7218 u94 94),Z2843,Z2843⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1156,(R Z5290 u79 79),Z1156,Z1156⟩,⟨Z2176,Z5862,Z2176,Z2176⟩,⟨Z2875,(R Z7433 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4426 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1471,(R (R Z5544 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u109 Z2321 109),Z6442,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,(R Z7655 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R Z587 u16 16),(R Z4708 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1779,(R (R Z5630 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6823,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3255⟩,⟨⟨Z1001,(R Z5029 u76 76),Z1001,Z1001⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨Z2748,Z6997,Z2748,Z2748⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1212 22),(R (R Z5343 u26 26) u90 90),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2222 43),(R Z6066 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R Z7478 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4449 u26 26) u90 90) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1573,(R Z5574 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2361 109),Z6540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3095,Z7682,Z3095,Z3095⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4969 u76 76) u87 87) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1841,(R (R (R Z5646 u26 26) u90 90) u112 112),Z1841,Z1841⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3320⟩,⟨⟨Z1024,(R Z5053 u76 76),Z1024,Z1024⟩,⟨Z1994,(R (R Z5763 u96 96) u112 112),Z1994,Z1994⟩,⟨(R Z2785 u86 86),(R Z7026 u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4106 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1368,(R Z5392 u112 112),Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6298,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2972 u26 26),Z7571,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u72 Z395 72),Z4508,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1589,(R (R Z5597 u26 26) u90 90),Z1589,Z1589⟩,⟨(R (R Z2460 u16 16) u64 64),Z6716,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),(R Z7778 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4988 u26 26) u76 76) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R (R Z5667 u96 96) u112 112),Z1878,Z1878⟩,⟨Z2660,Z6934,Z2660,Z2660⟩,Z3382⟩,⟨⟨Z1068,(R (R (R Z5236 u26 26) u79 79) u90 90),Z1068,Z1068⟩,⟨Z2048,(R Z5784 u96 96),Z2048,Z2048⟩,⟨Z2819,(R Z7141 u94 94),Z2819,Z2819⟩,Z3710⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4232 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1413,(R Z5521 u87 87),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6356,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3009 43),Z7613,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4584 u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5613 u26 26) u90 90) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,Z7813,Z3195,Z3195⟩⟩,⟨⟨(R Z983 u87 87),(R Z5011 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5716 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,Z6965,Z2678,Z2678⟩,Z3463⟩,⟨⟨(R u22 Z1107 22),(R Z5259 u79 79),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2081,Z5813,Z2081,Z2081⟩,⟨Z2850,(R (R Z7264 u64 64) u94 94),Z2850,Z2850⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1112 22),(R Z5267 u79 79),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u72 Z2091 72),(R Z5830 u112 112),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2861 u64 64),Z7415,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4252 u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1423,(R (R Z5527 u87 87) u112 112),Z1423,Z1423⟩,⟨(R u45 Z2309 45),Z6404,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3019 43),(R Z7629 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4600,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1754,(R (R Z5619 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3208 u94 94),Z7833,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z990,(R (R (R Z5016 u76 76) u96 96) u112 112),Z990,Z990⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z6970 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1162,(R (R Z5305 u79 79) u112 112),Z1162,Z1162⟩,⟨Z2201,(R Z5994 u94 94),Z2201,Z2201⟩,⟨Z2881,(R Z7455 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4432 u26 26) u90 90) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1507,(R Z5551 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2326 109),(R Z6458 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),Z7663,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4927 u76 76) u79 79) u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1789 43),(R (R Z5635 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6843,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3263⟩,⟨⟨Z1006,(R (R Z5037 u76 76) u112 112),Z1006,Z1006⟩,⟨Z1983,Z5749,Z1983,Z1983⟩,⟨Z2762,(R Z7004 u94 94),Z2762,Z2762⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z5349 u26 26) u90 90),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2227 107),Z6088,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7502,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4454 u26 26) u90 90),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1578,(R (R Z5580 u87 87) u112 112),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6580 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3101,(R Z7737 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4977 u76 76) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1851,(R (R Z5651 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2626,Z6874,Z2626,Z2626⟩,Z3326⟩,⟨⟨Z1030,(R (R Z5203 u79 79) u112 112),Z1030,Z1030⟩,⟨Z2017,(R (R Z5769 u96 96) u112 112),Z2017,Z2017⟩,⟨Z2796,(R Z7033 u64 64),Z2796,Z2796⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4200 u79 79) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1385,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2246 43),(R Z6314 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2984,(R Z7588 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u72 Z402 72),(R Z4536 u112 112),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R Z5602 u26 26) u90 90),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2507 113),Z6725,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3147 109),(R (R Z7786 u64 64) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4994 u76 76),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1885,Z5678,Z1885,Z1885⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,Z3412⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z5241 u26 26) u79 79) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2054,Z5792,Z2054,Z2054⟩,⟨(R Z2835 u87 87),Z7158,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1149,(R (R Z5275 u79 79) u96 96),Z1149,Z1149⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5845 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,Z7420,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4384 u87 87) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1433,(R Z5533 u87 87),Z1433,Z1433⟩,⟨(R u109 Z2313 109),(R Z6416 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3035 107),Z7647,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4636,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1769,(R (R Z5623 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),(R Z7842 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z994,(R Z5021 u76 76),Z994,Z994⟩,⟨Z1965,Z5728,Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z6975,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5329 u87 87),Z1201,Z1201⟩,⟨Z2205,Z6007,Z2205,Z2205⟩,⟨Z2885,(R (R Z7460 u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4437 u26 26) u90 90),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R Z1516 u94 94),(R Z5559 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2330 45),Z6480,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,(R Z7672 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4939 u26 26) u76 76) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1819 107),(R (R Z5639 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z6851 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3301⟩,⟨⟨Z1016,(R Z5043 u76 76),Z1016,Z1016⟩,⟨Z1987,(R Z5755 u96 96),Z1987,Z1987⟩,⟨Z2772,(R (R Z7008 u64 64) u94 94),Z2772,Z2772⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R (R (R Z4071 u26 26) u76 76) u90 90),Z88,Z88⟩,⟨Z1292,(R Z5363 u96 96),Z1292,Z1292⟩,⟨(R u107 Z2232 107),Z6120,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,Z7526,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4460 u26 26) u90 90),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1582,(R (R Z5590 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,(R Z7767 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z750,(R (R (R (R Z4981 u26 26) u76 76) u90 90) u96 96),Z750,Z750⟩,⟨Z1858,Z5657,Z1858,Z1858⟩,⟨Z2648,Z6893,Z2648,Z2648⟩,Z3351⟩,⟨⟨Z1034,(R (R (R Z5225 u79 79) u87 87) u96 96),Z1034,Z1034⟩,⟨Z2022,(R Z5775 u96 96),Z2022,Z2022⟩,⟨Z2804,Z7089,Z2804,Z2804⟩,Z3680⟩⟩,⟨⟨⟨Z161,(R (R (R Z4204 u26 26) u79 79) u90 90),Z161,Z161⟩,⟨Z1403,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1403,Z1403⟩,⟨(R u43 Z2250 43),Z6332,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2994 u90 90),(R Z7600 u94 94),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4560 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5606 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6758,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3176,(R Z7791 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z936,(R Z5001 u76 76),Z936,Z936⟩,⟨Z1889,Z5696,Z1889,Z1889⟩,⟨Z2671,(R Z6945 u64 64),Z2671,Z2671⟩,Z3433⟩,⟨⟨(R u22 Z1100 22),(R (R (R Z5245 u26 26) u79 79) u90 90),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2061,(R Z5797 u112 112),Z2061,Z2061⟩,⟨(R Z2839 u87 87),Z7189,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1153,(R Z5285 u79 79),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,Z7428,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),(R Z4416 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5541 u87 87),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R Z7652 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4676 u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1774,(R (R (R Z5627 u26 26) u90 90) u112 112),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6820 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3237⟩,⟨⟨Z998,(R Z5026 u76 76),Z998,Z998⟩,⟨Z1969,(R Z5738 u112 112),Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z6980,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R (R Z5340 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u43 Z2214 43),Z6052,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2889,Z7470,Z2889,Z2889⟩⟩,⟨⟨Z315,(R (R Z4444 u26 26) u90 90),Z315,Z315⟩,⟨(R u22 Z1528 22),(R Z5566 u87 87),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2335 45),(R Z6534 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3091,Z7678,Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R (R Z4966 u26 26) u76 76) u87 87) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1833,(R (R (R Z5643 u26 26) u90 90) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6863,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1020,(R (R Z5048 u76 76) u112 112),Z1020,Z1020⟩,⟨Z1991,(R Z5760 u96 96),Z1991,Z1991⟩,⟨(R Z2782 u86 86),(R Z7021 u64 64),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4088 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,(R (R Z5377 u96 96) u112 112),Z1360,Z1360⟩,⟨(R u107 Z2238 107),Z6160,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2963,Z7568,Z2963,Z2963⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4466 u26 26) u90 90),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1586,(R (R Z5594 u26 26) u90 90),Z1586,Z1586⟩,⟨(R Z2457 u16 16),(R (R Z6600 u64 64) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3119 45),(R (R Z7775 u64 64) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4985 u26 26) u76 76) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5664 u96 96),Z1863,Z1863⟩,⟨Z2653,(R Z6908 u94 94),Z2653,Z2653⟩,Z3372⟩,⟨⟨Z1040,(R (R Z5233 u79 79) u87 87),Z1040,Z1040⟩,⟨Z2044,(R (R Z5780 u96 96) u112 112),Z2044,Z2044⟩,⟨Z2815,(R Z7109 u94 94),Z2815,Z2815⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4216 u79 79) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1410,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2271 107),(R Z6348 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2998 u90 90),(R (R Z7604 u64 64) u94 94),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z463,(R Z4574 u96 96),Z463,Z463⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5610 u26 26) u90 90) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),(R (R Z7796 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,(R (R Z5007 u76 76) u112 112),Z970,Z970⟩,⟨(R u109 Z1924 109),(R Z5711 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2675,(R Z6962 u94 94),Z2675,Z2675⟩,Z3439⟩,⟨⟨(R u22 Z1104 22),(R (R Z5253 u79 79) u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2076,(R Z5807 u112 112),Z2076,Z2076⟩,⟨Z2844,(R Z7229 u94 94),Z2844,Z2844⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R Z5292 u79 79),Z1158,Z1158⟩,⟨Z2177,(R Z5864 u112 112),Z2177,Z2177⟩,⟨Z2877,(R Z7444 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4428 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1489,(R (R Z5545 u87 87) u96 96),Z1489,Z1489⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3066,(R Z7656 u94 94),Z3066,Z3066⟩⟩,⟨⟨(R Z588 u16 16),Z4716,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1780,(R (R Z5631 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6824,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3258⟩,⟨⟨Z1002,(R (R Z5031 u76 76) u112 112),Z1002,Z1002⟩,⟨Z1979,(R Z5744 u112 112),Z1979,Z1979⟩,⟨(R u22 Z2749 22),(R Z7000 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1214 22),(R (R Z5344 u26 26) u90 90),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2223 43),(R Z6068 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2898 49),Z7479,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z330 72),(R (R (R Z4450 u26 26) u90 90) u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1574,(R Z5575 u87 87),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6545,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3096,Z7683,Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4970 u76 76) u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1843,(R (R Z5647 u26 26) u90 90),Z1843,Z1843⟩,⟨(R u113 Z2613 113),Z6870,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3321⟩,⟨⟨Z1026,(R Z5056 u76 76),Z1026,Z1026⟩,⟨Z1995,(R Z5764 u96 96),Z1995,Z1995⟩,⟨(R Z2786 u86 86),Z7027,(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4108 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,Z5393,Z1369,Z1369⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z2973,Z7573,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4516 u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1591,(R (R (R Z5598 u26 26) u90 90) u96 96),Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z6718,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),(R (R Z7781 u64 64) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4989 u26 26) u76 76) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R Z5670 u96 96),Z1879,Z1879⟩,⟨Z2661,Z6936,Z2661,Z2661⟩,Z3384⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R (R (R Z5237 u26 26) u79 79) u90 90) u96 96),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2049,(R Z5785 u96 96),Z2049,Z2049⟩,⟨Z2821,(R Z7142 u94 94),Z2821,Z2821⟩,Z3715⟩⟩,⟨⟨⟨Z177,(R (R Z4236 u79 79) u112 112),Z177,Z177⟩,⟨Z1418,(R (R Z5522 u87 87) u96 96),Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z6364,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R Z7617 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4588 u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1731,(R (R (R Z5614 u26 26) u90 90) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6794,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3198,Z7819,Z3198,Z3198⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5012 u76 76) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1936 109),Z5718,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2679,Z6966,Z2679,Z2679⟩,Z3464⟩,⟨⟨(R u22 Z1108 22),(R Z5262 u79 79),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u72 Z2082 72),Z5816,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,(R Z7402 u94 94),Z2852,Z2852⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26797 ok26797)
